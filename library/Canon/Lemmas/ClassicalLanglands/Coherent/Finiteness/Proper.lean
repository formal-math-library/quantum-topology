import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.ChowCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.TestModule
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.TwistFinite

/-!
# Finiteness of coherent cohomology for proper schemes over a Noetherian ring

For a scheme `X` proper over a Noetherian ring `A` the cohomology of a coherent module is
finitely generated over `A`. The proof is by dévissage: at each point the direct image of a high
twist along a projective cover of the closure of the point is a test module.

## Main results

* `AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_coherent`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

namespace ProjectiveChartData

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} (g : Y ⟶ X) {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t) (V : X.Opens) (m : ℕ)

/-- The restriction of a section over the preimage of `V` to the charts, as a map of modules. -/
def twistRestriction [Fintype D.index] :
    ((Scheme.Modules.pushforward g ⋙ sectionsAt V).obj (D.twist m)) ⟶
      FinsetComplex.obj (D.twistSystem g V m) 0 :=
  (Scheme.Modules.pushforward g ⋙ sectionsAt V).map
      (extendUnit ((∅ : Finset D.index).inf D.chart) (D.twist m)) ≫
    FinsetComplex.augmentation (D.twistSystem g V m)

/-- A section over the preimage of `V` is determined by its restrictions to the charts. -/
theorem twistRestriction_injective [Fintype D.index] :
    Function.Injective (D.twistRestriction g V m) := by
  intro (x : Γ(D.twist m, g ⁻¹ᵁ V)) (y : Γ(D.twist m, g ⁻¹ᵁ V)) hxy
  let F : TopCat.Sheaf Ab Y := ⟨_, (D.twist m).isSheaf⟩
  refine F.eq_of_locally_eq' (fun j : D.index ↦ D.preimageChart g V {j}) (g ⁻¹ᵁ V)
    (fun j ↦ homOfLE inf_le_right) (fun z hz ↦ ?_) x y fun j ↦ ?_
  · obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (D.iSup_chart.ge (show z ∈ (⊤ : Y.Opens) from trivial))
    exact Opens.mem_iSup.mpr ⟨j, by simpa using hj, hz⟩
  · let r : FinsetComplex.Simplex D.index 0 := ⟨{j}, rfl⟩
    have hval (w : Γ(D.twist m, g ⁻¹ᵁ V)) :
        D.twistValue g V m (Pi.π (fun s : FinsetComplex.Simplex D.index 0 ↦
          (D.twistSystem g V m).obj s.1) r (D.twistRestriction g V m w)) =
          (D.twist m).res inf_le_right w := by
      have h : FinsetComplex.augmentation (D.twistSystem g V m) ≫ Pi.π (fun s :
          FinsetComplex.Simplex D.index 0 ↦ (D.twistSystem g V m).obj s.1) r =
          FinsetComplex.trans (D.twistSystem g V m) (Finset.empty_subset {j}) := by
        simp [FinsetComplex.augmentation, r]
      show D.twistValue g V m ((FinsetComplex.augmentation (D.twistSystem g V m) ≫
        Pi.π _ r) ((extendUnit ((∅ : Finset D.index).inf D.chart) (D.twist m)).app (g ⁻¹ᵁ V) w)) = _
      rw [h]
      refine (D.twistValue_res (Finset.empty_subset {j}) _).trans ?_
      rw [twistValue, extendEquiv_unit, res_res]
    exact (hval x).symm.trans ((congrArg _ (congrArg _ hxy)).trans (hval y))

/-- Over a Noetherian affine open the sections of the direct image of a twist are finitely
generated. -/
theorem finite_pushforward_twist [Fintype D.index] [LinearOrder D.index]
    (s : X ⟶ Spec (.of A)) [IsSeparated s] (hV : IsAffineOpen V)
    (hs : g ≫ s = t) [IsNoetherianRing Γ(X, V)] :
    Module.Finite Γ(X, V) Γ((Scheme.Modules.pushforward g).obj (D.twist m), V) := by
  obtain ⟨m₀, h⟩ := D.exists_forall_twistSystem g V s hV hs
  let K := FinsetComplex.complex (D.twistSystem g V m)
  let ψ : (Scheme.Modules.pushforward g ⋙ sectionsAt V).obj (D.twist m) ⟶ K.X 0 :=
    D.twistRestriction g V m
  have hψ : ψ ≫ K.d 0 1 = 0 := by
    show D.twistRestriction g V m ≫ (FinsetComplex.complex _).d 0 (0 + 1) = 0
    rw [FinsetComplex.complex_d, twistRestriction, Category.assoc,
      FinsetComplex.augmentation_comp_d, comp_zero]
  have : Mono ψ := (ModuleCat.mono_iff_injective ψ).2 (D.twistRestriction_injective g V m)
  let l := K.liftCycles ψ 1 (by simp) hψ
  have : Mono (l ≫ K.iCycles 0) := by
    rw [HomologicalComplex.liftCycles_i]
    infer_instance
  have : Mono l := mono_of_mono l (K.iCycles 0)
  have := K.isIso_homologyπ ((ComplexShape.up ℕ).prev 0) 0 rfl (by simp)
  have hmono : Mono (l ≫ K.homologyπ 0) := mono_comp' inferInstance inferInstance
  have := (h m).1 0
  exact Module.Finite.of_injective (l ≫ K.homologyπ 0).hom
    ((ModuleCat.mono_iff_injective _).1 hmono)

end ProjectiveChartData

namespace Scheme.Modules

/-- A scheme separated over a ring is separated. -/
theorem isSeparated_of_spec {R : CommRingCat.{u}} {Z : Scheme.{u}} (h : Z ⟶ Spec R)
    [IsSeparated h] : Z.IsSeparated :=
  ⟨by rw [show terminal.from Z = h ≫ terminal.from (Spec R) from Subsingleton.elim _ _]
      infer_instance⟩

variable {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec A)
  [IsProper f]

/-- At every point of a scheme proper over a Noetherian ring there is a test module with finitely
generated Čech cohomology. -/
theorem exists_isTestModule_hasFiniteCech {ι : Type} [LinearOrder ι] [Fintype ι]
    {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i)) (η : X) :
    ∃ G, IsTestModule (HasFiniteCech f U) G η := by
  classical
  have : X.IsSeparated := isSeparated_of_spec f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨Y, g, hY, hg, ⟨D⟩, hrange, hη, hnhd⟩ :=
    exists_projectiveChartData_cover_closure (A := A) f η
  have : Y.IsSeparated := isSeparated_of_spec (g ≫ f)
  let : Fintype D.index := Fintype.ofFinite _
  let : LinearOrder D.index := LinearOrder.lift' _ (Fintype.equivFin D.index).injective
  have (i : ι) := isNoetherianRing_sections (X := X) (haff i)
  choose m₀ hm₀ using fun i ↦ D.exists_forall_twistSystem g (U i) f (haff i) rfl
  let m := Finset.univ.sup m₀
  let : HasDerivedCategory X.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory (ModuleCat.{u} A) := HasDerivedCategory.standard _
  refine ⟨(Scheme.Modules.pushforward g).obj (D.twist m), ?_⟩
  have hexact : IsCechExactLocally g D.chart (D.twist m) := fun x ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.ge (show x ∈ (⊤ : X.Opens) from trivial))
    exact ⟨U i, haff i, hi, fun n ↦ D.exact_cechSectionsSystem g (U i) m n
      ((hm₀ i m).2 (Finset.le_sup (Finset.mem_univ i)) (n + 1) n.succ_pos)⟩
  have hfin : HasFiniteSections ((Scheme.Modules.pushforward g).obj (D.twist m)) := fun V hV ↦ by
    have := isNoetherianRing_sections (X := X) hV
    exact D.finite_pushforward_twist g V m f hV rfl
  obtain ⟨y, hy⟩ := hη
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (D.iSup_chart.ge (show y ∈ (⊤ : Y.Opens) from trivial))
  obtain ⟨V, hηV, hVW⟩ :=
    hnhd (D.chart j) ((Opens.ne_bot_iff_nonempty _).mpr ⟨y, hj⟩)
  refine isTestModule_pushforward g (D.twist m) _ hrange ⟨y, hy⟩ hfin
    (hasFiniteCech_pushforward f hU haff g D.iSup_chart D.isAffineOpen_chart hexact
      (D.hasFiniteCech_twist m))
    hηV hVW (D.twistGenerator m j) fun W' hW' hne h ↦ ?_
  have : Nonempty W' := ((Opens.ne_bot_iff_nonempty W').mp hne).to_subtype
  exact one_ne_zero ((D.bijective_smul_twistGenerator m hW').1
    (a₁ := (1 : Γ(Y, W'))) (a₂ := 0) (by simp [h]))

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- **Finiteness theorem.** The cohomology of a coherent module on a scheme proper over a
Noetherian ring is finitely generated over the ring. -/
theorem finite_cohomology_of_coherent {M : X.Modules} (hM : coherent M) (i : ℤ) :
    Module.Finite A (cohomologyModule f M i) := by
  classical
  have : X.IsSeparated := isSeparated_of_spec f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  obtain ⟨S, hS, hScov⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact ((⊤ : X.Opens) : Set X) from isCompact_univ)
  have : Fintype S := hS.fintype
  let U : Fin (Fintype.card S) → X.Opens := fun k ↦ ((Fintype.equivFin S).symm k).1.1
  have haff (k) : IsAffineOpen (U k) := ((Fintype.equivFin S).symm k).1.2
  have hU : ⨆ k, U k = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x ∈ ((⊤ : X.Opens) : Set X) := Set.mem_univ x
    rw [SetLike.mem_coe, hScov, Opens.mem_iSup] at hx
    obtain ⟨V, hx⟩ := hx
    rw [Opens.mem_iSup] at hx
    obtain ⟨hV, hx⟩ := hx
    exact Opens.mem_iSup.mpr ⟨Fintype.equivFin S ⟨V, hV⟩, by simpa [U] using hx⟩
  have := hM.1
  exact finite_cohomology_of_hasFiniteCech f hU haff
    ((isExactClass_hasFiniteCech f haff).of_coherent
      (fun η ↦ exists_isTestModule_hasFiniteCech f hU haff η) hM) i

end Scheme.Modules

end AlgebraicGeometry
