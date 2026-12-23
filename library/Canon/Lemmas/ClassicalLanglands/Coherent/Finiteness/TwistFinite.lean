import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DirectImage
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.CohomologyFinite
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ChartRatios
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Twist
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Finiteness and vanishing for the twisting sheaves

Let `g : Y ⟶ X` be a morphism to a separated scheme over a ring, with projective chart data on
`Y` over the ring. Over an affine open of `X` with Noetherian ring of functions the Čech complex
of `𝒪(m)` for the charts has finitely generated cohomology, vanishing in positive degrees for
large `m`. In particular `H^q(Y, 𝒪(m))` is finitely generated over a Noetherian base.

## Main results

* `AlgebraicGeometry.ProjectiveChartData.exists_forall_twistSystem`.
* `AlgebraicGeometry.ProjectiveChartData.hasFiniteCech_twist`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

namespace ProjectiveChartData

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} (g : Y ⟶ X) {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t) (V : X.Opens) (m : ℕ)

/-- Sections over an open, as modules over its functions. -/
abbrev sectionsAt (V : X.Opens) : X.Modules ⥤ ModuleCat.{u} Γ(X, V) :=
  SheafOfModules.evaluation X.ringCatSheaf (op V)

/-- The system of sections of `𝒪(m)` over the intersections of the charts with the preimage
of `V`. -/
abbrev twistSystem : Finset D.index ⥤ ModuleCat.{u} Γ(X, V) :=
  cechSystem D.chart (D.twist m) ⋙ Scheme.Modules.pushforward g ⋙ sectionsAt V

/-- An element of the system of sections as a section. -/
abbrev twistValue {S : Finset D.index} (z : (D.twistSystem g V m).obj S) :
    Γ(D.twist m, D.preimageChart g V S) :=
  extendEquiv (S.inf D.chart) (D.twist m) (g ⁻¹ᵁ V) z

variable {g V m}

theorem twistValue_smul {S : Finset D.index} (b : Γ(X, V))
    (z : (D.twistSystem g V m).obj S) :
    D.twistValue g V m (b • z) = D.fromBase g V S b • D.twistValue g V m z := by
  let z' : Γ(extendOpen (S.inf D.chart) (D.twist m), g ⁻¹ᵁ V) := z
  change extendEquiv _ _ _ (g.app V b • z') = _
  rw [extendEquiv_smul]
  congr 1

theorem twistValue_res {S T : Finset D.index} (h : S ⊆ T) (z : (D.twistSystem g V m).obj S) :
    D.twistValue g V m (GradedCech.res (D.twistSystem g V m) h z) =
      (D.twist m).res (D.preimageChart_anti g V h) (D.twistValue g V m z) :=
  extendEquiv_map (Finset.inf_mono h) _

variable (g V m)

/-- The map from functions to sections of `𝒪(m)` given by the generator of a chart. -/
def twistTrivialization (S : Finset D.index) (j : D.index) (hj : j ∈ S) :
    (D.system g V).obj S ≃ₗ[Γ(X, V)] (D.twistSystem g V m).obj S :=
  LinearEquiv.ofBijective
    (show (D.system g V).obj S →ₗ[Γ(X, V)] (D.twistSystem g V m).obj S from
    { toFun := fun x ↦ (show ↑((D.twistSystem g V m).obj S) from
        (extendEquiv (S.inf D.chart) (D.twist m) (g ⁻¹ᵁ V)).symm
          ((show Γ(Y, D.preimageChart g V S) from x) •
            (D.twist m).res (inf_le_left.trans (Finset.inf_le hj)) (D.twistGenerator m j)))
      map_add' := fun x y ↦
        (congrArg (extendEquiv (S.inf D.chart) (D.twist m) (g ⁻¹ᵁ V)).symm
          (add_smul (show Γ(Y, D.preimageChart g V S) from x)
            (show Γ(Y, D.preimageChart g V S) from y) _)).trans
          (map_add (extendEquiv (S.inf D.chart) (D.twist m) (g ⁻¹ᵁ V)).symm _ _)
      map_smul' := fun b x ↦ by
        apply (extendEquiv (S.inf D.chart) (D.twist m) (g ⁻¹ᵁ V)).injective
        refine Eq.trans ?_ (D.twistValue_smul b _).symm
        rw [twistValue, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, smul_smul]
        rfl })
    ((extendEquiv (S.inf D.chart) (D.twist m) (g ⁻¹ᵁ V)).symm.bijective.comp
      (D.bijective_smul_twistGenerator m (inf_le_left.trans (Finset.inf_le hj))))

theorem twistValue_twistTrivialization {S : Finset D.index} {j : D.index} (hj : j ∈ S)
    (x : (D.system g V).obj S) :
    D.twistValue g V m (D.twistTrivialization g V m S j hj x) =
      (show Γ(Y, D.preimageChart g V S) from x) •
        (D.twist m).res (inf_le_left.trans (Finset.inf_le hj)) (D.twistGenerator m j) :=
  (extendEquiv (S.inf D.chart) (D.twist m) (g ⁻¹ᵁ V)).apply_symm_apply _

variable [Fintype D.index] [DecidableEq D.index] (s : X ⟶ Spec (.of A)) [IsSeparated s]
  (hV : IsAffineOpen V) (hs : g ≫ s = t)

/-- The system of sections of `𝒪(m)` is the twist of degree `m` of the system of functions. -/
def twistOfTrivializations :
    (D.chartRatios g V s hV hs).Twist m (D.twistSystem g V m) where
  equiv := D.twistTrivialization g V m
  equiv_change {S j l} hj hl x := by
    apply (extendEquiv (S.inf D.chart) (D.twist m) (g ⁻¹ᵁ V)).injective
    refine (D.twistValue_twistTrivialization g V m hl x).trans
      (Eq.trans ?_ (D.twistValue_twistTrivialization g V m hj _).symm)
    show (show Γ(Y, D.preimageChart g V S) from x) • _ =
      (D.chartRatio g V S j l ^ m * (show Γ(Y, D.preimageChart g V S) from x)) • _
    rw [chartRatio, dif_pos hj, ← map_pow, mul_comm, mul_smul,
      D.res_twistGenerator m (inf_le_left.trans (Finset.inf_le hj))
        (inf_le_left.trans (Finset.inf_le hl))]
  res_equiv {S T} h {j} hj x := by
    apply (extendEquiv (T.inf D.chart) (D.twist m) (g ⁻¹ᵁ V)).injective
    refine (D.twistValue_res h _).trans
      (Eq.trans ?_ (D.twistValue_twistTrivialization g V m (h hj) _).symm)
    rw [twistValue_twistTrivialization, res_smul, res_res]
    rfl

include s hV hs in
/-- The Čech complexes of the twists have finitely generated cohomology, vanishing in positive
degrees for large twists. -/
theorem exists_forall_twistSystem [IsNoetherianRing Γ(X, V)] [LinearOrder D.index] :
    ∃ m₀ : ℕ, ∀ m : ℕ,
      (∀ q, Module.Finite Γ(X, V)
        ((FinsetComplex.complex (D.twistSystem g V m)).homology q)) ∧
      (m₀ ≤ m → ∀ q, 0 < q →
        IsZero ((FinsetComplex.complex (D.twistSystem g V m)).homology q)) := by
  classical
  obtain ⟨m₀, h⟩ := (D.chartRatios g V s hV hs).exists_forall_twist
  exact ⟨m₀, fun m ↦ h m _ (D.twistOfTrivializations g V m s hV hs)⟩

omit [DecidableEq D.index] in
/-- Vanishing of the cohomology of the system of sections is exactness of the Čech complex over
the preimage of `V`. -/
theorem exact_cechSectionsSystem [LinearOrder D.index] (n : ℕ)
    (h : IsZero ((FinsetComplex.complex (D.twistSystem g V m)).homology (n + 1))) :
    (ShortComplex.mk (FinsetComplex.d (cechSectionsSystem D.chart (D.twist m) (g ⁻¹ᵁ V)) n)
      (FinsetComplex.d (cechSectionsSystem D.chart (D.twist m) (g ⁻¹ᵁ V)) (n + 1))
      (FinsetComplex.d_comp_d (cechSectionsSystem D.chart (D.twist m) (g ⁻¹ᵁ V)) n)).Exact := by
  let F := forget₂ (ModuleCat.{u} Γ(X, V)) Ab.{u}
  let α : D.twistSystem g V m ⋙ F ≅ cechSectionsSystem D.chart (D.twist m) (g ⁻¹ᵁ V) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
  have h₁ : ((FinsetComplex.complex (D.twistSystem g V m)).sc' n (n + 1) (n + 1 + 1)).Exact := by
    rw [← HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr h
  have h₂ : ((F.mapHomologicalComplex _).obj (FinsetComplex.complex
      (D.twistSystem g V m))).ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
    exact h₁.map F
  have h₃ : (FinsetComplex.complex (cechSectionsSystem D.chart (D.twist m) (g ⁻¹ᵁ V))).ExactAt
      (n + 1) :=
    h₂.of_iso (FinsetComplex.mapIso (D.twistSystem g V m) F ≪≫
      { hom := FinsetComplex.map α.hom
        inv := FinsetComplex.map α.inv
        hom_inv_id := HomologicalComplex.hom_ext _ _ fun k ↦ Limits.Pi.hom_ext _ _ fun r ↦ by
          simp [FinsetComplex.map_f, FinsetComplex.mapObj]
        inv_hom_id := HomologicalComplex.hom_ext _ _ fun k ↦ Limits.Pi.hom_ext _ _ fun r ↦ by
          simp [FinsetComplex.map_f, FinsetComplex.mapObj] })
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)] at h₃
  refine (ShortComplex.exact_iff_of_iso ?_).mp h₃
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'])
    (by simp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'])

end ProjectiveChartData

/-- A finitely generated module stays finitely generated along a surjective map of rings. -/
theorem finite_restrictScalars_of_surjective {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Surjective φ) (M : ModuleCat.{u} S) [h : Module.Finite S M] :
    Module.Finite R ((ModuleCat.restrictScalars φ).obj M) := by
  classical
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin (R := S) (M := M)
  let e' : Fin n → ((ModuleCat.restrictScalars φ).obj M : ModuleCat.{u} R) := e
  refine ⟨⟨Finset.univ.image e', eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hx : (show M from x) ∈ Submodule.span S (Set.range e) := he ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun S |>.mp hx
  choose a ha using hφ
  have : ∑ i, a (c i) • e' i = x := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hc
    show φ (a (c i)) • e i = c i • e i
    rw [ha]
  rw [← this]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

namespace ProjectiveChartData

variable {A : CommRingCat.{u}} {Y : Scheme.{u}} {t : Y ⟶ Spec A} [Y.IsSeparated]
  (D : ProjectiveChartData (A := A) t) (m : ℕ) [Fintype D.index] [LinearOrder D.index]

omit [Y.IsSeparated] in
/-- The Čech cohomology of `𝒪(m)` over a Noetherian base is finitely generated. -/
theorem hasFiniteCech_twist [IsNoetherianRing A] :
    HasFiniteCech t D.chart (D.twist m) := by
  classical
  intro q
  have : IsNoetherianRing Γ(Spec A, ⊤) :=
    isNoetherianRing_of_ringEquiv A (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  obtain ⟨m₀, h⟩ := D.exists_forall_twistSystem t ⊤ (𝟙 (Spec A)) (isAffineOpen_top _)
    (Category.comp_id t)
  let F := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso A).inv.hom
  let K := FinsetComplex.complex (D.twistSystem t ⊤ m)
  let σ (S : Finset D.index) :
      (D.twistSystem t ⊤ m ⋙ F).obj S ≅ (cechModuleSystem t D.chart (D.twist m)).obj S :=
    LinearEquiv.toModuleIso (X₁ := ((D.twistSystem t ⊤ m ⋙ F).obj S : ModuleCat.{u} A))
      (show ((D.twistSystem t ⊤ m ⋙ F).obj S : ModuleCat.{u} A) ≃ₗ[A]
          (cechModuleSystem t D.chart (D.twist m)).obj S from
      { toFun := fun z ↦ (cechTermEquiv t D.chart (D.twist m) S).symm
          ((D.twist m).res (le_inf le_rfl le_top) (D.twistValue t ⊤ m z))
        map_add' := fun x y ↦ by
          rw [← map_add, ← map_add]
          congr 1
          exact congrArg ((D.twist m).res _)
            (map_add (extendEquiv (S.inf D.chart) (D.twist m) (t ⁻¹ᵁ ⊤)) x y)
        map_smul' := fun a z ↦ by
          apply (cechTermEquiv t D.chart (D.twist m) S).injective
          rw [RingHom.id_apply, cechTermEquiv_smul, AddEquiv.apply_symm_apply,
            AddEquiv.apply_symm_apply]
          show (D.twist m).res _ (D.twistValue t ⊤ m ((Scheme.ΓSpecIso A).inv a •
            (show (D.twistSystem t ⊤ m).obj S from z))) = _
          rw [twistValue_smul, res_smul]
          congr 1
          simp only [fromBase, baseToSections, ← ConcreteCategory.comp_apply,
            Scheme.Hom.appLE_map, Category.assoc]
          rw [Scheme.Hom.appLE]
        invFun := fun y ↦ (extendEquiv (S.inf D.chart) (D.twist m) (t ⁻¹ᵁ ⊤)).symm
          ((D.twist m).res inf_le_left (cechTermEquiv t D.chart (D.twist m) S y))
        left_inv := fun z ↦ by
          apply (extendEquiv (S.inf D.chart) (D.twist m) (t ⁻¹ᵁ ⊤)).injective
          rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, res_res]
          exact res_self _
        right_inv := fun y ↦ by
          apply (cechTermEquiv t D.chart (D.twist m) S).injective
          rw [AddEquiv.apply_symm_apply, twistValue, AddEquiv.apply_symm_apply, res_res]
          exact res_self _ })
  have hσ {S T : Finset D.index} (h : S ⊆ T) :
      FinsetComplex.trans (D.twistSystem t ⊤ m ⋙ F) h ≫ (σ T).hom =
        (σ S).hom ≫ FinsetComplex.trans (cechModuleSystem t D.chart (D.twist m)) h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    apply (cechTermEquiv t D.chart (D.twist m) T).injective
    show cechTermEquiv t D.chart (D.twist m) T ((cechTermEquiv t D.chart (D.twist m) T).symm
        ((D.twist m).res _ (D.twistValue t ⊤ m (GradedCech.res (D.twistSystem t ⊤ m) h z)))) =
      cechTermEquiv t D.chart (D.twist m) T (FinsetComplex.trans
        (cechModuleSystem t D.chart (D.twist m)) h ((σ S).hom z))
    refine ((cechTermEquiv t D.chart (D.twist m) T).apply_symm_apply _).trans
      (Eq.trans ?_ (cechTermEquiv_trans t D.chart (D.twist m) h _).symm)
    show (D.twist m).res _ (D.twistValue t ⊤ m (GradedCech.res (D.twistSystem t ⊤ m) h z)) =
      (D.twist m).res (Finset.inf_mono h) (cechTermEquiv t D.chart (D.twist m) S
        ((cechTermEquiv t D.chart (D.twist m) S).symm _))
    rw [twistValue_res, AddEquiv.apply_symm_apply, res_res, res_res]
    rfl
  let e : ((F.mapHomologicalComplex _).obj K) ≅
      FinsetComplex.complex (cechModuleSystem t D.chart (D.twist m)) :=
    FinsetComplex.mapIso (D.twistSystem t ⊤ m) F ≪≫
      GradedCech.complexIso (fun S _ ↦ σ S) fun _ h ↦ hσ h
  have hfin : Module.Finite A (F.obj (K.sc q).homology) :=
    have : Module.Finite Γ(Spec A, ⊤) (K.sc q).homology := (h m).1 q
    finite_restrictScalars_of_surjective _
      (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.surjective _
  exact Module.Finite.equiv (((K.sc q).mapHomologyIso F).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (.up ℕ) q).mapIso e).toLinearEquiv

end ProjectiveChartData

end AlgebraicGeometry
