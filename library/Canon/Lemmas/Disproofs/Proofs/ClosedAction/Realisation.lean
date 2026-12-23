/-
Automorphisms of the extended surface group induced by the classes over a mapping class of the
closed surface.
-/
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.Casson.Morita.Proofs.Core.ClosedRealisation
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.Extension
import Canon.QuantumRep.SUn.Representation

/-!
# Realising automorphisms of the surface word

An automorphism of the free group on the standard generators that fixes the surface word is
induced by an orientation-preserving diffeomorphism of the closed surface.  Every class fixing the
puncture over that mapping class acts on the universal central extension of the surface group as
the automorphism, up to a conjugation and powers of the central generator.

Route: `FiniteTypeFoundations.MoritaCore.exists_induces` (Dehn, Nielsen and Baer) for the
homeomorphism, `Surface.exists_mem_diffeoGroup_isotopicThrough` for its smoothing.

## Main results

* `Disproofs.ClosedAction.exists_surjection_forall`: one surjection onto the fundamental
  group for all classes.
* `Disproofs.ClosedAction.exists_mod_forall_induces`: the realisation.
-/

open FlatConnection Surface Surface.PunctureMarking QuantisationTheory.HyperellipticKernel
open Surface.Johnson (wordStabilizer)
open scoped Manifold ContDiff

noncomputable section

namespace Disproofs.ClosedAction

variable {g : ℕ}

/-- The values in the extension of the words in the standard generators. -/
def toExtension (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) →* SurfaceGroupExtension g :=
  (freeToExtension g).comp (FreeGroup.freeGroupCongr (pairIndex g)).toMonoidHom

/-- The surface word goes to the central generator. -/
theorem toExtension_surfaceRelator :
    toExtension g (surfaceRelator g) = SurfaceGroupExtension.centre g := by
  change freeToExtension g (FreeGroup.freeGroupCongr (pairIndex g) (surfaceRelator g)) = _
  rw [congr_surfaceRelator, freeToExtension_word]

/-- Every element of the extension is the value of a word. -/
theorem surjective_toExtension : Function.Surjective (toExtension g) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨o, rfl⟩
  rcases o with - | x
  · exact ⟨_, toExtension_surfaceRelator⟩
  · exact ⟨.of ((pairIndex g).symm x), by simp [toExtension, freeToExtension]⟩

/-- A word is trivial in the surface group when it lies in the normal closure of the relator. -/
theorem toSurfaceGroup_toExtension_eq_one_iff (z : FreeGroup (Fin g ⊕ Fin g)) :
    SurfaceGroupExtension.toSurfaceGroup g (toExtension g z) = 1 ↔
      z ∈ Subgroup.normalClosure {surfaceRelator g} := by
  change SurfaceGroupExtension.toSurfaceGroup g
    (freeToExtension g (FreeGroup.freeGroupCongr (pairIndex g) z)) = 1 ↔ _
  rw [← mk_eq_toSurfaceGroup_freeToExtension, PresentedGroup.mk_eq_one_iff]
  have h := Subgroup.map_normalClosure {surfaceRelator g}
    (FreeGroup.freeGroupCongr (pairIndex g)).toMonoidHom
    (FreeGroup.freeGroupCongr (pairIndex g)).surjective
  rw [Set.image_singleton] at h
  erw [← congr_surfaceRelator, ← h]
  exact Subgroup.mem_map_iff_mem (FreeGroup.freeGroupCongr (pairIndex g)).injective

section Surjection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {p : S} {q : ({p}ᶜ : Set S)}

/-- In every marking some surjection of the extension onto the fundamental group of the surface,
with the powers of the central generator as kernel, carries the automorphism that a class fixing
the puncture induces to the action of the class, up to a conjugation. -/
theorem exists_surjection_forall (hg : 2 ≤ g) (Sg : ClosedOriented S g)
    (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g) :
    ∃ u : SurfaceGroupExtension g →* FundamentalGroup.Concat S q.1, Function.Surjective u ∧
      u.ker = Subgroup.zpowers (SurfaceGroupExtension.centre g) ∧
      ∀ (f : diffeoGroup Sg.orientation ({p} : Set S)) (α : SurfaceGroupExtension.centreAut g),
        Mod.InducesExtensionAut Sg μ (QuotientGroup.mk f) α →
          ∃ (γ : Path ((f : S ≃ₜ S) q.1) q.1) (d : FundamentalGroup.Concat S q.1), ∀ y,
            u ((α : MulAut (SurfaceGroupExtension g)) y) =
              d * (f : S ≃ₜ S).mulAutFundamentalGroup γ (u y) * d⁻¹ := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨μ₀, m, hl⟩ := exists_liesOver (two_pos.trans_le hg) Sg.isOfType p q
  let τ : MulAut (SurfaceGroupExtension g) := μ₀.symm.trans μ
  let u : SurfaceGroupExtension g →* FundamentalGroup.Concat S q.1 :=
    (m.symm.toMonoidHom.comp (SurfaceGroupExtension.toSurfaceGroup g)).comp τ.symm.toMonoidHom
  have hu : ∀ w, u (μ (QuotientGroup.mk w)) = FundamentalGroup.Concat.map (inclusion p) rfl w :=
    fun w => by
      change m.symm (SurfaceGroupExtension.toSurfaceGroup g (μ₀ (μ.symm (μ _)))) = _
      rw [μ.symm_apply_apply, hl]
      exact m.symm_apply_apply _
  refine ⟨u, (m.symm.surjective.comp (surjective_toSurfaceGroup g)).comp τ.symm.surjective,
    le_antisymm (fun y hy => ?_) (Subgroup.zpowers_le.2 ?_), fun f α hα => ?_⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (ker_toSurfaceGroup_le_zpowers g
      (MonoidHom.mem_ker.2 (m.symm.map_eq_one_iff.1 (MonoidHom.mem_ker.1 hy))))
    obtain ⟨i, hi⟩ := exists_centre_zpow_eq_symm_centre hg τ.symm
    rw [τ.symm_symm] at hi
    rw [show y = τ (τ.symm y) from (τ.apply_symm_apply y).symm]
    refine (congrArg (· ∈ _) (congrArg τ hk)).mp ?_
    rw [map_zpow, ← hi]
    exact zpow_mem (zpow_mem (Subgroup.mem_zpowers _) _) _
  · obtain ⟨i, hi⟩ := exists_centre_zpow_eq_symm_centre hg τ
    refine MonoidHom.mem_ker.2 (m.symm.map_eq_one_iff.2 ?_)
    refine (congrArg (SurfaceGroupExtension.toSurfaceGroup g) hi).symm.trans ?_
    simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
  let γ := PathConnectedSpace.somePath (puncturedHomeo f q) q
  let γ' : Path ((f : S ≃ₜ S) q.1) q.1 := (γ.map (inclusion p).continuous).cast rfl rfl
  let σ := MulAut.congr μ (puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ)
  have hσ : ∀ y, u (σ y) = (f : S ≃ₜ S).mulAutFundamentalGroup γ' (u y) := by
    intro y
    obtain ⟨z, rfl⟩ := μ.surjective y
    induction z using QuotientGroup.induction_on with
    | _ x =>
      have h1 : σ (μ (QuotientGroup.mk x)) =
          μ (QuotientGroup.mk ((puncturedHomeo f).mulAutFundamentalGroup γ x)) := by
        simp only [σ, MulAut.congr]
        exact congrArg μ (congrArg _ (μ.symm_apply_apply _))
      rw [h1, hu, hu]
      exact concatMap_inclusion_mulAutFundamentalGroup (puncturedHomeo f)
        (f : S ≃ₜ S) (fun _ => rfl) γ x
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 ((diffeoExtensionClass_eq Sg μ f γ).symm.trans hα)
  refine ⟨γ', u (σ a), fun y => ?_⟩
  have hx : (α : MulAut (SurfaceGroupExtension g)) y = σ (a * y * a⁻¹) := by
    rw [← MulAut.conj_apply, ha, ← MulAut.mul_apply, mul_inv_cancel_left]
  rw [hx, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hσ y]

end Surjection

/-- **Realisation.**  An automorphism of the free group fixing the surface word has a mapping class
of the closed surface such that every class fixing the puncture over it acts on the extension as
the automorphism, up to a conjugation and powers of the central generator. -/
theorem exists_mod_forall_induces {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] (hg : 2 ≤ g)
    (Sg : ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}
    (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g) (b : wordStabilizer g) :
    ∃ φ₀ : Mod Sg.orientation (∅ : Set S), ∀ φ : Mod Sg.orientation ({p} : Set S),
      QuantumRep.SUn.ForgetsTo φ φ₀ → ∀ α, Mod.InducesExtensionAut Sg μ φ α →
        ∃ D : SurfaceGroupExtension g, ∀ z, ∃ m : ℤ,
          (α : MulAut (SurfaceGroupExtension g)) (toExtension g z) =
            D * toExtension g (b.1 z) * D⁻¹ * SurfaceGroupExtension.centre g ^ m := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  obtain ⟨u, hu, hker, hcov⟩ := exists_surjection_forall hg Sg μ
  -- the marking of the closed surface
  let η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S q.1 :=
    (MulEquiv.inv' (FundamentalGroup S q.1)).symm.toMonoidHom.comp (u.comp (toExtension g))
  have hη : ∀ z, MulOpposite.op (η z) = (u (toExtension g z))⁻¹ := fun z => rfl
  have hsurj : Function.Surjective η := (MulEquiv.inv' _).symm.surjective.comp
    (hu.comp surjective_toExtension)
  have hkerη : η.ker = Subgroup.normalClosure {surfaceRelator g} := by
    ext z
    rw [← toSurfaceGroup_toExtension_eq_one_iff, MonoidHom.mem_ker]
    change (MulEquiv.inv' (FundamentalGroup S q.1)).symm (u (toExtension g z)) = 1 ↔ _
    rw [MulEquiv.map_eq_one_iff, ← MonoidHom.mem_ker, hker]
    refine ⟨fun h => ?_, fun h => ker_toSurfaceGroup_le_zpowers g (MonoidHom.mem_ker.2 h)⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
    rw [← hk, map_zpow]
    simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
  obtain ⟨f₁, hf₁⟩ := FiniteTypeFoundations.MoritaCore.exists_induces Sg (by omega) hsurj hkerη b
  obtain ⟨d, hd, hiso⟩ := exists_mem_diffeoGroup_isotopicThrough Sg.orientation f₁.2
  refine ⟨QuotientGroup.mk ⟨d, hd⟩, ?_⟩
  rintro _ ⟨f, f₀, hf, rfl, hf₀⟩ α hα
  have hind : (f : S ≃ₜ S).Induces η b.1 := by
    rw [← hf]
    exact (hf₁.of_homotopic hiso.homotopic.symm).of_homotopic
      (SmoothIsotopicThrough.isotopicThrough (Mod.mk_eq_mk_iff.1 hf₀)).homotopic
  obtain ⟨p', hp'⟩ := hind
  obtain ⟨γ, e, he⟩ := hcov f α hα
  have hact : ∀ z, (f : S ≃ₜ S).mulAutFundamentalGroup p' (u (toExtension g z)) =
      u (toExtension g (b.1 z)) := fun z => by
    have h := congrArg MulOpposite.op (hp' z)
    rw [hη] at h
    rw [← inv_inj, ← map_inv, ← hη, h]
    rfl
  obtain ⟨D, hD⟩ := hu (e * FundamentalGroup.Concat.mk (γ.symm.trans p'))
  refine ⟨D, fun z => ?_⟩
  have hz : (D * toExtension g (b.1 z) * D⁻¹)⁻¹ *
      (α : MulAut (SurfaceGroupExtension g)) (toExtension g z) ∈ u.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, he,
      Homeomorph.mulAutFundamentalGroup_change_path (f : S ≃ₜ S) γ p', MulAut.mul_apply, hact,
      MulAut.conj_apply, map_mul, map_mul, map_inv, hD]
    group
  rw [hker] at hz
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hz
  exact ⟨m, by rw [hm, mul_inv_cancel_left]⟩

end Disproofs.ClosedAction

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
