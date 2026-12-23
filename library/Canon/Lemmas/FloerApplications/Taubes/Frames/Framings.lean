/-
The index of the normal operator of a curve on functions.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.ComplexLines
import Canon.Lemmas.FloerApplications.Taubes.Surface.Index

/-!
# Framings of the normal operator on functions

In a frame of the normal bundle of an immersed curve and a vector field on the surface the normal
sections and the forms of type `(0,1)` are functions, and the normal operator is an operator on
functions.  A framing of the normal operator is then a framing of this operator.

## Main results

* `FarFloer.Taubes.hasSurfaceIndex_of_isFraming`: the index of the operator on functions.
-/

universe u

open Complex EmbeddedContact Function Manifold3 Set
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}

variable (α J v e) in
theorem frameSection_add (f g : v.Domain → ℂ) :
    frameSection α J v e (f + g) = frameSection α J v e f + frameSection α J v e g :=
  funext fun _ => funext fun _ => map_add _ _ _

variable (α J v e) in
theorem frameSection_smul (c : ℝ) (f : v.Domain → ℂ) :
    frameSection α J v e (c • f) = c • frameSection α J v e f :=
  funext fun _ => funext fun z => map_smul (complexLine α J (v.map z).2 (e z)) c (f z)

variable (α J v e X) in
/-- Functions as forms of type `(0,1)`, as a linear map. -/
def frameFormMap : (v.Domain → ℂ) →ₗ[ℝ] FormAlong fun _ : Unit => v where
  toFun := frameForm α J v e X
  map_add' f g := funext fun _ => funext fun z => ContinuousLinearMap.ext fun a => by
    simp [frameForm, add_mul]
  map_smul' c f := funext fun _ => funext fun z => ContinuousLinearMap.ext fun a => by
    refine Eq.trans ?_ (map_smul (complexLine α J (v.map z).2 (e z)) c _)
    simp [frameForm, mul_assoc]

theorem frameForm_apply {z : v.Domain} (hX : X z ≠ 0) (f : v.Domain → ℂ) :
    frameForm α J v e X f () z (X z) = complexLine α J (v.map z).2 (e z) (f z) := by
  simp [frameForm, hX]

/-- A function that is zero at the punctures is determined by its form. -/
theorem eq_of_frameForm_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : ∀ z ∈ v.interior, e z ≠ 0) (hX : ∀ z ∈ v.interior, X z ≠ 0) {f g : v.Domain → ℂ}
    (hf : ∀ p ∈ v.punctures, f p = g p) (h : frameForm α J v e X f = frameForm α J v e X g) :
    f = g := by
  funext z
  by_cases hz : z ∈ v.punctures
  · exact hf z hz
  have h1 (f : v.Domain → ℂ) : quotientMap α J (v.map z).2 (e z)
      (frameForm α J v e X f () z (X z)) = f z := by
    rw [frameForm_apply (hX z hz), quotientMap_complexLine hα hJ,
      quotientMap_self hα hJ _ (he z hz), mul_one]
  rw [← h1 f, ← h1 g, h]

/-- **A framing of the normal operator gives the index of the operator on functions.** -/
theorem hasSurfaceIndex_of_isFraming (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : ∀ z ∈ v.interior, e z ≠ 0) (hX : ∀ z ∈ v.interior, X z ≠ 0)
    (hT : ∀ f ∈ surfaceFields v σ, normalOperator α J (fun _ : Unit => v) 0
      (frameSection α J v e f) = frameForm α J v e X (surfaceOperator v X T f))
    (h1 : BijOn (frameSection α J v e) (surfaceFields v σ) (normalSections α J fun _ : Unit => v))
    (h2 : BijOn (frameForm α J v e X) (surfaceFields v σ) (normalTargets α J fun _ : Unit => v))
    (h3 : (fun q f => q (frameSection α J v e f)) '' normalForms (fun _ : Unit => v) =
      surfaceForms v) {f : Border (SectionAlong fun _ : Unit => v) (FormAlong fun _ : Unit => v)}
    (hf : f.IsFraming (normalOperator α J (fun _ : Unit => v) 0)
      (normalSections α J fun _ : Unit => v) (normalTargets α J fun _ : Unit => v)
      (normalForms fun _ : Unit => v)) : HasSurfaceIndex v σ X T (f.n - f.m) := by
  obtain ⟨hψ, hQ, hadd, hsmul, hsol⟩ := hf
  choose ψ hψ1 hψ2 using fun j => h2.surjOn (hψ j)
  let b : Border (v.Domain → ℂ) (v.Domain → ℂ) :=
    ⟨f.m, f.n, ψ, fun u => f.Q (frameSection α J v e u), f.M⟩
  have h4 (u : v.Domain → ℂ) (p : Fin f.m → ℝ) (g : v.Domain → ℂ) (y : Fin f.n → ℝ)
      (hu : u ∈ surfaceFields v σ) (hg : g ∈ surfaceFields v σ) :
      Border.extend (surfaceOperator v X T) b.ψ b.Q b.M (u, p) = (g, y) ↔
        Border.extend (normalOperator α J (fun _ : Unit => v) 0) f.ψ f.Q f.M
          (frameSection α J v e u, p) = (frameForm α J v e X g, y) := by
    have h5 : normalOperator α J (fun _ : Unit => v) 0 (frameSection α J v e u) + ∑ j, p j • f.ψ j =
        frameForm α J v e X (surfaceOperator v X T u + ∑ j, p j • ψ j) := by
      refine Eq.trans ?_ (map_add (frameFormMap α J v e X) _ _).symm
      rw [map_sum, hT u hu]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [map_smul, ← hψ2 j]
      rfl
    rw [Border.extend, Border.extend, Prod.mk.injEq, Prod.mk.injEq, h5]
    refine and_congr_left fun _ => ⟨fun h => h ▸ rfl, fun h => ?_⟩
    refine eq_of_frameForm_eq hα hJ he hX (fun q hq => ?_) h
    have h6 : ∑ j, p j • ψ j ∈ surfaceSpace v σ :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hψ1 j)
    exact (congrArg₂ _ (if_pos hq) (h6.1 q hq)).trans ((add_zero _).trans (hg.1 q hq).symm)
  refine ⟨b, ⟨hψ1, fun i => h3 ▸ mem_image_of_mem _ (hQ i), fun u hu w hw => ?_, fun c u hu => ?_,
    fun g hg y => ?_⟩, rfl⟩
  · exact (congrArg f.Q (frameSection_add α J v e u w)).trans
      (hadd _ (h1.mapsTo hu) _ (h1.mapsTo hw))
  · exact (congrArg f.Q (frameSection_smul α J v e c u)).trans (hsmul c _ (h1.mapsTo hu))
  · obtain ⟨⟨ξ, p⟩, ⟨hξ, hp⟩, huniq⟩ := hsol _ (h2.mapsTo hg) y
    obtain ⟨u, hu, rfl⟩ := h1.surjOn hξ
    refine ⟨(u, p), ⟨hu, (h4 u p g y hu hg).2 hp⟩, fun ⟨w, q⟩ hw => ?_⟩
    have h5 := huniq (frameSection α J v e w, q) ⟨h1.mapsTo hw.1, (h4 w q g y hw.1 hg).1 hw.2⟩
    exact Prod.ext (h1.injOn hw.1 hu (congrArg Prod.fst h5)) (congrArg Prod.snd h5 :)

/-- An operator of index one that is not onto has two independent solutions. -/
theorem HasIndexOn.exists_pair {U : Type*} [AddCommGroup U] [Module ℝ U] {W : Submodule ℝ U}
    {D : U → U} (h : HasIndexOn W D 1) (hon : ¬ SurjOn D W W) :
    ∃ u : Fin 2 → U, LinearIndependent ℝ u ∧ ∀ i, u i ∈ W ∧ D (u i) = 0 := by
  obtain ⟨hD, h1, h2, h3⟩ := h
  let F := (hD.mk' _).submoduleComap W
  have : FiniteDimensional ℝ F.ker := h1
  have : FiniteDimensional ℝ (W ⧸ F.range) := h2
  have h4 : 0 < Module.finrank ℝ (W ⧸ F.range) := by
    refine Module.finrank_pos_iff.2 (Submodule.Quotient.nontrivial_iff.2 fun h =>
      hon fun g hg => ?_)
    obtain ⟨u, hu⟩ := LinearMap.range_eq_top.1 h ⟨g, hg⟩
    exact ⟨_, u.1.2, congrArg Subtype.val hu⟩
  have h5 : 2 ≤ Module.finrank ℝ F.ker := by
    have h5 := (LinearMap.index_eq_finrank_sub (f := F)).symm.trans h3
    omega
  let i : F.ker →ₗ[ℝ] U := W.subtype ∘ₗ (W.comap (hD.mk' _)).subtype ∘ₗ F.ker.subtype
  have hi : Injective i := Subtype.val_injective.comp (Subtype.val_injective.comp
    Subtype.val_injective)
  have h6 : 2 ≤ Module.finrank ℝ i.range := h5.trans_eq (LinearMap.finrank_range_of_inj hi).symm
  have h7 := (Module.finBasis ℝ i.range).linearIndependent.comp (Fin.castLE h6)
    (Fin.castLE_injective h6)
  refine ⟨_, h7.map' i.range.subtype (Submodule.ker_subtype _), fun j => ?_⟩
  obtain ⟨u, hu⟩ := (Module.finBasis ℝ i.range (Fin.castLE h6 j)).2
  have h8 : i u ∈ W ∧ D (i u) = 0 := ⟨u.1.1.2, congrArg Subtype.val u.2⟩
  rw [hu] at h8
  exact h8

/-- **An operator of index one that is not onto** has two independent solutions. -/
theorem exists_pair_of_hasSurfaceIndex [T1Space v.Domain] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (he : ∀ z ∈ v.interior, e z ≠ 0)
    (hT : ∀ f ∈ surfaceFields v σ, normalOperator α J (fun _ : Unit => v) 0
      (frameSection α J v e f) = frameForm α J v e X (surfaceOperator v X T f))
    (h1 : BijOn (frameSection α J v e) (surfaceFields v σ) (normalSections α J fun _ : Unit => v))
    (h2 : BijOn (frameForm α J v e X) (surfaceFields v σ) (normalTargets α J fun _ : Unit => v))
    (h : HasSurfaceIndex v σ X T 1) (hon : ¬ SurjOn (normalOperator α J (fun _ : Unit => v) 0)
      (normalSections α J fun _ : Unit => v) (normalTargets α J fun _ : Unit => v)) :
    ∃ ξ : Fin 2 → SectionAlong fun _ : Unit => v, ∀ c : Fin 2 → ℝ,
      ∑ i, c i • ξ i ∈ normalSections α J (fun _ : Unit => v) ∧
        normalOperator α J (fun _ : Unit => v) 0 (∑ i, c i • ξ i) = 0 ∧
        (c ≠ 0 → ∃ z ∈ v.interior, (∑ i, c i • ξ i) () z ≠ 0) := by
  obtain ⟨u, hu, h3⟩ := (hasSurfaceIndex_iff.1 h).exists_pair fun h3 => hon fun g hg => by
    obtain ⟨g, hg', rfl⟩ := h2.surjOn hg
    obtain ⟨u, hu, rfl⟩ := h3 hg'
    exact ⟨_, h1.mapsTo hu, hT u hu⟩
  refine ⟨fun i => frameSection α J v e (u i), fun c => ?_⟩
  have h4 : ∑ i, c i • frameSection α J v e (u i) = frameSection α J v e (∑ i, c i • u i) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, frameSection_add, frameSection_smul, frameSection_smul]
  have h5 : ∑ i, c i • u i ∈ surfaceSpace v σ :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h3 i).1
  have h6 : surfaceOperator v X T (∑ i, c i • u i) = 0 := by
    let L := (isLinearMap_surfaceOperator (X := X) (T := T) (W := surfaceSpace v σ)
      fun _ hf => hf.2.1).mk' _
    have h7 : L (∑ i, c i • ⟨u i, (h3 i).1⟩) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => (map_smul L _ _).trans
        ((congrArg (c i • ·) (h3 i).2).trans (smul_zero _))
    rwa [show L _ = surfaceOperator v X T _ from rfl, Submodule.coe_sum] at h7
  rw [h4]
  refine ⟨h1.mapsTo h5, ?_, fun hc => ?_⟩
  · rw [hT _ h5, h6]
    exact (frameFormMap α J v e X).map_zero
  · by_contra! h7
    refine hc (funext fun i => Fintype.linearIndependent_iff.1 hu c (funext fun z => ?_) i)
    by_cases hz : z ∈ v.punctures
    · exact h5.1 z hz
    · have h8 := quotientMap_complexLine hα hJ (v.map z).2 (e z) (e z) ((∑ i, c i • u i) z)
      rw [quotientMap_self hα hJ _ (he z hz), mul_one] at h8
      exact h8.symm.trans ((congrArg _ (h7 z hz)).trans (map_zero _))

end FarFloer.Taubes
