import Canon.Lemmas.ComplementaryLemmas.ExteriorPowers.Sections
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The exterior powers of a complex vector bundle

The exterior powers of the fibres of a complex vector bundle are the fibres of a vector bundle for
which the exterior products of continuous sections are continuous.

## Main definitions

* `ComplementaryLemmas.ExteriorPowers.powerBundle`: the exterior powers of a complex vector bundle.

## Main results

* `ComplementaryLemmas.ExteriorPowers.ιMulti_mem_sectionsAt`: exterior products of sections are continuous.
* `ComplementaryLemmas.ExteriorPowers.isomorphic_of_ιMulti`: isomorphisms out of an exterior power.
-/

noncomputable section

open Bundle Topology Supplements.AlgebraClasses

namespace ComplementaryLemmas.ExteriorPowers

/-- Multilinear functions of continuous vectors are continuous. -/
theorem continuousAt_multilinear {Z F : Type*} [TopologicalSpace Z] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {k n : ℕ} (f : MultilinearMap ℂ (fun _ : Fin k => Fin n → ℂ) F)
    {u : Fin k → Z → Fin n → ℂ} {z₀ : Z} (hu : ∀ i, ContinuousAt (u i) z₀) :
    ContinuousAt (fun z => f fun i => u i z) z₀ := by
  have h (z : Z) : f (fun i => u i z) =
      ∑ r : Fin k → Fin n, (∏ i, u i z (r i)) • f fun i => Pi.single (r i) 1 := by
    have hz : (fun i => u i z) = fun i => ∑ j, u i z j • (Pi.single j 1 : Fin n → ℂ) := by
      ext i
      simp [Pi.single_apply]
    rw [hz, f.map_sum]
    simp only [f.map_smul_univ]
  simp only [h]
  exact tendsto_finsetSum _ fun r _ => (tendsto_finsetProd _ fun i _ =>
    ((continuous_apply (r i)).continuousAt.comp (hu i))).smul_const _

/-- The isomorphism of the exterior powers of isomorphic vector spaces. -/
def powerCongr (k : ℕ) {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (e : M ≃ₗ[ℂ] N) : ⋀[ℂ]^k M ≃ₗ[ℂ] ⋀[ℂ]^k N :=
  .ofLinearMap (exteriorPower.map k e.toLinearMap) (exteriorPower.map k e.symm.toLinearMap)
    (by simp [← exteriorPower.map_comp]) (by simp [← exteriorPower.map_comp])

variable {X : Type} [TopologicalSpace X] {ξ η : ComplexVectorBundle X} {x₀ : X} {k : ℕ}

section Charts

variable (c : LocalChart ξ) (k)

/-- The coordinates of an exterior power of a coordinate space. -/
def powerBasis (n : ℕ) : ⋀[ℂ]^k (Fin n → ℂ) ≃ₗ[ℂ]
    (Fin (Module.finrank ℂ (⋀[ℂ]^k (Fin n → ℂ))) → ℂ) :=
  (Module.finBasis ℂ _).equivFun

/-- The coordinates of an exterior power of a fibre. -/
def powerCoord (x : X) : ⋀[ℂ]^k (ξ.E x) →ₗ[ℂ]
    (Fin (Module.finrank ℂ (⋀[ℂ]^k (Fin c.rank → ℂ))) → ℂ) :=
  (powerBasis k _).toLinearMap ∘ₗ exteriorPower.map k (c.coord x)

/-- The element of an exterior power of a fibre with given coordinates. -/
def powerVec (x : X) : (Fin (Module.finrank ℂ (⋀[ℂ]^k (Fin c.rank → ℂ))) → ℂ) →ₗ[ℂ]
    ⋀[ℂ]^k (ξ.E x) :=
  exteriorPower.map k (c.vec x) ∘ₗ (powerBasis k _).symm.toLinearMap

/-- The coordinates of an exterior product of continuous vectors are continuous. -/
theorem continuousAt_powerCoord {Z : Type*} [TopologicalSpace Z] {b : Z → X} {z₀ : Z}
    (h : b z₀ ∈ c.dom) {v : Fin k → ∀ z, ξ.E (b z)}
    (hv : ∀ i, ContinuousAt (fun z => (⟨b z, v i z⟩ : TotalSpace ℂ ξ.E)) z₀) :
    ContinuousAt (fun z => powerCoord k c (b z) (exteriorPower.ιMulti ℂ k fun i => v i z)) z₀ := by
  have h := continuousAt_multilinear ((powerBasis k c.rank).toLinearMap.compMultilinearMap
    (exteriorPower.ιMulti ℂ k).toMultilinearMap) fun i => ((c.continuousAt_iff h).1 (hv i)).2
  refine h.congr (.of_forall fun z => ?_)
  simp [powerCoord, exteriorPower.map_apply_ιMulti, Function.comp_def]

/-- The exterior powers of the fibres of a bundle, with their local coordinates. -/
def powerFamily (ξ : ComplexVectorBundle X) : ChartedFamily fun x => ⋀[ℂ]^k (ξ.E x) where
  dom i := (exists_localChart ξ i).choose.dom
  rank i := _
  coord i := powerCoord k (exists_localChart ξ i).choose
  vec i := powerVec k (exists_localChart ξ i).choose
  isOpen_dom i := LocalChart.isOpen_dom _
  mem_dom i := (exists_localChart ξ i).choose_spec
  vec_coord i y hy v := by
    have h : (exists_localChart ξ i).choose.vec y ∘ₗ (exists_localChart ξ i).choose.coord y = .id :=
      LinearMap.ext (LocalChart.vec_coord _ y hy)
    simp [powerVec, powerCoord, ← LinearMap.comp_apply, ← exteriorPower.map_comp, h]
  coord_vec i y hy v := by
    have h : (exists_localChart ξ i).choose.coord y ∘ₗ (exists_localChart ξ i).choose.vec y = .id :=
      LinearMap.ext (LocalChart.coord_vec _ y hy)
    simp [powerVec, powerCoord, ← LinearMap.comp_apply, ← exteriorPower.map_comp, h]
  continuousAt_change i j w y hy := by
    show ContinuousAt (fun y => powerCoord k (exists_localChart ξ j).choose y
      (exteriorPower.map k ((exists_localChart ξ i).choose.vec y) ((powerBasis k _).symm w))) y
    have hw := Submodule.mem_top (R := ℂ) (x := (powerBasis k _).symm w)
    rw [← exteriorPower.ιMulti_span] at hw
    generalize (powerBasis k _).symm w = v at hw ⊢
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, h⟩ := h
      simp only [← h, exteriorPower.map_apply_ιMulti]
      exact continuousAt_powerCoord k (b := id) _ hy.2 fun l =>
        LocalChart.continuousAt_vec _ hy.1 continuousAt_id (continuousAt_const (y := u l))
    | zero => simpa using continuousAt_const
    | add v w _ _ hv hw => exact (hv.add hw).congr (.of_forall fun y => by simp)
    | smul a v _ hv => exact (hv.const_smul a).congr (.of_forall fun y => by simp)

end Charts

/-- **The exterior powers of a complex vector bundle**: the fibres are the exterior powers of the
fibres. -/
def powerBundle (k : ℕ) (ξ : ComplexVectorBundle X) : ComplexVectorBundle X :=
  (powerFamily k ξ).toBundle

/-- Exterior products of continuous vectors are continuous. -/
theorem continuousAt_ιMulti {Z : Type*} [TopologicalSpace Z] {b : Z → X} {z₀ : Z}
    (hb : ContinuousAt b z₀) {v : Fin k → ∀ z, ξ.E (b z)}
    (hv : ∀ i, ContinuousAt (fun z => (⟨b z, v i z⟩ : TotalSpace ℂ ξ.E)) z₀) :
    ContinuousAt (fun z => (⟨b z, exteriorPower.ιMulti ℂ k fun i => v i z⟩ :
      TotalSpace ℂ (powerBundle k ξ).E)) z₀ :=
  (((powerFamily k ξ).localChart (b z₀)).continuousAt_iff ((powerFamily k ξ).mem_dom (b z₀))).2
    ⟨hb, continuousAt_powerCoord k _ (exists_localChart ξ (b z₀)).choose_spec hv⟩

/-- Exterior products of continuous sections are continuous. -/
theorem ιMulti_mem_sectionsAt {s : Fin k → ∀ x, ξ.E x} (hs : ∀ i, s i ∈ sectionsAt ξ x₀) :
    (fun x => exteriorPower.ιMulti ℂ k fun i => s i x) ∈ sectionsAt (powerBundle k ξ) x₀ :=
  continuousAt_ιMulti (b := id) continuousAt_id hs

/-- **Isomorphisms out of an exterior power of a bundle** are continuous if they are so on products
of sections. -/
theorem isomorphic_of_ιMulti (e : ∀ x, ⋀[ℂ]^k (ξ.E x) ≃ₗ[ℂ] η.E x)
    (he : ∀ x, ∀ s : Fin k → ∀ x, ξ.E x, (∀ i, s i ∈ sectionsAt ξ x) →
      (fun y => e y (exteriorPower.ιMulti ℂ k fun i => s i y)) ∈ sectionsAt η x) :
    (powerBundle k ξ).Isomorphic η := by
  refine isomorphic_of_sections (ξ := powerBundle k ξ) e
    (fun x => Set.range (exteriorPower.ιMulti ℂ k)) (fun x => exteriorPower.ιMulti_span ℂ k _) ?_
  rintro x _ ⟨v, rfl⟩
  choose s hs hv using fun i => exists_section (v i)
  exact ⟨_, ιMulti_mem_sectionsAt hs, congrArg (exteriorPower.ιMulti ℂ k) (funext hv), he x s hs⟩

/-- Isomorphic bundles have isomorphic exterior powers. -/
theorem isomorphic_powerBundle (h : ξ.Isomorphic η) :
    (powerBundle k ξ).Isomorphic (powerBundle k η) := by
  obtain ⟨e, he, -⟩ := h
  refine isomorphic_of_ιMulti (fun x => powerCongr k (e x)) fun x s hs => ?_
  exact mem_sectionsAt_of_eq (ιMulti_mem_sectionsAt fun i =>
    apply_mem_sectionsAt (g := fun x => (e x).toLinearMap) he (hs i)) fun y =>
      exteriorPower.map_apply_ιMulti (e y).toLinearMap _

end ComplementaryLemmas.ExteriorPowers
