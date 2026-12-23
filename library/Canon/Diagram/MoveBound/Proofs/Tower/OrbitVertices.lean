/-
An equivariant map of hyperbolic space that moves the vertices of a coned lift to their orbit
points.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ConedLift

/-!
# Moving the lifted vertices to the orbit

Different vertices off the cone vertices lie over different points, so the map that takes each
lift of a vertex to the orbit point of its vector commutes with the group.  A translation that
keeps the horoballs of a cusp keeps its null vector.

## Main results

* `LowDimensionalTopology.Tower.IsConedLift.exists_orbitMap`.
* `LowDimensionalTopology.Tower.lorentzRep_cuspVector_eq_of_image_highPart`.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set AbstractSimplicialComplex
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **An isometry that keeps all horoballs of a cusp keeps its null vector.** -/
theorem lorentzRep_cuspVector_eq_of_image_highPart {g : SL(2, ℂ)}
    {ε : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : ∀ T, ε '' highPart g T = highPart g T) :
    lorentzRep ε (cuspVector g) = cuspVector g := by
  have hmem : ∀ (p : UpperHalfSpace) (T : ℝ), p ∈ highPart g T ↔ T < (g⁻¹ • p).t := fun p T =>
    ⟨fun ⟨r, hr, e⟩ => by rw [← e, inv_smul_smul]; exact hr,
      fun hp => ⟨g⁻¹ • p, hp, smul_inv_smul g p⟩⟩
  have hheight : ∀ p, (g⁻¹ • ε p).t = (g⁻¹ • p).t := fun p =>
    eq_of_forall_lt_iff fun T => by
      rw [← hmem, ← hmem]
      conv_lhs => rw [← h T]
      exact ε.injective.mem_set_image
  have hval : ∀ p, lorentz (toHyperboloid p) (lorentzRep ε (cuspVector g)) =
      lorentz (toHyperboloid p) (cuspVector g) := fun p => by
    have key : ∀ p, lorentz (toHyperboloid p) (cuspVector g) = -(1 / (g⁻¹ • p).t) := fun p => by
      conv_lhs => rw [show p = moebius g (g⁻¹ • p) from (smul_inv_smul g p).symm]
      rw [cuspVector, ← lorentzRep_toHyperboloid, lorentz_lorentzRep,
        lorentz_toHyperboloid_infinity]
    conv_lhs => rw [show p = ε (ε.symm p) from (ε.apply_symm_apply p).symm]
    rw [← lorentzRep_toHyperboloid, lorentz_lorentzRep, key, key, ← hheight (ε.symm p),
      ε.apply_symm_apply]
  have hall := fun i : Fin 4 => LinearMap.congr_fun (LinearMap.ext_on
    span_range_toHyperboloid (f := lorentz.flip (lorentzRep ε (cuspVector g)))
    (g := lorentz.flip (cuspVector g)) (by rintro _ ⟨p, rfl⟩; exact hval p)) (Pi.single i 1)
  funext i
  have := hall i
  simp only [LinearMap.flip_apply, lorentz_apply] at this
  fin_cases i <;> simp at this ⊢ <;> linarith

namespace IsConedLift

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {C : CuspSystem S k} {q₀ : UpperHalfSpace} {R : ℝ} {n : ℕ}
  {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {a : Fin k → Fin n}
  {j : (Fin n → ℝ) → X} {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ} (h : IsConedLift C q₀ R K A a j σ z)
include h

/-- **The lifted vertices go to their orbit points** by a map that commutes with the group. -/
theorem exists_orbitMap
    (hinj : ∀ v w, v ∉ A → w ∉ A → j (Pi.single v 1) = j (Pi.single w 1) → v = w) :
    ∃ φ : UpperHalfSpace → UpperHalfSpace, (∀ g ∈ S.Γ, ∀ p, φ (g p) = g (φ p)) ∧
      ∀ s ∈ K.faces, Disjoint s A → ∀ v ∈ s,
        toHyperboloid (φ (σ s (Pi.single v 1))) = z s v := by
  classical
  have hsgl : ∀ {v}, v ∉ A → Disjoint ({v} : Finset (Fin n)) A := fun hv =>
    Finset.disjoint_singleton_left.2 hv
  have hface : ∀ v : Fin n, (Pi.single v 1 : Fin n → ℝ) ∈ closedFace {v} := fun v =>
    ⟨single_mem_stdSimplex ℝ v, fun i hi => by simp [Finset.mem_singleton.not.1 hi]⟩
  choose! y hy using fun v (hv : v ∉ A) =>
    h.vertex {v} (K.singleton_mem v) v (Finset.mem_singleton_self v) hv
  let P : UpperHalfSpace → Prop := fun p =>
    ∃ vg : Fin n × S.Γ, vg.1 ∉ A ∧ vg.2.1 (σ {vg.1} (Pi.single vg.1 1)) = p
  let φ : UpperHalfSpace → UpperHalfSpace := fun p =>
    if hp : P p then hp.choose.2.1 ((y hp.choose.1).1 q₀) else p
  have hφ : ∀ {v} (γ : S.Γ), v ∉ A →
      φ (γ.1 (σ {v} (Pi.single v 1))) = γ.1 ((y v).1 q₀) := by
    intro v γ hv
    have hp : P (γ.1 (σ {v} (Pi.single v 1))) := ⟨(v, γ), hv, rfl⟩
    simp only [φ, dif_pos hp]
    obtain ⟨hw, hwe⟩ := hp.choose_spec
    have hpr : ∀ {u}, u ∉ A → S.proj (σ {u} (Pi.single u 1)) = j (Pi.single u 1) := fun hu =>
      h.proj_section _ (K.singleton_mem _) (hsgl hu) _ (hface _)
    have hvw : hp.choose.1 = v := hinj _ _ hw hv (by
      rw [← hpr hw, ← hpr hv, ← S.proj_apply_of_mem hp.choose.2.2, hwe,
        S.proj_apply_of_mem γ.2])
    rw [hvw] at hwe ⊢
    congr 2
    have hfix : (γ⁻¹ * hp.choose.2 : S.Γ).1 (σ {v} (Pi.single v 1)) = σ {v} (Pi.single v 1) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, hwe]
      exact γ.1.symm_apply_apply _
    exact (inv_mul_eq_one.1 (Subtype.ext (S.free _ (γ⁻¹ * hp.choose.2).2 _ hfix))).symm
  refine ⟨φ, fun g hg p => ?_, fun s hs hd v hv => ?_⟩
  · by_cases hp : P p
    · obtain ⟨⟨v, γ⟩, hv, rfl⟩ := hp
      have := hφ (⟨g, hg⟩ * γ) hv
      rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply] at this
      rw [this, hφ γ hv]
    · have hgp : ¬ P (g p) := by
        rintro ⟨⟨v, γ⟩, hv, he⟩
        refine hp ⟨(v, ⟨g, hg⟩⁻¹ * γ), hv, ?_⟩
        rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, he]
        exact g.symm_apply_apply p
      simp only [φ, dif_neg hp, dif_neg hgp]
  · have hvA : v ∉ A := fun hA => Finset.disjoint_left.1 hd hv hA
    obtain ⟨γ, hγ⟩ := h.glue s hs {v} (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)
    rw [h.glue_section s hs hd {v} (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
      γ hγ _ (hface v), hφ γ hvA, hγ v (Finset.mem_singleton_self v), (hy v hvA).1,
      lorentzRep_toHyperboloid]

end IsConedLift

end LowDimensionalTopology.Tower

end
