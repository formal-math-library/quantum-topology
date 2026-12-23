/-
The weight system of a Lie algebra as a sum over the labellings of the arcs of a chord diagram.
-/
import Canon.ChordDiagram.LieWeightSystem
import Canon.Lemmas.QuantumTrace.Classical.TraceSum
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Weight systems in coordinates

Let `v` be a basis of the module `V` of the representation `ρ`, and `t` the sum of the squares of
an orthonormal basis of the Lie algebra. The ends of the chords divide the circles of a chord
diagram into arcs. A labelling of the arcs by the basis `v` gives to every chord the entry of `ρ(t)`
at the labels of the four arcs at its ends, and the weight system is the sum over the labellings of
the products of these entries.

## Main results

* `ChordDiagram.lieWeightSystem_eq_sum_arcs`: the weight system is this sum.
* `ChordDiagram.IsCode.exists_ends`: the ends of the chords can be numbered as it asks.
-/

noncomputable section

open Finset

namespace ChordDiagram

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {V : Type*} [AddCommGroup V] [Module K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis ι K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  (ρ : L →ₗ⁅K⁆ Module.End K V) {N : Type*} [Fintype N] [DecidableEq N] (v : Module.Basis N K V)

/-- The trace of a product of matrices around a circle; without factors it is the dimension. -/
theorem trace_ofFn_eq_sum_finRotate {n : ℕ} (M : Fin n → Matrix N N K) :
    (List.ofFn M).prod.trace = (if n = 0 then (Fintype.card N : K) else 1) *
      ∑ s : Fin n → N, ∏ j, M j (s j) (s (finRotate n j)) := by
  obtain _ | n := n
  · simp
  · rw [Matrix.trace_list_prod_ofFn, if_neg n.succ_ne_zero, one_mul]
    simp only [finRotate_apply]

/-- Every chord has two ends: the places of a code can be numbered by the letters and the truth
values. -/
theorem IsCode.exists_ends {m : ℕ} {w : Fin m → List ℕ} (hw : IsCode w) :
    ∃ e : ↥(flat w).toFinset × Bool ≃ (Σ c, Fin (w c).length), ∀ x, (w (e x).1)[(e x).2] = x.1 := by
  let f (p : Σ c, Fin (w c).length) : ↥(flat w).toFinset :=
    ⟨(w p.1)[p.2], List.mem_toFinset.2 (mem_flat.2 ⟨p.1, List.getElem_mem _⟩)⟩
  have h (a : ↥(flat w).toFinset) : Nonempty (Bool ≃ {p // f p = a}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    obtain ⟨c, hc⟩ := mem_flat.1 (List.mem_toFinset.1 a.2)
    rw [Fintype.card_bool, ← hw c a hc, Fintype.card_subtype, card_filter, Fintype.sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [← card_filter]
    exact (Fin.card_filter_univ_eq_vector_get_eq_count a.1 ⟨w c, rfl⟩).symm.trans
      (congrArg card (filter_congr fun _ _ => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩))
  exact ⟨(Equiv.sigmaEquivProd _ _).symm.trans ((Equiv.sigmaCongrRight fun a => (h a).some).trans
    (Equiv.sigmaFiberEquiv f)), fun x => congrArg Subtype.val ((h x.1).some x.2).2⟩

/-- **The weight system as a sum over labellings of the arcs.** Let `e` number the two ends of every
chord of the diagram with the code `w`, and let the arc of an end be the one that stops there. Each
labelling `s` of the arcs by a basis of `V` gives to a chord the entry of `∑ i, ρ (b i) ⊗ ρ (b i)`
with row the labels of the arcs that stop at its two ends, and with column the labels of the arcs
that start there. A circle without ends is one arc. -/
theorem lieWeightSystem_eq_sum_arcs {m : ℕ} {w : Fin m → List ℕ} (hw : IsCode w)
    (e : ↥(flat w).toFinset × Bool ≃ (Σ c, Fin (w c).length))
    (he : ∀ x, (w (e x).1)[(e x).2] = x.1) :
    lieWeightSystem B hB b hb ρ m (Space.of K (OnCircles.mk w hw)) =
      (Fintype.card N : K) ^ #{c | w c = []} *
        ∑ s : (Σ c, Fin (w c).length) → N, ∏ a : ↥(flat w).toFinset,
          LinearMap.toMatrix (v.tensorProduct v) (v.tensorProduct v)
            (∑ i, TensorProduct.map (ρ (b i)) (ρ (b i)))
            (s (e (a, false)), s (e (a, true)))
            (s ⟨_, finRotate _ (e (a, false)).2⟩, s ⟨_, finRotate _ (e (a, true)).2⟩) := by
  have key : lieWeightSystem B hB b hb ρ m (Space.of K (OnCircles.mk w hw)) =
      ∑ σ : ↥(flat w).toFinset → ι, ∏ c, LinearMap.trace K V (stateOps b ρ w σ c).prod := by
    rw [lieWeightSystem, Space.of]
    erw [Submodule.liftQ_apply]
    rw [Finsupp.linearCombination_single, one_smul,
      OnCircles.lift_mk _ (fun w r _ => lieStateSum_rotate _ ρ w r)
        (fun w f _ hf => lieStateSum_map _ ρ w f hf) hw]
    exact lieStateSum_eq b ρ w rfl
  have hmem (p : Σ c, Fin (w c).length) : (w p.1)[p.2] ∈ (flat w).toFinset := by
    rw [← e.apply_symm_apply p, he]
    exact (e.symm p).1.2
  have htr (σ : ↥(flat w).toFinset → ι) (c : Fin m) :
      LinearMap.trace K V (stateOps b ρ w σ c).prod =
        (if w c = [] then (Fintype.card N : K) else 1) * ∑ s : Fin (w c).length → N,
          ∏ j, LinearMap.toMatrixAlgEquiv v (ρ (b (σ ⟨_, hmem ⟨c, j⟩⟩))) (s j)
            (s (finRotate _ j)) := by
    have h : LinearMap.toMatrix v v (stateOps b ρ w σ c).prod =
        (List.ofFn fun j => LinearMap.toMatrixAlgEquiv v (ρ (b (σ ⟨_, hmem ⟨c, j⟩⟩)))).prod := by
      refine (map_list_prod (LinearMap.toMatrixAlgEquiv v) _).trans (congrArg List.prod ?_)
      refine List.ext_getElem (by simp [stateOps]) fun i h₁ h₂ => ?_
      simp only [stateOps, List.getElem_map, List.getElem_ofFn]
      rw [dif_pos]
      rfl
    rw [LinearMap.trace_eq_matrix_trace K v, h, trace_ofFn_eq_sum_finRotate]
    simp only [List.length_eq_zero_iff]
  have hentry (x y z t : N) : LinearMap.toMatrix (v.tensorProduct v) (v.tensorProduct v)
      (∑ i, TensorProduct.map (ρ (b i)) (ρ (b i))) (x, y) (z, t) =
      ∑ i, LinearMap.toMatrixAlgEquiv v (ρ (b i)) x z *
        LinearMap.toMatrixAlgEquiv v (ρ (b i)) y t := by
    simp [LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv_apply, mul_comm]
  have hone : ∏ c, (if w c = [] then (Fintype.card N : K) else 1) =
      (Fintype.card N : K) ^ #{c | w c = []} := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  simp only [key, htr, prod_mul_distrib, ← mul_sum, hone, hentry, prod_univ_sum,
    Fintype.piFinset_univ]
  refine congrArg _ (sum_comm.trans (((Equiv.piCurry fun (c : Fin m) (_ : Fin (w c).length) =>
    N).sum_comp _).symm.trans (sum_congr rfl fun s _ => sum_congr rfl fun σ _ => ?_)))
  have hσ (x : ↥(flat w).toFinset × Bool) : σ ⟨_, hmem (e x)⟩ = σ x.1 :=
    congrArg σ (Subtype.ext (he x))
  have h := (Fintype.prod_sigma fun p : (Σ c, Fin (w c).length) => LinearMap.toMatrixAlgEquiv v
    (ρ (b (σ ⟨_, hmem p⟩))) (s p) (s ⟨_, finRotate _ p.2⟩)).symm
  refine h.trans ?_
  rw [← e.prod_comp, Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_bool, mul_comm, hσ, hσ]

end ChordDiagram
