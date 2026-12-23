/-
Products of edge forms on the relative positions of a collapse in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.InteriorEdges
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Frame
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList

/-!
# Products of edge forms in a collapse in the interior

Forms in the base point and in the difference of two relative positions, vanishing on radial
vectors, are given for the edges.  Their product vanishes on the fibre when a displacement of the
points keeps the direction of every edge and is neither a translation nor a scaling.

## Main definitions

* `BVBFV.interiorEdgeForm`: the form of an edge.
* `BVBFV.interiorFrame`: the coordinate frame of the relative positions.
* `BVBFV.interiorFaceValue`: the product at given relative positions.

## Main results

* `BVBFV.interiorFaceValue_eq_zero_of_displacement`: **vanishing by a displacement.**
-/

open Set Filter Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n j q : ℕ}

section Kernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A product of forms which all vanish on a vector vanishes on it. -/
theorem wedgeValue_eq_zero_of_kernel (ξ : V) : ∀ (l : List (HomForm V)),
    (∀ a ∈ l, ∀ (u : Fin a.1 → V) (i : Fin a.1), u i = ξ → a.2 u = 0) →
    ∀ {N : ℕ} (w : Fin N → V) (i : Fin N), w i = ξ → wedgeValue l w = 0
  | [], _, N, w, i, _ => by rw [wedgeValue_nil, if_neg (by have := i.pos; omega)]
  | a :: l, h, N, w, i, hi => by
    by_cases hN : a.1 + degreeSum l = N
    · rw [wedgeValue_cons a l rfl hN]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_)
      obtain ⟨k, hk⟩ : ∃ k, Fin.cast hN (σ k) = i :=
        ⟨σ.symm (Fin.cast hN.symm i), by simp⟩
      induction k using Fin.addCases with
      | left k => rw [h a List.mem_cons_self _ k (by simp [hk, hi]), zero_mul]
      | right k =>
        rw [wedgeValue_eq_zero_of_kernel ξ l (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ k
          (by simp [hk, hi]), mul_zero]
    · exact wedgeValue_of_degree_ne _ (show degreeSum (a :: l) ≠ N from hN) w

/-- A product of forms which vanish on a vector of a subspace vanishes on its frames. -/
theorem wedgeValue_append_eq_zero_of_kernel {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {N : ℕ}
    (e : Basis (Fin N) ℝ Z) (emb : Z →ₗ[ℝ] V) {ξ : Z} (hξ : ξ ≠ 0) (l : List (HomForm V))
    (h : ∀ a ∈ l, ∀ (u : Fin a.1 → V) (i : Fin a.1), u i = emb ξ → a.2 u = 0) (v : Fin q → V) :
    wedgeValue l (Fin.append v (emb ∘ e)) = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, e.repr ξ k ≠ 0 := by
    by_contra hc
    exact hξ ((LinearEquiv.map_eq_zero_iff e.repr).1 (Finsupp.ext fun k => by
      simpa using not_not.1 (not_exists.1 hc k)))
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue l (q + N)
  set b := Fin.append v (emb ∘ e) with hb
  have h0 : Ω (Function.update b (Fin.natAdd q k) (emb ξ)) = 0 := by
    rw [hΩ]
    exact wedgeValue_eq_zero_of_kernel (emb ξ) l h _ _ (Function.update_self ..)
  rw [← e.sum_repr ξ, map_sum, Ω.map_update_sum] at h0
  rw [Finset.sum_eq_single k] at h0
  · rw [map_smul, Ω.map_update_smul, smul_eq_mul] at h0
    have he : Function.update b (Fin.natAdd q k) (emb (e k)) = b :=
      Function.update_eq_self_iff.2 (by simp [b])
    rw [he] at h0
    rw [← hΩ]
    exact (mul_eq_zero.1 h0).resolve_left hk
  · intro m _ hm
    rw [map_smul, Ω.map_update_smul, smul_eq_mul,
      Ω.map_eq_zero_of_eq _ (i := Fin.natAdd q k) (j := Fin.natAdd q m) ?_ ?_, mul_zero]
    · rw [Function.update_self, Function.update_of_ne (by simpa using hm)]
      simp [b]
    · simpa using Ne.symm hm
  · simp

end Kernel

/-- The form of an edge at given relative positions. -/
def interiorEdgeForm
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (ε : ℝ) (u : ConfigurationVector n j 1) (e : Fin (j + 2) × Fin (j + 2)) :
    HomForm (InteriorSpace n j) :=
  ⟨n, (α (interiorRelative ε u e.2 - interiorRelative ε u e.1)).compContinuousLinearMap
    (interiorEdgeDeriv e.1 e.2)⟩

/-- The coordinate frame of the relative positions. -/
def interiorFrame (n j : ℕ) (i : Fin (j * (n + 1) + 1 * n)) : ConfigurationVector n j 1 :=
  match coordinateIndex n j 1 i with
  | Sum.inl (w, a) => (Pi.single w (EuclideanSpace.single a 1), 0)
  | Sum.inr (w, a) => (0, Pi.single w (EuclideanSpace.single a 1))

/-- It is the basis of coordinate vectors. -/
theorem coordinateBasis_eq_interiorFrame : ⇑(coordinateBasis n j 1) = interiorFrame n j := by
  funext i
  obtain ⟨l, rfl⟩ := (coordinateIndex n j 1).symm.surjective i
  rw [coordinateBasis, Basis.reindex_apply]
  rcases l with ⟨w, a⟩ | ⟨w, a⟩
  · simp only [interiorFrame, Equiv.apply_symm_apply, Equiv.symm_symm]
    refine Prod.ext ?_ ?_
    · rw [Basis.prod_apply_inl_fst, Basis.reindex_apply, Pi.basis_apply]
      simp
    · rw [Basis.prod_apply_inl_snd]
  · simp only [interiorFrame, Equiv.apply_symm_apply, Equiv.symm_symm]
    refine Prod.ext ?_ ?_
    · rw [Basis.prod_apply_inr_fst]
    · rw [Basis.prod_apply_inr_snd, Basis.reindex_apply, Pi.basis_apply]
      simp

/-- The product of the forms of the edges on base vectors and the frame. -/
def interiorFaceValue
    (α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
    (ε : ℝ) (es : List (Fin (j + 2) × Fin (j + 2))) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (u : ConfigurationVector n j 1) : ℝ :=
  wedgeValue (es.map (interiorEdgeForm α ε u))
    (Fin.append (fun i => ((v i, 0) : InteriorSpace n j)) fun i => (0, interiorFrame n j i))

/-- The normalisation of the first two relative positions. -/
theorem interiorRelative_zero_one (ε : ℝ) (u : ConfigurationVector n j 1) :
    interiorRelative ε u 0 = 0 ∧ interiorRelative ε u 1 0 = ε := by
  refine ⟨rfl, ?_⟩
  show (Fin.cons ε (fun i => u.2 0 i) : Fin (n + 1) → ℝ) 0 = ε
  rfl

/-- Displacements fixing the first point and the first coordinate of the second come from
configurations. -/
theorem interiorRelativeDeriv_surjective
    (d : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) (h0 : d 0 = 0) (h1 : d 1 0 = 0) :
    ∃ ξ : ConfigurationVector n j 1, ∀ v, interiorRelativeDeriv v ξ = d v := by
  refine ⟨(fun v => d v.succ.succ, fun _ => horizontalPart (d 1)), fun v => ?_⟩
  refine Fin.cases ?_ (fun v' => Fin.cases ?_ (fun v'' => ?_) v') v
  · simp [interiorRelativeDeriv, h0]
  · simpa [interiorRelativeDeriv] using horizontalLift_horizontalPart (x := d 1) h1
  · simp [interiorRelativeDeriv]

variable
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

/-- **Vanishing by a displacement** of the points which keeps the direction of every edge and is
neither a translation nor a scaling. -/
theorem interiorFaceValue_eq_zero_of_displacement
    (hα : ∀ w, w ≠ 0 → ∀ (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) (c : ℝ), v i = (0, c • w) → α w v = 0)
    {ε : ℝ} (hε : ε ≠ 0) {es : List (Fin (j + 2) × Fin (j + 2))}
    {u : ConfigurationVector n j 1}
    (hu : ∀ e ∈ es, interiorRelative ε u e.1 ≠ interiorRelative ε u e.2)
    (d : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)))
    (hd : ∀ e ∈ es, ∃ c : ℝ,
      d e.2 - d e.1 = c • (interiorRelative ε u e.2 - interiorRelative ε u e.1))
    {p p' : Fin (j + 2)} (hp : interiorRelative ε u p ≠ interiorRelative ε u p')
    (hpd : d p = d p') {p'' : Fin (j + 2)} (hne : d p'' ≠ d p)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    interiorFaceValue α ε es v u = 0 := by
  obtain ⟨hr0, hr1⟩ := interiorRelative_zero_one ε u
  set r := interiorRelative ε u with hr
  set s : ℝ := (d 1 0 - d 0 0) / ε with hs
  obtain ⟨ξ, hξ⟩ := interiorRelativeDeriv_surjective (fun w => d w - d 0 - s • r w)
    (by simp [hr0]) (by
      simp only [PiLp.sub_apply, PiLp.smul_apply, hr1, smul_eq_mul, hs]
      field_simp
      ring)
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    have hall : ∀ w, d w = d 0 + s • r w := fun w => by
      have h : (0 : EuclideanSpace ℝ (Fin (n + 1))) = d w - d 0 - s • r w := by simpa using hξ w
      calc d w = (d w - d 0 - s • r w) + (d 0 + s • r w) := by abel
        _ = d 0 + s • r w := by rw [← h, zero_add]
    have hs0 : s = 0 := by
      have h : s • (r p - r p') = 0 := by
        have h' := hpd
        rw [hall p, hall p'] at h'
        rw [smul_sub, add_left_cancel h', sub_self]
      exact (smul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hp)
    exact hne (by rw [hall p'', hall p, hs0, zero_smul, zero_smul])
  have key := wedgeValue_append_eq_zero_of_kernel (coordinateBasis n j 1)
    (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1))) (ConfigurationVector n j 1)) hξ0
    (es.map (interiorEdgeForm α ε u)) ?_ fun i => (v i, 0)
  · rw [coordinateBasis_eq_interiorFrame] at key
    exact key
  intro a ha w i hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  obtain ⟨c, hc⟩ := hd e he
  refine hα _ (sub_ne_zero.2 (hu e he).symm) _ i (c - s) ?_
  show interiorEdgeDeriv e.1 e.2 (w i) = _
  rw [hw]
  refine Prod.ext rfl ?_
  show interiorRelativeDeriv e.2 ξ - interiorRelativeDeriv e.1 ξ = (c - s) • _
  rw [hξ, hξ, sub_smul]
  rw [← hc, smul_sub]
  abel

end BVBFV
