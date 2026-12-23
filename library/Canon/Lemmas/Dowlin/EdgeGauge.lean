/-
The scalars of the edge maps of a cube of circle algebras and their gauge.
-/
import Canon.Lemmas.Dowlin.EdgeMap
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Khovanov.CubeGaugeGroup
import Mathlib.Tactic.FieldSimp

/-!
# Gauging the edge maps of a cube of circle algebras

On an abstract cube of resolutions let `z s c` give the edge maps between the algebras of the
circles, of Khovanov's degrees, such that every square anticommutes.  The scalars of the edges
then anticommute.  If the scalar of an edge is nonzero whenever the later coordinates take
prescribed values, all are nonzero, and rescaling the vertices turns the cube into Khovanov's.

## Main results

* `Dowlin.ne_zero_of_square`: nonzero scalars spread along anticommuting squares.
* `Dowlin.exists_scale_coeff_rename_mul`: the rescaling.
* `Dowlin.smul_mem_range_of_cone`: a scalar killing a cone of a map that is zero on homology
  kills the homology of both ends.
-/

open MvPolynomial Function KhovanovB KhovanovB.CubeCommutes

namespace Dowlin

variable {n : ℕ} {K : Type*} [Field K]

/-- Nonzero values spread along anticommuting squares from the edges whose later coordinates take
prescribed values to all edges. -/
theorem ne_zero_of_square (a : (Fin n → Bool) → Fin n → K)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      a s c * a (update s c true) c' = -(a s c' * a (update s c' true) c))
    (o : Fin n → Bool) (hbase : ∀ s c, s c = false → (∀ j, c < j → s j = o j) → a s c ≠ 0)
    (s : Fin n → Bool) (c : Fin n) (hsc : s c = false) : a s c ≠ 0 := by
  induction c using WellFoundedGT.induction generalizing s with
  | _ c ihc =>
    generalize hN : (Finset.univ.filter fun j => c < j ∧ s j ≠ o j).card = N
    induction N using Nat.strong_induction_on generalizing s with
    | _ N ih =>
      by_cases h : ∀ j, c < j → s j = o j
      · exact hbase s c hsc h
      obtain ⟨j, hj⟩ := not_forall.1 h
      obtain ⟨hcj, hsj⟩ := Classical.not_imp.1 hj
      have hne : c ≠ j := hcj.ne
      -- moving the coordinate `j` to its prescribed value leaves fewer exceptions
      set s' := update s j (o j) with hs'
      have hlt : (Finset.univ.filter fun i => c < i ∧ s' i ≠ o i).card < N := by
        rw [← hN]
        refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases eq_or_ne i j with rfl | hij
          · exact absurd (update_self ..) hi.2
          · rw [hs', update_of_ne hij] at hi
            exact hi
        · have hj' := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ j, hcj, hsj⟩)
          exact (Finset.mem_filter.1 hj').2.2 (update_self ..)
      have hs'c : s' c = false := by rw [hs', update_of_ne hne]; exact hsc
      have h1 := ih _ hlt s' hs'c rfl
      rcases hsj' : s j with _ | _
      · have hoj : o j = true := by simpa [hsj'] using Ne.symm hsj
        rw [hs', hoj] at h1
        have h2 := mul_ne_zero (ihc j hcj s hsj') h1
        intro h0
        have h3 := hanti s c j hne hsc hsj'
        rw [h0, zero_mul, eq_comm, neg_eq_zero] at h3
        exact h2 h3
      · have hoj : o j = false := by simpa [hsj'] using Ne.symm hsj
        have hs'j : s' j = false := by rw [hs', update_self, hoj]
        have hback : update s' j true = s := by
          rw [hs', update_idem, ← hsj', update_eq_self]
        have h2 := mul_ne_zero h1 (ihc j hcj (update s' c true)
          (by rw [update_of_ne hne.symm]; exact hs'j))
        intro h0
        have h3 := hanti s' j c hne.symm hs'j hs'c
        rw [hback, h0, mul_zero, eq_comm, neg_eq_zero] at h3
        exact h2 h3

/-- A scalar that kills the homology of the cone of a map which is zero on homology kills the
homology of the source and of the target. -/
theorem smul_mem_range_of_cone {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (dV : V →ₗ[R] V) (dW : W →ₗ[R] W) (F : V →ₗ[R] W)
    (hF : ∀ x, dV x = 0 → F x ∈ LinearMap.range dW) (ρ : R)
    (hρ : ∀ x y, dV x = 0 → F x + dW y = 0 → ∃ u v, dV u = ρ • x ∧ F u + dW v = ρ • y) :
    (∀ x, dV x = 0 → ρ • x ∈ LinearMap.range dV) ∧
      ∀ y, dW y = 0 → ρ • y ∈ LinearMap.range dW := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨w, hw⟩ := hF x hx
    obtain ⟨u, v, hu, -⟩ := hρ x (-w) hx (by rw [map_neg, hw, add_neg_cancel])
    exact ⟨u, hu⟩
  · obtain ⟨u, v, hu, hv⟩ := hρ 0 y (map_zero _) (by rw [map_zero, zero_add, hy])
    obtain ⟨w, hw⟩ := hF u (by rw [hu, smul_zero])
    exact ⟨w + v, by rw [map_add, hw, hv]⟩

section Cube

variable {Pt : Type*} [Fintype Pt] {Circ : (Fin n → Bool) → Type*} [∀ s, Fintype (Circ s)]
  [∀ s, DecidableEq (Circ s)] (circleOf : ∀ s, Pt → Circ s) (p q : Fin n → Pt)

omit [Fintype Pt] in
/-- The change of the number of circles along an edge of the cube. -/
theorem card_circle_edge (hsurj : ∀ s, Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {s : Fin n → Bool} {c : Fin n} (hc : s c = false) :
    (Fintype.card (Circ (update s c true)) : ℤ) = Fintype.card (Circ s) +
      if circleOf s (p c) = circleOf s (q c) then 1 else -1 := by
  have hms := hMS s _ c hc rfl
  split_ifs with he
  · have key := CubeDegree.Refines.sum_label (hms.split he) (hsurj _) (hsurj s)
      (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun _ _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at key
    omega
  · have key := CubeDegree.Refines.sum_label (hms.merge he) (hsurj s) (hsurj _)
      (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun _ _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at key
    omega

omit [Fintype Pt] in
/-- **Anticommuting squares give anticommuting scalars.** -/
theorem scalar_mul_eq_neg [CharZero K] (hsurj : ∀ s, Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (z : (Fin n → Bool) → Fin n → MvPolynomial Pt K) (a : (Fin n → Bool) → Fin n → K)
    (ha : ∀ s c, s c = false → rename (circleOf (update s c true)) (z s c) =
      a s c • rename (circleOf (update s c true)) (edgeFactor (circleOf s) (p c) (q c)))
    (hwd : ∀ s c, s c = false → ∀ r : MvPolynomial Pt K,
      rename (circleOf s) r ∈ squareIdeal K (Circ s) →
        rename (circleOf (update s c true)) (r * z s c) ∈ squareIdeal K (Circ (update s c true)))
    {s : Fin n → Bool} {c c' : Fin n} (hne : c ≠ c') (hc : s c = false) (hc' : s c' = false)
    (hsq : rename (circleOf (update (update s c true) c' true))
        (z s c * z (update s c true) c' + z s c' * z (update s c' true) c) ∈
      squareIdeal K (Circ (update (update s c true) c' true))) :
    a s c * a (update s c true) c' = -(a s c' * a (update s c' true) c) := by
  have hcomm : update (update s c' true) c true = update (update s c true) c' true :=
    update_comm hne.symm true true s
  have h1 : update s c true c' = false := by rw [update_of_ne hne.symm]; exact hc'
  have h2 : update s c' true c = false := by rw [update_of_ne hne]; exact hc
  let ε : (Fin n → Bool) → Fin n → K := fun s c =>
    if circleOf s (p c) = circleOf s (q c) then 2 else 1
  -- the value at the ones of a composite of two edges
  have key : ∀ c c', s c = false → update s c true c' = false →
      eval (fun _ => (1 : K))
          (rename (circleOf (update (update s c true) c' true)) (z s c * z (update s c true) c')) =
        a s c * a (update s c true) c' * (ε s c * ε (update s c true) c') := by
    intro c c' hc hc'
    set F : MvPolynomial Pt K := edgeFactor (circleOf s) (p c) (q c)
    have hdiff := hwd _ _ hc' (z s c - a s c • F) (by
      rw [map_sub, map_smul, ha s c hc, sub_self]
      exact zero_mem _)
    have h0 := eval_eq_zero_of_mem hdiff (v := fun _ => (1 : K)) fun _ => one_pow 2
    rw [sub_mul, map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, map_mul (rename _), map_smul, ha _ _ hc', map_mul, smul_eval, smul_eval, eval_rename,
      eval_rename, Function.comp_def, eval_one_edgeFactor, eval_one_edgeFactor]
    ring
  have h0 := eval_eq_zero_of_mem hsq (v := fun _ => (1 : K)) fun _ => one_pow 2
  have hk := key c' c hc' h2
  rw [hcomm] at hk
  rw [map_add, map_add, key c c' hc h1, hk] at h0
  have hε : ε s c * ε (update s c true) c' = ε s c' * ε (update s c' true) c := by
    have e1 := card_circle_edge circleOf p q hsurj hMS hc
    have e2 := card_circle_edge circleOf p q hsurj hMS h1
    have e3 := card_circle_edge circleOf p q hsurj hMS hc'
    have e4 := card_circle_edge circleOf p q hsurj hMS h2
    rw [hcomm] at e4
    simp only [ε]
    split_ifs at e1 e2 e3 e4 ⊢ <;> first | omega | ring
  have hε0 : ε s c' * ε (update s c' true) c ≠ 0 := by
    simp only [ε]
    split_ifs <;> norm_num
  rw [hε, ← add_mul, mul_eq_zero] at h0
  exact eq_neg_of_add_eq_zero_left (h0.resolve_right hε0)

/-- **The gauge.**  After rescaling the vertices the edge maps have, on the square-free monomials
without the marked circle, the matrix of the cube with Khovanov's structure constants and the
standard signs. -/
theorem exists_scale_coeff_rename_mul [CharZero K] (hsurj : ∀ s, Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (z : (Fin n → Bool) → Fin n → MvPolynomial Pt K)
    (hhom : ∀ s c, s c = false → (rename (circleOf (update s c true)) (z s c)).IsHomogeneous
      (if circleOf s (p c) = circleOf s (q c) then 1 else 0))
    (hwd : ∀ s c, s c = false → ∀ r : MvPolynomial Pt K,
      rename (circleOf s) r ∈ squareIdeal K (Circ s) →
        rename (circleOf (update s c true)) (r * z s c) ∈ squareIdeal K (Circ (update s c true)))
    (hsq : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      rename (circleOf (update (update s c true) c' true))
          (z s c * z (update s c true) c' + z s c' * z (update s c' true) c) ∈
        squareIdeal K (Circ (update (update s c true) c' true)))
    (o : Fin n → Bool)
    (hne : ∀ s c, s c = false → (∀ j, c < j → s j = o j) →
      rename (circleOf (update s c true)) (z s c) ∉ squareIdeal K (Circ (update s c true)))
    (pt : Pt) :
    ∃ η : (Fin n → Bool) → K, (∀ s, η s ≠ 0) ∧ ∀ s c, s c = false →
      ∀ (r : MvPolynomial Pt K) (ℓ' : Circ (update s c true) → Bool),
        ℓ' (circleOf (update s c true) pt) = false →
          η (update s c true) *
              coeff (labelExp ℓ') (rename (circleOf (update s c true)) (r * z s c)) =
            ∑ ℓ : {ℓ : Circ s → Bool // ℓ (circleOf s pt) = false},
              η s * coeff (labelExp ℓ.1) (rename (circleOf s) r) *
                ((CubeCommutes.edgeSign s c * edgeCoeff (circleOf s) (circleOf (update s c true))
                  (p c) (q c) CubeCommutes.mulCoeff CubeCommutes.comulCoeff ℓ.1 ℓ' : ℤ) : K) := by
  have hex : ∀ s c, ∃ a : K, s c = false → rename (circleOf (update s c true)) (z s c) =
      a • rename (circleOf (update s c true)) (edgeFactor (circleOf s) (p c) (q c)) := by
    intro s c
    by_cases hc : s c = false
    · obtain ⟨a, ha⟩ := exists_rename_eq_smul_edgeFactor (hMS s _ c hc rfl) (hhom s c hc)
        (hwd s c hc)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose a ha using hex
  have hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      a s c * a (update s c true) c' = -(a s c' * a (update s c' true) c) :=
    fun s c c' h hc hc' => scalar_mul_eq_neg circleOf p q hsurj hMS z a ha hwd h hc hc'
      (hsq s c c' h hc hc')
  have ha0 := ne_zero_of_square a hanti o fun s c hc hlater h0 => hne s c hc hlater (by
    rw [ha s c hc, h0, zero_smul]
    exact zero_mem _)
  obtain ⟨η, hη0, hη⟩ := CubeGauge.exists_gauge_field a ha0 hanti
  refine ⟨fun s => (η s)⁻¹, fun s => inv_ne_zero (hη0 s), fun s c hc r ℓ' hℓ' => ?_⟩
  rw [coeff_rename_mul (hMS s _ c hc rfl) (hsurj s) (hsurj _) (ha s c hc) (hwd s c hc) pt r hℓ',
    ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := hη s c hc
  have h' : (η (update s c true))⁻¹ * a s c = (η s)⁻¹ * (CubeCommutes.edgeSign s c : K) := by
    field_simp [hη0 s, hη0 (update s c true)]
    linear_combination h
  rw [h', Int.cast_mul]
  ring

end Cube

end Dowlin
