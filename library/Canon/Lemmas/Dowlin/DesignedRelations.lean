/-
The relations of the designed grid with a set of blocks deleted.
-/
import Canon.Lemmas.Dowlin.DesignedKernel
import Canon.Lemmas.Dowlin.DesignedMerge
import Canon.Lemmas.Dowlin.Vertex

/-!
# The vertices of the cube of the designed grid

If the blocks deleted from the designed grid of the oriented smoothing are those smoothed against
the orientation in a state of a closure diagram, their pairs and the relations of the merged grid
generate the kernel of the algebra of the circles of the state
(`Grid.BraidGrid.IsMergedVertex.span_sup_relationIdeal`), so that the homology of the extension is
this algebra (`Grid.BraidGrid.IsMergedVertex.exists_hasPairsHomology`).

## Main results

* `Grid.BraidGrid.IsMergedVertex.span_sup_relationIdeal`: the kernel of the circles.
* `Grid.BraidGrid.IsMergedVertex.exists_hasPairsHomology`: the homology at a vertex.
-/

open Finset Function MvPolynomial Dowlin

namespace Grid

namespace BraidGrid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)}

namespace IsMergedVertex

section Relations

variable {ts : List (Fin w.length)} {n : ℕ}
  {W : Fin n × Fin n → MvPolynomial (Fin (size w)) ℚ} {d : Fin n × Fin n → ℕ}
  {col row : Fin (size w) → Fin n} (h : IsMergedVertex w ts W d col row)

include h

/-- Cells away from the deleted blocks keep the derivative of the potential. -/
theorem potentialDerivative_eq {x y : Fin (size w)}
    (hx : ∀ t ∈ ts, x ∉ pointCols (blockPoint w t))
    (hy : ∀ t ∈ ts, y ∉ pointRows (blockPoint w t)) :
    potentialDerivative W (col x, row y) =
      potentialDerivative ((diagram w (oriented w)).markWeight ℚ) (x, y) := by
  refine mul_left_cancel₀ (Diagram.markWeight_ne_zero (diagram w (oriented w)) (k := ℚ) (x, y))
    ?_
  conv_lhs => rw [← h.weight_eq x y hx hy]
  rw [mul_potentialDerivative, mul_potentialDerivative]
  exact congrArg₂ (· - ·) (h.row_prod y hy) (h.col_prod x hx)

omit h in
/-- The `X` of a column away from the deleted blocks is away from their rows. -/
theorem X_notMem {c : Fin (size w)} (hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) :
    ∀ t ∈ ts, (diagram w (oriented w)).X c ∉ pointRows (blockPoint w t) := fun t ht hX =>
  hc t ht (mem_pointCols_of_diagram_X w _ t hX)

/-- **A relation away from the deleted blocks**: two columns following one another. -/
theorem sub_mem_relationIdeal {c : Fin (size w)} 
    (hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) :
    MvPolynomial.X ((diagram w (oriented w)).O.symm ((diagram w (oriented w)).X c)) -
      MvPolynomial.X c ∈ relationIdeal W := by
  rw [← Diagram.potentialDerivative_markWeight, ← h.potentialDerivative_eq hc (X_notMem hc)]
  exact potentialDerivative_mem_relationIdeal W _

variable {B : Type*} [CommRing B] (ψ : MvPolynomial (Fin (size w)) ℚ →+* B)
  (hnext : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
    ψ (MvPolynomial.X ((diagram w (oriented w)).O.symm ((diagram w (oriented w)).X c))) =
      ψ (MvPolynomial.X c))

include hnext in
/-- **The rows in a ring where following columns agree**: twice a square. -/
theorem map_prod_row (hin : ∀ t ∈ ts, ψ (MvPolynomial.X (colIdx w (.step t (lo w t)))) =
      -ψ (MvPolynomial.X (colIdx w (.step t (hi w t))))) (a : Fin (size w)) :
    ψ (∏ x, W (x, row ((diagram w (oriented w)).O a))) = 2 * ψ (MvPolynomial.X a) ^ 2 := by
  by_cases hy : ∀ t ∈ ts, (diagram w (oriented w)).O a ∉ pointRows (blockPoint w t)
  · rw [h.row_prod _ hy, Diagram.prod_markWeight_row]
    set c := (diagram w (oriented w)).X.symm ((diagram w (oriented w)).O a) with hc
    have hXc : (diagram w (oriented w)).X c = (diagram w (oriented w)).O a :=
      Equiv.apply_symm_apply _ _
    have hn := hnext c fun t ht hcol => by
      obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 hcol
      exact hy t ht (hXc ▸ he ▸ diagram_X_exit_mem w (oriented w) t e)
    rw [hXc, Equiv.symm_apply_apply] at hn
    rw [map_mul, map_add, ← hn]
    ring
  · push Not at hy
    obtain ⟨t, ht, hmem⟩ := hy
    obtain ⟨u, hu⟩ := (mem_pointRows_blockPoint w).1 hmem
    have ha : a = colIdx w (.step t (side w t u)) := by
      rw [← symm_O_block w (oriented w) t u, ← hu, Equiv.symm_apply_apply]
    rw [hu, h.row_prod_deleted t ht u, map_mul, map_mul, map_neg, map_ofNat, ha]
    cases u <;> simp only [side, Bool.false_eq_true, if_false, if_true] <;> rw [hin t ht] <;> ring

include hnext in
/-- **The columns in a ring where following columns agree**: twice a square. -/
theorem map_prod_col (hgo : ∀ t ∈ ts, ψ (MvPolynomial.X (colW w t)) =
      -ψ (MvPolynomial.X (colE w t))) (c : Fin (size w)) :
    ψ (∏ y, W (col c, y)) = 2 * ψ (MvPolynomial.X c) ^ 2 := by
  by_cases hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)
  · rw [h.col_prod _ hc, Diagram.prod_markWeight_col, map_mul, map_add, hnext c hc]
    ring
  · push Not at hc
    obtain ⟨t, ht, hmem⟩ := hc
    obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 hmem
    rw [he, h.col_prod_deleted t ht e, map_mul, map_mul, map_neg, map_ofNat]
    cases e <;> [rw [← colW]; rw [← colE]] <;> rw [hgo t ht] <;> ring

variable {v : List (Fin (m - 1) × Bool)} (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  (s : (Braid.closureDiagram v).State)

omit h in
/-- The square of the image of a column is the square of its circle. -/
theorem circleAlgHom_X_sq (i : Fin (size w)) :
    circleAlgHom w v s (MvPolynomial.X i) ^ 2 =
      MvPolynomial.X ((Braid.closureDiagram v).circleOf s (colArc w v i)) ^ 2 := by
  rw [circleAlgHom_X, mul_pow, sq (C _), ← C_mul, colSign_mul_self, C_1, one_mul]

omit h in
/-- The variables go to linear forms. -/
theorem isHomogeneous_circleAlgHom_X (i : Fin (size w)) :
    (circleAlgHom w v s (MvPolynomial.X i)).IsHomogeneous 1 := by
  rw [circleAlgHom_X]
  exact isHomogeneous_C_mul_X _ _

variable (hts : ∀ t, t ∈ ts ↔ smoothingChoice w v hv s t = false)

omit h in
include hpos hts in
/-- Following columns away from the deleted blocks lie on one circle. -/
theorem circleAlgHom_next {c : Fin (size w)} (hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) :
    circleAlgHom w v s
        (MvPolynomial.X ((diagram w (oriented w)).O.symm ((diagram w (oriented w)).X c))) =
      circleAlgHom w v s (MvPolynomial.X c) := by
  by_cases hb : ∃ t, c ∈ pointCols (blockPoint w t)
  · obtain ⟨t, hmem⟩ := hb
    obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 hmem
    have hr : smoothingChoice w v hv s t = true :=
      Bool.eq_true_of_not_eq_false fun hf => hc t ((hts t).2 hf) hmem
    rw [diagram_X, show rowX w (oriented w) (.exit t e) = .block t (!(sgn w t ^^ e)) by
      simp [rowX, oriented], symm_O_block]
    exact rename_arcsMap_oriented w v hv hpos hr e
  · push Not at hb
    refine rename_arcsMap_outside w v hv hpos (fun t => ⟨fun e => hb t ?_, fun e => hb t ?_⟩) ?_
    · exact (mem_pointCols_blockPoint w).2 ⟨false, e⟩
    · exact (mem_pointCols_blockPoint w).2 ⟨true, e⟩
    · have hX := diagram_X_eq_of_notMem w (oriented w) (crossings w) (c := (colIdx w).symm c)
        (i := (diagram w (oriented w)).X c) (by simpa using fun t ht => absurd ht (hb t))
        (by simp)
      simp only [OrderIso.apply_symm_apply] at hX
      rw [← hX]
      exact Equiv.apply_symm_apply (diagram w (oriented w)).O _

omit h in
include hpos hts in
/-- The two strands coming in at a deleted block have opposite images. -/
theorem circleAlgHom_lo {t : Fin w.length} (ht : t ∈ ts) :
    circleAlgHom w v s (MvPolynomial.X (colIdx w (.step t (lo w t)))) =
      -circleAlgHom w v s (MvPolynomial.X (colIdx w (.step t (hi w t)))) :=
  rename_arcsMap_incoming w v hv hpos ((hts t).1 ht)

omit h in
include hpos hts in
/-- The two strands going out at a deleted block have opposite images. -/
theorem circleAlgHom_colW {t : Fin w.length} (ht : t ∈ ts) :
    circleAlgHom w v s (MvPolynomial.X (colW w t)) =
      -circleAlgHom w v s (MvPolynomial.X (colE w t)) :=
  rename_arcsMap_outgoing w v hv hpos ((hts t).1 ht)

omit h in
include hpos hts in
/-- The pairs go to zero. -/
theorem circleAlgHom_pair {t : Fin w.length} (ht : t ∈ ts) :
    circleAlgHom w v s (defectForm w t) = 0 ∧ circleAlgHom w v s (totalForm w t) = 0 := by
  simp only [defectForm, totalForm, map_add, map_sub, circleAlgHom_lo hv hpos s hts ht,
    circleAlgHom_colW hv hpos s hts ht]
  exact ⟨by ring, by ring⟩

include hpos hts in
/-- The products of the lines go to twice the squares of the circles. -/
theorem circleAlgHom_prod (a c : Fin (size w)) :
    circleAlgHom w v s (∏ x, W (x, row ((diagram w (oriented w)).O a))) =
        2 * MvPolynomial.X ((Braid.closureDiagram v).circleOf s (colArc w v a)) ^ 2 ∧
      circleAlgHom w v s (∏ y, W (col c, y)) =
        2 * MvPolynomial.X ((Braid.closureDiagram v).circleOf s (colArc w v c)) ^ 2 := by
  have hn := fun c => circleAlgHom_next hv hpos s hts (c := c)
  have h1 := h.map_prod_row (circleAlgHom w v s).toRingHom hn
    (fun t ht => circleAlgHom_lo hv hpos s hts ht) a
  have h2 := h.map_prod_col (circleAlgHom w v s).toRingHom hn
    (fun t ht => circleAlgHom_colW hv hpos s hts ht) c
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, circleAlgHom_X_sq] at h1 h2
  exact ⟨h1, h2⟩

include hpos hts in
/-- The image of a weight times that of its derivative. -/
theorem circleAlgHom_mul_potentialDerivative (a c : Fin (size w)) :
    circleAlgHom w v s (W (col c, row ((diagram w (oriented w)).O a))) *
        circleAlgHom w v s (potentialDerivative W (col c, row ((diagram w (oriented w)).O a))) =
      2 * MvPolynomial.X ((Braid.closureDiagram v).circleOf s (colArc w v a)) ^ 2 -
        2 * MvPolynomial.X ((Braid.closureDiagram v).circleOf s (colArc w v c)) ^ 2 := by
  obtain ⟨h1, h2⟩ := h.circleAlgHom_prod hv hpos s hts a c
  rw [← map_mul, mul_potentialDerivative, map_sub, h1, h2]

include hpos hts in
/-- A weight divides twice the squares of the circles of its row and of its column. -/
theorem circleAlgHom_dvd (a c : Fin (size w)) :
    circleAlgHom w v s (W (col c, row ((diagram w (oriented w)).O a))) ∣
        2 * MvPolynomial.X ((Braid.closureDiagram v).circleOf s (colArc w v a)) ^ 2 ∧
      circleAlgHom w v s (W (col c, row ((diagram w (oriented w)).O a))) ∣
        2 * MvPolynomial.X ((Braid.closureDiagram v).circleOf s (colArc w v c)) ^ 2 := by
  obtain ⟨h1, h2⟩ := h.circleAlgHom_prod hv hpos s hts a c
  rw [← h1, ← h2]
  exact ⟨map_dvd _ (dvd_prod_of_mem (fun x => W (x, _)) (mem_univ (col c))),
    map_dvd _ (dvd_prod_of_mem (fun y => W (col c, y)) (mem_univ _))⟩

include hpos hts in
/-- The image of a weight is not zero. -/
theorem circleAlgHom_weight_ne_zero (p : Fin n × Fin n) : circleAlgHom w v s (W p) ≠ 0 := by
  obtain ⟨c, hc⟩ := h.col_surjective p.1
  obtain ⟨y, hy⟩ := h.row_surjective p.2
  have hd := (h.circleAlgHom_dvd hv hpos s hts ((diagram w (oriented w)).O.symm y) c).2
  rw [hc, Equiv.apply_symm_apply, hy] at hd
  exact ne_zero_of_dvd_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (X_ne_zero _))) hd

include hpos hts in
/-- **No weight of degree one lies in the ideal of the squares.** -/
theorem circleAlgHom_weight_notMem (p : Fin n × Fin n) (hp : d p = 1) :
    circleAlgHom w v s (W p) ∉ squareIdeal ℚ ((Braid.closureDiagram v).Circle s) := fun hmem =>
  h.circleAlgHom_weight_ne_zero hv hpos s hts p (eq_zero_of_isHomogeneous_one_of_mem
    (by
      have := (h.isHomogeneous p).aeval (n := 1)
        (fun i => circleAlgHom w v s (MvPolynomial.X i)) (isHomogeneous_circleAlgHom_X s)
      rwa [one_mul, hp, show aeval (fun i => circleAlgHom w v s (MvPolynomial.X i)) =
        circleAlgHom w v s from (MvPolynomial.aeval_unique _).symm] at this) hmem)

include hpos hts in
/-- The derivatives of the potential go to the ideal of the squares. -/
theorem relationIdeal_le :
    relationIdeal W ≤
      (squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨c, hc⟩ := h.col_surjective p.1
  obtain ⟨y, hy⟩ := h.row_surjective p.2
  have hprod := h.circleAlgHom_mul_potentialDerivative hv hpos s hts
    ((diagram w (oriented w)).O.symm y) c
  obtain ⟨hr, hk⟩ := h.circleAlgHom_dvd hv hpos s hts ((diagram w (oriented w)).O.symm y) c
  rw [hc, Equiv.apply_symm_apply, hy, Prod.mk.eta] at hprod hr hk
  rw [SetLike.mem_coe, Ideal.mem_comap]
  have h2 : IsUnit (2 : MvPolynomial ((Braid.closureDiagram v).Circle s) ℚ) := by
    rw [← map_ofNat MvPolynomial.C 2]
    exact (Ne.isUnit two_ne_zero).map MvPolynomial.C
  set r := (Braid.closureDiagram v).circleOf s (colArc w v ((diagram w (oriented w)).O.symm y))
  set k := (Braid.closureDiagram v).circleOf s (colArc w v c)
  by_cases hu : IsUnit (circleAlgHom w v s (W p))
  · refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
    rw [hprod, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (sq_sub_sq_mem r k)
  · -- a weight of positive degree divides the squares of two circles only if they are one
    rw [(IsUnit.dvd_mul_left h2), dvd_prime_pow (MvPolynomial.X_prime (i := r))] at hr
    obtain ⟨i, -, hi⟩ := hr
    obtain rfl | hi0 := Nat.eq_zero_or_pos i
    · exact absurd (hi.isUnit_iff.2 (by simp)) hu
    have hrk : r = k := by
      rw [← MvPolynomial.X_dvd_X (R := ℚ)]
      exact (MvPolynomial.X_prime (i := r)).dvd_of_dvd_pow
        ((h2.dvd_mul_left).1 (((dvd_pow_self _ hi0.ne').trans hi.symm.dvd).trans hk))
    rw [hrk, sub_self, mul_eq_zero] at hprod
    rw [hprod.resolve_left (h.circleAlgHom_weight_ne_zero hv hpos s hts p)]
    exact Ideal.zero_mem _

include hpos hts in
/-- **The pairs and the relations generate the kernel** of the algebra of the circles. -/
theorem span_sup_relationIdeal :
    Ideal.span {x | ∃ p ∈ vertexPairs w ts, x = p.1 ∨ x = p.2.1} ⊔ relationIdeal W =
      (squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) := by
  refine le_antisymm (sup_le (Ideal.span_le.2 ?_) (h.relationIdeal_le hv hpos s hts)) ?_
  · rintro x ⟨p, hp, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rcases hx with rfl | rfl
    · simp [(circleAlgHom_pair hv hpos s hts ht).1]
    · simp [(circleAlgHom_pair hv hpos s hts ht).2]
  set I := Ideal.span {x | ∃ p ∈ vertexPairs w ts, x = p.1 ∨ x = p.2.1} ⊔ relationIdeal W
  have hC : IsUnit (2 : MvPolynomial (Fin (size w)) ℚ) := by
    rw [← map_ofNat MvPolynomial.C 2]
    exact (Ne.isUnit two_ne_zero).map MvPolynomial.C
  have hnx : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
      MvPolynomial.X ((diagram w (oriented w)).O.symm ((diagram w (oriented w)).X c)) -
        MvPolynomial.X c ∈ I := fun c hc => Ideal.mem_sup_right (h.sub_mem_relationIdeal hc)
  have hpair : ∀ t ∈ ts, defectForm w t ∈ I ∧ totalForm w t ∈ I := fun t ht => by
    constructor <;> refine Ideal.mem_sup_left (Ideal.subset_span ⟨_,
      List.mem_map_of_mem ht, ?_⟩)
    exacts [Or.inl rfl, Or.inr rfl]
  have hin : ∀ t ∈ ts, MvPolynomial.X (colIdx w (.step t (lo w t))) +
      MvPolynomial.X (colIdx w (.step t (hi w t))) ∈ I := fun t ht => by
    refine (Ideal.unit_mul_mem_iff_mem I hC).1 ?_
    convert add_mem (hpair t ht).1 (hpair t ht).2 using 1
    simp only [defectForm, totalForm]
    ring
  have hgo : ∀ t ∈ ts, MvPolynomial.X (colW w t) + MvPolynomial.X (colE w t) ∈ I :=
      fun t ht => by
    refine (Ideal.unit_mul_mem_iff_mem I hC).1 ?_
    convert sub_mem (hpair t ht).2 (hpair t ht).1 using 1
    simp only [defectForm, totalForm]
    ring
  refine comap_squareIdeal_le w v hv hpos s (fun a c hc e => ?_) (fun t e hr => ?_)
    (fun t hr => hin t ((hts t).2 hr)) (fun t hr => hgo t ((hts t).2 hr)) fun a c => ?_
  · have hmem : ∀ t, c ∉ pointCols (blockPoint w t) := fun t ht => by
      obtain ⟨b, rfl⟩ := (mem_pointCols_blockPoint w).1 ht
      cases b
      · exact (hc t).1 rfl
      · exact (hc t).2 rfl
    have hX := diagram_X_eq_of_notMem w (oriented w) (crossings w) (c := (colIdx w).symm c)
      (i := (diagram w (oriented w)).X c) (by simpa using fun t ht => absurd ht (hmem t))
      (by simp)
    simp only [OrderIso.apply_symm_apply] at hX
    have := hnx c fun t _ => hmem t
    rwa [hX, ← e, show (diagram w (crossings w)).O = (diagram w (oriented w)).O from rfl,
      Equiv.symm_apply_apply] at this
  · have ht : t ∉ ts := fun ht => by simp [(hts t).1 ht] at hr
    have := hnx (colIdx w (.exit t e)) (colIdx_exit_notMem_of_notMem ht e)
    rwa [diagram_X, show rowX w (oriented w) (.exit t e) = .block t (!(sgn w t ^^ e)) by
      simp [rowX, oriented], symm_O_block] at this
  · let q := Ideal.Quotient.mk I
    have hq : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
        q (MvPolynomial.X ((diagram w (oriented w)).O.symm ((diagram w (oriented w)).X c))) =
          q (MvPolynomial.X c) := fun c hc => Ideal.Quotient.eq.2 (hnx c hc)
    have hq1 : ∀ t ∈ ts, q (MvPolynomial.X (colIdx w (.step t (lo w t)))) =
        -q (MvPolynomial.X (colIdx w (.step t (hi w t)))) := fun t ht =>
      eq_neg_of_add_eq_zero_left ((map_add q _ _).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.2 (hin t ht)))
    have hq2 : ∀ t ∈ ts, q (MvPolynomial.X (colW w t)) =
        -q (MvPolynomial.X (colE w t)) := fun t ht =>
      eq_neg_of_add_eq_zero_left ((map_add q _ _).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.2 (hgo t ht)))
    have key : ∀ a x, q (∏ i, W (i, row ((diagram w (oriented w)).O a))) =
        q (∏ i, W (col x, i)) := fun a x => by
      refine Ideal.Quotient.eq.2 ?_
      rw [← mul_potentialDerivative W (col x, row ((diagram w (oriented w)).O a))]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (potentialDerivative_mem_relationIdeal W _))
    have h' : q (2 * MvPolynomial.X a ^ 2) = q (2 * MvPolynomial.X c ^ 2) := by
      simp only [map_mul, map_pow, map_ofNat]
      rw [← h.map_prod_row q hq hq1 a, ← h.map_prod_row q hq hq1 c, key a a, key c a]
    refine (Ideal.unit_mul_mem_iff_mem I hC).1 ?_
    rw [mul_sub]
    exact Ideal.Quotient.eq.1 h'

end Relations

section Homology

variable {ts : List (Fin w.length)} {n : ℕ}
  {W : Fin (n + 1) × Fin (n + 1) → MvPolynomial (Fin (size w)) ℚ}
  {d : Fin (n + 1) × Fin (n + 1) → ℕ} {col row : Fin (size w) → Fin (n + 1)}
  (h : IsMergedVertex w ts W d col row)
  {v : List (Fin (m - 1) × Bool)} (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  (s : (Braid.closureDiagram v).State)
  (hts : ∀ t, t ∈ ts ↔ smoothingChoice w v hv s t = false)

include h hpos hts in
/-- **The homology at a vertex of the designed grid**: the algebra of the circles of the state,
with the degree of a generator. -/
theorem exists_hasPairsHomology (S : SignAssignment (n + 1)) (A : ℤ) :
    ∃ e : ℤ, 8 * e = 8 * A - markOffset d +
        8 * ((Fintype.card ((Braid.closureDiagram v).Circle s) : ℤ) - 2) ∧
      HasPairsHomology (vertexPairs w ts) (weightedBoundary S W)
        (stateProj fun x => markGrading d x + A) ⊥
        ((squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s)) e := by
  classical
  obtain ⟨c, -⟩ := h.col_surjective 0
  have : Nonempty ((Braid.closureDiagram v).Circle s) :=
    ⟨(Braid.closureDiagram v).circleOf s (colArc w v c)⟩
  have hdeg : ∀ p ∈ vertexPairs w ts, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ 
      p.1.IsHomogeneous i ∧
      p.2.1.IsHomogeneous (2 - i) := by
    intro p hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨1, by omega, rfl,
      (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)).sub
        (isHomogeneous_X _ _),
      (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)).add
        (isHomogeneous_X _ _)⟩
  obtain ⟨e, he, hH⟩ := exists_hasPairsHomology_crossingless (circleAlgHom w v s)
    (isHomogeneous_circleAlgHom_X s) (circleAlgHom_surjective w v hv s) n h.crossingless W S
    h.isHomogeneous h.isUnit hdeg
    (by rw [vertexPairs, List.length_map, Fintype.card_fin]; have := h.add_length; omega)
    h.potential_add (h.span_sup_relationIdeal hv hpos s hts)
    (h.circleAlgHom_weight_notMem hv hpos s hts) A
  refine ⟨e, ?_, hH⟩
  have h0 : ((vertexPairs w ts).map fun p => p.2.2 - 1).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
      simp
  rw [h0, add_zero] at he
  exact he

end Homology

end IsMergedVertex

end BraidGrid

end Grid
