/-
The functions on the opens of `Y_1`.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Bubble.LineChains
import Canon.Lemmas.LaurentPolynomial.TwoChart
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The functions on the opens of `Y_1`

The two charts of `Y_1` are affine lines and their intersection is a punctured line.  So the
functions on each open are Laurent polynomials in the coordinate `T` of the chart of the first
letter: those with no negative powers, those with no positive powers and all of them.  The torus
gives `T` the weight `w 0 - w 1`.

## Main definitions and results

* `CautisKamnitzer.lineOpen`, `CautisKamnitzer.lineOverlap`: the opens.
* `CautisKamnitzer.lineCoord`: the coordinates.
* `CautisKamnitzer.lineLaurent`: the functions as Laurent polynomials, with weights.
-/

noncomputable section

namespace CautisKamnitzer

open Chain Submodule LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram

/-- The chart of the letter `c`. -/
def lineOpen (c : Fin 2) : ChartSet 1 := ⟨{fun _ => c}, Finset.singleton_nonempty _⟩

/-- The intersection of the two charts. -/
def lineOverlap : ChartSet 1 := ⟨Finset.univ, Finset.univ_nonempty⟩

/-- It is inside every open. -/
theorem le_lineOverlap (U : ChartSet 1) : U ≤ lineOverlap := Finset.subset_univ _

/-- There are three opens. -/
theorem eq_lineOpen_or_eq_lineOverlap (U : ChartSet 1) :
    U = lineOpen 0 ∨ U = lineOpen 1 ∨ U = lineOverlap := by
  have hv (v : Fin 1 → Fin 2) : v = (fun _ => 0) ∨ v = fun _ => 1 := by
    rcases Fin.exists_fin_two.1 ⟨v 0, rfl⟩ with h | h
    · exact Or.inl (funext fun i => (congrArg v (Subsingleton.elim i 0)).trans h)
    · exact Or.inr (funext fun i => (congrArg v (Subsingleton.elim i 0)).trans h)
  by_cases h0 : (fun _ => 0) ∈ U.1 <;> by_cases h1 : (fun _ => 1) ∈ U.1
  · refine Or.inr (Or.inr (Subtype.ext (Finset.eq_univ_of_forall fun v => ?_)))
    rcases hv v with rfl | rfl
    exacts [h0, h1]
  · refine Or.inl (Subtype.ext (Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun v hvU => ?_⟩))
    rcases hv v with rfl | rfl
    exacts [rfl, absurd hvU h1]
  · refine Or.inr (Or.inl (Subtype.ext
      (Finset.eq_singleton_iff_unique_mem.2 ⟨h1, fun v hvU => ?_⟩)))
    rcases hv v with rfl | rfl
    exacts [absurd hvU h0, rfl]
  · obtain ⟨v, hvU⟩ := U.2
    rcases hv v with rfl | rfl
    exacts [absurd hvU h0, absurd hvU h1]

variable {N : ℕ} (hn : 1 ≤ N)

/-- The universal chain of an open is framed by each letter of the open. -/
theorem isFramedBy_lineFrame {U : ChartSet 1} {c : Fin 2} (hc : (fun _ => c) ∈ U.1) :
    (chartChain hn U).IsFramedBy (lineFrame hn c) :=
  (isUniversalFor_chartChain hn U).1 _ (Finset.mem_image_of_mem (wordFrame hn) hc)

/-- The coordinate of the chart of `c` on an open inside it. -/
def lineCoord {U : ChartSet 1} {c : Fin 2} (hc : (fun _ => c) ∈ U.1) : chartOverlap hn U :=
  (exists_member_one_eq (isFramedBy_lineFrame hn hc)).choose

/-- The universal line is spanned by its vector. -/
theorem member_one_chartChain {U : ChartSet 1} {c : Fin 2} (hc : (fun _ => c) ∈ U.1) :
    (chartChain hn U).member 1 = span _ {lineVector c (lineCoord hn hc)} :=
  (exists_member_one_eq (isFramedBy_lineFrame hn hc)).choose_spec

/-- Restrictions keep the coordinates. -/
theorem chartRes_lineCoord {U V : ChartSet 1} (h : U ≤ V) {c : Fin 2}
    (hc : (fun _ => c) ∈ U.1) : chartRes hn h (lineCoord hn hc) = lineCoord hn (h hc) := by
  refine lineVector_injective hn ((coordMap_span_lineVector (chartRes hn h).toRingHom c _).symm
    |>.trans ?_)
  rw [← member_one_chartChain hn hc, ← member_map, map_chartRes, member_one_chartChain hn (h hc)]

/-- The letters of the overlap. -/
theorem mem_lineOverlap (c : Fin 2) : (fun _ => c) ∈ lineOverlap.1 := Finset.mem_univ _

/-- On the overlap the coordinates are inverse to each other. -/
theorem lineCoord_mul_lineCoord :
    lineCoord hn (mem_lineOverlap 0) * lineCoord hn (mem_lineOverlap 1) = 1 :=
  mul_eq_one_of_span_eq hn
    ((member_one_chartChain hn (mem_lineOverlap 0)).symm.trans
      (member_one_chartChain hn (mem_lineOverlap 1)))

variable (d : ℤ) (w : Fin 2 → ℤ)

/-- The weight of the bottom of a block. -/
theorem torusWeight_bottom (c : Fin 2) : torusWeight d w (c, (⟨0, hn⟩ : Fin N)) = w c := by
  simp [torusWeight]

/-- The spanning vector is homogeneous of weight `w c`. -/
theorem isHomogeneous_lineVector {U : ChartSet 1} {c : Fin 2} (hc : (fun _ => c) ∈ U.1) :
    IsHomogeneous (X := chartDiagram hn d w) (torusWeight (N := N) d w) (w c)
      (lineVector c (lineCoord hn hc)) := by
  have h := isHomogeneous_of_comp_eq_single hn d w U
    ((member_one_chartChain hn hc).symm ▸
      isFrameMatrix_span_lineVector (hn := hn) c (lineCoord hn hc))
    (v := lineVector c (lineCoord hn hc)) ((member_one_chartChain hn hc).symm ▸
      mem_span_singleton_self _) (i := ⟨0, Nat.one_pos⟩) (funext fun r => by
      obtain rfl : r = ⟨0, Nat.one_pos⟩ := Fin.ext (by
        have : (r : ℕ) < 1 := r.2
        show (r : ℕ) = 0
        omega)
      simp [lineFrame_apply, lineVector])
  rwa [lineFrame_apply, torusWeight_bottom] at h

/-- The coordinate of the chart of `c` has weight `w c - w (1 - c)`. -/
theorem lineCoord_mem_piece {U : ChartSet 1} {c : Fin 2} (hc : (fun _ => c) ∈ U.1) :
    lineCoord hn hc ∈ (chartDiagram hn d w).piece U (w c - w (1 - c)) := by
  have h := isHomogeneous_lineVector hn d w hc (1 - c, ⟨0, hn⟩)
  rw [torusWeight_bottom] at h
  have e : lineVector (N := N) c (lineCoord hn hc) (1 - c, ⟨0, hn⟩) = lineCoord hn hc := by
    simp [lineVector, show ¬(1 - c = c) by omega]
  exact e ▸ h

variable {hn}

/-- The chart of `c` is a line. -/
theorem exists_chartEquiv (c : Fin 2) :
    ∃ e : chartOverlap hn (lineOpen c) ≃ₐ[ℂ] Polynomial ℂ,
      e (lineCoord hn (U := lineOpen c) (Finset.mem_singleton_self _)) = Polynomial.X := by
  let hc : (fun _ => c) ∈ (lineOpen c).1 := Finset.mem_singleton_self _
  obtain ⟨L, hL, hLf⟩ := exists_lineChain hn c (Polynomial.X : Polynomial ℂ)
  obtain ⟨ψ, hψ, -⟩ := (isUniversalFor_chartChain hn (lineOpen c)).2 (Polynomial ℂ) L fun s hs => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
    rw [show v = fun _ => c from Finset.mem_singleton.1 hv]
    exact hLf
  have hψx : ψ (lineCoord hn hc) = Polynomial.X := by
    refine lineVector_injective hn ((coordMap_span_lineVector ψ.toRingHom c _).symm.trans ?_)
    rw [← member_one_chartChain hn hc, ← member_map, hψ, hL]
  let φ : Polynomial ℂ →ₐ[ℂ] chartOverlap hn (lineOpen c) := Polynomial.aeval (lineCoord hn hc)
  refine ⟨AlgEquiv.ofAlgHom ψ φ (Polynomial.algHom_ext ?_) ?_, hψx⟩
  · simp [φ, hψx]
  · refine (isUniversalFor_chartChain hn (lineOpen c)).algHom_ext (eq_of_member_one_eq ?_)
    rw [member_map, member_map, member_one_chartChain hn hc, coordMap_span_lineVector,
      coordMap_span_lineVector]
    simp [φ, hψx]

/-- The overlap is a punctured line. -/
theorem exists_overlapEquiv :
    ∃ e : chartOverlap hn lineOverlap ≃ₐ[ℂ] ℂ[T;T⁻¹],
      e (lineCoord hn (mem_lineOverlap 0)) = T 1 ∧
        e (lineCoord hn (mem_lineOverlap 1)) = T (-1) := by
  obtain ⟨L, hL, -⟩ := exists_lineChain hn (0 : Fin 2) (T 1 : ℂ[T;T⁻¹])
  have hT : (T 1 : ℂ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  obtain ⟨ψ, hψ, -⟩ := (isUniversalFor_chartChain hn lineOverlap).2 ℂ[T;T⁻¹] L fun s hs => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
    rw [show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim _ _)]
    exact isFramedBy_of_mul_eq_one hL hT (v 0)
  have hψ0 : ψ (lineCoord hn (mem_lineOverlap 0)) = T 1 := by
    refine lineVector_injective hn ((coordMap_span_lineVector ψ.toRingHom 0 _).symm.trans ?_)
    rw [← member_one_chartChain hn (mem_lineOverlap 0), ← member_map, hψ, hL]
  have hψ1 : ψ (lineCoord hn (mem_lineOverlap 1)) = T (-1) := by
    have h := congrArg ψ (lineCoord_mul_lineCoord hn)
    rw [map_mul, map_one, hψ0, ← hT] at h
    exact (isUnit_T 1).mul_left_cancel h
  let u : (chartOverlap hn lineOverlap)ˣ :=
    Units.mkOfMulEqOne _ _ (lineCoord_mul_lineCoord hn)
  let φ : ℂ[T;T⁻¹] →ₐ[ℂ] chartOverlap hn lineOverlap :=
    { eval₂ (algebraMap ℂ (chartOverlap hn lineOverlap)) u with
      commutes' := fun r => by simp [LaurentPolynomial.algebraMap_apply] }
  have hφT : φ (T 1) = lineCoord hn (mem_lineOverlap 0) := by
    show eval₂ _ u (T 1) = _
    rw [eval₂_T, zpow_one]
    rfl
  refine ⟨AlgEquiv.ofAlgHom ψ φ ?_ ?_, hψ0, hψ1⟩
  · refine AlgHom.ext fun f => ?_
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n a =>
      have hn' : ψ ((u ^ n : (chartOverlap hn lineOverlap)ˣ) : chartOverlap hn lineOverlap) =
          T n := by
        induction n using Int.induction_on with
        | zero => simp
        | succ k ih =>
          rw [zpow_add_one, Units.val_mul, map_mul, ih, T_add]
          exact congrArg (T (k : ℤ) * ·) hψ0
        | pred k ih =>
          rw [zpow_sub_one, Units.val_mul, map_mul, ih, sub_eq_add_neg, T_add]
          exact congrArg (T (-(k : ℤ)) * ·) hψ1
      show ψ (eval₂ _ u (C a * T n)) = _
      rw [eval₂_C_mul_T, map_mul, AlgHom.commutes, hn']
      rfl
  · refine (isUniversalFor_chartChain hn lineOverlap).algHom_ext (eq_of_member_one_eq ?_)
    rw [member_map, member_map, member_one_chartChain hn (mem_lineOverlap 0),
      coordMap_span_lineVector, coordMap_span_lineVector]
    simp [hψ0, hφT]

/-- The exponents of the monomials on an open. -/
def lineExponents (U : ChartSet 1) : Set ℤ :=
  {j | ((fun _ => (1 : Fin 2)) ∉ U.1 → 0 ≤ j) ∧ ((fun _ => (0 : Fin 2)) ∉ U.1 → j ≤ 0)}

variable (hn) in
/-- The functions on an open as Laurent polynomials in the coordinate of the first letter. -/
def lineLaurent (U : ChartSet 1) : chartOverlap hn U →ₐ[ℂ] ℂ[T;T⁻¹] :=
  (exists_overlapEquiv (hn := hn)).choose.toAlgHom.comp (chartRes hn (le_lineOverlap U))

/-- Restrictions keep the Laurent polynomial. -/
theorem lineLaurent_chartRes {U V : ChartSet 1} (h : U ≤ V) (f : chartOverlap hn U) :
    lineLaurent hn V (chartRes hn h f) = lineLaurent hn U f :=
  congrArg (exists_overlapEquiv (hn := hn)).choose
    ((chartDiagram hn 0 0).res_trans h (le_lineOverlap V) f)

/-- The coordinate of the first letter is `T`. -/
theorem lineLaurent_lineCoord_zero {U : ChartSet 1} (hc : (fun _ => 0) ∈ U.1) :
    lineLaurent hn U (lineCoord hn hc) = T 1 := by
  rw [lineLaurent, AlgHom.comp_apply, chartRes_lineCoord]
  exact (exists_overlapEquiv (hn := hn)).choose_spec.1

/-- The coordinate of the second letter is `T⁻¹`. -/
theorem lineLaurent_lineCoord_one {U : ChartSet 1} (hc : (fun _ => 1) ∈ U.1) :
    lineLaurent hn U (lineCoord hn hc) = T (-1) := by
  rw [lineLaurent, AlgHom.comp_apply, chartRes_lineCoord]
  exact (exists_overlapEquiv (hn := hn)).choose_spec.2

/-- On the overlap every Laurent polynomial occurs, once. -/
theorem bijective_lineLaurent_lineOverlap : Function.Bijective (lineLaurent hn lineOverlap) := by
  have h : lineLaurent hn lineOverlap = (exists_overlapEquiv (hn := hn)).choose.toAlgHom :=
    AlgHom.ext fun f => congrArg (exists_overlapEquiv (hn := hn)).choose
      ((chartDiagram hn 0 0).res_self lineOverlap f)
  rw [h]
  exact (exists_overlapEquiv (hn := hn)).choose.bijective

/-- On the first chart they are the polynomials in `T`. -/
theorem exists_lineLaurent_eq_toLaurent :
    ∃ e : chartOverlap hn (lineOpen 0) ≃ₐ[ℂ] Polynomial ℂ,
      ∀ f, lineLaurent hn (lineOpen 0) f = Polynomial.toLaurent (e f) := by
  obtain ⟨e, he⟩ := exists_chartEquiv (hn := hn) 0
  refine ⟨e, fun f => ?_⟩
  have h : (lineLaurent hn (lineOpen 0)).comp e.symm.toAlgHom = Polynomial.toLaurentAlg := by
    refine Polynomial.algHom_ext ?_
    show lineLaurent hn (lineOpen 0) (e.symm Polynomial.X) = _
    rw [← he]
    refine ((congrArg _ (e.symm_apply_apply _)).trans
      (lineLaurent_lineCoord_zero (hn := hn) _)).trans ?_
    rw [he]
    simp
  simpa using DFunLike.congr_fun h (e f)

/-- On the second chart they are the polynomials in `T⁻¹`. -/
theorem exists_lineLaurent_eq_invert :
    ∃ e : chartOverlap hn (lineOpen 1) ≃ₐ[ℂ] Polynomial ℂ,
      ∀ f, lineLaurent hn (lineOpen 1) f = invert (Polynomial.toLaurent (e f)) := by
  obtain ⟨e, he⟩ := exists_chartEquiv (hn := hn) 1
  refine ⟨e, fun f => ?_⟩
  have h : (lineLaurent hn (lineOpen 1)).comp e.symm.toAlgHom =
      (invert (R := ℂ)).toAlgHom.comp Polynomial.toLaurentAlg := by
    refine Polynomial.algHom_ext ?_
    show lineLaurent hn (lineOpen 1) (e.symm Polynomial.X) = _
    rw [← he]
    refine ((congrArg _ (e.symm_apply_apply _)).trans
      (lineLaurent_lineCoord_one (hn := hn) _)).trans ?_
    rw [he]
    simp
  simpa using DFunLike.congr_fun h (e f)

/-- **The functions on every open are Laurent polynomials, faithfully.** -/
theorem injective_lineLaurent (U : ChartSet 1) : Function.Injective (lineLaurent hn U) := by
  rcases eq_lineOpen_or_eq_lineOverlap U with rfl | rfl | rfl
  · obtain ⟨e, he⟩ := exists_lineLaurent_eq_toLaurent (hn := hn)
    exact fun f g h => e.injective (Polynomial.toLaurent_injective (by rw [← he, ← he, h]))
  · obtain ⟨e, he⟩ := exists_lineLaurent_eq_invert (hn := hn)
    exact fun f g h => e.injective (Polynomial.toLaurent_injective
      (invert.injective (by rw [← he, ← he, h])))
  · exact bijective_lineLaurent_lineOverlap.1

variable (hn) in
/-- The coefficients of a function on an open. -/
def lineMonomials (U : ChartSet 1) : chartOverlap hn U →ₗ[ℂ] ℤ →₀ ℂ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap ∘ₗ (lineLaurent hn U).toLinearMap

/-- They are the coefficients of the Laurent polynomial. -/
theorem lineMonomials_apply (U : ChartSet 1) (f : chartOverlap hn U) :
    lineMonomials hn U f = (lineLaurent hn U f).coeff :=
  rfl

/-- **The monomials of an open.** -/
theorem range_lineMonomials (U : ChartSet 1) :
    LinearMap.range (lineMonomials hn U) = Finsupp.supported ℂ ℂ (lineExponents U) := by
  ext g
  rw [LinearMap.mem_range, Finsupp.mem_supported']
  rcases eq_lineOpen_or_eq_lineOverlap U with rfl | rfl | rfl
  · obtain ⟨e, he⟩ := exists_lineLaurent_eq_toLaurent (hn := hn)
    constructor
    · rintro ⟨f, rfl⟩ j hj
      rw [lineMonomials_apply, he]
      refine coeff_toLaurent_of_neg _ ?_
      by_contra hj'
      exact hj ⟨fun _ => not_lt.1 hj', fun h => absurd (Finset.mem_singleton_self _) h⟩
    · intro hg
      have hneg (j : ℤ) (hj : j < 0) : g j = 0 := hg j fun h => by
        have := h.1 (by simp [lineOpen, funext_iff])
        omega
      refine ⟨e.symm (Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
        (g.comapDomain Nat.cast Nat.cast_injective.injOn))), ?_⟩
      rw [lineMonomials_apply, he, AlgEquiv.apply_symm_apply]
      refine Finsupp.ext fun j => ?_
      rcases lt_or_ge j 0 with hj | hj
      · rw [coeff_toLaurent_of_neg _ hj, hneg j hj]
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
        rw [coeff_toLaurent_natCast]
        rfl
  · obtain ⟨e, he⟩ := exists_lineLaurent_eq_invert (hn := hn)
    constructor
    · rintro ⟨f, rfl⟩ j hj
      rw [lineMonomials_apply, he, invert_apply]
      refine coeff_toLaurent_of_neg _ ?_
      by_contra hj'
      exact hj ⟨fun h => absurd (Finset.mem_singleton_self _) h, fun _ => by omega⟩
    · intro hg
      have hpos (j : ℤ) (hj : 0 < j) : g j = 0 := hg j fun h => by
        have := h.2 (by simp [lineOpen, funext_iff])
        omega
      refine ⟨e.symm (Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
        (g.comapDomain (fun n : ℕ => -(n : ℤ))
          (neg_injective.comp Nat.cast_injective).injOn))), ?_⟩
      rw [lineMonomials_apply, he, AlgEquiv.apply_symm_apply]
      refine Finsupp.ext fun j => ?_
      rw [invert_apply]
      rcases lt_or_ge (-j) 0 with hj | hj
      · rw [coeff_toLaurent_of_neg _ hj, hpos j (by omega)]
      · obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le hj
        rw [hn', coeff_toLaurent_natCast, show j = -(n : ℤ) by omega]
        rfl
  · refine ⟨fun _ j hj => absurd ⟨fun h => absurd (Finset.mem_univ _) h,
      fun h => absurd (Finset.mem_univ _) h⟩ hj, fun _ => ?_⟩
    obtain ⟨f, hf⟩ := bijective_lineLaurent_lineOverlap.2 (AddMonoidAlgebra.ofCoeff g)
    exact ⟨f, by rw [lineMonomials_apply, hf]⟩

/-- The monomial of exponent `j` on the overlap has weight `j * (w 0 - w 1)`. -/
theorem mem_piece_of_lineLaurent_eq_T (j : ℤ) {f : chartOverlap hn lineOverlap}
    (hf : lineLaurent hn lineOverlap f = T j) :
    f ∈ (chartDiagram hn d w).piece lineOverlap (j * (w 0 - w 1)) := by
  induction j using Int.induction_on generalizing f with
  | zero =>
    obtain rfl : f = 1 := bijective_lineLaurent_lineOverlap.1 (by rw [hf, map_one, T_zero])
    rw [zero_mul]
    exact one_mem_piece _
  | succ k ih =>
    obtain ⟨g, hg⟩ := bijective_lineLaurent_lineOverlap (hn := hn).2 (T (k : ℤ))
    obtain rfl : f = g * lineCoord hn (mem_lineOverlap 0) := bijective_lineLaurent_lineOverlap.1
      (by rw [hf, map_mul, hg, lineLaurent_lineCoord_zero, T_add])
    rw [add_mul, one_mul]
    exact mul_mem_piece (ih hg) (lineCoord_mem_piece hn d w (mem_lineOverlap 0))
  | pred k ih =>
    obtain ⟨g, hg⟩ := bijective_lineLaurent_lineOverlap (hn := hn).2 (T (-(k : ℤ)))
    obtain rfl : f = g * lineCoord hn (mem_lineOverlap 1) := bijective_lineLaurent_lineOverlap.1
      (by rw [hf, map_mul, hg, lineLaurent_lineCoord_one, sub_eq_add_neg, T_add])
    rw [sub_mul, one_mul, sub_eq_add_neg, neg_sub]
    exact mul_mem_piece (ih hg) (lineCoord_mem_piece hn d w (mem_lineOverlap 1))

/-- The component of weight `k` keeps the monomials of that weight. -/
theorem lineMonomials_coeff (f : chartOverlap hn lineOverlap) (k j : ℤ) :
    lineMonomials hn lineOverlap ((chartCoaction hn d w lineOverlap f).coeff k) j =
      if j * (w 0 - w 1) = k then lineMonomials hn lineOverlap f j else 0 := by
  obtain ⟨g, rfl⟩ := (AlgEquiv.ofBijective (lineLaurent hn lineOverlap)
    bijective_lineLaurent_lineOverlap).symm.surjective f
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, map_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp
  | C_mul_T n a =>
    set x := (AlgEquiv.ofBijective (lineLaurent hn lineOverlap)
      bijective_lineLaurent_lineOverlap).symm (C a * T n) with hx
    have hxL : lineLaurent hn lineOverlap x = C a * T n := by
      rw [hx]
      exact (AlgEquiv.ofBijective (lineLaurent hn lineOverlap)
        bijective_lineLaurent_lineOverlap).apply_symm_apply _
    obtain ⟨y, hy⟩ := bijective_lineLaurent_lineOverlap (hn := hn).2 (T n)
    have hxy : x = a • y := bijective_lineLaurent_lineOverlap.1 (by
      rw [hxL, map_smul, hy, Algebra.smul_def]
      rfl)
    have hxp : x ∈ (chartDiagram hn d w).piece lineOverlap (n * (w 0 - w 1)) :=
      hxy ▸ Submodule.smul_mem _ a (mem_piece_of_lineLaurent_eq_T d w n hy)
    have hρ : chartCoaction hn d w lineOverlap x = C x * T (n * (w 0 - w 1)) :=
      (mem_piece _).1 hxp
    rw [hρ, coeff_C_mul_T]
    have hxj : lineMonomials hn lineOverlap x j = if n = j then a else 0 := by
      rw [lineMonomials_apply, hxL, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
    rw [hxj]
    rcases eq_or_ne n j with rfl | hj
    · rw [if_pos rfl] at hxj ⊢
      split_ifs <;> first | omega | exact hxj | simp
    · rw [if_neg hj] at hxj ⊢
      split_ifs <;> first | omega | exact hxj | simp

/-- **The weights of the monomials.** -/
theorem mem_piece_iff {U : ChartSet 1} {k : ℤ} {f : chartOverlap hn U} :
    f ∈ (chartDiagram hn d w).piece U k ↔
      lineMonomials hn U f ∈ Finsupp.supported ℂ ℂ {j | j * (w 0 - w 1) = k} := by
  have hres : lineMonomials hn U f =
      lineMonomials hn lineOverlap (chartRes hn (le_lineOverlap U) f) := by
    rw [lineMonomials_apply, lineMonomials_apply, lineLaurent_chartRes]
  rw [hres, Finsupp.mem_supported']
  constructor
  · intro hf j hj
    have hρ : chartCoaction hn d w lineOverlap (chartRes hn (le_lineOverlap U) f) =
        C (chartRes hn (le_lineOverlap U) f) * T k :=
      (mem_piece _).1 (res_mem_piece (X := chartDiagram hn d w) (le_lineOverlap U) hf)
    have h := lineMonomials_coeff d w (chartRes hn (le_lineOverlap U) f) k j
    rwa [hρ, coeff_C_mul_T, if_pos rfl,
      if_neg (show ¬j * (w 0 - w 1) = k from hj)] at h
  · intro hf
    have hcoeff : (chartCoaction hn d w U f).coeff k = f := by
      refine injective_lineLaurent U (LaurentPolynomial.ext fun j => ?_)
      rw [← lineLaurent_chartRes (le_lineOverlap U), ← lineLaurent_chartRes (le_lineOverlap U) f]
      have hc : chartCoaction hn d w lineOverlap (chartRes hn (le_lineOverlap U) f) =
          mapCoeff (chartRes hn (le_lineOverlap U)) (chartCoaction hn d w U f) :=
        (chartDiagram hn d w).res_equivariant (le_lineOverlap U) f
      have hk : chartRes hn (le_lineOverlap U) ((chartCoaction hn d w U f).coeff k) =
          (chartCoaction hn d w lineOverlap (chartRes hn (le_lineOverlap U) f)).coeff k := by
        rw [hc]
        exact (coeff_mapCoeff _ _ k).symm
      rw [hk]
      refine (lineMonomials_coeff d w _ k j).trans ?_
      split_ifs with h
      · rfl
      · exact (hf j h).symm
    exact hcoeff ▸ coeff_mem_piece (chartCoaction_spec hn d w U).2 f k

/-- The monomials of weight `k` on an open. -/
theorem map_piece_lineMonomials (U : ChartSet 1) (k : ℤ) :
    ((chartDiagram hn d w).piece U k).map (lineMonomials hn U) =
      Finsupp.supported ℂ ℂ (lineExponents U ∩ {j | j * (w 0 - w 1) = k}) := by
  rw [Finsupp.supported_inter, ← range_lineMonomials (hn := hn)]
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨LinearMap.mem_range_self _ f, (mem_piece_iff d w).1 hf⟩
  · rintro ⟨⟨f, rfl⟩, hf⟩
    exact ⟨f, (mem_piece_iff d w).2 hf, rfl⟩

end CautisKamnitzer

end
