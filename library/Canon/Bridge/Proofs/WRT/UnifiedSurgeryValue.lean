/-
Habiro's formula on an admissible link gives the invariants of that link at the roots of unity.
-/
import Canon.Bridge.Proofs.KnotPolynomial.FramedLinkFunction
import Canon.Bridge.Proofs.WRT.CompletedJones
import Canon.Bridge.Proofs.WRT.Values
import Canon.Lemmas.WRT.LinkValue

/-!
# The twisted coloured Jones polynomial of an admissible link

Let `L` be an admissible framed link of the sphere and `K`, with the signs `s`, its zero-framed
copy in space.  A diagram of the twisted link has a cyclotomic expansion with divisible
coefficients, and it is the twist of the coloured Jones function of `K`.  So the coloured Jones
polynomial of `K` with the twist elements as colours has a value in the Habiro ring, and its
evaluation at each root of unity is the value of `L` there.

## Main results

* `Knot.FramedLink.hasExpansion_of_representsFramed`: the expansion of the diagram is that of the
  coloured Jones function.
* `WRT.IsTwistLink.exists_isCompletedJonesValue`: the value and its evaluations.
-/

noncomputable section

open scoped Manifold LaurentPolynomial
open Metric Finset LaurentPolynomial

namespace WRT

/-- The value of a Laurent polynomial at `T = A⁻¹` is that of the inverted polynomial at `A`. -/
theorem eval₂_bracketVariable_inv (f : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹ f =
      Canon.intLaurentToRatFunc (invert f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, invert_T, Canon.QHolonomicity.intLaurentToRatFunc_T, eval₂_T,
      inv_zpow']
    congr 1
    simp

/-- A sum over boxes of a product of functions of the components does not depend on the
numbering. -/
theorem sum_piFinset_comp_equiv {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [AddCommMonoid R] (κ : α ≃ β) (s : Finset ℕ) (F : (β → ℕ) → R) :
    ∑ p ∈ Fintype.piFinset (fun _ : α => s), F (p ∘ κ.symm) =
      ∑ q ∈ Fintype.piFinset (fun _ : β => s), F q :=
  Finset.sum_nbij' (fun p => p ∘ κ.symm) (fun q => q ∘ κ)
    (fun p hp => by simp only [Fintype.mem_piFinset] at hp ⊢; exact fun y => hp _)
    (fun q hq => by simp only [Fintype.mem_piFinset] at hq ⊢; exact fun x => hq _)
    (fun p _ => by funext x; simp) (fun q _ => by funext y; simp) fun p _ => rfl

end WRT

namespace Knot.FramedLink

open Canon Canon.Skein.SpaceBracket

variable {m : ℕ}

/-- On one link with the framings `0` and `± 1`, a cyclotomic expansion of a diagram of the
second, its components matched by brackets, is one of the coloured Jones function of the first. -/
theorem hasExpansion_of_representsFramed
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (h0 : ∀ i, K.toPeriodOneFramed.framingNumber i = 0)
    {g : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ i, IsFraming (K.toLink.toPeriodOne.curve i) (g i)) {w : Fin m → ℤˣ}
    (hgn : ∀ i, (⟨K.toLink.toPeriodOne, g, hg⟩ : SpatialFramedLink).framingNumber i = (w i : ℤ))
    {D : LinkDiagram} (κ : D.Component ≃ Fin m) (hs : ∀ x, D.selfWrithe x = (w (κ x) : ℤ))
    (hbr : ∀ c : Fin m → ℤ, D.coloredBracket (c ∘ κ) =
      threadValue (isUnit_T (R := ℤ) 1).unit
        (⟨K.toLink.toPeriodOne, g, hg⟩ : SpatialFramedLink).toFramedLink
        (fun i : Fin m => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i)))
    {c : (D.Component → ℕ) → ℤ[T;T⁻¹]}
    (hc : ∀ N, D.HasCyclotomicExpansion (fun x => w (κ x)) N c) :
    WRT.HasExpansion K fun p => c (p ∘ κ) := by
  classical
  intro N n hn
  rw [WRT.classValue, WRT.eval₂_bracketVariable_inv, WRT.quantumVariableEval, RingHom.comp_apply]
  congr 1
  set S : ℤ[T;T⁻¹] := ∑ p ∈ Fintype.piFinset fun _ : Fin m => range N,
    c (p ∘ κ) * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i) with hS
  have hsum : ∑ p ∈ Fintype.piFinset fun _ : D.Component => range N,
      c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n (κ x)) = S := by
    rw [hS, ← WRT.sum_piFinset_comp_equiv κ]
    refine sum_congr rfl fun p _ => ?_
    congr 1
    · congr 1; funext x; simp
    · exact Fintype.prod_equiv κ _ _ fun x => by simp
  have hD := hc N (fun x => n (κ x)) fun x => hn _
  rw [hsum, LinkDiagram.framedColoredJones, K.invert_linkFunction_eq_threadValue n] at *
  have hcast : (fun x => (((n (κ x) + 1 : ℕ) : ℤ)) - 1) = (fun i : Fin m => (n i : ℤ)) ∘ κ :=
    funext fun x => by simp
  rw [hcast, hbr] at hD
  replace hD := (congrArg (_ * ·) (threadValue_colour_of_framing K.toLink.toPeriodOne
    K.toPeriodOneFramed.isFraming hg (fun i : Fin m => (n i : ℤ)))).symm.trans hD
  rw [← mul_assoc] at hD
  refine (isUnit_T (∑ i, (w i : ℤ) * ((n i : ℤ) * (n i + 2)))).mul_left_cancel ?_
  rw [κ.sum_comp (fun i : Fin m => (w i : ℤ) * ((n i : ℤ) * (n i + 2)))] at hD
  rw [← hD, ← mul_assoc]
  congr 1
  have hT : ∀ (f : Fin m → ℤ) (t : Finset (Fin m)),
      (T (∑ i ∈ t, f i) : ℤ[T;T⁻¹]) = ∏ i ∈ t, T (f i) := fun f t => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [sum_cons, prod_cons, T_add, ih]
  rw [hT, map_prod, map_prod, ← prod_mul_distrib]
  refine Eq.trans ?_ (congrArg (· * _) (Fintype.prod_equiv κ _ (fun i : Fin m =>
    (C (((n i : ℤ) * ((w i : ℤ) + 1)).negOnePow : ℤ) : ℤ[T;T⁻¹])) fun x => ?_).symm)
  swap
  · rw [hs]
    push_cast
    ring_nf
  refine Eq.trans (prod_congr rfl fun i _ => ?_)
    (prod_mul_distrib (s := (univ : Finset (Fin m))))
  erw [h0 i, hgn i]
  rw [zero_add, mul_one, sub_zero, mul_zpow, ← zpow_mul, ← zpow_mul, Units.val_mul, T_unit_zpow]
  rw [show (((-1 : ℤ[T;T⁻¹]ˣ) ^ ((n i : ℤ) * (w i : ℤ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C ((((n i : ℤ) * (w i : ℤ)).negOnePow : ℤ)) by
    rw [Int.negOnePow_def]
    have h2 : Units.map ((C : ℤ →+* ℤ[T;T⁻¹]) : ℤ →* ℤ[T;T⁻¹]) (-1) = -1 := Units.ext (by simp)
    rw [← h2, ← map_zpow, Units.coe_map]
    rfl, ← mul_assoc (C _) (C _), ← map_mul, ← Units.val_mul, ← Int.negOnePow_add, mul_comm (T _)]
  congr 1
  · congr 2
    rw [Int.negOnePow_eq_iff]
    exact ⟨-((n i : ℤ) * (w i : ℤ)), by ring⟩
  · congr 1
    ring

end Knot.FramedLink

namespace WRT

open Canon

variable {m : ℕ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} {s : Fin m → ℤˣ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The zero-framed copy of an admissible link has a coloured Jones polynomial with the twist
elements as colours, and its evaluations are the values of the link at the roots of unity. -/
theorem IsTwistLink.exists_isCompletedJonesValue (h : IsTwistLink K s L)
    (hL : DehnSurgery.IsAdmissible L) :
    ∃ J : HabiroRingB,
      IsCompletedJonesValue K
        (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
          not_isOfFinOrder_bracketVariable_sq (s i)) J ∧
      ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
        IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
          ∀ t : ℂ, IsLinkValue (orderOf ζ) A L t ↔ t = HabiroRingB.eval ζ hζ J := by
  classical
  obtain ⟨hiso, hself, hfr⟩ := h
  have h0 : ∀ i, K.toPeriodOneFramed.framingNumber i = 0 := fun i =>
    (K.component i).isSelfLinkingNumber_iff_framingNumber.1 (hself i)
  obtain ⟨g, hg, hgn⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.toLink.toPeriodOne L.framing
  set G : SpatialFramedLink := ⟨K.toLink.toPeriodOne, g, hg⟩ with hG
  let w : Fin m → ℤˣ := fun i => -(s i)
  have hw : ∀ i, G.framingNumber i = (w i : ℤ) := fun i =>
    (hgn i).trans ((hfr i).trans (Units.val_neg (s i)).symm)
  have hmat : G.linkingMatrix = Matrix.diagonal fun i : Fin m => (w i : ℤ) := by
    ext (i : Fin m) (j : Fin m)
    rcases eq_or_ne i j with rfl | hij
    · exact ((dif_pos rfl).trans (hw i)).trans
        (Matrix.diagonal_apply_eq (fun i : Fin m => (w i : ℤ)) i).symm
    · refine ((dif_neg hij).trans ?_).trans
        (Matrix.diagonal_apply_ne (fun i : Fin m => (w i : ℤ)) hij).symm
      rw [← Knot.Link.sphereLinkingNumber_toSphere_eq_toPeriodOne K.toLink hij,
        ← hiso.sphereLinkingNumber_eq]
      exact hL.1 i j hij
  obtain ⟨D, hD⟩ := G.exists_representsFramed
  obtain ⟨κ, hlk, hbr⟩ : ∃ κ : D.Component ≃ Fin m,
      (∀ x y, D.doubledLinkingMatrix x y =
        2 * (Matrix.diagonal fun i : Fin m => (w i : ℤ)) (κ x) (κ y)) ∧
      ∀ d : Fin m → ℤ, Canon.Skein.SpaceBracket.evalAt (isUnit_T (R := ℤ) 1).unit
        (D.coloredBracket (d ∘ κ)) = Canon.Skein.SpaceBracket.threadValue
          (isUnit_T (R := ℤ) 1).unit G.toFramedLink
          (fun i : Fin m => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (d i)) := by
    obtain ⟨κ, hlk, hbr⟩ := hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
    exact ⟨κ, fun x y => (hlk x y).trans (by rw [hmat]; rfl), hbr⟩
  have hu : D.doubledLinkingMatrix = Matrix.diagonal fun x => 2 * (w (κ x) : ℤ) :=
    Matrix.ext fun x y => by
      rw [hlk]
      simp [Matrix.diagonal_apply, κ.injective.eq_iff]
  have hsw : ∀ x, D.selfWrithe x = (w (κ x) : ℤ) := fun x => by
    have := (D.doubledLinkingMatrix_self x).symm.trans (congrFun₂ hu x x)
    rw [Matrix.diagonal_apply_eq] at this
    omega
  obtain ⟨c, hc, hdiv, hpar⟩ := G.exists_cyclotomicExpansion_of_diagonal w hmat hD hu
  obtain ⟨g', hg', hval⟩ := LinkDiagram.exists_habiroRing_series hu hc hdiv hpar
  have hexp := K.hasExpansion_of_representsFramed h0 hg hw κ hsw
    (fun d => (Canon.evalAt_variable _).symm.trans (hbr d)) hc
  have hsup : ∀ p : Fin m → ℕ, univ.sup (p ∘ κ) = univ.sup p := fun p =>
    le_antisymm (Finset.sup_le fun x _ => Finset.le_sup (f := p) (mem_univ (κ x)))
      (Finset.sup_le fun i _ => by
        simpa using Finset.le_sup (f := p ∘ κ) (mem_univ (κ.symm i)))
  have hcompl := isCompletedJonesValue_series (K := K) (g := fun p => g' (p ∘ κ)) (s := s) hexp
    fun p => by
      have := hg' (p ∘ κ)
      rw [hsup] at this
      rw [this]
      congr 1
      exact Fintype.prod_equiv κ _ _ fun x => by simp [w]
  refine ⟨_, hcompl, fun ζ hζ A hA hprim t => ?_⟩
  set r := orderOf ζ with hr
  have hr1 : 1 ≤ r := orderOf_pos_iff.2 hζ
  have hA4 : ((-A : ℂˣ) : ℂ) ^ 4 = ζ := by rw [Units.val_neg, ← hA]; ring
  have hprim' : IsPrimitiveRoot ((-A : ℂˣ) : ℂ) (4 * r) := by
    simpa [← mul_assoc] using Canon.LinkDiagram.isPrimitiveRoot_neg hprim (by omega : 0 < r)
  have hζ' : IsOfFinOrder (((-A : ℂˣ) : ℂ) ^ 4) := by rwa [hA4]
  have hv := hval r (-A) hr1 hprim' hζ'
  have hseries : HabiroRing.series (fun k => ∑ p ∈ (Fintype.piFinset fun _ : Fin m =>
        range (k + 1)).filter (fun p => univ.sup p = k), HabiroRing.mapLaurent (g' (p ∘ κ))) =
      HabiroRing.series fun k => ∑ p ∈ (Fintype.piFinset fun _ : D.Component =>
        range (k + 1)).filter (fun p => univ.sup p = k), HabiroRing.mapLaurent (g' p) := by
    congr 1
    funext k
    rw [sum_filter, sum_filter, ← sum_piFinset_comp_equiv κ]
    refine sum_congr rfl fun p _ => ?_
    rw [← hsup]
    simp [Function.comp_assoc]
  rw [HabiroRingB.eval_toOther_symm, hseries]
  have hv' : HabiroRing.eval ζ hζ (HabiroRing.series fun k => ∑ p ∈ (Fintype.piFinset
      fun _ : D.Component => range (k + 1)).filter (fun p => univ.sup p = k),
        HabiroRing.mapLaurent (g' p)) = D.wrtValue r (-A) := by
    have key : ∀ (x y : ℂ) (hx : IsOfFinOrder x) (hy : IsOfFinOrder y), x = y → ∀ u,
        HabiroRing.eval x hx (u : HabiroRing ℤ) = HabiroRing.eval y hy u := by
      rintro x y hx hy rfl u; rfl
    exact (key _ _ hζ hζ' hA4.symm _).trans hv.symm
  rw [hv']
  rcases eq_or_lt_of_le hr1 with h1 | h2
  · rw [← h1, isLinkValue_one_iff, LinkDiagram.wrtValue, if_pos rfl]
  · have hiso' : L.toLink.IsotopicB
        (Knot.Link.ofPeriodOne G.toLink (Equiv.refl (Fin m))).toSphere :=
      (Knot.Link.ofPeriodOne_toPeriodOne K.toLink).symm ▸ hiso
    have hiff := (isLinkSum_and_isLinkValue_iff (L := L) (F := G) (e := Equiv.refl (Fin m))
      (-A) h2 hiso' hgn hD).2 t
    rwa [neg_neg] at hiff

end WRT

end
