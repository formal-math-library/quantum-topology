/-
The identity of the move exchanging two 4-simplices for four.
-/
import Canon.Lemmas.DouglasReutter.Moves.Cancellation

/-!
# The identity of the (2,4) move

Lemma 4.3.5 of Douglas and Reutter.  The three symbols on the side with four simplices are
exchanged by the (3,3) identity for three symbols, one of which cancels against the negative
symbol of `12345`; only the triangle `135` of the other side survives.

* `DouglasReutter.Moves.HomFamily.exists_hom_eq`: a complete family through a given 1-morphism.
* `DouglasReutter.Moves.sum_tracePairing_homDual_mul`: expansion of a linear function.
* `DouglasReutter.Moves.identityTwoFour_of`: the identity, from the (3,3) identity and the
  cancellation.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

omit [IsAlgClosed k] in
include h in
/-- Every simple 1-morphism is a member of some complete family. -/
theorem HomFamily.exists_hom_eq {A X : B} (t : A ⟶ X) (ht : Simple t) :
    ∃ (R : HomFamily A X) (j : Fin R.card), R.hom j = t := by
  classical
  let _ : Setoid (A ⟶ X) := isIsomorphicSetoid (A ⟶ X)
  have := (h.isFiniteSemisimpleCategory A X).finite_simpleClasses
  let C := {x : Quotient (isIsomorphicSetoid (A ⟶ X)) // Simple x.out}
  let e := Finite.equivFin C
  have hsimple : ∀ {f g : A ⟶ X}, Simple f → IsIsomorphic f g → Simple g := fun hf ⟨i⟩ =>
    Simple.of_iso i.symm
  let c : C := ⟨Quotient.mk _ t, hsimple ht (Setoid.symm (Quotient.mk_out t))⟩
  refine ⟨{ card := Nat.card C
            hom := fun i => if i = e c then t else (e.symm i).1.out
            simple := fun i => by
              split_ifs
              exacts [ht, (e.symm i).2]
            eq_of_iso := fun i j hij => ?_
            exists_iso := fun f hf => ?_ }, e c, if_pos rfl⟩
  · have hval : ∀ i, Quotient.mk (isIsomorphicSetoid (A ⟶ X))
        (if i = e c then t else (e.symm i).1.out) = (e.symm i).1 := fun i => by
      split_ifs with hi
      · rw [hi, Equiv.symm_apply_apply]
      · exact Quotient.out_eq _
    have : (e.symm i).1 = (e.symm j).1 := by
      rw [← hval i, ← hval j]
      exact Quotient.sound hij
    exact e.symm.injective (Subtype.ext this)
  · let d : C := ⟨Quotient.mk _ f, hsimple hf (Setoid.symm (Quotient.mk_out f))⟩
    refine ⟨e d, ?_⟩
    change IsIsomorphic f _
    refine Quotient.exact (s := isIsomorphicSetoid (A ⟶ X)) ?_
    split_ifs with hd
    · exact congrArg Subtype.val (e.injective hd)
    · rw [Equiv.symm_apply_apply, Quotient.out_eq]

/-- A linear function is the sum of its values on the basis, weighted by the pairings with the
dual family. -/
theorem sum_tracePairing_homDual_mul {A X : B} {f g : A ⟶ X} {φ : (f ⟶ g) → k}
    (hφ : IsLinearMap k φ) (a : f ⟶ g) :
    ∑ i, h.tracePairing S g f (homDual h S f g i) a * φ (homBasis h f g i) = φ a := by
  have := h.isPerfPair_tracePairing S g f
  have hcoord : ∀ i, h.tracePairing S g f (homDual h S f g i) a = (homBasis h f g).repr a i :=
    fun i => LinearMap.congr_fun
      ((h.tracePairing S g f).apply_symm_toPerfPair_self ((homBasis h f g).coord i)) a
  conv_rhs => rw [← (homBasis h f g).sum_repr a]
  rw [show φ = hφ.mk' φ from rfl, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hcoord, smul_eq_mul]

section Sums

omit [IsAlgClosed k] in
/-- A combination of linear functions is linear. -/
theorem isLinearMap_sum_mul {V ι : Type*} [AddCommGroup V] [Module k V] [Fintype ι] {c : ι → k}
    {φ : ι → V → k} (hφ : ∀ i, IsLinearMap k (φ i)) : IsLinearMap k fun v => ∑ i, c i * φ i v := by
  constructor
  · intro v w
    simp only [(hφ _).map_add, mul_add, Finset.sum_add_distrib]
  · intro r v
    simp only [(hφ _).map_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm r]

omit [IsAlgClosed k] in
/-- A combination of linear functions is linear, with the weights on the right. -/
theorem isLinearMap_sum_mul' {V ι : Type*} [AddCommGroup V] [Module k V] [Fintype ι] {c : ι → k}
    {φ : ι → V → k} (hφ : ∀ i, IsLinearMap k (φ i)) :
    IsLinearMap k fun v => ∑ i, φ i v * c i := by
  simpa only [mul_comm _ (c _)] using isLinearMap_sum_mul hφ

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

omit [IsAlgClosed k] in
/-- Two weighted sums are exchanged. -/
theorem sum_mul_sum_comm (w : α → k) (v : β → k) (f : α → β → k) :
    ∑ a, w a * ∑ b, v b * f a b = ∑ b, v b * ∑ a, w a * f a b := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    mul_left_comm _ _ _)

omit [IsAlgClosed k] in
/-- A sum is carried inside three others. -/
theorem sum_comm_three (f : α → β → γ → δ → k) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))

omit [IsAlgClosed k] in
/-- Two triples of sums are exchanged. -/
theorem sum_comm_three_three {I₁ I₂ I₃ : Type*} [Fintype I₁] [Fintype I₂] [Fintype I₃]
    (f : I₁ → I₂ → I₃ → β → γ → δ → k) :
    ∑ x, ∑ y, ∑ z, ∑ b, ∑ c, ∑ d, f x y z b c d = ∑ b, ∑ c, ∑ d, ∑ x, ∑ y, ∑ z, f x y z b c d :=
  (Finset.sum_congr rfl fun _ _ =>
    (Finset.sum_congr rfl fun _ _ => sum_comm_three _).trans (sum_comm_three _)).trans
    (sum_comm_three _)

omit [IsAlgClosed k] in
/-- A weighted sum is taken out of three sums and a product. -/
theorem sum_mul_out {I₁ I₂ I₃ : Type*} [Fintype I₁] [Fintype I₂] [Fintype I₃] (w : α → k)
    (X : α → I₁ → I₂ → I₃ → k) (Y : I₁ → I₂ → I₃ → k) :
    ∑ x, ∑ y, ∑ z, (∑ a, w a * X a x y z) * Y x y z =
      ∑ a, w a * ∑ x, ∑ y, ∑ z, X a x y z * Y x y z := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (sum_comm_three _).symm

omit [IsAlgClosed k] in
/-- The sums of the side with four simplices, reordered with the three positive symbols inside. -/
theorem sum_fourSimplices {A C D E : Type*} [Fintype A] [Fintype C] [Fintype D] [Fintype E]
    {I₁ : A → C → Type*} {I₂ : A → D → Type*} {I₃ : A → E → Type*} {I₄ : C → D → Type*}
    {I₅ : C → E → Type*} {I₆ : D → E → Type*} [∀ a c, Fintype (I₁ a c)]
    [∀ a d, Fintype (I₂ a d)] [∀ a e, Fintype (I₃ a e)] [∀ c d, Fintype (I₄ c d)]
    [∀ c e, Fintype (I₅ c e)] [∀ d e, Fintype (I₆ d e)] (wA : A → k) (wC : C → k) (wD : D → k)
    (wE : E → k) (N : ∀ c d e, I₄ c d → I₅ c e → I₆ d e → k)
    (F₁ F₂ F₃ : ∀ a c d e, I₁ a c → I₂ a d → I₃ a e → I₄ c d → I₅ c e → I₆ d e → k) :
    ∑ a, wA a * ∑ c, wC c * ∑ d, wD d * ∑ e, wE e * ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, ∑ i₅, ∑ i₆,
        N c d e i₄ i₅ i₆ * F₁ a c d e i₁ i₂ i₃ i₄ i₅ i₆ * F₂ a c d e i₁ i₂ i₃ i₄ i₅ i₆ *
          F₃ a c d e i₁ i₂ i₃ i₄ i₅ i₆ =
      ∑ c, wC c * ∑ d, wD d * ∑ e, wE e * ∑ i₄, ∑ i₅, ∑ i₆, N c d e i₄ i₅ i₆ *
        ∑ a, wA a * ∑ i₁, ∑ i₂, ∑ i₃, F₁ a c d e i₁ i₂ i₃ i₄ i₅ i₆ *
          F₂ a c d e i₁ i₂ i₃ i₄ i₅ i₆ * F₃ a c d e i₁ i₂ i₃ i₄ i₅ i₆ := by
  refine (sum_mul_sum_comm _ _ _).trans (Finset.sum_congr rfl fun c _ => congrArg _ ?_)
  refine (sum_mul_sum_comm _ _ _).trans (Finset.sum_congr rfl fun d _ => congrArg _ ?_)
  refine (sum_mul_sum_comm _ _ _).trans (Finset.sum_congr rfl fun e _ => congrArg _ ?_)
  simp only [Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun a _ => sum_comm_three_three _).trans (sum_comm_three _)).trans
    ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => by ring

omit [IsAlgClosed k] in
/-- The sums of the cancelling side, with the cancelling contraction inside. -/
theorem sum_threeSimplices {J C D E : Type*} [Fintype J] [Fintype C] [Fintype D] [Fintype E]
    {I₁ I₂ I₃ : J → Type*} {I₄ : C → D → Type*} {I₅ : C → E → Type*} {I₆ : D → E → Type*}
    [∀ j, Fintype (I₁ j)] [∀ j, Fintype (I₂ j)] [∀ j, Fintype (I₃ j)] [∀ c d, Fintype (I₄ c d)]
    [∀ c e, Fintype (I₅ c e)] [∀ d e, Fintype (I₆ d e)] (wJ : J → k) (wC : C → k) (wD : D → k)
    (wE : E → k) (N : ∀ c d e, I₄ c d → I₅ c e → I₆ d e → k)
    (F₁ : ∀ c d e j, I₂ j → I₃ j → I₄ c d → I₅ c e → I₆ d e → k)
    (F₂ : ∀ j, I₁ j → I₃ j → k) (F₃ : ∀ j, I₁ j → I₂ j → k) :
    ∑ c, wC c * ∑ d, wD d * ∑ e, wE e * ∑ i₄, ∑ i₅, ∑ i₆, N c d e i₄ i₅ i₆ *
        ∑ j, wJ j * ∑ i₁, ∑ i₂, ∑ i₃, F₁ c d e j i₂ i₃ i₄ i₅ i₆ * F₂ j i₁ i₃ * F₃ j i₁ i₂ =
      ∑ j, wJ j * ∑ i₁, ∑ i₂, ∑ i₃, (∑ c, wC c * ∑ d, wD d * ∑ e, wE e * ∑ i₄, ∑ i₅, ∑ i₆,
        F₁ c d e j i₂ i₃ i₄ i₅ i₆ * N c d e i₄ i₅ i₆) * (F₂ j i₁ i₃ * F₃ j i₁ i₂) := by
  symm
  refine (Finset.sum_congr rfl fun j _ => congrArg _ (sum_mul_out _ _ _)).trans
    ((sum_mul_sum_comm _ _ _).trans (Finset.sum_congr rfl fun c _ => congrArg _ ?_))
  refine (Finset.sum_congr rfl fun j _ => congrArg _ (sum_mul_out _ _ _)).trans
    ((sum_mul_sum_comm _ _ _).trans (Finset.sum_congr rfl fun d _ => congrArg _ ?_))
  refine (Finset.sum_congr rfl fun j _ => congrArg _ (sum_mul_out _ _ _)).trans
    ((sum_mul_sum_comm _ _ _).trans (Finset.sum_congr rfl fun e _ => congrArg _ ?_))
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun a _ => sum_comm_three_three _).trans (sum_comm_three _)).trans
    ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => by ring

end Sums

/-- **The (2,4) identity** (Lemma 4.3.5) follows from the (3,3) identity and the cancellation. -/
theorem identityTwoFour_of (h33 : IdentityThreeThree h S) (hc : IsCancelling h S) :
    IdentityTwoFour h S := by
  intro o01 o02 o03 o04 o05 o12 o13 o14 o15 o23 o25 o34 o35 o45 s01 s02 s03 s04 s05 s12 s13 s14
    s15 s23 s25 s34 s35 s45 t012 u012 t013 u013 t014 u014 t015 u015 t023 u023 t025 u025 t034 u034
    t035 u035 t045 u045 t123 u123 t125 u125 t134 u134 t135 u135 t145 u145 t235 u235 t345 u345
    a0123 b0125 a0134 a0145 b0235 b0345 a1235 a1345 E24 R024 R124 R234 R245
  obtain ⟨R135, j₀, hj₀⟩ := HomFamily.exists_hom_eq h t135 u135
  subst hj₀
  let G : ∀ j, (assocLeft M t123 (R135.hom j) ⟶ assocRight M t235 t125) →
      (assocLeft M t134 t145 ⟶ assocRight M t345 (R135.hom j)) → k := fun j c1235 c1345 =>
    contraction h S (assocLeft M t013 t035) (assocRight M (R135.hom j) t015) fun a0135 b0135 =>
      posValue h S t013 t134 t345 t014 t034 (R135.hom j) t145 t015 t035 t045 a0134 a0145 c1345
          b0135 b0345 *
        posValue h S t012 t123 t235 t013 t023 t125 (R135.hom j) t015 t025 t035 a0123 a0135 c1235
          b0125 b0235
  let K : ∀ j, (assocRight M t235 t125 ⟶ assocLeft M t123 (R135.hom j)) →
      (assocRight M t345 (R135.hom j) ⟶ assocLeft M t134 t145) → k := fun j b1235 b1345 =>
    longSum h S t123 t134 t145 t125 t235 t345 (R135.hom j) (R135.hom j₀) E24 R124 R234 R245
      b1235 b1345 a1235 a1345
  -- the side with four simplices is the sum over the triangle `135` of the other side
  trans ∑ j, h.dim S (R135.hom j) *
      contraction h S (assocLeft M t123 (R135.hom j)) (assocRight M t235 t125) fun c1235 b1235 =>
      contraction h S (assocLeft M t134 t145) (assocRight M t345 (R135.hom j)) fun c1345 b1345 =>
        K j b1235 b1345 * G j c1235 c1345
  · -- only `t135` itself survives
    rw [Finset.sum_eq_single j₀ ?_ (by simp)]
    · have hne := h.dim_ne_zero S (R135.hom j₀)
      have hK : ∀ b b', h.dim S (R135.hom j₀) * K j₀ b b' =
          h.tracePairing S (assocRight M t235 t125) (assocLeft M t123 (R135.hom j₀)) b a1235 *
            h.tracePairing S (assocRight M t345 (R135.hom j₀)) (assocLeft M t134 t145) b' a1345 :=
        fun b b' => by
          simp only [K]
          rw [(hc s12 s23 s34 s45 s13 s35 s14 s25 s15 t123 u123 t134 u134 t145 u145 t125 u125
            t235 u235 t345 u345 (R135.hom j₀) (R135.simple j₀) E24 R124 R234 R245 b b').1,
            mul_inv_cancel_left₀ hne]
      have h1 : ∀ c1345, IsLinearMap k fun c1235 => G j₀ c1235 c1345 := fun c1345 =>
        isLinearMap_sum_mul fun x => isLinearMap_endUnitEquiv_backTrace h S
          (pentagonPos_isLinearMap₀ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      have h2 : ∀ c1235, IsLinearMap k fun c1345 => G j₀ c1235 c1345 := fun c1235 =>
        isLinearMap_sum_mul' fun x => isLinearMap_endUnitEquiv_backTrace h S
          (pentagonPos_isLinearMap₀ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      change G j₀ a1235 a1345 = _
      simp only [contraction, Finset.mul_sum, ← mul_assoc, hK]
      rw [← sum_tracePairing_homDual_mul h S (h1 a1345) a1235]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sum_tracePairing_homDual_mul h S (h2 _) a1345, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
    · intro j _ hj
      have hK : ∀ b b', K j b b' = 0 := fun b b' =>
        (hc s12 s23 s34 s45 s13 s35 s14 s25 s15 t123 u123 t134 u134 t145 u145 t125 u125
          t235 u235 t345 u345 (R135.hom j) (R135.simple j) E24 R124 R234 R245 b b').2
          (R135.hom j₀) (R135.simple j₀) ⟨fun i => hj (R135.eq_of_iso _ _ ⟨i⟩)⟩ a1235 a1345
      simp only [contraction, hK, zero_mul, Finset.sum_const_zero, mul_zero]
  symm
  -- the three positive symbols inside the sums are exchanged for those of the other side
  refine ((Finset.sum_congr rfl fun i _ => congrArg _ ((sum_fourSimplices (k := k) _ _ _ _ _ _ _
    _).trans ((Finset.sum_congr rfl fun c _ => congrArg _ <| Finset.sum_congr rfl fun d _ =>
      congrArg _ <| Finset.sum_congr rfl fun e _ => congrArg _ <| Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => congrArg _
          (h33 s01 s02 s03 s04 s05 s12 s13 s14 s15 s23 (E24.isSimple i) s25 s34 s35 s45
            t012 u012 t013 u013 t014 u014 t015 u015 t023 u023 t025 u025 t034 u034 t035 u035
            t045 u045 t123 u123 _ ((R124 i).simple c) t125 u125 t134 u134 t145 u145
            _ ((R234 i).simple d) t235 u235 _ ((R245 i).simple e) t345 u345 a0123 b0125 a0134
            a0145 b0235 b0345 _ _ _ R135 (R024 i)).symm).trans
      (sum_threeSimplices (k := k) _ _ _ _ _ _ _ _)))).trans (sum_mul_sum_comm _ _ _)).trans
    (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  refine (sum_mul_out _ _ _).symm.trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => ?_)
  exact (Finset.mul_sum _ _ _).symm

end DouglasReutter.Moves
