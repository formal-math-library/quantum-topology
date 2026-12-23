import Canon.Lemmas.Kontsevich.Bracketed.Examples
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkIntegralLog
import Canon.Lemmas.Kontsevich.Bracketed.TwistIntegral
import Canon.Lemmas.Tangle.LongitudeWordExamples
import Canon.FurtherNotions.BracketedIntegral
import Canon.FiniteTypeFoundations.QTangleIntegral.Integral.Sanity
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents.Sanity
import Canon.Lemmas.FurtherNotions.QTangleProducts
import Canon.Lemmas.FurtherNotions.QTanglePieces

/-!
# Tests for the Kontsevich integral of q-tangles from a Drinfeld associator

`FurtherNotions.qTangleIntegral` is the functor that the elementary q-tangles determine:

* It depends on the isotopy class only. Vertical strands have no chord, one q-tangle above another
  has the composite of their integrals, and one beside another has their product.
* A crossing has the exponential of half a chord, with its sign. A maximum has no chord; a minimum
  and the round circle have `ν`. Vertical strands with the brackets `u (v w)` above and `(u v) w`
  below have the associator, spread over the strands of `u`, `v` and `w`.
* Up to powers of `ν` on the arcs that begin and end on the same side it is the functor of Le and
  Murakami.

`Kontsevich.bracketedIntegral` is this functor on string links:

* The integral depends on the isotopy class of the string link only, it takes products of string
  links to products, and it is group-like: the exponential of exactly one series of connected
  diagrams.
* It begins with the chords, with the linking numbers and half the framing numbers as coefficients.
* The trivial string link has the integral `1`, and the full twist of two strands has the
  exponential of a chord, with the sign of the crossings.
* For framed string links with brackets on their ends it is the integral whose logarithm is
  `Kontsevich.stringLinkIntegralLog`.
* For string links in Morse position its logarithm carries the same information, modulo diagrams
  with a cycle, as that of the integral over the chords, `Kontsevich.stringLinkIntegral`.
-/

noncomputable section

namespace Supplements.BracketedIntegralSanity

open FiniteTypeFoundations Jacobi Kontsevich StrandChord TangleB FurtherNotions
open FiniteTypeFoundations.QTangleDecomposition FurtherNotions.BracketedIntegral
open StrandChord.CompletedChordAlgebra (pull glue rMatrix halfChord)
open GradedCompletion (component)

variable {K : Type*} [Field K] [Algebra ℚ K]
  {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
  (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)

/-! ### The functor on q-tangles -/

section functor

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] {a₁ c₁ a₂ c₂ a c : ℕ} {P : FramedParenthesizedTangleB a₁ c₁}
  {Q : FramedParenthesizedTangleB a₂ c₂} {L L' : FramedParenthesizedTangleB a c}

omit [Fintype X] [DecidableEq X] in
/-- A q-tangle has a diagram with its brackets. -/
private theorem exists_diagram (e : X ≃ Fin a ⊕ Fin c) (L : FramedParenthesizedTangleB a c) :
    ∃ D : QTangleDecomposition X, D.Presents e L.toFramedTangleB ∧
      Level.unsigned D.top = Level.unsigned L.topParen ∧
        Level.unsigned D.bottom = Level.unsigned L.botParen := by
  have hlen {w : NonAssocWord Bool} {l : List Bool} (h : Level.signList w = l) :
      (Level.unsigned w).length = l.length :=
    (length_signList w).symm.trans (congrArg _ h)
  exact exists_presents_unsigned e L.toFramedTangleB (hlen L.toList_topParen)
    (hlen L.toList_botParen)

/-- **Isotopy invariance**, also when the end points slide along their lines. -/
theorem qTangleIntegral_eq_of_freeEndIsotopic
    (h : L.toFramedTangleB.FreeEndIsotopic L'.toFramedTangleB) (ht : L'.topParen = L.topParen)
    (hb : L'.botParen = L.botParen) (e : X ≃ Fin a ⊕ Fin c) :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) (z : CompletedChordAlgebra K X),
      qTangleIntegral hφ e L = completedChordsToJacobi K _ z ∧
        qTangleIntegral hφ (e.trans (Equiv.sumCongr σ τ)) L' = completedChordsToJacobi K _ z := by
  obtain ⟨D, hD, htD, hbD⟩ := exists_diagram e L
  obtain ⟨T, T₁, hbb, hT, hR, F, hF, ⟨φ₀, ψ₀, h0⟩, φ₁, ψ₁, h1⟩ := id hD
  obtain ⟨σ, τ, T₂, hR', hF'⟩ := exists_numbered_of_freeEndIsotopic
    (FramedTangleB.FreeEndIsotopic.trans
      ⟨T₁, hR, F, hF, ⟨1, 1, φ₀, ψ₀, h0⟩, ⟨1, 1, φ₁, ψ₁, h1⟩⟩ h)
  exact ⟨σ.symm, τ.symm, _, qTangleIntegral_eq hφ hD htD hbD, qTangleIntegral_eq hφ
    ⟨_, T₂, isBlackboard_renumbered hbb, hT.renumbered σ τ, hR', hF'⟩
    (htD.trans (congrArg _ ht.symm)) (hbD.trans (congrArg _ hb.symm))⟩

/-- If `L` consists of `P` above `Q`, its arc `i` runs through the components `l` of `P` and `Q`, in
this order: they make it up, it begins in the first one, and each meets the next. -/
def RunsThrough (L : FramedTangleB a c) (P : FramedTangleB a₁ c₁) (Q : FramedTangleB a₂ c₂)
    (e₁ : Y ≃ Fin a₁ ⊕ Fin c₁) (e₂ : Z ≃ Fin a₂ ⊕ Fin c₂) (i : Fin a) (l : List (Y ⊕ Z)) : Prop :=
  L.toTangleB.component (.inl i) = ⋃ t ∈ l, stackPiece P Q e₁ e₂ t ∧
    (∃ t ∈ l.head?, L.arc i 0 ∈ stackPiece P Q e₁ e₂ t) ∧
      l.IsChain fun t t' => (stackPiece P Q e₁ e₂ t ∩ stackPiece P Q e₁ e₂ t').Nonempty

/-- The series `z` on the components named by `e` is made of the series `x` and `y` on those named
by `e₁` and `e₂`: of their diagrams beside each other, on the components joined along `p`. -/
def IsJoined (e₁ : Y ≃ Fin a₁ ⊕ Fin c₁) (e₂ : Z ≃ Fin a₂ ⊕ Fin c₂) (e : X ≃ Fin a ⊕ Fin c)
    (p : X → List (Y ⊕ Z))
    (x : GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun y => (e₁ y).isRight)))
    (y : GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun z => (e₂ z).isRight)))
    (z : GradedCompletion.space (TangleSpace.degreePart K (skeletonKinds fun x => (e x).isRight))) :
    Prop :=
  ∃ hp : IsJoining (skeletonKinds (Sum.elim (fun y => (e₁ y).isRight) fun z => (e₂ z).isRight))
      (skeletonKinds fun x => (e x).isRight) p,
    ∀ d, z.1 d = joinSpace K hp (∑ q ∈ Finset.HasAntidiagonal.antidiagonal d,
      besideClosed _ _ (x.1 q.1) (y.1 q.2))

/-- **Composition.** The integral of the q-tangle `L` that consists of `P` above `Q` is the
composite of their integrals: the diagrams of `P` and `Q` on the components of `L`, each of which
runs through components of `P` and `Q`. -/
theorem qTangleIntegral_of_isProduct
    (h : P.toFramedTangleB.IsProduct Q.toFramedTangleB L.toFramedTangleB)
    (ht : L.topParen = P.topParen) (hm : P.botParen = Q.topParen) (hb : L.botParen = Q.botParen)
    (e₁ : Y ≃ Fin a₁ ⊕ Fin c₁) (e₂ : Z ≃ Fin a₂ ⊕ Fin c₂) (e : X ≃ Fin a ⊕ Fin c) :
    ∃ p : X → List (Y ⊕ Z),
      (∀ x i, e x = .inl i →
        RunsThrough L.toFramedTangleB P.toFramedTangleB Q.toFramedTangleB e₁ e₂ i (p x)) ∧
      IsJoined e₁ e₂ e p (qTangleIntegral hφ e₁ P) (qTangleIntegral hφ e₂ Q)
        (qTangleIntegral hφ e L) := by
  obtain ⟨D₁, hD₁, ht₁, hb₁⟩ := exists_diagram e₁ P
  obtain ⟨D₂, hD₂, ht₂, hb₂⟩ := exists_diagram e₂ Q
  have hm' : D₁.bottom = D₂.top := word_ext (hb₁.trans ((congrArg _ hm).trans ht₂.symm))
    (List.map_injective_iff.2 Bool.not_injective
      (hD₁.boundarySigns_eq.2.trans (h.1.botWord_eq_topWord.trans hD₂.boundarySigns_eq.1.symm)))
  obtain ⟨D, p, hD, hp⟩ := exists_presents_isLinkedStack h hD₁ hD₂ hm' e
  have hc₁ : D₁.closed = fun x => (e₁ x).isRight := funext (let ⟨_, _, _, hT, _⟩ := hD₁; hT.1)
  have hc₂ : D₂.closed = fun x => (e₂ x).isRight := funext (let ⟨_, _, _, hT, _⟩ := hD₂; hT.1)
  have hc : D.closed = fun x => (e x).isRight := funext (let ⟨_, _, _, hT, _⟩ := hD; hT.1)
  have hrun (x : X) (i : Fin a) (hi : e x = .inl i) :
      RunsThrough L.toFramedTangleB P.toFramedTangleB Q.toFramedTangleB e₁ e₂ i (p x) := by
    obtain ⟨κ, hκ, hκp⟩ := exists_component_eq_of_isLinkedStack h.1 hD₁ hD₂ hD hp
    refine ⟨?_, ⟨_, List.head_mem_head? (hp.linkage.ne_nil x),
      endPoint_mem_stackPiece h.1 hD₁ hD₂ hD hp hi⟩,
      isChain_inter_nonempty_of_isLinkedStack h.1 hD₁ hD₂ hp x⟩
    rw [← hκp, hκ x ((congrFun hc x).trans (by rw [hi]; rfl)), hi]
  rw [qTangleIntegral_eq hφ hD₁ ht₁ hb₁, qTangleIntegral_eq hφ hD₂ ht₂ hb₂,
    qTangleIntegral_eq hφ hD ((congrArg _ hp.top).trans (ht₁.trans (congrArg _ ht.symm)))
      ((congrArg _ hp.bottom).trans (hb₂.trans (congrArg _ hb.symm)))]
  obtain ⟨levels, top, bottom, joins, closed, _, _, _, _, _, _⟩ := D
  obtain ⟨levels₁, top₁, bottom₁, joins₁, closed₁, _, _, _, _, _, _⟩ := D₁
  obtain ⟨levels₂, top₂, bottom₂, joins₂, closed₂, _, _, _, _, _, _⟩ := D₂
  obtain rfl : closed = _ := hc
  obtain rfl : closed₁ = _ := hc₁
  obtain rfl : closed₂ = _ := hc₂
  exact ⟨p, hrun, hp.joining, fun d => hp.toIsStack.integral_eq d⟩

/-- If `L` consists of `P` on the left of `Q`, its components have the names of those of `P` and
`Q`. -/
def KeepsNames (L : FramedTangleB a c) (P : FramedTangleB a₁ c₁) (Q : FramedTangleB a₂ c₂)
    (e₁ : Y ≃ Fin a₁ ⊕ Fin c₁) (e₂ : Z ≃ Fin a₂ ⊕ Fin c₂) (e : Y ⊕ Z ≃ Fin a ⊕ Fin c) : Prop :=
  (∀ y, L.toTangleB.component (e (.inl y)) = P.toTangleB.component (e₁ y)) ∧
    ∀ z, L.toTangleB.component (e (.inr z)) =
      (· + (P.width, 0, 0)) '' Q.toTangleB.component (e₂ z)

/-- **Tensor products.** The integral of the q-tangle `L` that consists of `P` on the left of `Q`
consists of the diagrams of `P` beside those of `Q`. -/
theorem qTangleIntegral_of_isTensor
    (h : P.toFramedTangleB.IsTensor Q.toFramedTangleB L.toFramedTangleB)
    (ht : L.topParen = P.topParen * Q.topParen) (hb : L.botParen = P.botParen * Q.botParen)
    (e₁ : Y ≃ Fin a₁ ⊕ Fin c₁) (e₂ : Z ≃ Fin a₂ ⊕ Fin c₂) {e : Y ⊕ Z ≃ Fin a ⊕ Fin c}
    (he : KeepsNames L.toFramedTangleB P.toFramedTangleB Q.toFramedTangleB e₁ e₂ e) :
    IsJoined e₁ e₂ e (fun x => [x]) (qTangleIntegral hφ e₁ P) (qTangleIntegral hφ e₂ Q)
      (qTangleIntegral hφ e L) := by
  obtain ⟨D₁, hD₁, ht₁, hb₁⟩ := exists_diagram e₁ P
  obtain ⟨D₂, hD₂, ht₂, hb₂⟩ := exists_diagram e₂ Q
  obtain ⟨D, hp⟩ := exists_isBeside D₁ D₂
  have hD := presents_of_isTensor h hD₁ hD₂ hp he.1 he.2
  have hc₁ : D₁.closed = fun x => (e₁ x).isRight := funext (let ⟨_, _, _, hT, _⟩ := hD₁; hT.1)
  have hc₂ : D₂.closed = fun x => (e₂ x).isRight := funext (let ⟨_, _, _, hT, _⟩ := hD₂; hT.1)
  have hc : D.closed = fun x => (e x).isRight := funext (let ⟨_, _, _, hT, _⟩ := hD; hT.1)
  unfold IsJoined
  rw [qTangleIntegral_eq hφ hD₁ ht₁ hb₁, qTangleIntegral_eq hφ hD₂ ht₂ hb₂,
    qTangleIntegral_eq hφ hD
      (by rw [hp.top, ht, Level.unsigned_mul, Level.unsigned_mul, ht₁, ht₂])
      (by rw [hp.bottom, hb, Level.unsigned_mul, Level.unsigned_mul, hb₁, hb₂]), ← hc]
  have hj : IsJoining (skeletonKinds D.closed) (skeletonKinds D.closed) fun x => [x] :=
    (IsMatching.refl D).isJoining
  have key := fun d => hp.twisted_eq (Φ := associatorOfSeries K φ) (a := 1) (b := 1) d
  rw [show Sum.elim (1 : Y → CompletedChordAlgebra K (Fin 1)) 1 = 1 from Sum.elim_const_const 1,
    singles_one, one_mul, twisted_one, twisted_one] at key
  have hcl := hp.closed
  generalize D.closed = κ at hj hcl ⊢
  obtain ⟨levels₁, top₁, bottom₁, joins₁, closed₁, _, _, _, _, _, _⟩ := D₁
  obtain ⟨levels₂, top₂, bottom₂, joins₂, closed₂, _, _, _, _, _, _⟩ := D₂
  obtain rfl : closed₁ = _ := hc₁
  obtain rfl : closed₂ = _ := hc₂
  subst hcl
  exact ⟨hj, fun d => (key d).trans (TangleSpace.join_refl K hj _).symm⟩

/-- **The functor of Le and Murakami.** The integral is their normalised value, with a power of `ν`
summed onto every component: `ν` on an arc with both ends on the top line, the inverse of `ν` on one
with both ends on the bottom line, and nothing on the others. -/
theorem qTangleIntegral_eq_summed_normalizedValue {e : X ≃ Fin a ⊕ Fin c}
    {D : QTangleDecomposition X} (hD : D.Presents e L.toFramedTangleB)
    (ht : Level.unsigned D.top = Level.unsigned L.topParen)
    (hb : Level.unsigned D.bottom = Level.unsigned L.botParen) :
    ∃ (ν : (CompletedChordAlgebra K (Fin 1))ˣ) (w : CompletedChordAlgebra K X),
      ν.1 = nu (associatorOfSeries K φ) ∧
      completedChordsToJacobi K D.closed w = D.normalizedValue (associatorOfSeries K φ) ∧
      qTangleIntegral hφ e L = completedChordsToJacobi K _
        ((Finset.univ.toList.map fun x =>
          onComponent x (ν ^ QTangleIntegralSanity.endsExponent D x).1).prod * w) := by
  have hc : D.closed = fun x => (e x).isRight := funext (let ⟨_, _, _, hT, _⟩ := hD; hT.1)
  obtain ⟨ν, w, hν, hw, h⟩ := QTangleIntegralSanity.integral_eq_summed_normalizedValue D
    (associatorOfSeries K φ) (isGroupLike_associatorOfSeries hφ.groupLike).1
  refine ⟨ν, w, hν, hw, (qTangleIntegral_eq hφ hD ht hb).trans ?_⟩
  rw [← hc]
  exact h

end functor

/-! ### The elementary q-tangles -/

/-- A diagram in which the arcs have the ends of those of the blackboard framed tangle `S`, in the
same order, presents `S`. -/
private theorem presents_of_isMorseWord {X : Type} {a : ℕ} {S : FramedTangleB a 0}
    (hS : S.IsBlackboard) (D : QTangleDecomposition X) (e : X ≃ Fin a ⊕ Fin 0)
    (hW : S.toTangleB.IsMorseWord D.slabWord) (ht : boundarySigns D.top = S.topWord)
    (hc : ∀ x, D.closed x = false)
    (he : ∀ π : X ≃ X, (∀ x i, e x = Sum.inl i →
      ((D.entryPlace (π x)).1 = true ↔ S.toTangleB.IsTopEnd (i, false)) ∧
        (D.entryPlace (π x)).2 = endRank S.toTangleB (i, false)) → ∀ x, π x = x) :
    D.Presents e S := by
  obtain ⟨z, hC⟩ := DrawnTangle.exists_isCut_of_levels D.joins hW ht
  obtain ⟨E, hl, ht', hb, hdr⟩ := hC.exists_draws e
  have hP : E.Presents e S := presents_of_isBlackboard hS hdr
  have hcE : E.closed = D.closed := funext fun x => by
    rw [hdr.1, hc]
    rcases e x with i | j
    · rfl
    · exact j.elim0
  obtain ⟨π, hπ, hw⟩ := D.exists_equiv_of_levels_eq E hl.symm ht'.symm
  have hπ1 : ∀ x, π x = x := he π fun x i hi => by
    obtain ⟨h1, h2⟩ := hP.entryPlace_eq hi
    rw [hπ.entry x (by rw [hcE, hc])]
    exact ⟨h1, h2⟩
  have hwalk : E.walk = D.walk := funext fun x => by rw [← hw, hπ1]
  suffices E = D from this ▸ hP
  obtain ⟨l, t, b, _, c, w, _, _, _, _, _, _⟩ := E
  obtain ⟨l', t', b', _, c', w', _, _, _, _, _, _⟩ := D
  obtain rfl : l = l' := hl
  obtain rfl : t = t' := ht'
  obtain rfl : b = b' := hb
  obtain rfl : c = c' := hcE
  obtain rfl : w = w' := hwalk
  rfl

/-- The maximum with the word `(+-)` at the bottom, as a q-tangle. -/
def capTangle : FramedParenthesizedTangleB 1 0 :=
  ⟨.cap false, 1, .of true * .of false, (cap_topWord false).symm, (cap_botWord false).symm⟩

/-- The minimum with the word `(+-)` at the top, as a q-tangle. -/
def cupTangle : FramedParenthesizedTangleB 1 0 :=
  ⟨.cup true, .of true * .of false, 1, (cup_topWord true).symm, (cup_botWord true).symm⟩

/-- The crossing of two falling strands, as a q-tangle with the word `(++)` at both ends. -/
def crossingTangle (pos : Bool) : FramedParenthesizedTangleB 2 0 :=
  ⟨.crossing pos false false, .of true * .of true, .of true * .of true,
    (crossing_topWord pos false false).symm, (crossing_botWord pos false false).symm⟩

/-- **Extrema.** A maximum has no chord, and a minimum has the series `ν`. -/
theorem qTangleIntegral_extrema :
    qTangleIntegral hφ (Equiv.sumEmpty (Fin 1) (Fin 0)).symm capTangle =
        completedChordsToJacobi K _ 1 ∧
      qTangleIntegral hφ (Equiv.sumEmpty (Fin 1) (Fin 0)).symm cupTangle =
        completedChordsToJacobi K _ (nu (associatorOfSeries K φ)) := by
  obtain ⟨h1, h2⟩ := QTangleIntegralSanity.integral_extrema (associatorOfSeries K φ)
  have hcap : QTangleExamples.capArc.Presents (Equiv.sumEmpty (Fin 1) (Fin 0)).symm (.cap false) :=
    presents_of_isMorseWord ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ _ _ (isMorseWord_cap false)
      (cap_topWord false).symm (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  have hcup : QTangleExamples.cupArc.Presents (Equiv.sumEmpty (Fin 1) (Fin 0)).symm (.cup true) :=
    presents_of_isMorseWord ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ _ _ (isMorseWord_cup true)
      (cup_topWord true).symm (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  exact ⟨(qTangleIntegral_eq hφ (L := capTangle) hcap rfl rfl).trans h1,
    (qTangleIntegral_eq hφ (L := cupTangle) hcup rfl rfl).trans h2⟩

/-- The round circle without twists, as a q-tangle. -/
def circleTangle : FramedParenthesizedTangleB 0 1 :=
  ⟨.twistedRing 0, 1, 1, (faceWord_of_no_arcs _ true).symm, (faceWord_of_no_arcs _ false).symm⟩

/-- **The round circle** has the series `ν`. -/
theorem qTangleIntegral_circle :
    qTangleIntegral hφ (Equiv.emptySum (Fin 0) (Fin 1)).symm circleTangle =
      completedChordsToJacobi K _ (nu (associatorOfSeries K φ)) :=
  (qTangleIntegral_eq hφ (L := circleTangle) PresentsSanity.presents_circle rfl rfl).trans
    (QTangleIntegralSanity.integral_circle _)

/-- The integral of a half twist is the exponential of half a chord with the sign of the
crossing. -/
private theorem diagramIntegral_halfTwist (Φ : CompletedChordAlgebra K (Fin 3)) (p : Bool) :
    diagramIntegral Φ (halfTwist p) =
      GradedCompletion.exp ((if p then 2⁻¹ else -2⁻¹ : K) • chordSeries K) := by
  obtain ⟨c, hc, hpow, h⟩ :=
    exists_component_diagramIntegral Φ (halfTwist p) (by cases p <;> decide)
  obtain ⟨ε, hε⟩ : ∃ ε : K, ε = if p then 2⁻¹ else -2⁻¹ := ⟨_, rfl⟩
  let u : ChordAlgebra.degreePart K (Fin 2) 1 := ⟨.of K _ (StrandChord.Diagram.chord 0 1),
    Submodule.subset_span ⟨_, StrandChord.Diagram.degree_chord _ _, rfl⟩⟩
  have hu : halfChord K (0 : Fin 2) 1 = (2⁻¹ : K) • GradedCompletion.ofHomogeneous _ 1 u :=
    GradedCompletion.ext fun d => by
      rw [CompletedChordAlgebra.component_halfChord, map_smul,
        GradedCompletion.component_ofHomogeneous]
      split_ifs <;> simp [u]
  have h1 := CompletedChordAlgebra.glue_turnAll_rMatrix (R := K) (i := (0 : Fin 2)) (j := 1)
    (by decide)
  have hval : (halfTwist p).compositeValue Φ =
      GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 (ε • u)) := by
    rw [compositeValue_halfTwist, map_smul, hε]
    cases p
    · have h := CompletedChordAlgebra.glue_turnAll_inverse (rMatrix K (0 : Fin 2) 1).isUnit
      rw [h1, Ring.inverse_unit] at h
      exact h.trans (congrArg GradedCompletion.exp (by simp [hu]))
    · exact h1.trans (congrArg GradedCompletion.exp hu)
  refine GradedCompletion.ext fun d => ?_
  rw [h, hval, GradedCompletion.component_exp_ofHomogeneous_one, map_smul, hpow, chordSeries,
    ← hε, ← map_smul, GradedCompletion.component_exp_ofHomogeneous_one]
  refine congrArg (fun x : TangleSpace K (fun _ : Fin 2 => SiteKind.interval) =>
    algebraMap ℚ K (d.factorial : ℚ)⁻¹ • x ^ d) ?_
  exact (map_smul c ε _).trans
    (congrArg (ε • ·) ((hc _).trans (of_chordTangle_chord (by decide) _)))

/-- **Crossings.** A crossing of two falling strands has the exponential of half a chord between
them, with the sign of the crossing. -/
theorem qTangleIntegral_crossing (pos : Bool) (d : ℕ) :
    (qTangleIntegral hφ PresentsSanity.crossNames (crossingTangle pos)).1 d =
      component _ d (GradedCompletion.exp ((if pos then 2⁻¹ else -2⁻¹ : K) • chordSeries K)) := by
  rw [qTangleIntegral_eq hφ (L := crossingTangle pos) (PresentsSanity.presents_crossing pos)
    (by cases pos <;> rfl) (by cases pos <;> rfl),
    ← diagramIntegral_halfTwist (associatorOfSeries K φ) pos]
  exact (PowerSeries.coeff_mk d (completedChordsToJacobi K (fun _ => false)
    ((halfTwist pos).withNu (associatorOfSeries K φ) (halfTwist pos).numMinima)).1).symm

/-- The signs of a word with brackets. -/
abbrev signs (t : FreeMagma Bool) : List Bool := Level.signList (t : NonAssocWord Bool)

/-- Vertical strands with the brackets of `t` at the top and those of `b` at the bottom, as a
q-tangle. -/
def strandsTangle (t b : FreeMagma Bool) (h : signs b = signs t) :
    FramedParenthesizedTangleB (signs t).length 0 :=
  ⟨.strands (signs t), t, b, (strands_topWord _).symm, h.trans (strands_botWord _).symm⟩

/-- A stack of levels without crossings and extrema is a diagram of vertical strands. -/
private theorem exists_presents_strands (t : FreeMagma Bool) {ls : List Level}
    {u v : NonAssocWord Bool} (hls : IsChainOf ls u v)
    (hs : (ls.map fun l => (levelSlab l).toList).reverse.flatten = [])
    (hu : Level.signList u = (signs t).map not) :
    ∃ D : QTangleDecomposition (Fin (signs t).length), D.levels = ls ∧ D.top = u ∧ D.bottom = v ∧
      D.Presents (Equiv.sumEmpty _ (Fin 0)).symm (FramedTangleB.strands (signs t)) := by
  obtain ⟨z, hC⟩ := DrawnTangle.exists_isCut_of_levels (T := TangleB.strands (signs t)) hls
    (hs ▸ isMorseWord_strands _) (by
      rw [strands_topWord, boundarySigns, hu]
      simp [Function.comp_def])
  obtain ⟨E, hl, ht, hb, hdr⟩ := hC.exists_draws (Equiv.sumEmpty _ (Fin 0)).symm
  exact ⟨E, hl, ht, hb, presents_of_isBlackboard ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ hdr⟩

/-- **Identities.** Vertical strands with the same brackets at both ends have no chord. -/
theorem qTangleIntegral_identity (t : FreeMagma Bool) :
    qTangleIntegral hφ (Equiv.sumEmpty _ (Fin 0)).symm (strandsTangle t t rfl) =
      completedChordsToJacobi K _ 1 := by
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  obtain ⟨h1, h2⟩ := hf (Level.unsigned (t : NonAssocWord Bool)) ((signs t).map not)
    ((List.length_map _).trans (length_signList _))
  obtain ⟨D, hD, ht, hb, hP⟩ := exists_presents_strands t (ls := []) rfl rfl h2
  rw [qTangleIntegral_eq hφ (L := strandsTangle t t rfl) hP (ht ▸ h1) (hb ▸ h1),
    withNu_of_numMinima_eq_zero D _ fun x => ?_, compositeValue_of_levels_eq_nil hD]
  exact List.countP_eq_zero.2 fun j _ => absurd j.2 (by simp [hD])

/-- Brackets do not matter for the signs. -/
theorem signs_assoc (u v w : FreeMagma Bool) : signs (u * v * w) = signs (u * (v * w)) := by
  simp only [signs, WithOne.coe_mul, Level.signList_mul, List.append_assoc]

/-- The diagram of vertical strands whose brackets are moved. -/
private theorem exists_presents_move (u v w : FreeMagma Bool) :
    ∃ (D : QTangleDecomposition (Fin (signs (u * (v * w))).length)) (l : Level)
      (A B C : FreeMagma Unit), D.levels = [l] ∧
      l.shape = .move false (.of ()) 0 A B C (hi := Nat.one_pos) ∧
      A.length = (signs u).length ∧ B.length = (signs v).length ∧ C.length = (signs w).length ∧
      Level.unsigned D.top = Level.unsigned (strandsTangle _ _ (signs_assoc u v w)).topParen ∧
      Level.unsigned D.bottom = Level.unsigned (strandsTangle _ _ (signs_assoc u v w)).botParen ∧
      D.Presents (Equiv.sumEmpty _ (Fin 0)).symm (FramedTangleB.strands (signs (u * (v * w)))) := by
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  let M : FreeMagma Bool → FreeMagma Unit := FreeMagma.map fun _ => ()
  have hM : ∀ t, (M t).length = (signs t).length := fun t =>
    (length_signList (t : NonAssocWord Bool)).symm
  let s := (signs (u * (v * w))).map not
  have hr : s.length = (Level.Shape.rightWord (M u) (M v) (M w)).length :=
    (List.length_map _).trans (length_signList _)
  obtain ⟨hr₁, hr₂⟩ := hf _ _ hr
  obtain ⟨hl₁, hl₂⟩ := hf (Level.Shape.leftWord (M u) (M v) (M w)) s
    (hr.trans (add_assoc (M u).length (M v).length (M w).length).symm)
  let l : Level := ⟨.move false (.of ()) 0 (M u) (M v) (M w) (hi := Nat.one_pos), f _ s, f _ s,
    hr₁, hl₁, by
      rw [hr₂, hl₂]
      exact (congrArg (fun n => Diagram.Sliced.orientedRow (.replicate n .id) s s) hr.symm).trans
        (orientedRow_replicate _)⟩
  obtain ⟨D, hD, ht, hb, hP⟩ := exists_presents_strands (u * (v * w)) (ls := [l]) rfl rfl hr₂
  exact ⟨D, l, M u, M v, M w, hD, rfl, hM u, hM v, hM w, ht ▸ l.unsigned_top,
    hb ▸ l.unsigned_bottom, hP⟩

/-- The value of moved brackets. -/
private theorem compositeValue_of_move {N : ℕ} {D : QTangleDecomposition (Fin N)} {l : Level}
    {A B C : FreeMagma Unit} (hD : D.levels = [l])
    (hl : l.shape = .move false (.of ()) 0 A B C (hi := Nat.one_pos))
    (hN : A.length + B.length + C.length = N) {r : Fin N → Bool}
    (hr : ∀ i : Fin N, (0, (i : ℕ)) ∈ D.walk i ∧ D.isUp (0, (i : ℕ)) = !r i)
    (Φ : CompletedChordAlgebra K (Fin 3)) :
    D.compositeValue Φ = glue K (fun i => (i, 0)) r (pull K (fun i : Fin N => some
      (if (i : ℕ) < A.length then 0 else if (i : ℕ) < A.length + B.length then 1 else 2)) Φ) := by
  have h1 : D.levels.length = 1 := by rw [hD]; rfl
  have hp : ∀ i : Fin N, (0, (i : ℕ)) ∈ QTangle.points D.top D.levels := fun i =>
    (D.walk_nodup i).2 _ (hr i).1
  have hn : ∀ {n : ℕ} (hn : n = 1) (f : Fin n → CompletedChordAlgebra K D.Strand),
      (List.ofFn f).prod = f ⟨0, hn ▸ Nat.one_pos⟩ := by
    rintro n rfl f
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
    rfl
  have hw : l.shape.width = N := by
    rw [hl, ← hN]
    exact (add_assoc A.length B.length C.length).symm
  rw [QTangleDecomposition.compositeValue, hn h1]
  have hf : ∀ (s : D.Strand) (i : Fin N), (if h : s.1.1 = 0 ∧ s.1.2 < N then
      some (⟨s.1.2, h.2⟩ : Fin N) else none) = some i ↔ (⟨(0, (i : ℕ)), hp i⟩ : D.Strand) = s := by
    refine fun s i => ⟨fun hs => ?_, ?_⟩
    · split_ifs at hs with h
      cases hs
      exact Subtype.ext (Prod.ext h.1.symm rfl)
    · rintro rfl
      exact dif_pos ⟨rfl, i.2⟩
  have hval : D.levelValue Φ ⟨0, h1 ▸ Nat.one_pos⟩ = pull K (fun s : D.Strand =>
      if h : s.1.1 = 0 ∧ s.1.2 < N then some (⟨s.1.2, h.2⟩ : Fin N) else none)
      (pull K (fun i : Fin N => some (if (i : ℕ) < A.length then 0
        else if (i : ℕ) < A.length + B.length then 1 else 2)) Φ) := by
    have key : ∀ l' : Level.Shape, l' = .move false (.of ()) 0 A B C (hi := Nat.one_pos) →
        pull K (fun s : D.Strand => if h : s.1.1 = 0 ∧ s.1.2 < l'.width then
          some (⟨s.1.2, h.2⟩ : Fin l'.width) else none) (l'.value Φ) =
        pull K (fun s : D.Strand =>
          if h : s.1.1 = 0 ∧ s.1.2 < N then some (⟨s.1.2, h.2⟩ : Fin N) else none)
          (pull K (fun i : Fin N => some (if (i : ℕ) < A.length then 0
            else if (i : ℕ) < A.length + B.length then 1 else 2)) Φ) := by
      rintro l' rfl
      rw [hl] at hw
      simp only [Level.Shape.value, Bool.false_eq_true, if_false]
      rw [CompletedChordAlgebra.pull_pull, CompletedChordAlgebra.pull_pull]
      refine congrArg (pull K · Φ) (funext fun s => ?_)
      by_cases h : s.1.1 = 0 ∧ s.1.2 < N
      · rw [dif_pos h, dif_pos ⟨h.1, hw.symm ▸ h.2⟩]
        have h2 := h.2
        simp only [Option.bind_some, Level.Shape.cabling]
        split_ifs <;> first | rfl | omega
      · rw [dif_neg h, dif_neg (hw.symm ▸ h)]
        rfl
    exact key _ (by simp [hD, hl])
  rw [hval, CompletedChordAlgebra.glue_pull_of_injective hf D.piece_injective]
  have hc : ∀ i : Fin N, D.componentOf ⟨(0, (i : ℕ)), hp i⟩ = i := fun i =>
    (D.componentOf_eq_iff _ i).2 (hr i).1
  refine CompletedChordAlgebra.glue_congr_of_supportedOn (S := Set.univ)
    (fun i j h => (Prod.mk.inj h).1) (fun i j h => ?_) (fun i _ => hc i)
    (fun i _ j _ _ h => absurd h (lt_irrefl 0)) (fun i _ => ?_) fun d =>
    ChordAlgebra.mem_supportedOn_univ _
  · rw [← hc i, ← hc j]
    exact congrArg Prod.fst h
  · show (!D.isUp (0, (i : ℕ))) = r i
    rw [(hr i).2, Bool.not_not]

/-- The places of the ends of vertical strands. -/
private theorem endRank_strands (w : List Bool) (i : Fin w.length) (b : Bool) :
    ((strands w).IsTopEnd (i, b) ↔ b ≠ w.get i) ∧ endRank (strands w) (i, b) = i := by
  have htop : ∀ j c, (strands w).IsTopEnd (j, c) ↔ c ≠ w.get j := fun j c => by
    rw [IsTopEnd, strands_endPoint, show (strands w).height = 1 from rfl]
    by_cases h : c = w.get j <;> simp [h]
  refine ⟨htop i b, ?_⟩
  have hf : Function.Injective fun j : Fin w.length => (j, xor (xor b (w.get i)) (w.get j)) :=
    fun _ _ h => congrArg Prod.fst h
  have hi : (↑(Finset.Iio i) : Set (Fin w.length)).ncard = i := by
    rw [Set.ncard_coe_finset, Fin.card_Iio]
  conv_rhs => rw [← hi, ← Set.ncard_image_of_injective _ hf]
  rw [endRank]
  congr 1
  ext ⟨j, c⟩
  rw [Set.mem_ofPred_eq, htop, htop, strands_endPoint, strands_endPoint]
  simp only [Set.mem_image, Finset.coe_Iio, Set.mem_Iio, Prod.mk.injEq, add_lt_add_iff_left,
    Nat.cast_lt, Fin.val_fin_lt]
  constructor
  · rintro ⟨h, hj⟩
    refine ⟨j, hj, rfl, ?_⟩
    revert h
    generalize w.get i = x, w.get j = y
    cases b <;> cases c <;> cases x <;> cases y <;> simp
  · rintro ⟨k, hk, rfl, rfl⟩
    refine ⟨?_, hk⟩
    generalize w.get i = x, w.get k = y
    cases b <;> cases x <;> cases y <;> simp

/-- **The associator.** Vertical strands with the brackets `u (v w)` at the top and `(u v) w` at the
bottom have the associator: its first strand is replaced by the strands of `u`, the second by those
of `v` and the third by those of `w`, and the rising strands are reversed. -/
theorem qTangleIntegral_associator (u v w : FreeMagma Bool) :
    qTangleIntegral hφ (Equiv.sumEmpty _ (Fin 0)).symm
        (strandsTangle (u * (v * w)) (u * v * w) (signs_assoc u v w)) =
      completedChordsToJacobi K _
        (glue K (fun i => (i, 0)) (signs (u * (v * w))).get (pull K (fun i : Fin _ =>
          some (if (i : ℕ) < (signs u).length then 0
            else if (i : ℕ) < (signs u).length + (signs v).length then 1 else 2))
          (associatorOfSeries K φ))) := by
  obtain ⟨D, l, A, B, C, hD, hl, hA, hB, hC, ht, hb, hP⟩ := exists_presents_move u v w
  rw [qTangleIntegral_eq hφ hP ht hb, withNu_of_numMinima_eq_zero D _ fun x => ?_]
  · refine congrArg (completedChordsToJacobi K fun _ => false) ?_
    rw [← hA, ← hB]
    refine compositeValue_of_move hD hl ?_ (fun i => ?_) _
    · simp [hA, hB, hC, signs, WithOne.coe_mul, Level.signList_mul, add_assoc]
    · have hc : D.closed i = false := congrFun (closed_of_presents_strands hP) i
      cases hi : (signs (u * (v * w))).get i
      · obtain ⟨h1, h2⟩ := hP.exitPlace_eq (x := i) (i := i) rfl
        obtain ⟨h3, h4⟩ := endRank_strands (signs (u * (v * w))) i true
        have h : D.exitPlace i = (true, (i : ℕ)) :=
          Prod.ext (h1.2 (h3.2 (by rw [hi]; decide))) (h2.trans h4)
        have h5 := D.last_eq_of_exitPlace hc
        rw [h] at h5
        exact ⟨h5 ▸ D.walk_last_mem i, h5 ▸ congrArg Prod.fst h⟩
      · obtain ⟨h1, h2⟩ := hP.entryPlace_eq (x := i) (i := i) rfl
        obtain ⟨h3, h4⟩ := endRank_strands (signs (u * (v * w))) i false
        have h : D.entryPlace i = (true, (i : ℕ)) :=
          Prod.ext (h1.2 (h3.2 (by rw [hi]; decide))) (h2.trans h4)
        have h5 := D.head_eq_of_entryPlace hc
        rw [h] at h5
        exact ⟨h5 ▸ D.walk_head_mem i, h5 ▸ Bool.not_eq_true' _ ▸ congrArg Prod.fst h⟩
  · refine List.countP_eq_zero.2 fun j _ => ?_
    have key : ∀ l' : Level.Shape, l' = .move false (.of ()) 0 A B C (hi := Nat.one_pos) →
        ¬ (match l' with
          | .cup _ i => decide (((j : ℕ), i) ∈ D.walk x)
          | _ => false) = true := by
      rintro l' rfl
      exact Bool.false_ne_true
    exact key _ (by simp [hD, hl])

/-! ### String links -/

section stringLinks

variable {m : ℕ} {p : Fin m → ℝ} {T T' : TangleB m 0} (hT : T.IsStringLink p)
  (hT' : T'.IsStringLink p) {b : NonAssocWord Unit} (hb : b.length = m) {w : Fin m → ℤ}
  {D : QTangleDecomposition (Fin m)}

/-- The integral of any diagram, in the completed algebra of the strands. -/
private theorem eq_diagramIntegral (hD : IsStringLinkDiagram b T w D) :
    bracketedIntegral hφ hT hb w = diagramIntegral (associatorOfSeries K φ) D := by
  refine (existsUnique_bracketedIntegral hφ hT hb w).unique
    (existsUnique_bracketedIntegral hφ hT hb w).choose_spec.1 fun L E hL hTL ht hb' hE hw d => ?_
  rw [qTangleIntegral_eq hφ (presents_of_isStringLinkDiagram hD hT hL hTL fun i =>
    (hE.framingNumber_eq_writhe i).trans (congrArg _ (hw i))) (hD.1.trans ht.symm)
      (hD.2.1.trans hb'.symm)]
  exact PowerSeries.coeff_mk d (completedChordsToJacobi K (fun _ => false)
    (D.withNu (associatorOfSeries K φ) D.numMinima)).1

/-- **The functor.** On a framed string link with the brackets `b` at both ends the integral is that
of this q-tangle. -/
theorem component_bracketedIntegral {L : FramedParenthesizedTangleB m 0}
    (hL : L.toTangleB.IsStringLink p) (hw : ∀ i, L.framingNumber i = w i)
    (ht : Level.unsigned L.topParen = b) (hb' : Level.unsigned L.botParen = b) (d : ℕ) :
    component _ d (bracketedIntegral hφ hL hb w) =
      (qTangleIntegral hφ (Equiv.sumEmpty (Fin m) (Fin 0)).symm L).1 d := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hL hb w
  exact (existsUnique_bracketedIntegral hφ hL hb w).choose_spec.1 L D hL (.refl _) ht hb'
    (hD.presents hw) hD.2.2.1 d

/-- The integral of a string link has two names. -/
theorem bracketedIntegral_eq_framedStringLinkIntegral :
    Kontsevich.bracketedIntegral hφ hT hb w = framedStringLinkIntegral hφ hT hb w :=
  rfl

/-- **Isotopy invariance.** -/
theorem bracketedIntegral_eq_of_fixedEndIsotopic (h : T.FixedEndIsotopic T') :
    bracketedIntegral hφ hT hb w = bracketedIntegral hφ hT' hb w := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT' hb w
  rw [eq_diagramIntegral hφ hT' hb hD, eq_diagramIntegral hφ hT hb
    (hD.of_fixedEndIsotopic h fun i => ?_)]
  rw [(hT.2 i).1, (hT'.2 i).1, h.height_eq]

/-- **Products.** The integral of a product of framed string links, `L₁` above `L₂`, is the product
of the integrals. -/
theorem bracketedIntegral_eq_mul {L L₁ L₂ : FramedTangleB m 0} (h : L₁.IsProduct L₂ L)
    (hL : L.toTangleB.IsStringLink p) (h₁ : L₁.toTangleB.IsStringLink p)
    (h₂ : L₂.toTangleB.IsStringLink p) {w₁ w₂ : Fin m → ℤ} (hw : ∀ i, L.framingNumber i = w i)
    (hw₁ : ∀ i, L₁.framingNumber i = w₁ i) (hw₂ : ∀ i, L₂.framingNumber i = w₂ i) :
    bracketedIntegral hφ hL hb w =
      bracketedIntegral hφ h₁ hb w₁ * bracketedIntegral hφ h₂ hb w₂ := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hL hb w
  obtain ⟨D₁, hD₁⟩ := exists_isStringLinkDiagram h₁ hb w₁
  obtain ⟨D₂, hD₂⟩ := exists_isStringLinkDiagram h₂ hb w₂
  rw [eq_diagramIntegral hφ hL hb hD, eq_diagramIntegral hφ h₁ hb hD₁,
    eq_diagramIntegral hφ h₂ hb hD₂]
  exact diagramIntegral_eq_mul (isAssociator_evalChords hφ)
    (isGroupLike_associatorOfSeries hφ.groupLike) h hL h₁ h₂ (hD.presents hw) (hD₁.presents hw₁)
    (hD₂.presents hw₂) (hD.1.trans hD₁.1.symm) (hD₁.2.1.trans hD₂.1.symm)
    (hD.2.1.trans hD₂.2.1.symm)

/-- **The integral is group-like:** it is the exponential of exactly one series of connected
diagrams, its logarithm. -/
theorem exp_eq_bracketedIntegral_iff
    (C : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval))) :
    (∀ n, component _ n C ∈ FurtherTheory.connectedPart K _) ∧
        GradedCompletion.exp C = bracketedIntegral hφ hT hb w ↔
      C = GradedCompletion.log (bracketedIntegral hφ hT hb w) := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb w
  have hG := isGroupLike_associatorOfSeries hφ.groupLike
  rw [eq_diagramIntegral hφ hT hb hD]
  refine ⟨fun ⟨hC, h⟩ => ?_, ?_⟩
  · rw [← h, GradedCompletion.log_exp (eq_zero_of_mem_connectedPart (hC 0)
      (GradedCompletion.component_mem 0 C))]
  · rintro rfl
    exact ⟨component_log_diagramIntegral_mem_connectedPart hG D,
      GradedCompletion.exp_log (component_zero_diagramIntegral hG D)⟩

/-- **The first term.** The coefficient of the chord between two strands is half the sum of the
signs of their crossings in any diagram; that of the chord with both ends on one strand is half its
framing number. -/
theorem component_one_bracketedIntegral (hD : IsStringLinkDiagram b T w D) :
    component _ 1 (bracketedIntegral hφ hT hb w) =
      ∑ q : Fin m × Fin m with q.1 ≤ q.2, algebraMap ℚ K ((D.writhe q.1 q.2 : ℚ) / 2) •
        TangleSpace.of K _ (SmallDiagram.strandChord q.1 q.2) ∧ ∀ i, D.writhe i i = w i := by
  refine ⟨?_, hD.2.2.1⟩
  rw [eq_diagramIntegral hφ hT hb hD, ← GradedCompletion.component_one_log]
  exact component_one_log_diagramIntegral (isAssociator_evalChords hφ)
    (isGroupLike_associatorOfSeries hφ.groupLike) (let ⟨_, _, _, _, _, _, hS⟩ := hD; hS.1)

/-- **The trivial string link** has the integral `1`, with any brackets. -/
theorem bracketedIntegral_verticalStrands {h : ℝ} (hh : 0 < h) (hp : StrictMono p)
    (hp' : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) :
    bracketedIntegral hφ (IsStringLink.of_verticalStrands (hh := hh) (hp := hp.injective)
      (hpw := hp')) hb 0 = 1 := by
  rw [eq_diagramIntegral hφ _ hb (isStringLinkDiagram_verticalStrands hb one_pos hh hp hp'),
    diagramIntegral_straight]

/-- **The full twist** of two strands has the exponential of the chord between them, with the sign
of the crossings. -/
theorem bracketedIntegral_twoHelix {h a : ℝ} (hh : 0 < h) (ha : Real.sin a = 0) {q : Bool}
    (hq : a = if q then -(2 * Real.pi) else 2 * Real.pi) {p : Fin 2 → ℝ}
    (hS : (twoHelix h hh a ha).IsStringLink p) (hb : (NonAssocWord.of () * .of ()).length = 2) :
    bracketedIntegral hφ hS hb 0 =
      GradedCompletion.exp ((if q then 1 else -1 : ℤ) • chordSeries K) := by
  rw [eq_diagramIntegral hφ hS hb (isStringLinkDiagram_twoHelix hh ha hq),
    diagramIntegral_fullTwist]

/-- **Framed string links with brackets.** For a framed string link with the framing numbers `w` and
the brackets `b` on its ends the logarithm of the integral is `Kontsevich.stringLinkIntegralLog`. -/
theorem log_bracketedIntegral {L : FramedParenthesizedTangleB m 0}
    (hL : L.toTangleB.IsStringLink p) (hw : ∀ i, L.framingNumber i = w i)
    (ht : Level.unsigned L.topParen = b) (hb' : Level.unsigned L.botParen = b) :
    GradedCompletion.log (bracketedIntegral hφ hL hb w) =
      stringLinkIntegralLog (isAssociator_evalChords hφ)
        (isGroupLike_associatorOfSeries hφ.groupLike) L := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hL hb w
  rw [eq_diagramIntegral hφ hL hb hD]
  exact (stringLinkIntegralLog_eq _ _ (hD.isDiagramOf hw ht hb')).symm

/-- **The integral over the chords.** For two string links in Morse position the logarithms of the
integrals agree up to the degree `k`, modulo diagrams with a cycle, exactly when the logarithms of
the integrals over the chords do. -/
theorem forall_sub_mem_cyclePart_iff {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ) (hM : T.IsMorse) (hM' : T'.IsMorse) {k : ℕ} :
    (∀ n ≤ k, component _ n (GradedCompletion.log (bracketedIntegral hφ hT hb 0)) -
        component _ n (GradedCompletion.log (bracketedIntegral hφ hT' hb 0)) ∈
          TangleSpace.cyclePart ℂ _) ↔
      ∀ n ≤ k, component _ n (GradedCompletion.log (stringLinkIntegral T 0)) -
        component _ n (GradedCompletion.log (stringLinkIntegral T' 0)) ∈
          TangleSpace.cyclePart ℂ _ := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb 0
  obtain ⟨D', hD'⟩ := exists_isStringLinkDiagram hT' hb 0
  rw [eq_diagramIntegral hφ hT hb hD, eq_diagramIntegral hφ hT' hb hD']
  exact forall_component_log_diagramIntegral_sub_mem_iff_stringLink hφ hT hM hT' hM' hD hD'

end stringLinks

end Supplements.BracketedIntegralSanity

end
