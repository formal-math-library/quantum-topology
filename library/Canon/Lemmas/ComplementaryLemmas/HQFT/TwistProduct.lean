import Canon.Lemmas.ComplementaryLemmas.HQFT.CoverCohomological
import Canon.Lemmas.ComplementaryLemmas.HQFT.FoldedAnnulus

/-!
# The multiplication of the twisted theory of the double cover

A connected surface with a constant map, two incoming circles and one outgoing circle multiplies the
vectors of the module of a circle. In the theory of lifts through a covering map this is the product
of functions on the lifts. In the twist of the theory of the double cover of the circle by the
exchange of the two sheets it is the multiplication of the complex numbers, so over an ordered field
it has no zero divisors.

## Main results

* `ComplementaryLemmas.coverTau_tmul_apply`: the product of functions on the lifts.
* `ComplementaryLemmas.eq_zero_or_eq_zero_of_signTwist`: the twisted theory has no zero divisors.
-/

open HQFT HQFT.Model Canon.Models.Annulus
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

section Cover

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {x : X} {n : ℕ} {p : C(E, X)}
  {K : Type} [CommRing K]

/-- The function of a product of functions on the lifts on the pieces of a disjoint union. -/
theorem coverTensorIso_symm_tmul_apply {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (v : CoverSpace p K M) (w : CoverSpace p K N) (G : Lifts p L.charMap) :
    (coverTensorIso p K D).symm (v ⊗ₜ w) G = v (liftsProdMap D G).1 * w (liftsProdMap D G).2 :=
  finsuppTensorFinsupp'_apply_apply K _ _ v w _ _

/-- Over a connected cobordism with a constant map every lift is constant, so the value at a lift on
the outgoing base is the value at the lift on the incoming base that is the same constant. -/
theorem coverTau_apply_res₁ (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y}))
    {W : XCobordism.{0} X x n} [PreconnectedSpace W.W] (hc : ∀ w, W.charMap w = x) (o : W.xBase₁.M)
    (v : CoverSpace p K W.xBase₀) (G : Lifts p W.charMap) :
    coverTau p K W v G.res₁ = v G.res₀ := by
  classical
  have := finite_lifts_cobordism hp hfin W
  have := Fintype.ofFinite (Lifts p W.charMap)
  rw [coverTau_eq_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single G, Finsupp.single_eq_same]
  · intro G' _ hne
    refine Finsupp.single_eq_of_ne fun h => hne (Lifts.ext fun w => ?_)
    have h' : G'.1 (W.incl₁ o) = G.1 (W.incl₁ o) := congrArg (fun c => c.1 o) h.symm
    exact (Lifts.apply_eq_of_const hp hc G' w _).trans
      (h'.trans (Lifts.apply_eq_of_const hp hc G _ w))
  · exact fun h => absurd (Finset.mem_univ G) h

/-- **The product of functions on the lifts**: the multiplication of the theory of lifts. -/
theorem coverTau_tmul_apply (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y}))
    {M : XManifold.{0} X x n} {W : XCobordism.{0} X x n} [PreconnectedSpace W.W]
    (hc : ∀ w, W.charMap w = x) (o : W.xBase₁.M) (D : M.DisjointUnion M W.xBase₀)
    (v w : CoverSpace p K M) (G : Lifts p W.charMap) :
    coverTau p K W ((coverTensorIso p K D).symm (v ⊗ₜ w)) G.res₁ =
      v (liftsProdMap D G.res₀).1 * w (liftsProdMap D G.res₀).2 :=
  (coverTau_apply_res₁ hp hfin hc o _ G).trans (coverTensorIso_symm_tmul_apply D v w _)

end Cover

universe v w

/-- The multiplication of the twist of a theory by an involution. -/
theorem signTwist_τ_tmul {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K]
    [Invertible (2 : K)] (H : HQFT.{0} X x n K) (σ : HQFT.Hom H H)
    (hσ : ∀ M v, σ.app M (σ.app M v) = v) {M N : XManifold.{0} X x n} {W : XCobordism.{0} X x n}
    (D : M.DisjointUnion N W.xBase₀) (v : H.space M) (w : H.space N) :
    (signTwist H σ hσ).τ W (((signTwist H σ hσ).tensorIso D).symm (v ⊗ₜ w)) =
      ⅟(2 : K) • (H.τ W ((H.tensorIso D).symm (v ⊗ₜ w)) +
        H.τ W ((H.tensorIso D).symm (σ.app M v ⊗ₜ w)) +
        H.τ W ((H.tensorIso D).symm (v ⊗ₜ σ.app N w)) -
        H.τ W ((H.tensorIso D).symm (σ.app M v ⊗ₜ σ.app N w))) := by
  refine Eq.trans (b := H.τ W ((H.tensorIso D).symm (oddSign (σ.app M) (σ.app N) (v ⊗ₜ w)))) rfl ?_
  rw [oddSign_tmul]
  simp only [map_smul, map_sub, map_add]

/-- A constant lift of the constant map through the double cover of the circle. -/
def constLift {Z : Type} [TopologicalSpace Z] {g : C(Z, Circ)} (hg : ∀ z, g z = 0) (e : Circ)
    (he : (2 : ℤ) • e = 0) : Lifts (windCirc 2) g :=
  ⟨.const Z e, fun z => he.trans (hg z).symm⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]

/-- **The twisted theory of the double cover has no zero divisors**: its multiplication is that of
the complex numbers. -/
theorem eq_zero_or_eq_zero_of_signTwist {W : XCobordism.{0} Circ 0 1} [PreconnectedSpace W.W]
    (hc : ∀ w, W.charMap w = 0) (o : W.xBase₁.M)
    (D : (constCircle (0 : Circ)).DisjointUnion (constCircle 0) W.xBase₀)
    {v w : CoverSpace (windCirc 2) K (constCircle (0 : Circ))}
    (h : (signTwist (dblHQFT K) (dblDeckHom K) dblDeckHom_app_app).τ W
      (((signTwist (dblHQFT K) (dblDeckHom K) dblDeckHom_app_app).tensorIso D).symm
        (v ⊗ₜ w)) = 0) : v = 0 ∨ w = 0 := by
  have hp := isCoveringMap_windCirc two_ne_zero
  have hfin := finite_fiber_windCirc two_ne_zero
  have h2 : (2 : ℤ) • ((((1 / 2 : ℝ) : ℝ) : Circ)) = 0 := two_zsmul_eq_zero_iff.2 (Or.inr rfl)
  let A : Lifts (windCirc 2) (constCircle (0 : Circ)).charMap :=
    constLift (fun _ => rfl) 0 (smul_zero _)
  let B : Lifts (windCirc 2) (constCircle (0 : Circ)).charMap := constLift (fun _ => rfl) _ h2
  -- a function on the lifts that vanishes at the two constants is zero
  have hz (v : CoverSpace (windCirc 2) K (constCircle (0 : Circ))) (hA : v A = 0) (hB : v B = 0) :
      v = 0 := Finsupp.ext fun G => by
    have hG := Lifts.apply_eq_of_const hp (fun _ => rfl) G
    rcases two_zsmul_eq_zero_iff.1 (G.2 (0 : Circ)) with h | h
    · rw [show G = A from Lifts.ext fun m => (hG m (0 : Circ)).trans h, hA, Finsupp.zero_apply]
    · rw [show G = B from Lifts.ext fun m => (hG m (0 : Circ)).trans h, hB, Finsupp.zero_apply]
  -- the exchange of the sheets exchanges the two constants
  let σ := coverDeck halfShift windCirc_two_halfShift K (constCircle (0 : Circ))
  have hσ (v : CoverSpace (windCirc 2) K (constCircle (0 : Circ))) (G) :
      σ v (G.deck halfShift windCirc_two_halfShift) = v G :=
    Finsupp.mapDomain_apply (Lifts.deckEquiv halfShift windCirc_two_halfShift _).injective v G
  have hAB : A = B.deck halfShift windCirc_two_halfShift := Lifts.ext fun _ =>
    ((two_zsmul _).symm.trans h2).symm
  have hBA : B = A.deck halfShift windCirc_two_halfShift := Lifts.ext fun _ => (zero_add _).symm
  have hσA v : σ v A = v B := (congrArg (σ v) hAB).trans (hσ v B)
  have hσB v : σ v B = v A := (congrArg (σ v) hBA).trans (hσ v A)
  let mul (v w : CoverSpace (windCirc 2) K (constCircle (0 : Circ))) :
      CoverSpace (windCirc 2) K W.xBase₁ :=
    coverTau (windCirc 2) K W ((coverTensorIso (windCirc 2) K D).symm (v ⊗ₜ w))
  have h' : ⅟(2 : K) • (mul v w + mul (σ v) w + mul v (σ w) - mul (σ v) (σ w)) = 0 :=
    (signTwist_τ_tmul (dblHQFT K) (dblDeckHom K) dblDeckHom_app_app D v w).symm.trans h
  have h3 : mul v w + mul (σ v) w + mul v (σ w) - mul (σ v) (σ w) = 0 :=
    (smul_eq_zero.1 h').resolve_left (Invertible.ne_zero _)
  let GA : Lifts (windCirc 2) W.charMap := constLift hc 0 (smul_zero _)
  let GB : Lifts (windCirc 2) W.charMap := constLift hc _ h2
  have hA v w : mul v w GA.res₁ = v A * w A := coverTau_tmul_apply hp hfin hc o D v w GA
  have hB v w : mul v w GB.res₁ = v B * w B := coverTau_tmul_apply hp hfin hc o D v w GB
  have eA := DFunLike.congr_fun h3 GA.res₁
  have eB := DFunLike.congr_fun h3 GB.res₁
  rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.zero_apply] at eA eB
  rw [hA, hA, hA, hA, hσA, hσA] at eA
  rw [hB, hB, hB, hB, hσB, hσB] at eB
  have e1 : v A * w A - v B * w B = 0 := by linear_combination (eA - eB) / 2
  have e2 : v A * w B + v B * w A = 0 := by linear_combination (eA + eB) / 2
  have e3 : (v A ^ 2 + v B ^ 2) * (w A ^ 2 + w B ^ 2) = 0 := by
    linear_combination (v A * w A - v B * w B) * e1 + (v A * w B + v B * w A) * e2
  have hsq (a b : K) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  rcases mul_eq_zero.1 e3 with h | h
  · exact .inl (hz v (hsq _ _ h).1 (hsq _ _ h).2)
  · exact .inr (hz w (hsq _ _ h).1 (hsq _ _ h).2)

end ComplementaryLemmas

end
