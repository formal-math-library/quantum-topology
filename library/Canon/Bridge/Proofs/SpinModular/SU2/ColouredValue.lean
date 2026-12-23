/-
Coloured links in the category of quantum `sl₂` at a level and the Kauffman bracket.
-/
import Canon.Bridge.Proofs.KnotPolynomial.BracketInteger
import Canon.Bridge.Proofs.KnotPolynomial.FramedLinkFunction
import Canon.Bridge.Proofs.SpinModular.SU2.LevelCategory
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ClosureEvaluation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorFraming

/-!
# Coloured links at a level of quantum `sl₂` and the Kauffman bracket

A numbered diagram of a framed link, its component `i` coloured by the simple object of weight
`b i`, evaluates at level `k` to `∏ (-1) ^ (b i (f i + 1))` times the bracket at
`A = exp (π i / (2 (k + 2)))` of the link threaded by the Chebyshev polynomials `S_{b i}`, where
`f i` is the framing number.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.eq_threadValue_of_isColouredInvariant`
* `Canon.Sl2Level.endScalar_eval_simpleObj_eq_threadValue`
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace Canon.BraidGroup.IsLabelledClosure

open Skein.SpaceBracket BraidWord RankOneBridge Canon.MelvinMorton
open LusztigSpecialisation (WeylModule IsColouredInvariant)

/-- The coloured number of a labelled closed braid is a signed threaded bracket of its framed
closure. -/
theorem eq_threadValue_of_isColouredInvariant {K : Type} [Field K] [CharZero K] {s ζ : Kˣ}
    (hs : s ^ 2 = ζ) {n : ℕ} {β : BraidGroup n} {F : SpatialFramedLink}
    {f : Fin n → Fin F.numComponents} (hl : IsLabelledClosure β F f)
    (g : Fin F.numComponents → ℕ) {x : K}
    (hx : IsColouredInvariant (CartanDatum.typeA 1) ζ s
      (fun j => WeylModule (CartanDatum.typeA 1) ζ fun _ => g j) β f x) :
    x = (∏ i, ((((g i : ℤ) * (F.framingNumber i + 1)).negOnePow : ℤ) : K)) *
      threadValue s F.toFramedLink
        fun i : Fin F.numComponents => Polynomial.Chebyshev.S K (g i : ℤ) := by
  classical
  set V := (isUnit_T (R := ℤ) 1).unit with hV
  have hsV : Units.map (evalAt s : ℤ[T;T⁻¹] →* K) V = s := Units.ext (by simp [evalAt, hV])
  have hmap : threadValue s F.toFramedLink
        (fun i : Fin F.numComponents => Polynomial.Chebyshev.S K (g i : ℤ)) =
      evalAt s (threadValue V F.toFramedLink
        fun i : Fin F.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (g i : ℤ)) := by
    have h := threadValue_map V (evalAt s) F.toFramedLink
      fun i : Fin F.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (g i : ℤ)
    simp only [Polynomial.Chebyshev.map_S, hsV] at h
    exact h
  rw [hmap]
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
      have := a.1.isLt
      omega
    rw [ofWord_nil] at hx
    obtain ⟨hgen, e, hvia, -⟩ := hl.exists_closedLink_isIsotopicVia
    have hD : (closureDiagram ([] : BraidWord n)).RepresentsFramed F :=
      ⟨_, isProjectionOf_closedLink _, e, hvia⟩
    obtain ⟨κ, hlk, hbr⟩ := hD.exists_evalAt_coloredBracket_eq V
    have hf : ∀ i, F.framingNumber i = 0 := fun i => by
      obtain ⟨z, rfl⟩ := κ.surjective i
      have h := (LinkDiagram.doubledLinkingMatrix_self _ z).symm.trans (hlk z z)
      rw [SpatialFramedLink.linkingMatrix, dif_pos rfl] at h
      have h0 : (closureDiagram ([] : BraidWord n)).selfWrithe z = 0 := by
        have : IsEmpty (Fin (closureDiagram ([] : BraidWord n)).numCrossings) := Fin.isEmpty'
        simp [LinkDiagram.selfWrithe]
      omega
    have hbij : Function.Bijective f :=
      ⟨fun a b _ => Fin.ext (by omega), hl.surjective⟩
    have hterm : ∀ N : ℕ, evalAt s ((Polynomial.Chebyshev.S ℤ (N : ℤ)).eval₂
        (Int.castRingHom ℤ[T;T⁻¹]) circleValue) = (-1) ^ N * qNat (s ^ 2) (N + 1) := fun N => by
      rw [Polynomial.eval₂_eq_eval_map, Polynomial.Chebyshev.map_S,
        show Polynomial.eval circleValue (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
          unknotColourValue N from rfl, unknotColourValue_eq, map_mul, map_pow, map_neg, map_one]
      exact congrArg _ (by exact_mod_cast QuantumInvariant.evalAt_bracketQInt s (N + 1))
    refine Eq.trans ?_ (congrArg (fun b => _ * evalAt s b)
      ((evalAt_variable _).symm.trans (hbr fun i => (g i : ℤ))))
    rw [hx.eq_prod_one, LinkDiagram.coloredBracket_of_numCrossings_eq_zero _ rfl, map_prod]
    simp only [Function.comp_apply, hterm, hf, zero_add, mul_one,
      LusztigSpecialisation.trace_pivotalElement_weylModule_A1]
    rw [κ.prod_comp fun i => (-1) ^ g i * qNat (s ^ 2) (g i + 1), ← Finset.prod_mul_distrib,
      hbij.prod_comp fun i => qNat ζ (g i + 1)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_assoc, hs, Int.negOnePow_def, zpow_natCast]
    push_cast
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · obtain ⟨u, hasc, ht, hu⟩ := exists_isAscending_ofWord hn (ofWord v)
    rw [← hu] at hl hx
    obtain ⟨κ, hax, hself, hbr⟩ := hl.exists_componentEquiv_axisComponent ht
    have hcol : ∀ p, f (toPerm (ofWord u) p) = f p := fun p =>
      (hl.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
    rw [(isColouredInvariant_iff_eval_framedColoredJones hs (by omega) (hw := ht) hasc hcol
        (nC := fun z => g (κ z) + 1) (fun p => by simp [hax]) x).1 hx,
      LinkDiagram.framedColoredJones]
    refine Eq.trans ?_ (congrArg (fun b => _ * evalAt s b) (hbr fun i => (g i : ℤ)))
    show evalAt s _ = _
    rw [map_mul]
    refine congrArg₂ (· * ·) ?_ (congrArg (fun c => evalAt s (u.closureDiagram.coloredBracket c))
      (funext fun z => by simp))
    rw [evalAt, LaurentPolynomial.eval₂_C, map_prod, ← κ.prod_comp]
    refine Finset.prod_congr rfl fun z _ => ?_
    simp [hself]

end Canon.BraidGroup.IsLabelledClosure

open CategoryTheory MonoidalCategory

namespace Canon.Sl2Level

open SlicedTangle LusztigSpecialisation Skein.SpaceBracket

variable {k : ℕ}

/-- A numbered diagram of a framed link coloured by weights evaluates at level `k` to the signed
threaded bracket of the link at the root of the level. -/
theorem endScalar_eval_simpleObj_eq_threadValue (L : SpatialFramedLink)
    {d : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []}
    (hd : d.IsNumberedDiagram) (b : Fin L.numComponents → Fin (k + 1)) :
    endScalar ℂ (X := 𝟙_ (Sl2Level k))
        (d.eval (fun j => simpleObj k (b j)) (noCouponMap fun j => simpleObj k (b j))) =
      (∏ i, ((((((b i : ℕ) : ℤ)) * (L.framingNumber i + 1)).negOnePow : ℤ) : ℂ)) *
        threadValue ((CartanDatum.typeA 1).levelRoot (k + 2)) L.toFramedLink
          fun i : Fin L.numComponents => Polynomial.Chebyshev.S ℂ ((b i : ℕ) : ℤ) := by
  obtain ⟨n, β, f, hl⟩ := BraidGroup.exists_isLabelledClosure L
  obtain ⟨x, hx⟩ := exists_isColouredInvariant_weylModule (D := CartanDatum.typeA 1)
    (g := fun j _ => (b j : ℕ)) CartanDatum.TypeA.isFiniteType (ζ := param k)
    (s := (CartanDatum.typeA 1).levelRoot (k + 2))
    (by rw [NaturalModule.weightDenominator_A1, levelRoot_sq]) β f
    fun p => (hl.apply_eq_iff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  rw [← hl.eq_threadValue_of_isColouredInvariant (levelRoot_sq k) (fun j => (b j : ℕ)) hx]
  rcases n with _ | n
  · have : IsEmpty (Fin L.numComponents) := hl.surjective.isEmpty
    obtain ⟨_ | ⟨⟨l, gen, r⟩, w⟩, hpath⟩ := d
    · obtain ⟨v, rfl⟩ := BraidGroup.ofWord_surjective β
      obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
        have := a.1.isLt
        omega
      rw [BraidGroup.ofWord_nil] at hx
      rw [hx.eq_prod_one, Finset.univ_eq_empty, Finset.prod_empty]
      exact endScalar_id
    · exfalso
      cases gen with
      | crossing a _ _ => exact IsEmpty.false a.1
      | cup a => exact IsEmpty.false a.1
      | cap a => exact IsEmpty.false a.1
      | coupon c => exact c.elim
  · obtain ⟨d', hd'⟩ := (L.reverseComponents fun _ => true).exists_isNumberedDiagram
    have := NegligibleQuotient.functor_linear (T := Tilting k) ℂ
    rw [IsColouredInvariant.eq_endScalar_eval_quotient
      (V := fun j => WeylModule (CartanDatum.typeA 1) (param k) fun _ => (b j : ℕ))
      CartanDatum.TypeA.isFiniteType
      (isRMatrixCommutor_rankOneBraiding (levelRoot_sq k))
      (isInverseRibbonAction_rMatrixRibbonOf (levelRoot_sq k)
        (isRankOneBraiding_rankOneBraided (levelRoot_sq k))) hl
      (fun j => weyl k (b j) (Nat.lt_succ_of_lt (b j).2)) (fun j => LinearEquiv.refl _ _) hx hd']
    refine congrArg (fun g : 𝟙_ (Sl2Level k) ⟶ 𝟙_ _ => endScalar ℂ g) ?_
    refine Eq.trans ?_ (eval_eq_eval_dual _ hd hd').symm
    exact eval_closed_congr (fun j => (nonempty_rightDual_simpleObj_iso (b j)).some.symm) d

end Canon.Sl2Level

end
