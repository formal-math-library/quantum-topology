/-
The translation back from the slice presentation of Rouquier's algebra respects relations.
-/
import Canon.Bridge.Proofs.KacMoody.RouquierRelations

/-!
# The relations of the slice presentation hold in `KacMoody.A`

The translation `KacMoody.RouquierBridge.ofOther` sends every relation of
`Canon.TwoKacMoody.presentation` to a relation of `KacMoody.A`. With
`KacMoody.RouquierBridge.toOther_mem_relations` this makes the two translations inverse
bijections between the spaces of 2-morphisms.
-/

universe u v v' w w'

noncomputable section

namespace KacMoody.RouquierBridge

open PresentedBicategory
open Canon (GeneralizedCartanMatrix GeneralizedRootDatum SignedIndex TwoPresentation
  GradedTwoQuiver)

section Powers

variable {X : Type v} {L : Type u} {G : Type w'} {k : Type w} [CommRing k] {act : L → X → X}
  {reg : G → X} {dom cod : G → List L} {R : X → List L → List L → Set (PreCell k L G)}

/-- Powers of two endomorphisms that commute modulo the relations commute modulo the relations. -/
theorem pow_mul_pow_sub_mem_ideal {a : X} {x : List L} {A B : PreCell k L G}
    (hA : A ∈ cells k act reg dom cod a x x) (hB : B ∈ cells k act reg dom cod a x x)
    (hAB : A * B - B * A ∈ ideal k act reg dom cod R a x x) (m n : ℕ) :
    A ^ m * B ^ n - B ^ n * A ^ m ∈ ideal k act reg dom cod R a x x := by
  have h1 : ∀ m, A ^ m * B - B * A ^ m ∈ ideal k act reg dom cod R a x x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : A ^ (m + 1) * B - B * A ^ (m + 1) =
          A ^ m * (A * B - B * A) + (A ^ m * B - B * A ^ m) * A := by
        rw [pow_succ]
        noncomm_ring
      rw [e]
      exact add_mem (mul_mem_ideal_of_mem_cells' (pow_mem_cells hA m) hAB)
        (mul_mem_ideal_of_mem_cells ih hA)
  induction n with
  | zero => simp
  | succ n ih =>
    have e : A ^ m * B ^ (n + 1) - B ^ (n + 1) * A ^ m =
        (A ^ m * B ^ n - B ^ n * A ^ m) * B + B ^ n * (A ^ m * B - B * A ^ m) := by
      rw [pow_succ]
      noncomm_ring
    rw [e]
    exact add_mem (mul_mem_ideal_of_mem_cells ih hB)
      (mul_mem_ideal_of_mem_cells' (pow_mem_cells hB n) (h1 m))

end Powers

section Relations

variable {I : Type u} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  {Γ : Type w'} [AddCommGroup Γ] {k : Type w} [CommRing k]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C Y}
  {deg : Y → Canon.TwoKacMoody.Generator I → Γ}
  {α : I → X} {h : I → X →+ ℤ} {π : Y →+ X} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The translation of a generator is zero or one generator between the translated words, and that
generator translates back to it. -/
theorem ofGenerator_eq (g : Canon.TwoKacMoody.Generator I) (μ : X) :
    ofGenerator k h μ g = 0 ∨ ∃ G : Gen I X (InvGen h),
      ofGenerator k h μ g = FreeAlgebra.ι k ([], G, []) ∧ Gen.reg (invReg h) G = μ ∧
      Gen.dom (invDom h) G = g.source.map toLetter ∧
      Gen.cod (invCod h) G = g.target.map toLetter ∧ toGenerator h G = g := by
  cases g with
  | dot i => exact .inr ⟨Gen.dot i μ, rfl, rfl, rfl, rfl, rfl⟩
  | cross i j => exact .inr ⟨Gen.cross i j μ, rfl, rfl, rfl, rfl, rfl⟩
  | unit i => exact .inr ⟨Gen.unit i μ, rfl, rfl, rfl, rfl, rfl⟩
  | counit i => exact .inr ⟨Gen.counit i μ, rfl, rfl, rfl, rfl, rfl⟩
  | crossInv i j => exact .inr ⟨Gen.extra (Sum.inl (i, j, μ)), rfl, rfl, rfl, rfl, rfl⟩
  | cupInv i m =>
    rw [ofGenerator]
    split_ifs with hm
    · exact .inr ⟨Gen.extra (Sum.inr (Sum.inl ⟨(i, μ), ⟨m, hm⟩⟩)), rfl, rfl, rfl, rfl, rfl⟩
    · exact .inl rfl
  | capInv i m =>
    rw [ofGenerator]
    split_ifs with hm
    · exact .inr ⟨Gen.extra (Sum.inr (Sum.inr ⟨(i, μ), ⟨m, hm⟩⟩)), rfl, rfl, rfl, rfl, rfl⟩
    · exact .inl rfl

/-- The translation of a slice with nothing on its right. -/
@[simp high] theorem ofOther_slice_nil (a : X) (l : List (SignedIndex I))
    (g : Canon.TwoKacMoody.Generator I) :
    ofOther k R deg α h a ((Canon.TwoKacMoody.quiver R deg).slice k l g []) =
      whisk k (l.map toLetter) [] (ofGenerator k h a g) :=
  ofOther_slice k R deg α h a l g []

/-- An interchange of slices translates to a relation of any presentation on the generators of
`KacMoody.A`. -/
theorem ofOther_interchange
    {T : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (InvGen h)))} (a : X)
    (g g' : Canon.TwoKacMoody.Generator I) (m : List (SignedIndex I)) :
    ofOther k R deg α h a
        ((Canon.TwoKacMoody.quiver R deg).slice k [] g (m ++ g'.source) *
            (Canon.TwoKacMoody.quiver R deg).slice k (g.target ++ m) g' [] -
          (Canon.TwoKacMoody.quiver R deg).slice k (g.source ++ m) g' [] *
            (Canon.TwoKacMoody.quiver R deg).slice k [] g (m ++ g'.target)) ∈
      ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) T a
        ((g.source ++ m ++ g'.source).map toLetter)
        ((g.target ++ m ++ g'.target).map toLetter) := by
  have hw : wordAct (act α) (g'.target.map toLetter) a =
      wordAct (act α) (g'.source.map toLetter) a := by
    cases g' <;>
      simp [Canon.TwoKacMoody.Generator.source, Canon.TwoKacMoody.Generator.target, toLetter] <;>
      abel
  simp only [map_sub, map_mul, ofOther_slice, List.map_append, List.map_nil, wordAct_append,
    wordAct_nil, hw]
  rcases ofGenerator_eq (k := k) (h := h) g
      (wordAct (act α) (m.map toLetter) (wordAct (act α) (g'.source.map toLetter) a)) with
    e | ⟨G, e, hG, hGd, hGc, -⟩
  · simp [e]
  rcases ofGenerator_eq (k := k) (h := h) g' a with e' | ⟨G', e', hG', hG'd, hG'c, -⟩
  · simp [e']
  simp only [e, e', whisk_ι, List.nil_append, List.append_nil]
  refine mem_ideal_of_mem_exch ⟨[], G, m.map toLetter, G', [], ?_, ?_, ?_⟩
  · refine ⟨?_, wordAct_dom_eq_cod _ _, ?_, ⟨?_, wordAct_dom_eq_cod _ _, ?_, ?_⟩⟩
    · simp [hG, wordAct_append, hG'd]
    · simp [hGd, hG'd]
    · simpa using hG'
    · simp [hG'd, hGc]
    · simp [hG'c, hGc, isDiag_nil_iff]
  · refine ⟨?_, wordAct_dom_eq_cod _ _, ?_, ⟨?_, wordAct_dom_eq_cod _ _, ?_, ?_⟩⟩
    · simpa using hG'
    · simp [hGd, hG'd]
    · simp [hG, wordAct_append, hG'c, hw]
    · simp [hGd, hG'c]
    · simp [hG'c, hGc, isDiag_nil_iff]
  · simp [hGd, hGc, hG'd, hG'c]

variable (hroot : ∀ i, π (R.root i) = α i) (hco : ∀ i y, h i (π y) = R.coroot i y)
  (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)

include hQs in
/-- A two-variable polynomial with its variables exchanged, at two dots in the other order, has
the same value modulo the relations of `KacMoody.A`. -/
theorem evalTwo_sub_evalPair_mem (a : X) (i j : I) :
    KLRAlgebra.evalTwo (Q j i) 1 (gen k α a [(1, i)] (Gen.dot j) [])
        (gen (Ex := InvGen h) k α a [] (Gen.dot i) [(1, j)]) -
      Canon.KLR.evalPair (Q i j) (gen k α a [] (Gen.dot i) [(1, j)])
        (gen k α a [(1, i)] (Gen.dot j) []) ∈
      ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x z => coreRel k α Q lam x z ∪ invRel k α h lam x z) a
        [(1, i), (1, j)] [(1, i), (1, j)] := by
  classical
  rw [← hQs i j]
  unfold KLRAlgebra.evalTwo Canon.KLR.evalPair
  rw [MvPolynomial.support_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective,
    Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective
      (Equiv.swap (0 : Fin 2) 1).injective hab), ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e _ => ?_
  have h0 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e) 0 = e 1 := by
    simp
  have h1 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e) 1 = e 0 := by
    simp
  rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective, one_mul,
    h0, h1, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have hι := gen_dot_mem_cells (k := k) (α := α) (regEx := invReg h) (domEx := invDom h)
    (codEx := invCod h)
  have hx : gen (Ex := InvGen h) k α a [(1, i)] (Gen.dot j) [] * gen k α a [] (Gen.dot i) [(1, j)] -
      gen k α a [] (Gen.dot i) [(1, j)] * gen k α a [(1, i)] (Gen.dot j) [] ∈
      ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x z => coreRel k α Q lam x z ∪ invRel k α h lam x z) a
        [(1, i), (1, j)] [(1, i), (1, j)] := by
    refine (Submodule.neg_mem_iff _).1 ?_
    rw [neg_sub]
    refine mem_ideal_of_mem_exch ⟨[], Gen.dot i (act α (1, j) a), [], Gen.dot j a, [], ?_, ?_, ?_⟩
    · refine ⟨rfl, wordAct_dom_eq_cod _ _, rfl, ⟨rfl, wordAct_dom_eq_cod _ _, rfl, ?_⟩⟩
      rfl
    · refine ⟨rfl, wordAct_dom_eq_cod _ _, rfl, ⟨rfl, wordAct_dom_eq_cod _ _, rfl, ?_⟩⟩
      rfl
    · rfl
  exact pow_mul_pow_sub_mem_ideal (hι a [(1, i)] j []) (hι a [] i [(1, j)]) hx _ _

include hco hQ0 hQs in
/-- A relation of the slice presentation translates to a relation of `KacMoody.A`. -/
theorem ofOther_relation {y : Y} {s t : List (SignedIndex I)}
    {r : (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k}
    (hr : Canon.TwoKacMoody.Relation R deg Q y s t r) :
    ofOther k R deg α h (π y) r ∈
      ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x z => coreRel k α Q lam x z ∪ invRel k α h lam x z) (π y)
        (s.map toLetter) (t.map toLetter) := by
  have hd := ofOther_mem_cells (α := α) (h := h) (π y)
    ((Canon.TwoKacMoody.presentation R deg Q).relation_mem _ _ _ _ hr)
  cases hr
  case crossSquare i j =>
    have e : gen (Ex := InvGen h) k α (π y) [] (Gen.cross i j) [] *
        gen k α (π y) [] (Gen.cross j i) [] -
        KLRAlgebra.evalTwo (Q j i) 1 (gen k α (π y) [(1, i)] (Gen.dot j) [])
          (gen k α (π y) [] (Gen.dot i) [(1, j)]) ∈
        ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
          (fun lam x z => coreRel k α Q lam x z ∪ invRel k α h lam x z) (π y)
          [(1, i), (1, j)] [(1, i), (1, j)] := by
      have hdot := gen_dot_mem_cells (k := k) (α := α) (regEx := invReg h) (domEx := invDom h)
        (codEx := invCod h) (π y)
      have hX : gen (Ex := InvGen h) k α (π y) [] (Gen.dot i) [(1, j)] ∈
          cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) (π y)
            [(1, i), (1, j)] [(1, i), (1, j)] := hdot [] i [(1, j)]
      have hY : gen (Ex := InvGen h) k α (π y) [(1, i)] (Gen.dot j) [] ∈
          cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) (π y)
            [(1, i), (1, j)] [(1, i), (1, j)] := hdot [(1, i)] j []
      have hcross := gen_cross_mem_cells (k := k) (α := α) (regEx := invReg h) (domEx := invDom h)
        (codEx := invCod h) (π y) []
      have hT : gen (Ex := InvGen h) k α (π y) [] (Gen.cross i j) [] *
          gen k α (π y) [] (Gen.cross j i) [] ∈
          cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) (π y)
            [(1, i), (1, j)] [(1, i), (1, j)] :=
        mul_mem_cells (hcross i j []) (hcross j i [])
      have hP : ∀ p : MvPolynomial (Fin 2) k, KLRAlgebra.evalTwo p 1
          (gen (Ex := InvGen h) k α (π y) [(1, i)] (Gen.dot j) [])
          (gen k α (π y) [] (Gen.dot i) [(1, j)]) ∈
          cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) (π y)
            [(1, i), (1, j)] [(1, i), (1, j)] := fun p =>
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells
          (one_mem_cells _ _) (pow_mem_cells hY _)) (pow_mem_cells hX _))
      exact mem_ideal_of_mem (Or.inl (Or.inl ⟨i, j, rfl, rfl, rfl⟩)) (sub_mem hT (hP _))
    have e' := add_mem e (evalTwo_sub_evalPair_mem (h := h) hQs (π y) i j)
    rw [sub_add_sub_cancel] at e'
    simpa [Canon.TwoKacMoody.dotAt, ofGenerator, gen, toLetter, Canon.KLR.evalPair] using e'
  case nilHeckeRight i =>
    have key : ∀ p q : PreCell k (Letter I) (Gen I X (InvGen h)),
        q - p - 1 = -(p - q + 1) := fun p q => by abel
    refine (Submodule.neg_mem_iff _).1
      (mem_ideal_of_mem ?_ ((Submodule.neg_mem_iff _).2 hd))
    exact .inl <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, by simp [toLetter], by simp [toLetter],
        by simp [Canon.TwoKacMoody.dotAt, ofGenerator, gen, toLetter, key, neg_neg]⟩
  case cupInvOutside i m hm =>
    have hm' : ¬ m < (h i (π y)).toNat := by have := hco i y; omega
    simp [ofGenerator, hm']
  case capInvOutside i m hm =>
    have hm' : ¬ m < (-h i (π y)).toNat := by have := hco i y; omega
    simp [ofGenerator, hm']
  all_goals refine mem_ideal_of_mem ?_ hd
  case zigzagPos i =>
    exact .inl <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, by simp [toLetter], by simp [toLetter], by simp [ofGenerator, gen, toLetter]⟩
  case zigzagNeg i =>
    exact .inl <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨i, by simp [toLetter], by simp [toLetter], by simp [ofGenerator, gen, toLetter]⟩
  case nilHeckeLeft i =>
    exact .inl <| .inr <| .inr <| .inr <| .inl
      ⟨i, by simp [toLetter], by simp [toLetter],
        by simp [Canon.TwoKacMoody.dotAt, ofGenerator, gen, toLetter]⟩
  case dotSlideLeft i j hij =>
    exact .inl <| .inr <| .inl ⟨i, j, hij, by simp [toLetter], by simp [toLetter],
      by simp [Canon.TwoKacMoody.dotAt, ofGenerator, gen, toLetter]⟩
  case dotSlideRight i j hij =>
    exact .inl <| .inr <| .inr <| .inl ⟨i, j, hij, by simp [toLetter], by simp [toLetter],
      by simp [Canon.TwoKacMoody.dotAt, ofGenerator, gen, toLetter]⟩
  case braid i j l hil =>
    by_cases e : i = l
    · subst e
      obtain rfl := hil rfl
      have hQ0 : KLRAlgebra.divDiff (Q i i) 1 (gen (Ex := InvGen h) k α (π y) [] (Gen.dot i)
          [(1, i), (1, i)]) (gen k α (π y) [(1, i)] (Gen.dot i) [(1, i)])
          (gen k α (π y) [(1, i), (1, i)] (Gen.dot i) []) = 0 := by
        simp [KLRAlgebra.divDiff, hQ0 i]
      refine .inl <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨i, i, by simp [toLetter], by simp [toLetter], ?_⟩
      rw [hQ0]
      simp [ofGenerator, gen, toLetter]
    · exact .inl <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, j, l, e,
        by simp [toLetter], by simp [toLetter], by simp [ofGenerator, gen, toLetter]⟩
  case braidDifference i j hij =>
    exact .inl <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, j, by simp [toLetter], by simp [toLetter],
        by simp [Canon.TwoKacMoody.dotAt, ofGenerator, gen, toLetter, Canon.KLR.dividedDiff,
          KLRAlgebra.divDiff, Finset.sum_mul, map_sum]⟩
  case sigmaInv i j hij =>
    exact .inr <| .inl ⟨i, j, hij, by simp [toLetter], by simp [toLetter],
      by simp [Canon.TwoKacMoody.sigma, sigma, ofGenerator, gen, toLetter]⟩
  case invSigma i j hij =>
    exact .inr <| .inr <| .inl ⟨i, j, hij, by simp [toLetter], by simp [toLetter],
      by simp [Canon.TwoKacMoody.sigma, sigma, ofGenerator, gen, toLetter]⟩
  case rhoInv i =>
    refine .inr <| .inr <| .inr <| .inl ⟨i, by simp [toLetter], by simp [toLetter], ?_⟩
    rw [show (R.coroot i y).toNat = (h i (π y)).toNat by rw [hco], Finset.sum_range]
    simp [Canon.TwoKacMoody.sigma, Canon.TwoKacMoody.dottedCounit, Canon.TwoKacMoody.dotAt,
      sigma, ofGenerator, gen, toLetter, map_sum, mul_assoc, phi, psi]
    refine Finset.sum_congr rfl fun x _ => if_pos ?_
    have := x.isLt
    omega
  case invRho i =>
    refine .inr <| .inr <| .inr <| .inr <| .inl ⟨i, by simp [toLetter], by simp [toLetter], ?_⟩
    rw [show (-R.coroot i y).toNat = (-h i (π y)).toNat by rw [hco], Finset.sum_range]
    simp [Canon.TwoKacMoody.sigma, Canon.TwoKacMoody.dottedUnit, Canon.TwoKacMoody.dotAt,
      sigma, ofGenerator, gen, toLetter, map_sum, mul_assoc, chi, psi]
    refine Finset.sum_congr rfl fun x _ => if_pos ?_
    have := x.isLt
    omega
  case crossInvDottedCounit i m hm =>
    have hm' : m < (h i (π y)).toNat := by have := hco i y; omega
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, ⟨m, hm'⟩, by simp [toLetter],
      by simp, by simp [Canon.TwoKacMoody.dottedCounit, Canon.TwoKacMoody.dotAt,
        ofGenerator, gen, toLetter, psi, mul_assoc]⟩
  case cupInvSigma i m hm =>
    have hm' : m < (h i (π y)).toNat := by have := hco i y; omega
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨i, ⟨m, hm'⟩, by simp,
      by simp [toLetter], by simp [Canon.TwoKacMoody.sigma, sigma, ofGenerator, gen, toLetter,
        phi, hm']⟩
  case cupInvDottedCounit i m l hm hl =>
    have hm' : m < (h i (π y)).toNat := by have := hco i y; omega
    have hl' : l < (h i (π y)).toNat := by have := hco i y; omega
    by_cases e : m = l
    · subst e
      exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨i, ⟨m, hm'⟩, by simp, by simp,
          by simp [Canon.TwoKacMoody.dottedCounit, Canon.TwoKacMoody.dotAt, ofGenerator, gen,
            toLetter, phi, hm', mul_assoc]⟩
    · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨i, ⟨l, hl'⟩, ⟨m, hm'⟩, fun e' => e (congrArg Fin.val e').symm, by simp, by simp,
          by simp [Canon.TwoKacMoody.dottedCounit, Canon.TwoKacMoody.dotAt, ofGenerator, gen,
            toLetter, phi, hm', e, mul_assoc]⟩
  case dottedUnitCrossInv i m hm =>
    have hm' : m < (-h i (π y)).toNat := by have := hco i y; omega
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, ⟨m, hm'⟩, by simp, by simp [toLetter],
        by simp [Canon.TwoKacMoody.dottedUnit, Canon.TwoKacMoody.dotAt, ofGenerator, gen,
          toLetter, psi, mul_assoc]⟩
  case sigmaCapInv i m hm =>
    have hm' : m < (-h i (π y)).toNat := by have := hco i y; omega
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, ⟨m, hm'⟩, by simp [toLetter], by simp,
        by simp [Canon.TwoKacMoody.sigma, sigma, ofGenerator, gen, toLetter, chi, hm']⟩
  case dottedUnitCapInv i m l hm hl =>
    have hm' : m < (-h i (π y)).toNat := by have := hco i y; omega
    have hl' : l < (-h i (π y)).toNat := by have := hco i y; omega
    by_cases e : m = l
    · subst e
      exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
        .inr <| .inr
        ⟨i, ⟨m, hm'⟩, by simp, by simp,
          by simp [Canon.TwoKacMoody.dottedUnit, Canon.TwoKacMoody.dotAt, ofGenerator, gen,
            toLetter, chi, hm', mul_assoc]⟩
    · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
        .inr <| .inl
        ⟨i, ⟨m, hm'⟩, ⟨l, hl'⟩, fun e' => e (congrArg Fin.val e'), by simp, by simp,
          by simp [Canon.TwoKacMoody.dottedUnit, Canon.TwoKacMoody.dotAt, ofGenerator, gen,
            toLetter, chi, hl', e, mul_assoc]⟩

include hroot hco hQ0 hQs in
/-- The translation back sends relations over `y` to relations of `KacMoody.A` over `π y`. -/
theorem ofOther_mem_ideal {y : Y} {s t : List (SignedIndex I)}
    {m : (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k}
    (hm : m ∈ (Canon.TwoKacMoody.presentation R deg Q).relations y s t) :
    ofOther k R deg α h (π y) m ∈
      ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x z => coreRel k α Q lam x z ∪ invRel k α h lam x z) (π y)
        (s.map toLetter) (t.map toLetter) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, s', t', r, a, b, hr, ha, hb, rfl⟩ := hm
    rw [map_mul, map_mul, ofOther_whisker]
    have hr' : ofOther k R deg α h (wordAct (act α) (v.map toLetter) (π y)) r ∈
        ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
          (fun lam x z => coreRel k α Q lam x z ∪ invRel k α h lam x z)
          (wordAct (act α) (v.map toLetter) (π y)) (s'.map toLetter) (t'.map toLetter) := by
      rw [wordAct_map_toLetter (R := R) (deg := deg) hroot]
      cases hr with
      | interchange g g' m => exact ofOther_interchange _ g g' m
      | given hg => exact ofOther_relation hco hQ0 hQs hg
    refine mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' (ofOther_mem_cells _ ha) ?_)
      (ofOther_mem_cells _ hb)
    simpa using whisk_mem_ideal (u.map toLetter) (v.map toLetter) hr'
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

end Relations

end KacMoody.RouquierBridge
