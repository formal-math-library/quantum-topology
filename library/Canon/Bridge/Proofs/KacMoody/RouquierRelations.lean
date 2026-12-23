/-
The two presentations of Rouquier's 2-Kac–Moody algebra have the same relations.
-/
import Canon.Bridge.Proofs.KacMoody.RouquierTranslate
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence

/-!
# The relations of the two presentations of Rouquier's 2-Kac–Moody algebra agree

The translations `KacMoody.RouquierBridge.toOther` and `KacMoody.RouquierBridge.ofOther` send
relations to relations. The quiver Hecke relation of a double crossing is written with the two
variables in opposite orders, so it needs that dots on different strands commute.
-/

universe u v v' w w'

noncomputable section

namespace KacMoody.RouquierBridge

open PresentedBicategory
open Canon (GeneralizedCartanMatrix GeneralizedRootDatum SignedIndex TwoPresentation
  GradedTwoQuiver)

section Powers

variable {I : Type u} {Y : Type v'} [AddCommGroup Y] {Γ : Type w'} [AddCommGroup Γ]
  {k : Type w} [CommRing k] {L : Type u} {S : TwoPresentation k L Y Γ}

/-- Powers of two endomorphisms that commute up to relations commute up to relations. -/
theorem pow_mul_pow_congr {y : Y} {x : List L} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k x x) (hb : b ∈ S.quiver.diagrams k x x)
    (hab : S.Congr y x x (a * b) (b * a)) (m n : ℕ) :
    S.Congr y x x (a ^ m * b ^ n) (b ^ n * a ^ m) := by
  have h1 : ∀ m, S.Congr y x x (a ^ m * b) (b * a ^ m) := by
    intro m
    induction m with
    | zero => exact TwoPresentation.Congr.of_eq (by simp)
    | succ m ih =>
      refine TwoPresentation.Congr.trans (b := a ^ m * (b * a)) ?_ ?_
      · have := hab.mul_left (GradedTwoQuiver.pow_mem_diagrams ha m)
        simpa [pow_succ, mul_assoc] using this
      · have := ih.mul_right ha
        simpa [pow_succ, mul_assoc] using this
  induction n with
  | zero => exact TwoPresentation.Congr.of_eq (by simp)
  | succ n ih =>
    refine TwoPresentation.Congr.trans (b := b ^ n * a ^ m * b) ?_ ?_
    · have := ih.mul_right hb
      simpa [pow_succ, mul_assoc] using this
    · have := (h1 m).mul_left (GradedTwoQuiver.pow_mem_diagrams hb n)
      simpa [pow_succ, mul_assoc] using this

end Powers

section Relations

variable {I : Type u} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  {Γ : Type w'} [AddCommGroup Γ] {k : Type w} [CommRing k]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C Y}
  {deg : Y → Canon.TwoKacMoody.Generator I → Γ}
  {α : I → X} {h : I → X →+ ℤ} {π : Y →+ X} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The image of `KacMoody.sigma`. -/
theorem toOther_sigma (lam : X) (i j : I) :
    toOther k R deg h (sigma k α lam i j) = Canon.TwoKacMoody.sigma k R deg i j := by
  simp [sigma, gen, Canon.TwoKacMoody.sigma, toGenerator, Gen.unit, Gen.cross, Gen.counit]

/-- The two dots on a pair of upward strands commute up to relations. -/
theorem dot_congr_dot (y : Y) (i j : I) :
    (Canon.TwoKacMoody.presentation R deg Q).Congr y [SignedIndex.pos i, .pos j]
      [SignedIndex.pos i, .pos j]
      (Canon.TwoKacMoody.dotAt k R deg [] i [.pos j] *
        Canon.TwoKacMoody.dotAt k R deg [.pos i] j [])
      (Canon.TwoKacMoody.dotAt k R deg [.pos i] j [] *
        Canon.TwoKacMoody.dotAt k R deg [] i [.pos j]) := by
  refine Submodule.subset_span ⟨[], [], _, _, _, 1, 1,
    TwoPresentation.LocalRelation.interchange _ (Canon.TwoKacMoody.Generator.dot i)
      (Canon.TwoKacMoody.Generator.dot j) [], ?_, ?_, ?_⟩
  · exact GradedTwoQuiver.one_mem_diagrams _
  · exact GradedTwoQuiver.one_mem_diagrams _
  · simp [Canon.TwoKacMoody.dotAt, Canon.TwoKacMoody.Generator.source,
      Canon.TwoKacMoody.Generator.target]

/-- A two-variable polynomial with its variables exchanged, at two dots in the other order, has
the same value up to relations. -/
theorem evalTwo_congr_evalPair (y : Y) (i j : I)
    (hQs : MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i) :
    (Canon.TwoKacMoody.presentation R deg Q).Congr y [SignedIndex.pos i, .pos j]
      [SignedIndex.pos i, .pos j]
      (KLRAlgebra.evalTwo (Q j i) 1 (Canon.TwoKacMoody.dotAt k R deg [.pos i] j [])
        (Canon.TwoKacMoody.dotAt k R deg [] i [.pos j]))
      (Canon.KLR.evalPair (Q i j) (Canon.TwoKacMoody.dotAt k R deg [] i [.pos j])
        (Canon.TwoKacMoody.dotAt k R deg [.pos i] j [])) := by
  classical
  rw [← hQs]
  unfold KLRAlgebra.evalTwo Canon.KLR.evalPair
  rw [MvPolynomial.support_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective,
    Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective
      (Equiv.swap (0 : Fin 2) 1).injective hab)]
  unfold TwoPresentation.Congr
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e _ => ?_
  have h0 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e) 0 = e 1 := by
    simp
  have h1 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e) 1 = e 0 := by
    simp
  rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective, one_mul,
    h0, h1, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  refine TwoPresentation.Congr.symm (pow_mul_pow_congr ?_ ?_ (dot_congr_dot y i j) _ _)
  · exact GradedTwoQuiver.slice_mem_diagrams_of_eq _ _ _ rfl rfl
  · exact GradedTwoQuiver.slice_mem_diagrams_of_eq _ _ _ rfl rfl

variable (hroot : ∀ i, π (R.root i) = α i) (hco : ∀ i y, h i (π y) = R.coroot i y)
  (hQ0 : ∀ i, Q i i = 0) (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)

include hQ0 hQs in
/-- The quiver Hecke and duality relations translate to relations. -/
theorem toOther_coreRel {y : Y} {s t : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hρ : ρ ∈ coreRel k α Q (π y) s t) :
    toOther k R deg h ρ ∈
      (Canon.TwoKacMoody.presentation R deg Q).relations y (s.map toSigned) (t.map toSigned) := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, l, hil, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩
  · have h1 := TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
      (Canon.TwoKacMoody.Relation.crossSquare (R := R) (deg := deg) (Q := Q) y i j)
    have h2 := evalTwo_congr_evalPair (R := R) (deg := deg) y i j (hQs i j)
    have e := sub_mem h1 h2
    rw [sub_sub, add_sub_cancel] at e
    simpa [gen, toGenerator, Gen.cross, Gen.dot, Canon.TwoKacMoody.dotAt,
      KLRAlgebra.evalTwo, map_sum] using e
  · simpa [gen, toGenerator, Gen.cross, Gen.dot, Canon.TwoKacMoody.dotAt] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.dotSlideLeft (R := R) (deg := deg) (Q := Q) y hij)
  · simpa [gen, toGenerator, Gen.cross, Gen.dot, Canon.TwoKacMoody.dotAt] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.dotSlideRight (R := R) (deg := deg) (Q := Q) y hij)
  · simpa [gen, toGenerator, Gen.cross, Gen.dot, Canon.TwoKacMoody.dotAt] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.nilHeckeLeft (R := R) (deg := deg) (Q := Q) y i)
  · have e := neg_mem (TwoPresentation.Congr.of_relation
      (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.nilHeckeRight (R := R) (deg := deg) (Q := Q) y i))
    have key : ∀ p q : (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k,
        p - q + 1 = -(q - p - 1) := fun p q => by abel
    simpa [gen, toGenerator, Gen.cross, Gen.dot, Canon.TwoKacMoody.dotAt, key] using e
  · simpa [gen, toGenerator, Gen.cross] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.braid (R := R) (deg := deg) (Q := Q) y i j l
          (fun e => absurd e hil))
  · by_cases hij : i = j
    · subst hij
      simpa [gen, toGenerator, Gen.cross, KLRAlgebra.divDiff, hQ0] using
        TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
          (Canon.TwoKacMoody.Relation.braid (R := R) (deg := deg) (Q := Q) y i i i
            (fun _ => rfl))
    · simpa [gen, toGenerator, Gen.cross, Gen.dot, Canon.TwoKacMoody.dotAt,
        KLRAlgebra.divDiff, Canon.KLR.dividedDiff, Finset.sum_mul, map_sum] using
        TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
          (Canon.TwoKacMoody.Relation.braidDifference (R := R) (deg := deg) (Q := Q) y hij)
  · simpa [gen, toGenerator, Gen.unit, Gen.counit] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.zigzagPos (R := R) (deg := deg) (Q := Q) y i)
  · simpa [gen, toGenerator, Gen.unit, Gen.counit] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.zigzagNeg (R := R) (deg := deg) (Q := Q) y i)

include hco in
/-- The inversion relations translate to relations. -/
theorem toOther_invRel {y : Y} {s t : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hρ : ρ ∈ invRel k α h (π y) s t) :
    toOther k R deg h ρ ∈
      (Canon.TwoKacMoody.presentation R deg Q).relations y (s.map toSigned) (t.map toSigned) := by
  rcases hρ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  all_goals
    have hco' : ∀ n : Fin (h i (π y)).toNat, ((n : ℕ) : ℤ) < R.coroot i y := fun n => by
      have h1 := n.isLt
      have h2 := hco i y
      omega
    have hco'' : ∀ n : Fin (-h i (π y)).toNat, ((n : ℕ) : ℤ) < -R.coroot i y := fun n => by
      have h1 := n.isLt
      have h2 := hco i y
      omega
  · simpa [toOther_sigma, psi, toGenerator, Gen.extra] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.sigmaInv (R := R) (deg := deg) (Q := Q) y hij)
  · simpa [toOther_sigma, psi, toGenerator, Gen.extra] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.invSigma (R := R) (deg := deg) (Q := Q) y hij)
  · have e := TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
      (Canon.TwoKacMoody.Relation.rhoInv (R := R) (deg := deg) (Q := Q) y i)
    rw [show (R.coroot i y).toNat = (h i (π y)).toNat by rw [hco],
      Finset.sum_range] at e
    simpa [toOther_sigma, psi, phi, gen, toGenerator, Gen.extra, Gen.counit, Gen.dot,
      Canon.TwoKacMoody.dottedCounit, Canon.TwoKacMoody.dotAt, map_sum, mul_assoc] using e
  · have e := TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
      (Canon.TwoKacMoody.Relation.invRho (R := R) (deg := deg) (Q := Q) y i)
    rw [show (-R.coroot i y).toNat = (-h i (π y)).toNat by rw [hco],
      Finset.sum_range] at e
    simpa [toOther_sigma, psi, chi, gen, toGenerator, Gen.extra, Gen.unit,
      Gen.dot, Canon.TwoKacMoody.dottedUnit, Canon.TwoKacMoody.dotAt, map_sum, mul_assoc] using e
  · simpa [psi, gen, toGenerator, Gen.extra, Gen.dot, Gen.counit,
      Canon.TwoKacMoody.dottedCounit, Canon.TwoKacMoody.dotAt, mul_assoc] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.crossInvDottedCounit (R := R) (deg := deg) (Q := Q) y i n
          (hco' n))
  · simpa [toOther_sigma, phi, toGenerator, Gen.extra] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.cupInvSigma (R := R) (deg := deg) (Q := Q) y i n (hco' n))
  · simpa [phi, gen, toGenerator, Gen.extra, Gen.dot, Gen.counit, Fin.val_inj, hmn.symm,
      Canon.TwoKacMoody.dottedCounit, Canon.TwoKacMoody.dotAt, mul_assoc] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.cupInvDottedCounit (R := R) (deg := deg) (Q := Q) y i n m
          (hco' n) (hco' m))
  · simpa [phi, gen, toGenerator, Gen.extra, Gen.dot, Gen.counit,
      Canon.TwoKacMoody.dottedCounit, Canon.TwoKacMoody.dotAt, mul_assoc] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.cupInvDottedCounit (R := R) (deg := deg) (Q := Q) y i n n
          (hco' n) (hco' n))
  · simpa [toOther_sigma, chi, toGenerator, Gen.extra] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.sigmaCapInv (R := R) (deg := deg) (Q := Q) y i n (hco'' n))
  · simpa [psi, gen, toGenerator, Gen.extra, Gen.dot, Gen.unit,
      Canon.TwoKacMoody.dottedUnit, Canon.TwoKacMoody.dotAt, mul_assoc] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.dottedUnitCrossInv (R := R) (deg := deg) (Q := Q) y i n
          (hco'' n))
  · simpa [chi, gen, toGenerator, Gen.extra, Gen.dot, Gen.unit, Fin.val_inj, hmn,
      Canon.TwoKacMoody.dottedUnit, Canon.TwoKacMoody.dotAt, mul_assoc] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.dottedUnitCapInv (R := R) (deg := deg) (Q := Q) y i m n
          (hco'' m) (hco'' n))
  · simpa [chi, gen, toGenerator, Gen.extra, Gen.dot, Gen.unit,
      Canon.TwoKacMoody.dottedUnit, Canon.TwoKacMoody.dotAt, mul_assoc] using
      TwoPresentation.Congr.of_relation (S := Canon.TwoKacMoody.presentation R deg Q)
        (Canon.TwoKacMoody.Relation.dottedUnitCapInv (R := R) (deg := deg) (Q := Q) y i n n
          (hco'' n) (hco'' n))

/-- An interchange translates to a relation. -/
theorem toOther_exch {a : X} {y : Y} {s t : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hρ : ρ ∈ exch k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      a s t) :
    toOther k R deg h ρ ∈
      (Canon.TwoKacMoody.presentation R deg Q).relations y (s.map toSigned) (t.map toSigned) := by
  obtain ⟨p, g, q, g', r, h1, h2, rfl⟩ := hρ
  obtain ⟨-, -, rfl, h1'⟩ := h1
  obtain ⟨-, -, -, rfl⟩ := h1'
  refine Submodule.subset_span ⟨p.map toSigned, r.map toSigned, _, _, _, 1, 1,
    TwoPresentation.LocalRelation.interchange _ (toGenerator h g) (toGenerator h g')
      (q.map toSigned), ?_, ?_, ?_⟩
  · convert GradedTwoQuiver.one_mem_diagrams (k := k) _ using 2
    simp [source_toGenerator]
  · convert GradedTwoQuiver.one_mem_diagrams (k := k) _ using 2
    simp [target_toGenerator]
  · simp [source_toGenerator, target_toGenerator, GradedTwoQuiver.whisker_slice]

include hroot hco hQ0 hQs in
/-- The translation sends the relations of `KacMoody.A` over `π y` to relations over `y`. -/
theorem toOther_mem_relations {y : Y} {s t : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hm : m ∈ ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (fun lam x z => coreRel k α Q lam x z ∪ invRel k α h lam x z) (π y) s t) :
    toOther k R deg h m ∈
      (Canon.TwoKacMoody.presentation R deg Q).relations y (s.map toSigned) (t.map toSigned) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', z', ρ, A, B, hρR, hρ, hA, hB, rfl⟩ := hm
    rw [map_mul, map_mul, toOther_whisk]
    rw [wordAct_eq (R := R) (deg := deg) hroot] at hρR
    have hρ' : toOther k R deg h ρ ∈ (Canon.TwoKacMoody.presentation R deg Q).relations
        (y + (Canon.TwoKacMoody.quiver R deg).pathWeight (v.map toSigned))
        (x'.map toSigned) (z'.map toSigned) := by
      rcases hρR with (hρR | hρR) | hρR
      · exact toOther_coreRel hQ0 hQs hρR
      · exact toOther_invRel hco hρR
      · exact toOther_exch hρR
    refine TwoPresentation.mul_mem_relations_right (TwoPresentation.mul_mem_relations_left
      (toOther_mem_diagrams hA) ?_) (toOther_mem_diagrams hB)
    simpa using TwoPresentation.whisker_mem_relations (S := Canon.TwoKacMoody.presentation R deg Q)
      (u.map toSigned) (v.map toSigned) rfl hρ'
  | zero => simp
  | add m m' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
  | smul c m _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

end Relations

end KacMoody.RouquierBridge
