import Canon.FoamCategories.Webster.Proofs.ForcedCapScalar
import Canon.Lemmas.FloerLinks.Webster.CapQuotient

/-!
# The relation of a cap with a scalar is redundant

In Webster's Definition 7.15 a black strand passes under a cap to the left by (7.28), without a
scalar, and to the right by (7.27), with a product of coefficients of the parameters. The second
relation follows from the first and from those of the box. So the bimodule `K` of a coevaluation
has a presentation in which no such scalar occurs, and the order of the indices of these
coefficients plays no part in it.

## Main definitions

* `FoamCat.Webster.IsUnscaledCapRelation`: the relations other than (7.27).

## Main results

* `FoamCat.Webster.fromLeft_mem_of_fromRight`: (7.27) follows from (7.28) and the relations of the
  box.
* `FoamCat.Webster.exists_equiv_coevaluationBimodule`: `K` is given by the relations other than
  (7.27), as a graded module.
* `FoamCat.Webster.capClassOf_eq_zero_iff`: the same for a single element.
* `FoamCat.Webster.span_isCapRelation_eq`: (7.27) follows from the other relations.
* `FoamCat.Webster.hasCapLoops_of_isLongestWord`: a loop under the cap is the scalar.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace FoamCat.Webster

open FloerLinks.Webster KLR KLR.CupCap QuantumGroup FurtherNotions.WebsterCapScalar

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)} {ν : Multiset I}

section Relations

variable [DecidableEq I] (C : CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)

/-- The relations on the generator of `K` other than (7.27), the only one with a product of
coefficients of the parameters. -/
inductive IsUnscaledCapRelation : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) → Prop
  /-- The generator is the sum of the caps with their maximum at all the places. -/
  | unit : IsUnscaledCapRelation (1 - ∑ᶠ x : CapPlace lamPlus j ν, capTensor C Q w 1 x 1)
  /-- The strands that leave the maximum act on `L_μ`. -/
  | box (x : CapPlace lamPlus j ν)
      (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)))
      (hv : boxElement C Q D w v = 0) :
      IsUnscaledCapRelation (capTensor C Q w 1 x (insertDiagram x v))
  /-- A dot outside the cap moves past the height of the maximum. -/
  | dot (x : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)) :
      IsUnscaledCapRelation
        (capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b x.triple)) x 1 -
          capTensor C Q w 1 x
            (dotAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x))
  /-- A crossing of black strands on one side of the cap moves past the height of the
  maximum. -/
  | cross (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν - 1))
      (h : x.triple.Adjacent b) (hy : y.triple = x.triple.swap b) (hpos : y.pos = x.pos)
      (hb : x.SameSide b) :
      IsUnscaledCapRelation
        (capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.cross Q _ b x.triple h)) x
            1 - capTensor C Q w 1 y
          (crossAt Q lamPlus (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x))
  /-- A crossing towards the left of a black and a red strand moves past the height of the
  maximum. -/
  | up (x y : CapPlace lamPlus j ν) (m : Fin l) (h : x.triple.Step m y.triple)
      (hpos : y.pos = x.pos) :
      IsUnscaledCapRelation
        (capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) x 1 -
          capTensor C Q w 1 y (redAt Q lamPlus (gapSkip j m) * capIdem C Q w x))
  /-- A crossing towards the right of a black and a red strand moves past the height of the
  maximum. -/
  | down (x y : CapPlace lamPlus j ν) (m : Fin l) (h : x.triple.Step m y.triple)
      (hpos : y.pos = x.pos) :
      IsUnscaledCapRelation
        (capTensor C Q w (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)) y 1 -
          capTensor C Q w 1 x (redAt Q lamPlus (gapSkip j m) * capIdem C Q w y))
  /-- (7.28): the strand on the right of the maximum that crosses under the cap to its left is
  the strand on the left of the maximum. -/
  | fromRight (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν))
      (hy : y.triple = x.triple) (hp : x.Passes y b)
      (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
      IsUnscaledCapRelation
        (capTensor C Q w 1 x (insertDiagram x v * chainFromRight C Q w x y) -
          capTensor C Q w 1 y (insertDiagram y v))

variable {C Q D w}

/-- The relations are those without a scalar and (7.27). -/
theorem isCapRelation_iff {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)} :
    IsCapRelation C Q D w z ↔ IsUnscaledCapRelation C Q D w z ∨
      ∃ (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)) (v : _),
        y.triple = x.triple ∧ y.Passes x b ∧
          z = capTensor C Q w 1 x (insertDiagram x v * chainFromLeft C Q w y) -
            capScalar C Q w lamPlus j (x.triple.seq b) •
              capTensor C Q w 1 y (insertDiagram y v) := by
  constructor
  · intro h
    cases h with
    | unit => exact .inl .unit
    | box x v hv => exact .inl (.box x v ((boxElement_eq_zero_iff v).2 hv))
    | dot x b => exact .inl (.dot x b)
    | cross x y b h hy hpos hb => exact .inl (.cross x y b h hy hpos hb)
    | up x y m h hpos => exact .inl (.up x y m h hpos)
    | down x y m h hpos => exact .inl (.down x y m h hpos)
    | fromLeft x y b hy hp v => exact .inr ⟨x, y, b, v, hy, hp, rfl⟩
    | fromRight x y b hy hp v => exact .inl (.fromRight x y b hy hp v)
  · rintro (h | ⟨x, y, b, v, hy, hp, rfl⟩)
    · cases h with
      | unit => exact .unit
      | box x v hv => exact .box x v ((boxElement_eq_zero_iff v).1 hv)
      | dot x b => exact .dot x b
      | cross x y b h hy hpos hb => exact .cross x y b h hy hpos hb
      | up x y m h hpos => exact .up x y m h hpos
      | down x y m h hpos => exact .down x y m h hpos
      | fromRight x y b hy hp v => exact .fromRight x y b hy hp v
    · exact .fromLeft x y b hy hp v

end Relations

section Ideals

variable [DecidableEq I] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  {D : ℕ} {w : List I}
  {J : Submodule (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))}

omit [DecidableEq I] in
/-- In a left ideal with the relation (7.28) the cap at `x` is the cap at `y` with a strand that
crosses under it. -/
theorem capTensor_chainFromRight_mul_sub_mem_iff {x y : CapPlace lamPlus j ν}
    (h : capTensor C Q w 1 y (chainFromRight C Q w y x) - capTensor C Q w 1 x 1 ∈ J)
    (z z' : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) (s : k) :
    capTensor C Q w 1 y (chainFromRight C Q w y x * z - s • z') ∈ J ↔
      capTensor C Q w 1 x z - s • capTensor C Q w 1 y z' ∈ J := by
  have h' := Submodule.smul_mem J ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
    TensorProductAlgebra.flip Q lamPlus z) h
  rw [smul_eq_mul, mul_sub, one_tmul_mul_capTensor, one_tmul_mul_capTensor, one_mul] at h'
  rw [capTensor_sub, capTensor_smul]
  exact ⟨fun h₁ => by simpa using sub_mem h₁ h', fun h₁ => by simpa using add_mem h' h₁⟩

variable [Fintype I] [Fact (IsParameterPolynomials C Q)]

/-- **(7.27) follows from (7.28) and the relations of the box.** -/
theorem fromLeft_mem_of_fromRight (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc))
    (hbox : ∀ (x : CapPlace lamPlus j ν) v, boxElement C Q D w v = 0 →
      capTensor C Q w 1 x (insertDiagram x v) ∈ J)
    {x y : CapPlace lamPlus j ν} {b : Fin (Multiset.card ν)} (hy : y.triple = x.triple)
    (hp : y.Passes x b)
    (hright : capTensor C Q w 1 y (chainFromRight C Q w y x) - capTensor C Q w 1 x 1 ∈ J)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    capTensor C Q w 1 x (insertDiagram x v * chainFromLeft C Q w y) -
      capScalar C Q w lamPlus j (x.triple.seq b) • capTensor C Q w 1 y (insertDiagram y v) ∈ J := by
  refine (capTensor_chainFromRight_mul_sub_mem_iff hright _ _ _).1
    (capTensor_mem_of_mem_boxKilled hbox
      (((hasCapModules_of_isLongestWord C Q D w lamPlus j hw hdual ν y).1 _).1
        ((capTensor_chainFromRight_mul_sub_mem_iff ?_ _ _ _).2
          (mem_capRelations D (.fromLeft x y b hy hp v)))))
  have h := mem_capRelations D (.fromRight (C := C) (Q := Q) (w := w) y x b hy.symm hp 1)
  rwa [map_one, map_one, one_mul] at h

variable (D) in
/-- The left ideal of the relations is spanned by those other than (7.27). -/
theorem capRelations_eq_span_unscaled (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) :
    capRelations C Q D w lamPlus j ν = Ideal.span {z | IsUnscaledCapRelation C Q D w z} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun z hz =>
    mem_capRelations D (isCapRelation_iff.2 (.inl hz)))
  rw [capRelations_eq_span hw hdual, Submodule.span_le]
  intro z hz
  rcases isCapRelation_iff.1 hz with hz | ⟨x, y, b, v, hy, hp, rfl⟩
  · exact Submodule.subset_span hz
  · refine fromLeft_mem_of_fromRight hw hdual
      (fun x v hv => Submodule.subset_span (.box x v hv)) hy hp ?_ v
    have h := Submodule.subset_span (R := TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      (s := {z | IsUnscaledCapRelation C Q D w z})
      (IsUnscaledCapRelation.fromRight y x b hy.symm hp 1)
    rwa [map_one, map_one, one_mul] at h

/-- **The bimodule `K` of a coevaluation is given by the relations other than (7.27)**: an element
of `T^λ ⊗ T^{λ⁺}` kills the generator if and only if it lies in the left ideal of those relations.
So `K` does not depend on the scalar of (7.27). -/
theorem capClassOf_eq_zero_iff (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc))
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)} :
    (capClassOf z : coevaluationBimodule C Q D w lamPlus j ν) = 0 ↔
      z ∈ Ideal.span {z | IsUnscaledCapRelation C Q D w z} := by
  rw [← capRelations_eq_span_unscaled D hw hdual]
  exact Submodule.Quotient.mk_eq_zero _

/-- **The relation (7.27) of `K` follows from the others**: the relations on the generator span the
same left ideal as those other than (7.27). -/
theorem span_isCapRelation_eq (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) :
    Ideal.span {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) | IsCapRelation C Q D w z} =
      Ideal.span {z | IsUnscaledCapRelation C Q D w z} :=
  (capRelations_eq_span hw hdual).symm.trans (capRelations_eq_span_unscaled D hw hdual)

/-- **The bimodule `K` of a coevaluation is `T^λ ⊗ T^{λ⁺}` modulo the relations other than (7.27)**,
its degrees being those of that algebra less the degree of the box. So it does not depend on the
scalar of (7.27), nor on the order of the indices there. -/
theorem exists_equiv_coevaluationBimodule (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) :
    ∃ e : coevaluationBimodule C Q D w lamPlus j ν ≃ₗ[TensorProductAlgebra Q
            (lamPlus ∘ gapSkip j) ν ⊗[k] TensorProductAlgebra Q lamPlus
              (ν + capContent C w lamPlus j)]
          (_ ⧸ Ideal.span {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
              TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) |
            IsUnscaledCapRelation C Q D w z}),
      ∀ n x, x ∈ (coevaluationBimodule C Q D w lamPlus j ν).deg n ↔
        ∃ z ∈ capGrading C Q D w lamPlus j ν (n + D * boxShift C w (lamPlus j.castSucc)),
          e x = Submodule.Quotient.mk z := by
  let e := Submodule.quotEquivOfEq _ _ (capRelations_eq_span_unscaled (Q := Q) (ν := ν) D hw hdual)
  refine ⟨e, fun n x => ?_⟩
  rw [← sub_neg_eq_add]
  exact exists_congr fun z =>
    and_congr_right fun _ => ⟨fun h => h ▸ rfl, fun h => e.injective h.symm⟩

/-- **A loop under the cap is the scalar** (Webster, Lemma 7.16): a black strand that passes under
the cap and back is the straight one times `capScalar`, modulo what the box kills. -/
theorem hasCapLoops_of_isLongestWord (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) :
    HasCapLoops C Q D w lamPlus j ν := by
  intro p q b hpq hp
  have hR : capTensor C Q w 1 p (chainFromRight C Q w p q) - capTensor C Q w 1 q 1 ∈
      capRelations C Q D w lamPlus j ν := by
    have h := mem_capRelations D (.fromRight (C := C) (Q := Q) (w := w) p q b hpq.symm hp 1)
    rwa [map_one, map_one, one_mul] at h
  have hL : capTensor C Q w 1 q (chainFromLeft C Q w p) -
      capScalar C Q w lamPlus j (p.triple.seq b) • capTensor C Q w 1 p 1 ∈
        capRelations C Q D w lamPlus j ν := by
    have h := mem_capRelations D (.fromLeft (C := C) (Q := Q) (w := w) q p b hpq hp 1)
    rwa [map_one, map_one, one_mul, ← hpq] at h
  have hone : ∀ x : CapPlace lamPlus j ν, capTensor C Q w 1 x (capIdem C Q w x) =
      capTensor C Q w 1 x 1 := fun x => by rw [capTensor, capTensor, capIdem_mul_self, mul_one]
  constructor
  · refine ((hasCapModules_of_isLongestWord C Q D w lamPlus j hw hdual ν p).1 _).1
      ((capTensor_chainFromRight_mul_sub_mem_iff hR _ _ _).2 ?_)
    rwa [hone]
  · refine ((hasCapModules_of_isLongestWord C Q D w lamPlus j hw hdual ν q).1 _).1 ?_
    have h := add_mem (Submodule.smul_mem _ ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
      ⊗ₜ[k] TensorProductAlgebra.flip Q lamPlus (chainFromRight C Q w p q)) hL)
      (Submodule.smul_of_tower_mem _ (capScalar C Q w lamPlus j (p.triple.seq b)) hR)
    rwa [smul_eq_mul, mul_sub, mul_smul_comm, one_tmul_mul_capTensor, one_tmul_mul_capTensor,
      one_mul, smul_sub, sub_add_sub_cancel, ← hone, ← capTensor_smul, ← capTensor_sub] at h

end Ideals

end FoamCat.Webster

end
