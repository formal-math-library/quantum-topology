import Canon.FoamCategories.Webster.Proofs.CupCapClasses.BaseValue
import Canon.Lemmas.FloerLinks.Webster.CupCapRows
import Canon.Lemmas.FloerLinks.Webster.CupCapValues
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxClass

/-!
# The values of a cup and a cap at a row of two strands

With nothing outside a cap, the value of its bimodule at a triple is the part of the module of the
pair there, whose values are those of the form of the cap and whose class is the vector of the cup
up to the factor of the shift (Webster, Proposition 7.5 and Lemma 7.17).

## Main results

* `FloerLinks.Webster.isCupValue_zero`
* `FloerLinks.Webster.isCapValue_zero`
-/

noncomputable section

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

section Triples

variable {I : Type u}

/-- The groups of black strands of a relabelled triple are those of the triple. -/
theorem blacksAfter_relabelTriple {n : ℕ} {ls ls' : Fin n → I → ℕ} {ν ν' : Multiset I}
    (hls : ls = ls') (hν : ν = ν') (s : StendhalTriple ls ν) :
    (∀ m, kappaOrCard (relabelTriple hls hν s) m = kappaOrCard s m) ∧
      ∀ m, blacksAfter (relabelTriple hls hν s) m = blacksAfter s m := by
  subst hls hν
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Relabelling keeps graded dimensions. -/
theorem gram_relabelTriple {C : CartanDatum I} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} {D n : ℕ} {ls ls' : Fin n → I → ℕ}
    {ν ν' : Multiset I} (hls : ls = ls') (hν : ν = ν') (s t : StendhalTriple ls ν) :
    gram C Q D ls' (relabelTriple hls hν s) (relabelTriple hls hν t) = gram C Q D ls s t := by
  subst hls hν
  rfl

end Triples

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w)

/-- The values and the class of the module of a pair with dual labels. -/
theorem pairObj_capForm_and_class (hD : (D : ℤ) = C.index) (a : (I → ℕ) × Bool) {lam mu : I → ℕ}
    (hlam : lam = endLabel C w a) (hmu : mu = dualWeight C w lam) :
    (∀ t : StendhalTriple ![lam, mu] (content C w lam),
      pieceSeries t (pairObj C D Q w lam mu) = if kappaOrCard t 0 = 0 then
        algebraMap ℤ[T;T⁻¹] QSeries (capForm S.datum (col.obj a.1) a.2
          (rowVec col [(a.1, !a.2), a] [blacksAfter t 1, blacksAfter t 0])) else 0) ∧
    ∃ b : StendhalTriple ![lam, mu] (content C w lam) → QSeries,
      (∀ t, kappaOrCard t 0 ≠ 0 → b t = 0) ∧
      (∀ s, pieceSeries s (pairObj C D Q w lam mu) = ∑ t, b t * gram C Q D ![lam, mu] s t) ∧
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] cupVector S.datum (col.obj a.1) a.2 :
          QSeries ⊗[ℤ[T;T⁻¹]] (endRow col [(a.1, !a.2), a]).obj.V) =
        ∑ t, ((algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w lam) * b t)
          ⊗ₜ[ℤ[T;T⁻¹]] rowVec col [(a.1, !a.2), a] [blacksAfter t 1, blacksAfter t 0] :
          QSeries ⊗[ℤ[T;T⁻¹]] (endRow col [(a.1, !a.2), a]).obj.V) := by
  subst hlam hmu
  refine ⟨fun t => ?_, exists_boxObj_class_cupVector col a hD⟩
  split_ifs with ht
  · exact pieceSeries_boxObj_eq_capForm col a hD t ht
  · exact pieceSeries_boxObj_eq_zero_of_left C Q D w _ (show (t.kappa 0 : ℕ) ≠ 0 from ht)

variable (r : Fin 2 → (I → ℕ) × Bool)
  (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2))

omit [Fintype I] [DecidableEq I] in
include h in
/-- The two ends of a row of an arc, the right one first. -/
theorem endList_two : endList r = [((r 0).1, !(r 0).2), r 0] :=
  congrArg (fun a => [a, r 0]) (show r 1 = ((r 0).1, !(r 0).2) from h)

include h in
/-- The vector of groups in the row of an arc. -/
theorem rowCast_rowVec_two (g : [((r 0).1, !(r 0).2), r 0].map (signed col.obj) =
      rowList col.obj r) (B : List (List I)) :
    rowCast (map_endList col r) (rowVec col (endList r) B) =
        rowCast g (rowVec col [((r 0).1, !(r 0).2), r 0] B) := by
  have key : ∀ (K K' : List ((I → ℕ) × Bool)) (_ : K = K')
      (g₁ : K.map (signed col.obj) = rowList col.obj r)
      (g₂ : K'.map (signed col.obj) = rowList col.obj r),
      rowCast g₁ (rowVec col K B) = rowCast g₂ (rowVec col K' B) := by
    rintro _ _ rfl _ _
    rfl
  exact key _ _ (endList_two r h) _ g

variable (hD : (D : ℤ) = C.index) (hcap : HasCapModules C Q D w (labels C w r) 0 (0 : Multiset I))
  [Module.Finite k (RestrictScalars k
    (TensorProductAlgebra Q (labels C w r) ((0 : Multiset I) + capContent C w (labels C w r) 0))
    (capBimodule C Q D w (labels C w r) 0 (0 : Multiset I)).carrier)]
  (t : StendhalTriple (labels C w (r ∘ gapSkip 0)) (0 : Multiset I))

include hD hcap

/-- **The values at a row of two strands are the pairings of the map of the cap.** -/
theorem isCapValue_zero : IsCapValue Q D col r 0 h (0 : Multiset I) t := by
  classical
  intro Φ hΦ s'
  obtain ⟨s, rfl⟩ := (belowTriple C w (lamPlus := labels C w r)).surjective s'
  have hrel := blacksAfter_relabelTriple (capPair_eq (lamPlus := labels C w r))
    (zero_add (capContent C w (labels C w r) 0)).symm s
  refine (pieceSeries_capBimodule_projObj_zero hcap t s).trans
    (((pairObj_capForm_and_class col hD (r 0) (lam := labels C w r 0) (mu := labels C w r 1) rfl
      (labels_arc S.longest h)).1 s).trans ?_)
  have ht : gram C Q D (labels C w (r ∘ gapSkip 0)) t t = 1 := by
    refine (gram_eq_rowFun (Q := Q) hD (isTopFunctional_endTop col fun _ _ => 0) (r ∘ gapSkip 0)
      t (dif_neg (lt_irrefl 0)) t).trans ((congrArg _ ?_).trans (map_one _))
    refine (congrArg (_ * ·) (show _ = (1 : ℤ[T;T⁻¹]) from rfl)).trans ?_
    rw [mul_one]
    simp [groupWord, RedOrder.valueScale]
  have hone : ∀ c : ℤ[T;T⁻¹], Φ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] c : Completion col (r ∘ gapSkip 0)) =
      algebraMap ℤ[T;T⁻¹] QSeries c := fun c => by
    refine (congrArg Φ (show ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] c : Completion col (r ∘ gapSkip 0)) =
      algebraMap ℤ[T;T⁻¹] QSeries c • ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]]
        projectiveVector col (r ∘ gapSkip 0) t : Completion col (r ∘ gapSkip 0)) from ?_)).trans ?_
    · refine Eq.trans ?_ (algebraMap_smul QSeries c _).symm
      refine Eq.trans ?_ (TensorProduct.tmul_smul c (1 : QSeries) _)
      exact congrArg ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] ·) (mul_one c).symm
    · exact (Φ.map_smul _ _).trans
        ((congrArg (_ • ·) ((hΦ.same t).trans ht)).trans (mul_one _))
  refine Eq.trans ?_ (hone _).symm
  have hs' : kappaOrCard (belowTriple C w (lamPlus := labels C w r) s) 0 = kappaOrCard s 0 :=
    hrel.1 0
  split_ifs with hs
  · refine congrArg _ ?_
    have hB : groupList r (belowTriple C w (lamPlus := labels C w r) s) =
        [blacksAfter s 1, blacksAfter s 0] := congrArg₂ List.cons (hrel.2 1)
      (congrArg (fun x => [x]) (hrel.2 0))
    refine Eq.symm ((congrArg _ ((projectiveVector_eq_rowVec col r _ (hs'.trans hs)).trans
      ((congrArg (fun B => rowCast (map_endList col r) (rowVec col (endList r) B)) hB).trans
        (rowCast_rowVec_two col r h (rowList_two col r 0 h).symm _)))).trans ?_)
    exact rtHom_cap_two col r 0 h _
  · rw [show projectiveVector col r (belowTriple C w (lamPlus := labels C w r) s) = 0 from
      if_neg (fun e => hs (hs'.symm.trans e))]
    exact ((congrArg (algebraMap ℤ[T;T⁻¹] QSeries) (map_zero _)).trans (map_zero _)).symm

/-- **The values at a row of two strands have the class of the cup.** -/
theorem isCupValue_zero : IsCupValue Q D col r 0 h (0 : Multiset I) t := by
  classical
  obtain ⟨-, b, hb0, hb, hvec⟩ :=
    pairObj_capForm_and_class (Q := Q) col hD (r 0) (lam := labels C w r 0)
      (mu := labels C w r 1) rfl (labels_arc S.longest h)
  set e := belowTriple C w (lamPlus := labels C w r)
  refine ⟨fun u => b (e.symm u), fun s' => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := e.surjective s'
    refine (pieceSeries_capBimodule_projObj_zero hcap t s).trans ((hb s).trans ?_)
    refine Eq.trans ?_ (e.sum_comp fun u => b (e.symm u) * gram C Q D (labels C w r) u (e s))
    exact Finset.sum_congr rfl fun u _ => congrArg₂ (· * ·) (congrArg b (e.symm_apply_apply u).symm)
      ((gram_comm s u).trans (gram_relabelTriple _ _ u s).symm)
  let cast := rowCast (rowList_two col r 0 h).symm
  let T := cast.lTensor QSeries
  refine (congrArg ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] ·) (rtHom_cup_two col r 0 h)).trans ?_
  refine (congrArg T hvec).trans ((map_sum T _ _).trans ?_)
  refine Eq.trans ?_ (e.sum_comp fun u =>
    ((algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w (labels C w r 0)) * b (e.symm u))
      ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r u : Completion col r))
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Eq.trans ?_ (congrArg (fun v => ((algebraMap ℤ[T;T⁻¹] QSeries
    (cupFactor C D w (labels C w r 0)) * b v) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r (e u) :
      Completion col r)) (e.symm_apply_apply u).symm)
  have hrel := blacksAfter_relabelTriple (capPair_eq (lamPlus := labels C w r))
    (zero_add (capContent C w (labels C w r) 0)).symm u
  by_cases hu : kappaOrCard u 0 = 0
  · refine congrArg (fun y =>
      ((algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w (labels C w r 0)) * b u)
        ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r)) ?_
    have hB : groupList r (e u) = [blacksAfter u 1, blacksAfter u 0] :=
      congrArg₂ List.cons (hrel.2 1) (congrArg (fun x => [x]) (hrel.2 0))
    exact ((projectiveVector_eq_rowVec col r (e u) ((hrel.1 0).trans hu)).trans
      ((congrArg (fun B => rowCast (map_endList col r) (rowVec col (endList r) B)) hB).trans
        (rowCast_rowVec_two col r h (rowList_two col r 0 h).symm _))).symm
  · rw [hb0 u hu, mul_zero]
    exact (congrArg T (TensorProduct.zero_tmul _ _)).trans
      ((map_zero T).trans (TensorProduct.zero_tmul _ _).symm)

end FloerLinks.Webster
