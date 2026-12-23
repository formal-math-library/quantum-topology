import Canon.FoamCategories.Webster.Proofs.CupCapClasses.StrandProjective
import Canon.Lemmas.FloerLinks.Webster.CupCapRows
import Canon.Lemmas.FloerLinks.Webster.CupCapValues
import Canon.Lemmas.FloerLinks.Webster.DerivedTensorExact
import Canon.Lemmas.FloerLinks.Webster.Proofs.ProjectiveSpan

/-!
# The values of a cup after a straight strand is added

A black or red strand added on the right of the strands above a cup takes values that have the
class of the cup to such values, as the frames of straight strands carry the values and the map of
the cup commutes with the operators `F_i` and with an end on the right.

## Main results

* `FloerLinks.Webster.capValue_addStrand`, `FloerLinks.Webster.capValue_addRed`
* `FloerLinks.Webster.IsCupValue.addStrand`
* `FloerLinks.Webster.IsCupValue.addRed`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

/-- A linear map takes a combination of vectors to the combination of their images. -/
theorem baseChange_sum_tmul {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {r' : Fin m → (I → ℕ) × Bool}
    (f : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V →ₗ[ℤ[T;T⁻¹]]
      (RibbonDiagramB.obj (rowObj col.obj r')).obj.V) {ι : Type*} [Fintype ι]
    {y : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V} (a : ι → QSeries)
    (v : ι → (RibbonDiagramB.obj (rowObj col.obj r)).obj.V)
    (h : ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r) =
      ∑ u, (a u ⊗ₜ[ℤ[T;T⁻¹]] v u : Completion col r)) :
    ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] f y : Completion col r') =
      ∑ u, (a u ⊗ₜ[ℤ[T;T⁻¹]] f (v u) : Completion col r') :=
  (congrArg (f.lTensor QSeries) h).trans ((map_sum (f.lTensor QSeries) _ _).trans rfl)

/-- A combination over the old triples is one over the new ones. -/
theorem exists_fiberwise {n : ℕ} {r : Fin n → (I → ℕ) × Bool} {ν : Multiset I} {α : Type*}
    [Fintype α] (ι : α → StendhalTriple (labels C w r) ν) (b : α → QSeries) (c : QSeries) :
    ∃ b' : StendhalTriple (labels C w r) ν → QSeries,
      (∀ f : StendhalTriple (labels C w r) ν → QSeries,
        ∑ u, b' u * f u = ∑ u, b u * f (ι u)) ∧
      ∑ u, ((c * b' u) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r u : Completion col r) =
        ∑ u, ((c * b u) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r (ι u) : Completion col r) := by
  classical
  refine ⟨fun v => ∑ u ∈ Finset.univ.filter (ι · = v), b u, fun f => ?_, ?_⟩
  · simp only [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ ι fun u => b u * f (ι u)]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u hu => by
      rw [(Finset.mem_filter.1 hu).2]
  · refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
      (Finset.sum_fiberwise Finset.univ ι fun u =>
        ((c * b u) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r (ι u) : Completion col r))
    refine (congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r v) (Finset.mul_sum _ _ _)).trans ?_
    refine (TensorProduct.sum_tmul _ _ _).trans (Finset.sum_congr rfl fun u hu => ?_)
    rw [(Finset.mem_filter.1 hu).2]

/-- The vector after an outer black strand. -/
theorem projectiveVector_outerStrand {n : ℕ} (r : Fin (n + 1) → (I → ℕ) × Bool)
    {μ μ' : Multiset I} (i : I) (h : μ + {i} = μ') (t : StendhalTriple (labels C w r) μ) :
    projectiveVector col r ((outerStrand (labels C w r) i h).triple t) =
      applyF (RibbonDiagramB.obj (rowObj col.obj r)).obj [i] (projectiveVector col r t) := by
  subst h
  exact projectiveVector_addStrand col r i t

section Black

variable {n : ℕ} {r : Fin (n + 3) → (I → ℕ) × Bool} {j : Fin (n + 2)}
  {h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)} {ν : Multiset I}

omit [Fintype I] in
/-- The values after an outer black strand. -/
theorem capValue_addStrand (x : CapPlace (labels C w r) j ν) (i : I)
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
      (capBimodule C Q D w (labels C w r) j ν).carrier)]
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r) (ν + {i} + capContent C w (labels C w r) j))
      (capBimodule C Q D w (labels C w r) j (ν + {i})).carrier)]
    (hcap : HasCapModules C Q D w (labels C w r) j ν)
    (hcap' : HasCapModules C Q D w (labels C w r) j (ν + {i}))
    {b : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j) → QSeries}
    (hb : ∀ s, capValue Q D r j ν x.triple s = ∑ u, b u * gram C Q D (labels C w r) u s)
    (s : StendhalTriple (labels C w r) (ν + {i} + capContent C w (labels C w r) j)) :
    capValue (C := C) (w := w) Q D r j (ν + ({i} : Multiset I)) (x.addStrand i).triple s =
      ∑ u, b u * gram C Q D (labels C w r) ((outerStrand (labels C w r) i
        (add_right_comm ν (capContent C w (labels C w r) j) {i})).triple u) s :=
  pieceSeries_capBimodule_of_frame (blackFrame_mem_grading (D := D) i)
    (isStrandFrame_outerStrand x i) hcap hcap' hasProjectiveSpan
    (fun a => ⟨finiteBimoduleShiftIso _ _ _ _ _ a⟩) s
    (projective_restrictMod_outerStrand _ i _ _ _ (projective_projObj s))
    _ (blackFrame_idem i) b hb

/-- **An outer black strand keeps the values of a cup.** -/
theorem IsCupValue.addStrand (x : CapPlace (labels C w r) j ν) (i : I)
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
      (capBimodule C Q D w (labels C w r) j ν).carrier)]
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r) (ν + {i} + capContent C w (labels C w r) j))
      (capBimodule C Q D w (labels C w r) j (ν + {i})).carrier)]
    (hcap : HasCapModules C Q D w (labels C w r) j ν)
    (hcap' : HasCapModules C Q D w (labels C w r) j (ν + {i}))
    (hb : IsCupValue Q D col r j h ν x.triple) :
    IsCupValue Q D col r j h (ν + ({i} : Multiset I)) (x.addStrand i).triple := by
  obtain ⟨b, hb, hvec⟩ := hb
  let ι := (outerStrand (labels C w r) i
    (add_right_comm ν (capContent C w (labels C w r) j) {i})).triple
  obtain ⟨b', hb', hsum⟩ := exists_fiberwise (col := col) ι b
    (algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w (labels C w r j.castSucc)))
  refine ⟨b', fun s => ?_, ?_⟩
  · rw [hb']
    exact capValue_addStrand x i hcap hcap' hb s
  · refine Eq.trans ?_ hsum.symm
    have h1 := baseChange_sum_tmul (lowerEnd (RibbonDiagramB.obj (rowObj col.obj r)).obj [i]) _ _
      hvec
    refine Eq.trans (congrArg (fun y => ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r)) ?_)
      (h1.trans (Finset.sum_congr rfl fun u _ =>
        congrArg (fun y => (_ ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r))
          (projectiveVector_outerStrand r i _ u).symm))
    refine (congrArg (rtHom col (.cup r j h (.nil _)))
      (projectiveVector_addStrand col (r ∘ gapSkip j) i x.triple)).trans ?_
    exact rtHom_applyF col (.cup r j h (.nil _)) [i] _

end Black

section Red

variable {n : ℕ} {r : Fin (n + 3) → (I → ℕ) × Bool} {j' : Fin (n + 1)}
  {h : r j'.castSucc.succ = ((r j'.castSucc.castSucc).1, !(r j'.castSucc.castSucc).2)}
  {h' : Fin.init r j'.succ = ((Fin.init r j'.castSucc).1, !(Fin.init r j'.castSucc).2)}
  {ν : Multiset I}

omit [NeZero D] in
/-- The vector above a cap after an outer red strand. -/
theorem projectiveVector_addRed_gapSkip (hj : (j' : ℕ) = 0)
    (x : CapPlace (labels C w (Fin.init r)) j' ν) :
    projectiveVector col (r ∘ gapSkip j'.castSucc) (CapPlace.addRed (labels C w r) x).triple =
      rowCast (cons_rowList_gapSkip col r j'.castSucc hj j' hj)
        (rowTensor [signed col.obj (r (Fin.last (n + 2)))]
          (rowList col.obj (Fin.init r ∘ gapSkip j'))
          (col.signedVec (r (Fin.last (n + 2))) ⊗ₜ[ℤ[T;T⁻¹]]
            projectiveVector col (Fin.init r ∘ gapSkip j') x.triple)) := by
  obtain rfl : j' = 0 := Fin.ext hj
  exact projectiveVector_addRed col (r ∘ gapSkip (0 : Fin (n + 1)).castSucc) x.triple

omit [Fintype I] in
/-- The values after an outer red strand. -/
theorem capValue_addRed (x : CapPlace (labels C w (Fin.init r)) j' ν)
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w (Fin.init r))
        (ν + capContent C w (labels C w (Fin.init r)) j'))
      (capBimodule C Q D w (labels C w (Fin.init r)) j' ν).carrier)]
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j'.castSucc))
      (capBimodule C Q D w (labels C w r) j'.castSucc ν).carrier)]
    (hcap : HasCapModules C Q D w (labels C w (Fin.init r)) j' ν)
    (hcap' : HasCapModules C Q D w (labels C w r) j'.castSucc ν)
    {b : StendhalTriple (labels C w (Fin.init r))
      (ν + capContent C w (labels C w (Fin.init r)) j') → QSeries}
    (hb : ∀ s, capValue Q D (Fin.init r) j' ν x.triple s =
      ∑ u, b u * gram C Q D (labels C w (Fin.init r)) u s)
    (s : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j'.castSucc)) :
    capValue (C := C) (w := w) Q D r j'.castSucc ν (CapPlace.addRed (labels C w r) x).triple s =
      ∑ u, b u * gram C Q D (labels C w r) (StendhalTriple.addRed (labels C w r) u) s := by
  have : Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (Fin.init (labels C w r))
        (ν + capContent C w (Fin.init (labels C w r)) j'))
      (capBimodule C Q D w (Fin.init (labels C w r)) j' ν).carrier) := by assumption
  exact pieceSeries_capBimodule_of_frame
    (fun m a ha => TensorProductAlgebra.redStrandFunctors.hom_mem_grading Q (labels C w r) _
      (form C D) (symmetrizer C D) ha)
    (isStrandFrame_addRed (labels C w r) x) hcap hcap' hasProjectiveSpan
    (fun a => ⟨finiteBimoduleShiftIso _ _ _ _ _ a⟩) s
    (projective_restrictMod_redStrand _ _ _ _ (projective_projObj s))
    _ (TensorProductAlgebra.redStrandFunctors.hom_idem Q (labels C w r) _) b hb

/-- **An outer red strand keeps the values of a cup.** -/
theorem IsCupValue.addRed (hj : (j' : ℕ) = 0) (x : CapPlace (labels C w (Fin.init r)) j' ν)
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w (Fin.init r))
        (ν + capContent C w (labels C w (Fin.init r)) j'))
      (capBimodule C Q D w (labels C w (Fin.init r)) j' ν).carrier)]
    [Module.Finite k (RestrictScalars k
      (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j'.castSucc))
      (capBimodule C Q D w (labels C w r) j'.castSucc ν).carrier)]
    (hcap : HasCapModules C Q D w (labels C w (Fin.init r)) j' ν)
    (hcap' : HasCapModules C Q D w (labels C w r) j'.castSucc ν)
    (hb : IsCupValue Q D col (Fin.init r) j' h' ν x.triple) :
    IsCupValue Q D col r j'.castSucc h ν (CapPlace.addRed (labels C w r) x).triple := by
  obtain ⟨b, hb, hvec⟩ := hb
  let ι : StendhalTriple (labels C w (Fin.init r))
      (ν + capContent C w (labels C w (Fin.init r)) j') →
      StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j'.castSucc) :=
    StendhalTriple.addRed (labels C w r)
  obtain ⟨b', hb', hsum⟩ := exists_fiberwise (col := col) ι b
    (algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w (labels C w r j'.castSucc.castSucc)))
  refine ⟨b', fun s => ?_, ?_⟩
  · rw [hb']
    exact capValue_addRed x hcap hcap' hb s
  · refine Eq.trans ?_ hsum.symm
    let push : (RibbonDiagramB.obj (rowObj col.obj (Fin.init r))).obj.V →ₗ[ℤ[T;T⁻¹]]
        (RibbonDiagramB.obj (rowObj col.obj r)).obj.V :=
      rowPush col r ∘ₗ TensorProduct.mk ℤ[T;T⁻¹] _ _ (col.signedVec (r (Fin.last (n + 2))))
    have h1 := baseChange_sum_tmul push _ _ hvec
    refine Eq.trans (congrArg (fun y => ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r)) ?_)
      (h1.trans (Finset.sum_congr rfl fun u _ =>
        congrArg (fun y => (_ ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r))
          (projectiveVector_addRed col r u).symm))
    refine Eq.trans (congrArg (rtHom col (.cup r j'.castSucc h (.nil _))) ?_)
      (rtHom_cup_rowPush col r j'.castSucc h hj j' h' hj
        (col.signedVec (r (Fin.last (n + 2))))
        (projectiveVector col (Fin.init r ∘ gapSkip j') x.triple))
    exact projectiveVector_addRed_gapSkip hj x

end Red

end FloerLinks.Webster
