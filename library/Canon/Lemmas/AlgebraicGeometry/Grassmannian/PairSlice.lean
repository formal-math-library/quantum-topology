/-
A variety in a product of two Grassmannians is nonsingular when its parts in the affine charts are.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.AffineChart
import Canon.Lemmas.Checks.SmoothPoints.SmoothAlgebra
import Canon.Lemmas.FurtherTheory.Grassmannian.ClopenPart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.PairCone
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Retract
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Charts of a variety in a product of two Grassmannians

A subspace in the chart of the columns `I` of a Grassmannian has exactly one coframe whose matrix
has the identity in these columns.  The other entries are the coordinates of the chart, an affine
space.  In a chart of the product of two Grassmannians a set `S` of pairs of subspaces has a slice,
and `S` is nonsingular exactly when all its slices are complex submanifolds.  For a Zariski closed
set `S` this means that the coordinate rings of the slices are smooth over `ℂ`.

## Main definitions

* `Module.Grassmannian.pairSlice S I J`: the part of `S` in the chart of the columns `I` and `J`.

## Main results

* `Module.Grassmannian.isNonsingularPair_iff_pairSlice`.
* `Module.Grassmannian.isNonsingularPair_iff_smooth_pairSlice`.
-/

open MvPolynomial FurtherNotions.WeightFiltration Set Topology Filter
open _root_.Grassmannian (ChartVariables normalMatrix normalMatrix_apply)

noncomputable section

namespace Module.Grassmannian

variable {n a b : ℕ}

/-- The rows of the normal matrix of a chart at the point with the coordinates `x`. -/
def normalRows (I : Fin a → Fin n) (x : ChartVariables I → ℂ) : Fin a → Fin n → ℂ :=
  fun i j => eval x (normalMatrix ℂ I i j)

/-- The vectors of the standard basis for some columns. -/
def columnVectors (I : Fin a → Fin n) : Fin a → Fin n → ℂ :=
  fun k => Pi.single (I k) 1

/-- The coordinates of the point with the coframe `A` in the chart of the columns `I`. -/
def chartCoords (I : Fin a → Fin n) (A : Fin a → Fin n → ℂ) : ChartVariables I → ℂ :=
  fun p => dualRows (columnVectors I) A p.1 p.2.1

section One

variable {I : Fin a → Fin n} (hI : Function.Injective I)
include hI

/-- The rows of a normal matrix are dual to the vectors of its columns. -/
theorem rowForm_normalRows (x : ChartVariables I → ℂ) (i k : Fin a) :
    rowForm (normalRows I x) i (columnVectors I k) = if i = k then 1 else 0 := by
  have h := congrFun (congrFun (_root_.Grassmannian.normalMatrix_submatrix (k := ℂ) hI) i) k
  rw [Matrix.submatrix_apply, Matrix.one_apply] at h
  refine (rowForm_single _ i (I k)).trans ((congrArg (eval x) h).trans ?_)
  split_ifs <;> simp

/-- The coordinates of the rows of a normal matrix are its entries. -/
theorem chartCoords_normalRows (x : ChartVariables I → ℂ) :
    chartCoords I (normalRows I x) = x := by
  funext p
  rw [chartCoords, dualRows_eq_self (rowForm_normalRows hI x), normalRows,
    normalMatrix_apply _ p.2.2, eval_X]

/-- The rows of the normal matrix of a point are the dual rows of any of its coframes. -/
theorem normalRows_chartCoords {A : Fin a → Fin n → ℂ}
    (hA : pluckerCoord (rowForm A) (columnVectors I) ≠ 0) :
    normalRows I (chartCoords I A) = dualRows (columnVectors I) A := by
  funext i j
  by_cases h : j ∈ range I
  · obtain ⟨k, rfl⟩ := h
    rw [← rowForm_single (normalRows I _), ← rowForm_single (dualRows _ A)]
    exact (rowForm_normalRows hI _ i k).trans (rowForm_dualRows hA i k).symm
  · rw [normalRows, normalMatrix_apply _ h, eval_X, chartCoords]

/-- Every point with a normal matrix lies in the chart. -/
theorem pluckerCoord_normalRows (x : ChartVariables I → ℂ) :
    pluckerCoord (rowForm (normalRows I x)) (columnVectors I) ≠ 0 := by
  rw [pluckerCoord, show (Matrix.of fun i j => rowForm (normalRows I x) i (columnVectors I j)) = 1
    from Matrix.ext fun i j => (rowForm_normalRows hI x i j).trans Matrix.one_apply.symm,
    Matrix.det_one]
  exact one_ne_zero

end One

theorem contDiff_normalRows (I : Fin a → Fin n) : ContDiff ℂ 1 (normalRows I) :=
  contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
    contDiff_iff_contDiffAt.2 fun x =>
      (AnalyticOnNhd.eval_mvPolynomial (normalMatrix ℂ I i j) x (mem_univ x)).contDiffAt

theorem contDiffAt_chartCoords {I : Fin a → Fin n} {A : Fin a → Fin n → ℂ}
    (hA : pluckerCoord (rowForm A) (columnVectors I) ≠ 0) : ContDiffAt ℂ 1 (chartCoords I) A :=
  contDiffAt_pi.2 fun p => contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_dualRows hA) p.1) p.2.1

variable {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
  {I : Fin a → Fin n} {J : Fin b → Fin n}

/-- The **slice** of `S` in the chart of the columns `I` and `J`: the points of the chart, an affine
space with the other entries of two matrices as coordinates, whose rows are the coframes of a pair
in `S`. -/
def pairSlice (S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b))
    (I : Fin a → Fin n) (J : Fin b → Fin n) : Set (ChartVariables I ⊕ ChartVariables J → ℂ) :=
  {x | ∃ W ∈ S, W.1.IsCoframe (rowForm (normalRows I (x ∘ Sum.inl))) ∧
    W.2.IsCoframe (rowForm (normalRows J (x ∘ Sum.inr)))}

/-- The rows of the two normal matrices at a point of a chart. -/
def pairRows (I : Fin a → Fin n) (J : Fin b → Fin n) (x : ChartVariables I ⊕ ChartVariables J → ℂ) :
    Fin a ⊕ Fin b → Fin n → ℂ :=
  Sum.elim (normalRows I (x ∘ Sum.inl)) (normalRows J (x ∘ Sum.inr))

/-- The coordinates in a chart of the pair with the coframes `A`. -/
def pairCoords (I : Fin a → Fin n) (J : Fin b → Fin n) (A : Fin a ⊕ Fin b → Fin n → ℂ) :
    ChartVariables I ⊕ ChartVariables J → ℂ :=
  Sum.elim (chartCoords I (A ∘ Sum.inl)) (chartCoords J (A ∘ Sum.inr))

/-- The pairs of coframes of the pairs in a chart. -/
def chartDomain (I : Fin a → Fin n) (J : Fin b → Fin n) : Set (Fin a ⊕ Fin b → Fin n → ℂ) :=
  {A | pluckerCoord (rowForm (A ∘ Sum.inl)) (columnVectors I) ≠ 0 ∧
    pluckerCoord (rowForm (A ∘ Sum.inr)) (columnVectors J) ≠ 0}

theorem isOpen_chartDomain (I : Fin a → Fin n) (J : Fin b → Fin n) : IsOpen (chartDomain I J) :=
  (isOpen_ne_fun ((differentiable_pluckerCoord_rowForm _).continuous.comp
    (continuous_pi fun i => continuous_apply (Sum.inl i))) continuous_const).inter
  (isOpen_ne_fun ((differentiable_pluckerCoord_rowForm _).continuous.comp
    (continuous_pi fun i => continuous_apply (Sum.inr i))) continuous_const)

theorem contDiff_pairRows (I : Fin a → Fin n) (J : Fin b → Fin n) :
    ContDiff ℂ 1 (pairRows I J) := by
  refine contDiff_pi.2 fun i => ?_
  rcases i with i | i
  · exact contDiff_pi.1 ((contDiff_normalRows I).comp
      (contDiff_pi.2 fun p => contDiff_apply ℂ ℂ (Sum.inl p))) i
  · exact contDiff_pi.1 ((contDiff_normalRows J).comp
      (contDiff_pi.2 fun p => contDiff_apply ℂ ℂ (Sum.inr p))) i

theorem contDiffAt_pairCoords {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : A ∈ chartDomain I J) :
    ContDiffAt ℂ 1 (pairCoords I J) A := by
  refine contDiffAt_pi.2 fun p => ?_
  rcases p with p | p
  · exact contDiffAt_pi.1 ((contDiffAt_chartCoords hA.1).comp A
      (contDiff_pi.2 fun i => contDiff_apply ℂ (Fin n → ℂ) (Sum.inl i)).contDiffAt) p
  · exact contDiffAt_pi.1 ((contDiffAt_chartCoords hA.2).comp A
      (contDiff_pi.2 fun i => contDiff_apply ℂ (Fin n → ℂ) (Sum.inr i)).contDiffAt) p

section Injective

variable (hI : Function.Injective I) (hJ : Function.Injective J)
include hI hJ

theorem pairRows_mem_chartDomain (x : ChartVariables I ⊕ ChartVariables J → ℂ) :
    pairRows I J x ∈ chartDomain I J :=
  ⟨pluckerCoord_normalRows hI _, pluckerCoord_normalRows hJ _⟩

theorem pairCoords_pairRows (x : ChartVariables I ⊕ ChartVariables J → ℂ) :
    pairCoords I J (pairRows I J x) = x :=
  (congrArg₂ Sum.elim (chartCoords_normalRows hI _) (chartCoords_normalRows hJ _)).trans
    (Sum.elim_comp_inl_inr x)

/-- The pairs of `S` in a chart have their coordinates in the slice. -/
theorem pairCoords_mem_pairSlice {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : A ∈ chartDomain I J)
    (h : A ∈ coframeSpace S) : pairCoords I J A ∈ pairSlice S I J := by
  obtain ⟨W, hW, h₁, h₂⟩ := h
  refine ⟨W, hW, ?_, ?_⟩
  · exact (normalRows_chartCoords hI hA.1).symm ▸ isCoframe_dualRows h₁ hA.1
  · exact (normalRows_chartCoords hJ hA.2).symm ▸ isCoframe_dualRows h₂ hA.2

/-- The slice is a submanifold near a point when the coframes of `S` are. -/
theorem isSubmanifoldAt_pairSlice {x : ChartVariables I ⊕ ChartVariables J → ℂ}
    (hx : x ∈ pairSlice S I J) (h : IsSubmanifoldAt (coframeSpace S) (pairRows I J x)) :
    IsSubmanifoldAt (pairSlice S I J) x := by
  have hx' : pairRows I J x ∈ coframeSpace S := hx
  obtain ⟨ρ, hρ, hρS, hρid⟩ := h.exists_retract hx'
  have hρx : ρ (pairRows I J x) = pairRows I J x := hρid.self_of_nhds hx'
  have hc := (contDiff_pairRows I J).contDiffAt (x := x)
  have ht := hc.continuousAt.tendsto
  have hρt := hρ.continuousAt.tendsto.comp ht
  rw [hρx] at hρt
  refine isSubmanifoldAt_of_retract hx (r := fun y => pairCoords I J (ρ (pairRows I J y))) ?_ ?_ ?_
  · have hp := contDiffAt_pairCoords (pairRows_mem_chartDomain hI hJ x)
    rw [← hρx] at hp
    exact hp.comp x (hρ.comp x hc)
  · filter_upwards [ht.eventually hρS, hρt.eventually
      ((isOpen_chartDomain I J).mem_nhds (pairRows_mem_chartDomain hI hJ x))] with y h₁ h₂
      using pairCoords_mem_pairSlice hI hJ h₂ h₁
  · filter_upwards [ht.eventually hρid] with y hy hyS
    rw [hy hyS, pairCoords_pairRows hI hJ]

/-- The coframes of `S` are a submanifold near one in a chart when the slice is. -/
theorem isSubmanifoldAt_coframeSpace {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : A ∈ chartDomain I J)
    (hAS : A ∈ coframeSpace S) (h : IsSubmanifoldAt (pairSlice S I J) (pairCoords I J A)) :
    IsSubmanifoldAt (coframeSpace S) A := by
  obtain ⟨ρ, hρ, hρS, hρid⟩ := h.exists_retract (pairCoords_mem_pairSlice hI hJ hA hAS)
  have hc := contDiffAt_pairCoords hA
  have ht := hc.continuousAt.tendsto
  have hD := (isOpen_chartDomain I J).mem_nhds hA
  have hr := ((contDiff_pairRows I J).contDiffAt (x := ρ (pairCoords I J A))).comp A
    (hρ.comp A hc)
  refine isSubmanifoldAt_of_retract hAS (r := fun B => Sum.elim
    (combineRows (columnVectors I) (B ∘ Sum.inl) (normalRows I (ρ (pairCoords I J B) ∘ Sum.inl)))
    (combineRows (columnVectors J) (B ∘ Sum.inr) (normalRows J (ρ (pairCoords I J B) ∘ Sum.inr))))
    ?_ ?_ ?_
  · refine contDiffAt_pi.2 fun i => ?_
    rcases i with i | i
    · exact contDiffAt_pi.1 ((contDiff_combineRows (columnVectors I)).contDiffAt.comp A
        ((contDiff_pi.2 fun i => contDiff_apply ℂ (Fin n → ℂ) (Sum.inl i)).contDiffAt.prodMk
          (contDiffAt_pi.2 fun i => contDiffAt_pi.1 hr (Sum.inl i)))) i
    · exact contDiffAt_pi.1 ((contDiff_combineRows (columnVectors J)).contDiffAt.comp A
        ((contDiff_pi.2 fun i => contDiff_apply ℂ (Fin n → ℂ) (Sum.inr i)).contDiffAt.prodMk
          (contDiffAt_pi.2 fun i => contDiffAt_pi.1 hr (Sum.inr i)))) i
  · filter_upwards [ht.eventually hρS, hD] with B ⟨W, hW, h₁, h₂⟩ hB
    exact ⟨W, hW, isCoframe_combineRows h₁ (rowForm_normalRows hI _) hB.1,
      isCoframe_combineRows h₂ (rowForm_normalRows hJ _) hB.2⟩
  · filter_upwards [ht.eventually hρid, hD] with B hρB hB hBS
    rw [hρB (pairCoords_mem_pairSlice hI hJ hB hBS)]
    obtain ⟨W, hW, h₁, h₂⟩ := hBS
    have e₁ := normalRows_chartCoords hI hB.1
    have e₂ := normalRows_chartCoords hJ hB.2
    change Sum.elim (combineRows _ _ (normalRows I (chartCoords I (B ∘ Sum.inl))))
      (combineRows _ _ (normalRows J (chartCoords J (B ∘ Sum.inr)))) = B
    rw [e₁, e₂, combineRows_eq_self h₁ (isCoframe_dualRows h₁ hB.1) (rowForm_dualRows hB.1),
      combineRows_eq_self h₂ (isCoframe_dualRows h₂ hB.2) (rowForm_dualRows hB.2),
      Sum.elim_comp_inl_inr]

end Injective

/-- A subspace lies in one of the charts. -/
theorem exists_columnVectors {W : Grassmannian ℂ (Fin n → ℂ) a} {A : Fin a → Fin n → ℂ}
    (hA : W.IsCoframe (rowForm A)) :
    ∃ I : Fin a → Fin n, Function.Injective I ∧
      pluckerCoord (rowForm A) (columnVectors I) ≠ 0 := by
  obtain ⟨I, hI⟩ := exists_pluckerCoord_basis_ne_zero (Pi.basisFun ℂ (Fin n)) hA
  have he : (fun k => Pi.basisFun ℂ (Fin n) (I k)) = columnVectors I :=
    funext fun k => Pi.basisFun_apply ℂ (Fin n) (I k)
  refine ⟨I, fun i j hij => ?_, he ▸ hI⟩
  by_contra hne
  refine hI (Matrix.det_zero_of_column_eq hne fun k => ?_)
  simp only [Matrix.of_apply, Function.comp_apply, hij]

/-- **A set of pairs of subspaces is nonsingular exactly when all its slices are submanifolds**: the
slices in the charts of the product of the two Grassmannians, which are affine spaces. -/
theorem isNonsingularPair_iff_pairSlice :
    IsNonsingularPair S ↔ ∀ (I : Fin a → Fin n) (J : Fin b → Fin n), Function.Injective I →
      Function.Injective J → ∀ x ∈ pairSlice S I J, IsSubmanifoldAt (pairSlice S I J) x := by
  rw [isNonsingularPair_iff_isSubmanifoldAt]
  refine ⟨fun h I J hI hJ x hx => isSubmanifoldAt_pairSlice hI hJ hx (h _ hx), fun h A hA => ?_⟩
  obtain ⟨W, hW, h₁, h₂⟩ := hA
  obtain ⟨I, hI, h₁'⟩ := exists_columnVectors h₁
  obtain ⟨J, hJ, h₂'⟩ := exists_columnVectors h₂
  have hA : A ∈ coframeSpace S := ⟨W, hW, h₁, h₂⟩
  exact isSubmanifoldAt_coframeSpace hI hJ ⟨h₁', h₂'⟩ hA
    (h I J hI hJ _ (pairCoords_mem_pairSlice hI hJ ⟨h₁', h₂'⟩ hA))

/-- In the charts a closed set is given by the polynomials that vanish on it. -/
theorem mem_pairSlice_of_eval_eq_zero (hS : IsZariskiClosedPair S) (hI : Function.Injective I)
    (hJ : Function.Injective J) {x : ChartVariables I ⊕ ChartVariables J → ℂ}
    (hx : ∀ p ∈ vanishingIdeal ℂ (pairSlice S I J), eval x p = 0) : x ∈ pairSlice S I J := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨W₁, h₁⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
    (pluckerCoord_normalRows hI (x ∘ Sum.inl))
  obtain ⟨W₂, h₂⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
    (pluckerCoord_normalRows hJ (x ∘ Sum.inr))
  refine ⟨(W₁, W₂), (hP _ _ _ h₁ h₂).2 fun p hp => ?_, h₁, h₂⟩
  obtain ⟨q, hq⟩ := FurtherTheory.exists_eval_pairCoord p
  let r : MvPolynomial (ChartVariables I ⊕ ChartVariables J) ℂ :=
    aeval (fun s : (Fin a ⊕ Fin b) × Fin n => Sum.elim
      (fun i => rename Sum.inl (normalMatrix ℂ I i s.2))
      (fun i => rename Sum.inr (normalMatrix ℂ J i s.2)) s.1) q
  have hr (y : ChartVariables I ⊕ ChartVariables J → ℂ) :
      eval y r = eval (pairCoord (rowForm (normalRows I (y ∘ Sum.inl)))
        (rowForm (normalRows J (y ∘ Sum.inr)))) p := by
    refine Eq.trans ?_ (hq (pairRows I J y))
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe,
      ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f q) (funext fun s => ?_)
    obtain ⟨i | i, j⟩ := s
    all_goals
      refine (aeval_rename _ _ _).trans ?_
      rw [aeval_eq_eval]
      rfl
  rw [← hr]
  refine hx r fun y ⟨W, hW, h₁', h₂'⟩ => ?_
  rw [aeval_eq_eval]
  exact (hr y).trans ((hP _ _ _ h₁' h₂').1 hW p hp)

/-- **A closed set of pairs of subspaces is nonsingular exactly when the coordinate rings of all its
slices are smooth over `ℂ`.** -/
theorem isNonsingularPair_iff_smooth_pairSlice (hS : IsZariskiClosedPair S) :
    IsNonsingularPair S ↔ ∀ (I : Fin a → Fin n) (J : Fin b → Fin n), Function.Injective I →
      Function.Injective J → Algebra.Smooth ℂ
        (MvPolynomial (ChartVariables I ⊕ ChartVariables J) ℂ ⧸
          vanishingIdeal ℂ (pairSlice S I J)) := by
  rw [isNonsingularPair_iff_pairSlice]
  exact forall₄_congr fun I J hI hJ => (Checks.SmoothPoints.smooth_iff_isSubmanifoldAt
    fun x hx => mem_pairSlice_of_eval_eq_zero hS hI hJ hx).symm

end Module.Grassmannian
