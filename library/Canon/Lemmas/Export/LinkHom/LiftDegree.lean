/-
The degree of lifts of formal maps through comparisons.
-/
import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.Export.LinkHom.FormalComparison
import Canon.Lemmas.BarNatan.BracketHom
import Canon.Lemmas.ClarkMorrisonWalker.DegreePart
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.Export.LinkHom.SeamlessFunctor

/-!
# Lifts of homogeneous entries are homogeneous

Alternately oriented cobordisms keep their degree and comparisons have degree zero, so a lift up
to a unit of formal entries that are homogeneous, the degree shifts taken into account, is a
homogeneous chain map of the same degree.

## Main results

* `Export.alternatingFunctor_map_mem_ofDegree`;
* `Export.stateHeight_toCode`, `Export.stateShift_toCode`;
* `Export.IsLiftUpToUnit.isHomogeneous`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory BarNatan ClarkMorrisonWalker

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Oriented alternately, a formal morphism of degree `d` is one of degree `d`. -/
theorem alternatingFunctor_map_mem_ofDegree {O O' : Smoothing 0} {d : ℤ}
    {f : Cob3l.of O ⟶ Cob3l.of O'} (hf : f ∈ Cob3l.homogeneous O O' d) :
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map f ∈
      DisCob.ofDegree R ω d (LinkHom.circles O) (LinkHom.circles O') := by
  have : (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).Additive :=
    LinkHom.seamlessCob_additive R ω
  refine AddSubgroup.closure_induction (p := fun (x : Cob3l.of O ⟶ Cob3l.of O') _ =>
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map x ∈
      DisCob.ofDegree R ω d (LinkHom.circles O) (LinkHom.circles O')) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨C, hC, rfl⟩
    have e : (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map (Cob3l.homMk C) =
        DisCob.ofSurface (LinkHom.seamlessSurface (DottedCobordism.ofCobordism C)) := by
      rw [Functor.comp_map, Cob3l.toDotted_map_homMk]
      exact LinkHom.seamlessDotl_map_homMk R ω _
    rw [e]
    exact Submodule.subset_span
      ⟨DisorientedCobordism.mk (LinkHom.seamlessSurface (DottedCobordism.ofCobordism C)),
        (LinkHom.degree_seamlessSurface C).trans (C.degree_eq_sub.symm.trans hC), rfl⟩
  · rw [Functor.map_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [Functor.map_add]
    exact add_mem hx hy
  · intro x _ hx
    rw [Functor.map_neg]
    exact neg_mem hx

/-- The crossings of a diagram have the same signs as those of its code. -/
private theorem sign_toCode {X : OrientedTangleDiagram []} (c : Fin X.numCrossings) :
    X.toCode.1.sign X.toCode.2 c = X.sign c := by
  have hodd : X.toCode.1.oddOver c = X.oddOver c := by
    simp [Diagram.PD.oddOver, OrientedTangleDiagram.toCode, OrientedTangleDiagram.toPD,
      Diagram.PD.overOfOdd]
  unfold Diagram.PD.sign
  rw [hodd]
  rfl

/-- The height of a state is its number of `1`-smoothings less the negative crossings. -/
theorem stateHeight_toCode {X : OrientedTangleDiagram []} (a : X.State) :
    X.toCode.1.stateHeight X.toCode.2 a = (cubeHeight a : ℤ) - X.numNegative := by
  unfold Diagram.PD.stateHeight cubeHeight OrientedTangleDiagram.numNegative
  rw [Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter]
  push_cast
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun c _ => ?_)
  rw [sign_toCode]
  unfold OrientedTangleDiagram.sign
  split_ifs <;> simp_all

/-- The shift of a state of the code is the degree shift of the smoothing. -/
theorem stateShift_toCode {X : OrientedTangleDiagram []} (a : X.State) :
    X.toCode.1.stateShift X.toCode.2 a = LocalEquiv.grade X a := by
  unfold Diagram.PD.stateShift LocalEquiv.grade OrientedTangleDiagram.numPositive
    OrientedTangleDiagram.numNegative cubeHeight
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sign_toCode]
  unfold OrientedTangleDiagram.sign
  split_ifs <;> simp_all

/-- **A lift up to a unit of homogeneous entries is homogeneous.** -/
theorem IsLiftUpToUnit.isHomogeneous {X Y : OrientedTangleDiagram []}
    {κ : FormalComparison R ω X} {κ' : FormalComparison R ω Y}
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    (hφ : IsLiftUpToUnit κ κ' φ f) {n : ℤ}
    (hf : ∀ a a', f a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
      (LocalEquiv.grade X a - LocalEquiv.grade Y a' + n)) :
    IsHomogeneous φ (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
      (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2 n := by
  obtain ⟨u, hu⟩ := hφ
  intro r p q
  rw [← chainEntry_eq_f φ p q, hu]
  refine Submodule.smul_mem _ _ ?_
  have e : n + (X.toCode.1.disorientedComplex X.toCode.2 R ω).2 r p -
      (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2 r q =
      LocalEquiv.grade X p.1 - LocalEquiv.grade Y q.1 + n := by
    show n + X.toCode.1.stateShift X.toCode.2 p.1 - Y.toCode.1.stateShift Y.toCode.2 q.1 = _
    rw [stateShift_toCode, stateShift_toCode]
    ring
  rw [e]
  exact DisCob.comp_mem_ofDegree (zero_add _) (κ.inv_mem p.1)
    (DisCob.comp_mem_ofDegree (add_zero _) (alternatingFunctor_map_mem_ofDegree (hf p.1 q.1))
      (κ'.hom_mem q.1))

end Export
