import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

/-!
# Sums in the spaces of a spectrum

Let `X` be a spectrum and let the subspace `W` be the sum of `V` and a line orthogonal to `V`. Then
`X(V)` is the space of loops in `X(W)`: the point `x` gives the loop of the points `σ(x, a)`, where
`a` runs through the line. So points of `X(V)` have a sum, whose loop is the loop of the first
followed by the loop of the second. The structure maps of `X` and the maps of spectra respect these
sums.

## Main definitions

* `ComplementaryLemmas.LineStep`: the line.
* `ComplementaryLemmas.LineStep.loopHomeomorph`: `X(V)` is the space of loops in `X(W)`.
* `ComplementaryLemmas.LineStep.sum`: the sum of points of `X(V)`.

## Main results

* `ComplementaryLemmas.LineStep.structureMap_sum`: the structure maps are additive.
* `ComplementaryLemmas.LineStep.sum_sum`: the sums along two orthogonal lines commute with each other.
-/

universe u v

open CategoryTheory CoordinateFree OnePoint Topology unitInterval
open CoordinateFree.GPrespectrum

noncomputable section

namespace ComplementaryLemmas

section Loops

variable {K Z : Type*} [TopologicalSpace K] [T2Space K] [TopologicalSpace Z] {k₀ : K}

/-- If `K` is the interval with its ends identified, then based maps from `K` are loops. -/
def basedMapHomeomorph (q : C(I, K)) (hq : Function.Surjective q)
    (h₀ : ∀ t, q t = k₀ ↔ t = 0 ∨ t = 1) (h : ∀ s t, q s = q t → s = t ∨ q s = k₀) (z : Z) :
    ContinuousMap.BasedMap k₀ z ≃ₜ Path z z :=
  have key (γ : Path z z) (t : I) (ht : q t = k₀) : γ t = z := by
    rcases (h₀ t).1 ht with rfl | rfl
    · exact γ.source
    · exact γ.target
  have hf (γ : Path z z) : Function.FactorsThrough γ.toContinuousMap q := fun s t hst => by
    rcases h s t hst with rfl | hs
    · rfl
    · exact (key γ s hs).trans (key γ t (hst ▸ hs)).symm
  have hq' : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hq
  have hlift (γ : Path z z) (t : I) : hq'.lift γ.toContinuousMap (hf γ) (q t) = γ t :=
    DFunLike.congr_fun (hq'.lift_comp γ.toContinuousMap (hf γ)) t
  { toFun f := ⟨f.1.comp q, (congrArg f.1 ((h₀ 0).2 (.inl rfl))).trans f.2,
      (congrArg f.1 ((h₀ 1).2 (.inr rfl))).trans f.2⟩
    invFun γ := ⟨hq'.lift γ.toContinuousMap (hf γ), by
      rw [← (h₀ 0).2 (.inl rfl), hlift]
      exact γ.source⟩
    left_inv f := Subtype.ext (ContinuousMap.ext fun k => by
      obtain ⟨t, rfl⟩ := hq k
      exact hlift _ t)
    right_inv γ := Path.ext (funext fun t => hlift γ t)
    continuous_toFun := continuous_induced_rng.2
      ((ContinuousMap.continuous_precomp q).comp continuous_subtype_val)
    continuous_invFun := by
      refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
      have hp : IsQuotientMap (Prod.map id q : Path z z × I → Path z z × K) :=
        (isProperMap_id.prodMap q.continuous.isProperMap).isClosedMap.isQuotientMap
          (continuous_id.prodMap q.continuous) (Function.surjective_id.prodMap hq)
      refine hp.continuous_iff.2 ?_
      refine (continuous_eval (F := Path z z)).congr fun p => (hlift p.1 p.2).symm }

end Loops

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {V W : (IndexingSet.univ : IndexingSet U)}

/-- A coordinate on the orthogonal complement of the subspace `V` of `W`, which is a line. -/
structure LineStep (V W : (IndexingSet.univ : IndexingSet U)) where
  /-- `V` lies in `W`. -/
  le : V.1 ≤ W.1
  /-- The coordinate. -/
  equiv : ℝ ≃L[ℝ] ↥(W.1 ⊓ V.1ᗮ)

namespace LineStep

variable (L : LineStep V W)

/-- The quotient map from the interval to the one-point compactification of the line. -/
def point : C(I, OnePoint ↥(W.1 ⊓ V.1ᗮ)) :=
  ⟨fun t => L.equiv.toHomeomorph.onePointCongr (circleQuot t),
    (L.equiv.toHomeomorph.onePointCongr).continuous.comp circleQuot.continuous⟩

/-- The two ends of the interval go to infinity. -/
theorem point_eq_infty_iff (t : I) : L.point t = ∞ ↔ t = 0 ∨ t = 1 := by
  have h : L.point t = ∞ ↔ circleQuot t = ∞ :=
    L.equiv.toHomeomorph.onePointCongr.injective.eq_iff' rfl
  rw [h, circleQuot_eq_infty_iff, Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- Every point of the line is reached. -/
theorem point_surjective : Function.Surjective L.point :=
  L.equiv.toHomeomorph.onePointCongr.surjective.comp circleQuot_surjective

/-- Only the two ends of the interval are identified. -/
theorem point_fibre (s t : I) (h : L.point s = L.point t) : s = t ∨ L.point s = ∞ :=
  (circleQuot_fibre (L.equiv.toHomeomorph.onePointCongr.injective h)).imp_right
    fun h => congrArg L.equiv.toHomeomorph.onePointCongr h

/-- At every time the points on two lines are both at infinity, or have the same coordinate. -/
theorem point_eq_or {V' W' : (IndexingSet.univ : IndexingSet U)} (L' : LineStep V' W') (t : I) :
    (L.point t = ∞ ∧ L'.point t = ∞) ∨
      ∃ r, L.point t = OnePoint.some (L.equiv r) ∧ L'.point t = OnePoint.some (L'.equiv r) := by
  change (L.equiv.toHomeomorph.onePointCongr (circleQuot t) = ∞ ∧
    L'.equiv.toHomeomorph.onePointCongr (circleQuot t) = ∞) ∨
      ∃ r, L.equiv.toHomeomorph.onePointCongr (circleQuot t) = OnePoint.some (L.equiv r) ∧
        L'.equiv.toHomeomorph.onePointCongr (circleQuot t) = OnePoint.some (L'.equiv r)
  generalize circleQuot t = p
  induction p using OnePoint.rec with
  | infty => exact .inl ⟨rfl, rfl⟩
  | coe r => exact .inr ⟨r, rfl, rfl⟩

include L in
/-- The one-point compactification of the line is a Hausdorff space. -/
theorem t2Space : T2Space (OnePoint ↥(W.1 ⊓ V.1ᗮ)) :=
  L.equiv.toHomeomorph.onePointCongr.t2Space

section Sum

variable (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))

/-- The space `X(V)` is the space of loops in `X(W)`. -/
def loopHomeomorph : X.obj.space V ≃ₜ Path (X.obj.base W) (X.obj.base W) :=
  have := L.t2Space
  (X.property V W L.le).homeomorph.trans (basedMapHomeomorph L.point L.point_surjective
    L.point_eq_infty_iff L.point_fibre _)

/-- The loop of `x` runs through the points `σ(x, a)`. -/
theorem loopHomeomorph_apply (x : X.obj.space V) (t : I) :
    L.loopHomeomorph X x t = X.obj.structureMap V W L.le (x, L.point t) :=
  rfl

/-- The sum of two points of `X(V)`: its loop is the loop of the first point followed by the loop of
the second. -/
def sum : C(X.obj.space V × X.obj.space V, X.obj.space V) where
  toFun p := (L.loopHomeomorph X).symm
    ((L.loopHomeomorph X p.1).trans (L.loopHomeomorph X p.2))
  continuous_toFun := (L.loopHomeomorph X).symm.continuous.comp (Path.continuous_trans.comp
    ((L.loopHomeomorph X).continuous.prodMap (L.loopHomeomorph X).continuous))

/-- The loop of a sum is the loop of the first point followed by the loop of the second. -/
theorem loopHomeomorph_sum (x y : X.obj.space V) : L.loopHomeomorph X (L.sum X (x, y)) =
    (L.loopHomeomorph X x).trans (L.loopHomeomorph X y) :=
  (L.loopHomeomorph X).apply_symm_apply _

end Sum

section Map

variable {X X' Y : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
  {V' W' : (IndexingSet.univ : IndexingSet U)} (L' : LineStep V' W')

/-- A function of two variables respects sums if it is given by a function on the loops. -/
theorem map₂_sum {f : X.obj.space V → X'.obj.space V → Y.obj.space V'}
    {F : X.obj.space W → X'.obj.space W → Y.obj.space W'}
    (h : ∀ x x' t, Y.obj.structureMap V' W' L'.le (f x x', L'.point t) =
      F (X.obj.structureMap V W L.le (x, L.point t)) (X'.obj.structureMap V W L.le (x', L.point t)))
    (x y : X.obj.space V) (x' y' : X'.obj.space V) :
    f (L.sum X (x, y)) (L.sum X' (x', y')) = L'.sum Y (f x x', f y y') := by
  refine (L'.loopHomeomorph Y).injective (Path.ext (funext fun t => ?_))
  rw [loopHomeomorph_sum, loopHomeomorph_apply, h, ← loopHomeomorph_apply, ← loopHomeomorph_apply,
    loopHomeomorph_sum, loopHomeomorph_sum, Path.trans_apply, Path.trans_apply, Path.trans_apply]
  split_ifs <;> exact (h _ _ _).symm

/-- A function respects sums if it is given by a function on the loops. -/
theorem map_sum {f : X.obj.space V → Y.obj.space V'} {F : X.obj.space W → Y.obj.space W'}
    (h : ∀ x t, Y.obj.structureMap V' W' L'.le (f x, L'.point t) =
      F (X.obj.structureMap V W L.le (x, L.point t))) (x y : X.obj.space V) :
    f (L.sum X (x, y)) = L'.sum Y (f x, f y) :=
  L.map₂_sum L' (X' := X) (f := fun x _ => f x) (F := fun x _ => F x) (fun x _ t => h x t) x y x y

/-- Maps of spectra respect sums. -/
theorem hom_sum (f : X ⟶ Y) (x y : X.obj.space V) :
    f.hom.map V (L.sum X (x, y)) = L.sum Y (f.hom.map V x, f.hom.map V y) :=
  L.map_sum L (fun x t => (f.hom.map_structureMap V W L.le (x, L.point t)).symm) x y

end Map

section Parallel

variable {V' W' : (IndexingSet.univ : IndexingSet U)} {L} {L' : LineStep V' W'} (h : V.1 ≤ V'.1)
  (hL : ∀ r, (L'.equiv r : U) = L.equiv r)

variable (L) in
include L in
/-- The subspace `W` is the sum of `V` and the line. -/
theorem sup_eq : V.1 ⊔ V.1ᗮ ⊓ W.1 = W.1 :=
  have : FiniteDimensional ℝ V.1 := V.2
  Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection L.le

variable (L) in
/-- Every vector of `W` orthogonal to `V` lies on the line. -/
theorem exists_equiv_eq {w : U} (hw : w ∈ V.1ᗮ ⊓ W.1) : ∃ r, (L.equiv r : U) = w :=
  ⟨L.equiv.symm ⟨w, hw.2, hw.1⟩, by rw [L.equiv.apply_symm_apply]⟩

include h hL in
/-- If `V` lies in `V'` and both are extended by the same line, then `W` lies in `W'`. -/
theorem le_of_parallel : W.1 ≤ W'.1 := by
  rw [← L.sup_eq]
  refine sup_le (h.trans L'.le) fun w hw => ?_
  obtain ⟨r, rfl⟩ := L.exists_equiv_eq hw
  exact hL r ▸ (L'.equiv r).2.1

include hL in
/-- A vector of `V'` orthogonal to `V` is a vector of `W'` orthogonal to `W`. -/
theorem mem_of_parallel {z : U} (hz : z ∈ V'.1 ⊓ V.1ᗮ) : z ∈ W'.1 ⊓ W.1ᗮ := by
  refine ⟨L'.le hz.1, ?_⟩
  rw [← L.sup_eq, ← Submodule.inf_orthogonal]
  refine ⟨hz.2, fun w hw => ?_⟩
  obtain ⟨r, rfl⟩ := L.exists_equiv_eq hw
  exact hL r ▸ inner_eq_zero_symm.1 ((L'.equiv r).2.2 z hz.1)

variable (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))

/-- The line and a vector orthogonal to it can be added in either order. -/
theorem structureMap_point (x : X.obj.space V) (z : ↥(V'.1 ⊓ V.1ᗮ)) (t : I) :
    X.obj.structureMap V' W' L'.le (X.obj.structureMap V V' h (x, OnePoint.some z), L'.point t) =
      X.obj.structureMap W W' (le_of_parallel h hL) (X.obj.structureMap V W L.le (x, L.point t),
        OnePoint.some ⟨z, mem_of_parallel hL z.2⟩) := by
  obtain ⟨h₁, h₂⟩ | ⟨r, h₁, h₂⟩ := L.point_eq_or L' t
  · rw [h₁, h₂, X.obj.structureMap_infty, X.obj.structureMap_infty, X.obj.structureMap_base]
  · rw [h₁, h₂, X.obj.structureMap_trans, X.obj.structureMap_trans]
    congr 3
    exact Subtype.ext ((congrArg ((z : U) + ·) (hL r)).trans (add_comm _ _))

/-- The sum of the base point with itself is the base point. -/
theorem sum_base : L.sum X (X.obj.base V, X.obj.base V) = X.obj.base V :=
  (L.map_sum L (X := X) (Y := X) (f := fun _ => X.obj.base V) (F := fun _ => X.obj.base W)
    (fun _ _ => X.obj.structureMap_base _ _ _ _) (X.obj.base V) (X.obj.base V)).symm

include hL in
/-- The structure maps of a spectrum are additive. -/
theorem structureMap_sum (x y : X.obj.space V) (z : OnePoint ↥(V'.1 ⊓ V.1ᗮ)) :
    X.obj.structureMap V V' h (L.sum X (x, y), z) =
      L'.sum X (X.obj.structureMap V V' h (x, z), X.obj.structureMap V V' h (y, z)) := by
  induction z using OnePoint.rec with
  | infty => simp only [X.obj.structureMap_infty, sum_base]
  | coe z =>
    exact L.map_sum L' (X := X) (Y := X) (f := fun x => X.obj.structureMap V V' h (x, z))
      (F := fun x => X.obj.structureMap W W' (le_of_parallel h hL)
        (x, OnePoint.some ⟨z, mem_of_parallel hL z.2⟩))
      (structureMap_point h hL X · z) x y

/-- The sums along two orthogonal lines commute with each other. -/
theorem sum_sum (M : LineStep V V') (M' : LineStep W W') (hM : ∀ r, (M'.equiv r : U) = M.equiv r)
    (x y x' y' : X.obj.space V) : M.sum X (L.sum X (x, y), L.sum X (x', y')) =
      L.sum X (M.sum X (x, x'), M.sum X (y, y')) :=
  L.map₂_sum L (X := X) (X' := X) (Y := X) (f := fun x x' => M.sum X (x, x'))
    (F := fun x x' => M'.sum X (x, x'))
    (fun x x' t => structureMap_sum L.le hM X x x' (L.point t)) x y x' y'

end Parallel

end LineStep

end ComplementaryLemmas
