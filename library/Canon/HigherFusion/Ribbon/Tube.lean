import Canon.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Tangle.Higher.Point
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Cells and oriented tubes in space

A cell is a smooth family, over an extended simplex, of grids in `ℝ³`: intervals in each of the
three directions, as in the boxes of the spaces of tangles, one after another and with open gaps
between them.  The first two directions place
strands side by side, so strands avoid their intervals and run through the gaps between them; the
last direction is the direction in which a cell composes morphisms.

A tube from a cell `J` to a cell `K` is an open part of the box of `J` with a smooth map to the
box of `K` whose first two coordinates are an orientation preserving trivialisation of a
neighbourhood of some curves, with fibres the curves, and whose last coordinate is a height along
them: it never decreases along the curves, and it may rest only over the intervals of `K`.  For a
`K` with one gap and no morphism direction this is a family of oriented curves with a tubular
trivialisation of their normal bundles, so an oriented framed tangle.  For longer `K` it is such a
tangle with beads: the places where the height passes from one interval of `K` to the next.
Composition is taking preimages, which is strictly associative, so cells and tubes form a
category.

## Main definitions

* `HigherFusion.Cell`: the cells.
* `HigherFusion.Cell.tubeSpace`: the part of the box of a cell where strands may lie.
* `HigherFusion.TubeMap J K`: the tubes from `J` to `K`.
* The category of cells and tubes, an instance of `CategoryTheory.Category` on `Cell`.
-/

open scoped ContDiff Matrix

open CategoryTheory HigherBord

namespace HigherFusion

/-- A smooth family over an extended simplex of grids in `ℝ³`: the dimension of the simplex, for
each of the three directions one less than the number of intervals, and the intervals, which in
each direction lie strictly one after another at every parameter, so that every gap between them
is open. -/
def Cell : Type :=
  Σ dim : ℕ, Σ len : Fin 3 → ℕ,
    {I : ∀ i, IntSimplex (len i) dim // ∀ i, ∀ j j', j < j' → ∀ s, (I i).b j s < (I i).a j' s}

/-- The points of `ℝ³` with a parameter in the extended simplex. -/
abbrev SpacePoint (l : ℕ) : Type := (Fin 3 → ℝ) × ExtSimplex l

namespace Cell

variable (J : Cell)

/-- The dimension of the simplex of parameters of a cell. -/
abbrev dim : ℕ := J.1

/-- In each direction, one less than the number of intervals of a cell. -/
abbrev len : Fin 3 → ℕ := J.2.1

/-- The intervals of a cell. -/
abbrev I (i : Fin 3) : IntSimplex (J.len i) J.dim := J.2.2.1 i

/-- The intervals of a cell follow one another without meeting. -/
theorem separated (i : Fin 3) {j j' : Fin (J.len i + 1)} (h : j < j')
    (s : ExtSimplex J.dim) : (J.I i).b j s < (J.I i).a j' s :=
  J.2.2.2 i j j' h s

/-- The `i`-th coordinate of the point lies in one of the intervals of the direction `i`. -/
def InSlab (i : Fin 3) (x : SpacePoint J.dim) : Prop :=
  ∃ j, (J.I i).a j x.2 ≤ x.1 i ∧ x.1 i ≤ (J.I i).b j x.2

/-- The part of the family of boxes of a cell in which strands may lie: the points whose first
two coordinates avoid the intervals of these directions. -/
def tubeSpace : Set (SpacePoint J.dim) :=
  {x | x ∈ boxFamily J.I ∧ ¬ J.InSlab 0 x ∧ ¬ J.InSlab 1 x}

/-- A smooth family of intervals is continuous in the parameter. -/
theorem continuous_of_isSmooth {l : ℕ} {g : ExtSimplex l → ℝ} (h : ExtSimplex.IsSmooth g) :
    Continuous g := by
  obtain ⟨G, hG, hg⟩ := h
  exact (hG.continuous.comp' continuous_subtype_val).congr hg

/-- The points whose `i`-th coordinate lies in an interval form a closed set. -/
theorem isClosed_setOf_inSlab (i : Fin 3) : IsClosed {x | J.InSlab i x} := by
  simp only [InSlab, Set.ofPred_exists]
  refine isClosed_iUnion_of_finite fun j => ?_
  exact (isClosed_le ((continuous_of_isSmooth ((J.I i).smooth_a j)).comp' continuous_snd)
      ((continuous_apply i).comp' continuous_fst)).inter
    (isClosed_le ((continuous_apply i).comp' continuous_fst)
      ((continuous_of_isSmooth ((J.I i).smooth_b j)).comp' continuous_snd))

/-- The cell with the standard intervals `[-3, -1]`, `[1, 3]`, … in the numbers given by `len`,
over the point. -/
noncomputable def standard (len : Fin 3 → ℕ) : Cell :=
  ⟨0, len, fun _ => HigherTangle.standardIntervals _ 0, fun i j j' h s => by
    have h' : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
    simp only [HigherTangle.standardIntervals]
    linarith⟩

/-- The family of boxes of a cell is open. -/
theorem isOpen_box : IsOpen (boxFamily J.I : Set (SpacePoint J.dim)) := by
  simp only [boxFamily, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt ((continuous_of_isSmooth ((J.I i).smooth_a 0)).comp' continuous_snd)
      ((continuous_apply i).comp' continuous_fst)).inter
    (isOpen_lt ((continuous_apply i).comp' continuous_fst)
      ((continuous_of_isSmooth ((J.I i).smooth_b _)).comp' continuous_snd))

/-- The strand region of a cell is open. -/
theorem isOpen_tubeSpace : IsOpen J.tubeSpace :=
  J.isOpen_box.inter
    ((J.isClosed_setOf_inSlab 0).isOpen_compl.inter (J.isClosed_setOf_inSlab 1).isOpen_compl)

end Cell

/-- The point of the extended simplex that has the coordinates of `v` in all places but the
first. -/
noncomputable def retractToSimplex {l : ℕ} (v : Fin (l + 1) → ℝ) : ExtSimplex l :=
  ⟨v + Pi.single 0 (1 - ∑ i, v i), by simp [Finset.sum_add_distrib]⟩

/-- The retraction fixes the extended simplex. -/
theorem retractToSimplex_val {l : ℕ} (s : ExtSimplex l) : retractToSimplex s.1 = s :=
  Subtype.ext (by simp [retractToSimplex, s.2])

/-- The coordinates of the retraction depend smoothly on the vector. -/
theorem contDiff_retractToSimplex (l : ℕ) :
    ContDiff ℝ ∞ fun v : Fin (l + 1) → ℝ => (retractToSimplex v).1 := by
  refine contDiff_id.add ?_
  rw [contDiff_pi]
  intro i
  simp only [Pi.single_apply]
  split
  · exact contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)
  · exact contDiff_const

/-- The point of `ℝ³` times the extended simplex under a vector of `ℝ³ × ℝ^(l+1)`. -/
noncomputable def spaceRetract {l : ℕ} (v : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ)) : SpacePoint l :=
  (v.1, retractToSimplex v.2)

/-- The retraction of `ℝ³ × ℝ^(l+1)` is continuous. -/
theorem continuous_spaceRetract (l : ℕ) : Continuous (spaceRetract (l := l)) :=
  continuous_fst.prodMk
    (((contDiff_retractToSimplex l).continuous.comp' continuous_snd).subtype_mk _)

/-- The derivative at `x` of the slice of a map `ψ` over the parameter of `x`, as a matrix. -/
noncomputable def spaceJacobian {l : ℕ} (ψ : SpacePoint l → Fin 3 → ℝ) (x : SpacePoint l) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun y => ψ (y, x.2)) x.1).toLinearMap

/-- The conditions on the open set `U` and the map `ψ` of a tube from the cell `J` to the cell `K`
over the operator `param` of the simplices of parameters.  The set lies in the strand region of `J`
and is open, `ψ` is zero outside it, smooth on it in the point and the parameter, and maps it to
the strand region of `K` over `param`; moreover, on the slices:

* the first two coordinates of `ψ` are submersive, so that their fibres are curves, oriented by
  the positive orientation of the two coordinates on the normal planes, and the determinant of
  the derivative is not negative, that is, the height never decreases along the curves;
* where the determinant vanishes the image lies over an interval of `K` in the last direction,
  and the height is stationary;
* over an interval of `J` in the last direction the image lies over an interval of `K`, the
  height is constant in the horizontal directions and the curves cross the horizontal planes;
* the image of a compact part of the box of `J` stays in a compact part of the box of `K`, and
  the preimage in it of a compact part of the strand region of `K` is compact. -/
def IsTubeMap (J K : Cell) (param : Fin (J.dim + 1) →o Fin (K.dim + 1))
    (U : Set (SpacePoint J.dim)) (ψ : SpacePoint J.dim → Fin 3 → ℝ) : Prop :=
  IsOpen U ∧ U ⊆ J.tubeSpace ∧ (∀ x ∉ U, ψ x = 0) ∧
  (∀ x ∈ U, (ψ x, ExtSimplex.map param x.2) ∈ K.tubeSpace) ∧
  ContDiffOn ℝ ∞ (fun v => ψ (spaceRetract v)) (spaceRetract ⁻¹' U) ∧
  (∀ x ∈ U, ∀ w : Fin 3 → ℝ,
    ∃ v, (spaceJacobian ψ x *ᵥ v) 0 = w 0 ∧ (spaceJacobian ψ x *ᵥ v) 1 = w 1) ∧
  (∀ x ∈ U, 0 ≤ (spaceJacobian ψ x).det) ∧
  (∀ x ∈ U, (spaceJacobian ψ x).det = 0 →
    K.InSlab 2 (ψ x, ExtSimplex.map param x.2) ∧ ∀ v, (spaceJacobian ψ x *ᵥ v) 2 = 0) ∧
  (∀ x ∈ U, J.InSlab 2 x → K.InSlab 2 (ψ x, ExtSimplex.map param x.2) ∧
    (∀ v, v 2 = 0 → (spaceJacobian ψ x *ᵥ v) 2 = 0) ∧
      ∀ w : Fin 3 → ℝ, ∃ v, v 2 = 0 ∧
        (spaceJacobian ψ x *ᵥ v) 0 = w 0 ∧ (spaceJacobian ψ x *ᵥ v) 1 = w 1) ∧
  (∀ L ⊆ boxFamily J.I, IsCompact L → ∃ L' ⊆ boxFamily K.I, IsCompact L' ∧
    ∀ x ∈ U, x ∈ L → (ψ x, ExtSimplex.map param x.2) ∈ L') ∧
  ∀ L ⊆ boxFamily J.I, IsCompact L → ∀ W ⊆ K.tubeSpace, IsCompact W →
    IsCompact {x ∈ U | x ∈ L ∧ (ψ x, ExtSimplex.map param x.2) ∈ W}

/-- A tube from the cell `J` to the cell `K`: an operator on the parameters, an open set and a
map subject to `HigherFusion.IsTubeMap`.  It is a family of oriented curves in the box of `J`
with a trivialised tubular neighbourhood, coloured and beaded by the cell `K`; outside its set
the map is zero, so that it is determined by the three data and the values on the set. -/
def TubeMap (J K : Cell) : Type :=
  {d : (Fin (J.dim + 1) →o Fin (K.dim + 1)) × Set (SpacePoint J.dim) ×
    (SpacePoint J.dim → Fin 3 → ℝ) // IsTubeMap J K d.1 d.2.1 d.2.2}

namespace TubeMap

variable {J K N : Cell}

/-- The operator on the parameters. -/
abbrev param (f : TubeMap J K) : Fin (J.dim + 1) →o Fin (K.dim + 1) := f.1.1

/-- The tubular neighbourhood. -/
abbrev U (f : TubeMap J K) : Set (SpacePoint J.dim) := f.1.2.1

/-- The two normal coordinates and the height. -/
abbrev ψ (f : TubeMap J K) : SpacePoint J.dim → Fin 3 → ℝ := f.1.2.2

/-- The set of a tube is open. -/
theorem isOpen (f : TubeMap J K) : IsOpen f.U := f.2.1

/-- The set of a tube lies in the strand region. -/
theorem subset (f : TubeMap J K) : f.U ⊆ J.tubeSpace := f.2.2.1

/-- The map of a tube is zero outside its set. -/
theorem eq_zero (f : TubeMap J K) : ∀ x ∉ f.U, f.ψ x = 0 := f.2.2.2.1

/-- A tube maps into the strand region of its target. -/
theorem mapsTo (f : TubeMap J K) :
    ∀ x ∈ f.U, (f.ψ x, ExtSimplex.map f.param x.2) ∈ K.tubeSpace := f.2.2.2.2.1

/-- A tube is smooth in the point and the parameter. -/
theorem smooth (f : TubeMap J K) :
    ContDiffOn ℝ ∞ (fun v => f.ψ (spaceRetract v)) (spaceRetract ⁻¹' f.U) := f.2.2.2.2.2.1

/-- The normal coordinates of a tube are submersive. -/
theorem submersion (f : TubeMap J K) : ∀ x ∈ f.U, ∀ w : Fin 3 → ℝ,
    ∃ v, (spaceJacobian f.ψ x *ᵥ v) 0 = w 0 ∧ (spaceJacobian f.ψ x *ᵥ v) 1 = w 1 :=
  f.2.2.2.2.2.2.1

/-- The height of a tube does not decrease along its curves. -/
theorem det_nonneg (f : TubeMap J K) : ∀ x ∈ f.U, 0 ≤ (spaceJacobian f.ψ x).det :=
  f.2.2.2.2.2.2.2.1

/-- The height rests only over an interval, and is stationary there. -/
theorem singular (f : TubeMap J K) : ∀ x ∈ f.U, (spaceJacobian f.ψ x).det = 0 →
    K.InSlab 2 (f.ψ x, ExtSimplex.map f.param x.2) ∧
      ∀ v, (spaceJacobian f.ψ x *ᵥ v) 2 = 0 :=
  f.2.2.2.2.2.2.2.2.1

/-- The behaviour of a tube over the intervals of the last direction. -/
theorem cut (f : TubeMap J K) : ∀ x ∈ f.U, J.InSlab 2 x →
    K.InSlab 2 (f.ψ x, ExtSimplex.map f.param x.2) ∧
    (∀ v, v 2 = 0 → (spaceJacobian f.ψ x *ᵥ v) 2 = 0) ∧
      ∀ w : Fin 3 → ℝ, ∃ v, v 2 = 0 ∧
        (spaceJacobian f.ψ x *ᵥ v) 0 = w 0 ∧ (spaceJacobian f.ψ x *ᵥ v) 1 = w 1 :=
  f.2.2.2.2.2.2.2.2.2.1

/-- The image of a compact part of the box stays in a compact part of the box. -/
theorem bounded (f : TubeMap J K) : ∀ L ⊆ boxFamily J.I, IsCompact L →
    ∃ L' ⊆ boxFamily K.I, IsCompact L' ∧
      ∀ x ∈ f.U, x ∈ L → (f.ψ x, ExtSimplex.map f.param x.2) ∈ L' :=
  f.2.2.2.2.2.2.2.2.2.2.1

/-- A tube is proper over the strand region of its target. -/
theorem proper (f : TubeMap J K) : ∀ L ⊆ boxFamily J.I, IsCompact L →
    ∀ W ⊆ K.tubeSpace, IsCompact W →
      IsCompact {x ∈ f.U | x ∈ L ∧ (f.ψ x, ExtSimplex.map f.param x.2) ∈ W} :=
  f.2.2.2.2.2.2.2.2.2.2.2

/-- Two tubes with the same operator, set and map are equal. -/
@[ext]
theorem ext {f g : TubeMap J K} (ho : f.param = g.param) (hU : f.U = g.U) (hψ : f.ψ = g.ψ) :
    f = g :=
  Subtype.ext (Prod.ext ho (Prod.ext hU hψ))

/-- The point of the target cell under a point of the source. -/
def toTarget (f : TubeMap J K) (x : SpacePoint J.dim) : SpacePoint K.dim :=
  (f.ψ x, ExtSimplex.map f.param x.2)

/-- The domain in `ℝ³ × ℝ^(l+1)` of the extension of the map of a tube is open. -/
theorem isOpen_preimage (f : TubeMap J K) : IsOpen (spaceRetract ⁻¹' f.U) :=
  f.isOpen.preimage (continuous_spaceRetract _)

/-- A tube is smooth near every point over its set. -/
theorem contDiffAt (f : TubeMap J K) {x : SpacePoint J.dim} (hx : x ∈ f.U) :
    ContDiffAt ℝ ∞ (fun v => f.ψ (spaceRetract v)) (x.1, x.2.1) :=
  f.smooth.contDiffAt (f.isOpen_preimage.mem_nhds (by
    simpa [spaceRetract, retractToSimplex_val] using hx))

/-- The slices of a tube are differentiable. -/
theorem differentiableAt_slice (f : TubeMap J K) {x : SpacePoint J.dim} (hx : x ∈ f.U) :
    DifferentiableAt ℝ (fun y => f.ψ (y, x.2)) x.1 := by
  have h := ((f.contDiffAt hx).differentiableAt (by simp)).comp x.1
    ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x.2.1))
  simpa [Function.comp_def, spaceRetract, retractToSimplex_val] using h

/-- A tube is continuous on its set. -/
theorem continuousOn_toTarget (f : TubeMap J K) : ContinuousOn f.toTarget f.U := by
  refine ContinuousOn.prodMk ?_
    ((ExtSimplex.continuous_map f.param).comp' continuous_snd).continuousOn
  have h := f.smooth.continuousOn.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp' continuous_snd)).continuousOn
    (s := f.U) fun x hx => (by simpa [spaceRetract, retractToSimplex_val] using hx)
  exact h.congr fun x _ => by simp [spaceRetract, retractToSimplex_val]

/-- The set of a composite: the preimage of the set of the second tube. -/
def compSet (f : TubeMap J K) (g : TubeMap K N) : Set (SpacePoint J.dim) :=
  {x ∈ f.U | f.toTarget x ∈ g.U}

/-- The map of a composite, zero outside its set. -/
noncomputable def compMap (f : TubeMap J K) (g : TubeMap K N) :
    SpacePoint J.dim → Fin 3 → ℝ :=
  (compSet f g).indicator fun x => g.ψ (f.toTarget x)

/-- The set of a composite is open. -/
theorem isOpen_compSet (f : TubeMap J K) (g : TubeMap K N) : IsOpen (compSet f g) :=
  f.continuousOn_toTarget.isOpen_inter_preimage f.isOpen g.isOpen

/-- On its set the map of a composite is the composite map. -/
theorem compMap_of_mem (f : TubeMap J K) (g : TubeMap K N) {x : SpacePoint J.dim}
    (hx : x ∈ compSet f g) : compMap f g x = g.ψ (f.toTarget x) :=
  Set.indicator_of_mem hx _

/-- On its set the derivative of a composite is the product of the derivatives. -/
theorem spaceJacobian_compMap (f : TubeMap J K) (g : TubeMap K N) {x : SpacePoint J.dim}
    (hx : x ∈ compSet f g) :
    spaceJacobian (compMap f g) x = spaceJacobian g.ψ (f.toTarget x) * spaceJacobian f.ψ x := by
  have ho : IsOpen {y : Fin 3 → ℝ | (y, x.2) ∈ compSet f g} :=
    (isOpen_compSet f g).preimage (continuous_id.prodMk continuous_const)
  have he : (fun y => compMap f g (y, x.2)) =ᶠ[nhds x.1]
      fun y => g.ψ (f.ψ (y, x.2), ExtSimplex.map f.param x.2) :=
    Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => compMap_of_mem f g hy
  have hd := fderiv_comp x.1 (g := fun z => g.ψ (z, ExtSimplex.map f.param x.2))
    (f := fun y => f.ψ (y, x.2)) (g.differentiableAt_slice hx.2) (f.differentiableAt_slice hx.1)
  rw [spaceJacobian, he.fderiv_eq]
  erw [hd]
  exact LinearMap.toMatrix'_comp _ _

/-- A matrix with non-zero determinant is onto. -/
theorem exists_mulVec_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A.det ≠ 0) (w : Fin 3 → ℝ) :
    ∃ v, A *ᵥ v = w :=
  ⟨A⁻¹ *ᵥ w, by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h),
      Matrix.one_mulVec]⟩

/-- A vector with the prescribed first two coordinates and last coordinate zero has an image. -/
theorem exists_mulVec_horizontal {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h₀ : ∀ v, v 2 = 0 → (A *ᵥ v) 2 = 0)
    (h₁ : ∀ w : Fin 3 → ℝ, ∃ v, v 2 = 0 ∧ (A *ᵥ v) 0 = w 0 ∧ (A *ᵥ v) 1 = w 1)
    (w : Fin 3 → ℝ) (hw : w 2 = 0) : ∃ v, v 2 = 0 ∧ A *ᵥ v = w := by
  obtain ⟨v, hv, h0, h1⟩ := h₁ w
  refine ⟨v, hv, ?_⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact (h₀ v hv).trans hw.symm

/-- The composite of two tubes is a tube. -/
theorem isTubeMap_comp (f : TubeMap J K) (g : TubeMap K N) :
    IsTubeMap J N (g.param.comp f.param) (compSet f g) (compMap f g) := by
  dsimp only [IsTubeMap]
  refine ⟨?isOpen, ?subset, ?eqZero, ?mapsTo, ?smooth, ?submersion, ?detNonneg, ?singular,
    ?cut, ?bounded, ?proper⟩
  case isOpen =>
    exact isOpen_compSet f g
  case subset =>
    intro _ hx
    exact f.subset hx.1
  case eqZero =>
    intro _ hx
    exact Set.indicator_of_notMem hx _
  case mapsTo =>
    intro x hx
    rw [compMap_of_mem f g hx, OrderHom.comp_coe, ExtSimplex.map_comp]
    exact g.mapsTo _ hx.2
  case smooth =>
    have hΦ : ContDiffOn ℝ ∞
        (fun v => (f.ψ (spaceRetract v), ExtSimplex.pushforward f.param (retractToSimplex v.2).1))
        (spaceRetract ⁻¹' compSet f g) :=
      (f.smooth.mono fun v hv => hv.1).prodMk
        ((ExtSimplex.pushforward f.param).contDiff.comp
          ((contDiff_retractToSimplex _).comp contDiff_snd)).contDiffOn
    have heq : ∀ v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ),
        spaceRetract
        (f.ψ (spaceRetract v), ExtSimplex.pushforward f.param (retractToSimplex v.2).1) =
          f.toTarget (spaceRetract v) := fun v => by
      refine Prod.ext rfl ?_
      exact retractToSimplex_val (ExtSimplex.map f.param (retractToSimplex v.2))
    refine (g.smooth.comp hΦ fun v hv => ?_).congr fun v hv => ?_
    · rw [Set.mem_preimage, heq]
      exact hv.2
    · rw [Function.comp_apply, heq, compMap_of_mem f g hv]
  case submersion =>
    intro x hx w
    obtain ⟨v', h0, h1⟩ := g.submersion _ hx.2 w
    rw [spaceJacobian_compMap f g hx]
    simp only [← Matrix.mulVec_mulVec]
    rcases eq_or_ne (spaceJacobian f.ψ x).det 0 with h | h
    · obtain ⟨hs, hz⟩ := f.singular x hx.1 h
      obtain ⟨_, -, hsur⟩ := g.cut _ hx.2 hs
      obtain ⟨u, hu, hu0, hu1⟩ := hsur w
      obtain ⟨v, hv0, hv1⟩ := f.submersion x hx.1 u
      refine ⟨v, ?_⟩
      have : spaceJacobian f.ψ x *ᵥ v = u := by
        ext i
        fin_cases i
        · exact hv0
        · exact hv1
        · exact (hz v).trans hu.symm
      rw [this]
      exact ⟨hu0, hu1⟩
    · obtain ⟨v, hv⟩ := exists_mulVec_eq h v'
      exact ⟨v, by rw [hv]; exact h0, by rw [hv]; exact h1⟩
  case detNonneg =>
    intro x hx
    rw [spaceJacobian_compMap f g hx, Matrix.det_mul]
    exact mul_nonneg (g.det_nonneg _ hx.2) (f.det_nonneg _ hx.1)
  case singular =>
    intro x hx h
    rw [spaceJacobian_compMap f g hx, Matrix.det_mul, mul_eq_zero] at h
    rw [compMap_of_mem f g hx, OrderHom.comp_coe, ExtSimplex.map_comp,
      spaceJacobian_compMap f g hx]
    simp only [← Matrix.mulVec_mulVec]
    rcases h with h | h
    · exact ⟨(g.singular _ hx.2 h).1, fun v => (g.singular _ hx.2 h).2 _⟩
    · obtain ⟨hs, hz⟩ := f.singular x hx.1 h
      obtain ⟨hs', hz', -⟩ := g.cut _ hx.2 hs
      exact ⟨hs', fun v => hz' _ (hz v)⟩
  case cut =>
    intro x hx h
    obtain ⟨hs, hz, hsur⟩ := f.cut x hx.1 h
    obtain ⟨hs', hz', hsur'⟩ := g.cut _ hx.2 hs
    rw [compMap_of_mem f g hx, OrderHom.comp_coe, ExtSimplex.map_comp,
      spaceJacobian_compMap f g hx]
    simp only [← Matrix.mulVec_mulVec]
    refine ⟨hs', fun v hv => hz' _ (hz v hv), fun w => ?_⟩
    obtain ⟨u, hu, hu0, hu1⟩ := hsur' w
    obtain ⟨v, hv, hvu⟩ := exists_mulVec_horizontal hz hsur u hu
    exact ⟨v, hv, by rw [hvu]; exact hu0, by rw [hvu]; exact hu1⟩
  case bounded =>
    intro L hL hLc
    obtain ⟨L', hL', hLc', h'⟩ := f.bounded L hL hLc
    obtain ⟨L'', hL'', hLc'', h''⟩ := g.bounded L' hL' hLc'
    refine ⟨L'', hL'', hLc'', fun x hx hxL => ?_⟩
    rw [compMap_of_mem f g hx, OrderHom.comp_coe, ExtSimplex.map_comp]
    exact h'' _ hx.2 (h' x hx.1 hxL)
  case proper =>
    intro L hL hLc W hW hWc
    obtain ⟨L', hL', hLc', h'⟩ := f.bounded L hL hLc
    convert f.proper L hL hLc _
      (fun y hy => g.subset hy.1 : {y ∈ g.U | y ∈ L' ∧
        (g.ψ y, ExtSimplex.map g.param y.2) ∈ W} ⊆ K.tubeSpace)
      (g.proper L' hL' hLc' W hW hWc) using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      rw [compMap_of_mem f g hx, OrderHom.comp_coe, ExtSimplex.map_comp] at hxW
      exact ⟨hx.1, hxL, hx.2, h' x hx.1 hxL, hxW⟩
    · rintro ⟨hx, hxL, hxU, -, hxW⟩
      refine ⟨⟨hx, hxU⟩, hxL, ?_⟩
      rw [compMap_of_mem f g ⟨hx, hxU⟩, OrderHom.comp_coe, ExtSimplex.map_comp]
      exact hxW

/-- The composite of two tubes, with the preimage of the second. -/
noncomputable def comp (f : TubeMap J K) (g : TubeMap K N) : TubeMap J N :=
  ⟨(g.param.comp f.param, compSet f g, compMap f g), isTubeMap_comp f g⟩

/-- The derivative of the indicator of an open set applied to the projection to space. -/
theorem spaceJacobian_indicator_fst {l : ℕ} {U : Set (SpacePoint l)} (hU : IsOpen U)
    {x : SpacePoint l} (hx : x ∈ U) :
    spaceJacobian (U.indicator Prod.fst) x = 1 := by
  have he : (fun y => U.indicator Prod.fst (y, x.2)) =ᶠ[nhds x.1] fun y => y :=
    Filter.eventually_of_mem
      ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hx)
      fun y hy => Set.indicator_of_mem (s := U) (f := Prod.fst) hy
  rw [spaceJacobian, he.fderiv_eq, fderiv_fun_id]
  exact LinearMap.toMatrix'_id

/-- The strands of `K` that meet the box of `J`, with the projection to space, are a tube when
`param` carries box into box and intervals into intervals. -/
theorem isTubeMap_inclusion (J K : Cell) (param : Fin (J.dim + 1) →o Fin (K.dim + 1))
    (hbox : ∀ x, x ∈ boxFamily J.I → (x.1, ExtSimplex.map param x.2) ∈ boxFamily K.I)
    (hslab : ∀ i x, J.InSlab i x → K.InSlab i (x.1, ExtSimplex.map param x.2)) :
    IsTubeMap J K param {x | x ∈ boxFamily J.I ∧ (x.1, ExtSimplex.map param x.2) ∈ K.tubeSpace}
      (Set.indicator {x | x ∈ boxFamily J.I ∧ (x.1, ExtSimplex.map param x.2) ∈ K.tubeSpace}
        Prod.fst) := by
  dsimp only [IsTubeMap]
  refine ⟨?isOpen, ?subset, ?eqZero, ?mapsTo, ?smooth, ?submersion, ?detNonneg, ?singular,
    ?cut, ?bounded, ?proper⟩
  case isOpen =>
    exact J.isOpen_box.inter (K.isOpen_tubeSpace.preimage
      (continuous_fst.prodMk ((ExtSimplex.continuous_map param).comp' continuous_snd)))
  case subset =>
    intro x hx
    exact ⟨hx.1, fun h => hx.2.2.1 (hslab 0 x h), fun h => hx.2.2.2 (hslab 1 x h)⟩
  case eqZero =>
    intro _ hx
    exact Set.indicator_of_notMem hx _
  case mapsTo =>
    intro x hx
    rw [Set.indicator_of_mem hx]
    exact hx.2
  case smooth =>
    exact contDiff_fst.contDiffOn.congr fun v hv =>
      Set.indicator_of_mem (f := Prod.fst) hv
  case submersion =>
    intro x hx w
    rw [spaceJacobian_indicator_fst ?_ hx]
    · exact ⟨w, by simp, by simp⟩
    · exact J.isOpen_box.inter (K.isOpen_tubeSpace.preimage
        (continuous_fst.prodMk ((ExtSimplex.continuous_map param).comp' continuous_snd)))
  case detNonneg =>
    intro x hx
    rw [spaceJacobian_indicator_fst ?_ hx]
    · simp
    · exact J.isOpen_box.inter (K.isOpen_tubeSpace.preimage
        (continuous_fst.prodMk ((ExtSimplex.continuous_map param).comp' continuous_snd)))
  case singular =>
    intro x hx h
    rw [spaceJacobian_indicator_fst ?_ hx] at h
    · simp at h
    · exact J.isOpen_box.inter (K.isOpen_tubeSpace.preimage
        (continuous_fst.prodMk ((ExtSimplex.continuous_map param).comp' continuous_snd)))
  case cut =>
    intro x hx h
    rw [Set.indicator_of_mem hx, spaceJacobian_indicator_fst ?_ hx]
    · exact ⟨hslab 2 x h, fun v hv => by simp [hv],
        fun w => ⟨![w 0, w 1, 0], by simp, by simp, by simp⟩⟩
    · exact J.isOpen_box.inter (K.isOpen_tubeSpace.preimage
        (continuous_fst.prodMk ((ExtSimplex.continuous_map param).comp' continuous_snd)))
  case bounded =>
    intro L hL hLc
    exact ⟨(fun x => (x.1, ExtSimplex.map param x.2)) '' L,
      by rintro _ ⟨x, hx, rfl⟩; exact hbox x (hL hx),
      hLc.image (continuous_fst.prodMk ((ExtSimplex.continuous_map param).comp' continuous_snd)),
      fun x hx hxL => by rw [Set.indicator_of_mem hx]; exact ⟨x, hxL, rfl⟩⟩
  case proper =>
    intro L hL hLc W hW hWc
    convert hLc.inter_right (hWc.isClosed.preimage
      (f := fun x : SpacePoint J.dim => (x.1, ExtSimplex.map param x.2))
      (continuous_fst.prodMk ((ExtSimplex.continuous_map param).comp' continuous_snd))) using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      rw [Set.indicator_of_mem hx] at hxW
      exact ⟨hxL, hxW⟩
    · rintro ⟨hxL, hxW⟩
      refine ⟨⟨hL hxL, hW hxW⟩, hxL, ?_⟩
      rw [Set.indicator_of_mem (show x ∈ {x : SpacePoint J.dim |
        x ∈ boxFamily J.I ∧ (x.1, ExtSimplex.map param x.2) ∈ K.tubeSpace} from ⟨hL hxL, hW hxW⟩)]
      exact hxW

/-- The inclusion of a cell in one with finer or more intervals: over the parameters it moves
along `param`, and the strands are those of `K` that meet the box of `J`. -/
noncomputable def inclusion (J K : Cell) (param : Fin (J.dim + 1) →o Fin (K.dim + 1))
    (hbox : ∀ x, x ∈ boxFamily J.I → (x.1, ExtSimplex.map param x.2) ∈ boxFamily K.I)
    (hslab : ∀ i x, J.InSlab i x → K.InSlab i (x.1, ExtSimplex.map param x.2)) : TubeMap J K :=
  ⟨(param, {x | x ∈ boxFamily J.I ∧ (x.1, ExtSimplex.map param x.2) ∈ K.tubeSpace},
    Set.indicator {x | x ∈ boxFamily J.I ∧ (x.1, ExtSimplex.map param x.2) ∈ K.tubeSpace}
      Prod.fst), isTubeMap_inclusion J K param hbox hslab⟩

/-- The identity tube of a cell: its whole strand region, with the identity map. -/
noncomputable def id (J : Cell) : TubeMap J J :=
  inclusion J J OrderHom.id (fun x hx => by simpa [ExtSimplex.map_id] using hx)
    fun i x hx => by simpa [ExtSimplex.map_id] using hx

/-- The set of the identity tube is the strand region. -/
theorem id_U (J : Cell) : (TubeMap.id J).U = J.tubeSpace := by
  ext x
  simp only [TubeMap.id, inclusion, OrderHom.id_coe, ExtSimplex.map_id]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The map of the identity tube is the identity of space. -/
theorem id_ψ (J : Cell) {x : SpacePoint J.dim} (hx : x ∈ J.tubeSpace) :
    (TubeMap.id J).ψ x = x.1 := by
  rw [← id_U] at hx
  exact Set.indicator_of_mem hx _

/-- The identity tube is a left unit of composition. -/
theorem id_comp (f : TubeMap J K) : (TubeMap.id J).comp f = f := by
  have hU : ((TubeMap.id J).comp f).U = f.U := by
    ext x
    change x ∈ (TubeMap.id J).U ∧ ((TubeMap.id J).ψ x, ExtSimplex.map OrderHom.id x.2) ∈ f.U ↔ _
    rw [TubeMap.id_U, OrderHom.id_coe, ExtSimplex.map_id]
    exact ⟨fun h => by simpa [TubeMap.id_ψ J h.1] using h.2,
      fun h => ⟨f.subset h, by simpa [TubeMap.id_ψ J (f.subset h)] using h⟩⟩
  refine TubeMap.ext rfl hU (funext fun x => ?_)
  by_cases hx : x ∈ f.U
  · refine (TubeMap.compMap_of_mem _ f (Eq.mpr (congrArg (x ∈ ·) hU) hx :)).trans ?_
    simp only [TubeMap.toTarget, TubeMap.id_ψ J (f.subset hx)]
    exact congrArg f.ψ (Prod.ext rfl (ExtSimplex.map_id x.2))
  · exact (((TubeMap.id J).comp f).eq_zero x (hU ▸ hx)).trans (f.eq_zero x hx).symm

/-- The identity tube is a right unit of composition. -/
theorem comp_id (f : TubeMap J K) : f.comp (TubeMap.id K) = f := by
  have hU : (f.comp (TubeMap.id K)).U = f.U := by
    ext x
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [TubeMap.id_U]
    exact f.mapsTo x h
  refine TubeMap.ext rfl hU (funext fun x => ?_)
  by_cases hx : x ∈ f.U
  · exact (TubeMap.compMap_of_mem f _ (Eq.mpr (congrArg (x ∈ ·) hU) hx :)).trans
      (TubeMap.id_ψ K (f.mapsTo x hx))
  · exact ((f.comp (TubeMap.id K)).eq_zero x (hU ▸ hx)).trans (f.eq_zero x hx).symm

/-- Composition of tubes is associative. -/
theorem comp_assoc {P : Cell} (f : TubeMap J K) (g : TubeMap K N) (h : TubeMap N P) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  have key : ∀ x, x ∈ TubeMap.compSet f g →
      (f.comp g).toTarget x = g.toTarget (f.toTarget x) := fun x hx =>
    Prod.ext (TubeMap.compMap_of_mem f g hx)
      (ExtSimplex.map_comp (f.param : _ → _) (g.param : _ → _) x.2)
  have hU : ((f.comp g).comp h).U = (f.comp (g.comp h)).U := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      rw [key x h1] at h2
      exact ⟨h1.1, h1.2, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, by rw [key x ⟨h1, h2⟩]; exact h3⟩
  refine TubeMap.ext rfl hU (funext fun x => ?_)
  by_cases hx : x ∈ ((f.comp g).comp h).U
  · refine (TubeMap.compMap_of_mem _ h hx).trans ?_
    rw [key x hx.1]
    have hx' : x ∈ TubeMap.compSet f (g.comp h) := Eq.mp (congrArg (x ∈ ·) hU) hx
    exact ((TubeMap.compMap_of_mem f _ hx').trans
      (TubeMap.compMap_of_mem g h hx'.2)).symm
  · exact (((f.comp g).comp h).eq_zero x hx).trans
      ((f.comp (g.comp h)).eq_zero x (hU ▸ hx)).symm

end TubeMap

/-- The category of cells and oriented tubes between them, composed by taking preimages. -/
noncomputable instance Cell.category : SmallCategory Cell where
  Hom := TubeMap
  id := TubeMap.id
  comp := TubeMap.comp
  id_comp := TubeMap.id_comp
  comp_id := TubeMap.comp_id
  assoc := TubeMap.comp_assoc

end HigherFusion
