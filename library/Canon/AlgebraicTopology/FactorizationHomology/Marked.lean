/-
Factorization homology for manifolds with marked points and for manifolds with boundary.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Marked points and boundaries in factorization homology

Factorization homology of oriented manifolds has two extensions due to Ben-Zvi, Brochier and
Jordan. Each follows the same recipe. Fix a category of basic pieces; an algebra is a functor on
it that is symmetric monoidal with respect to disjoint union and insensitive to isotopies; its
factorization homology is the left Kan extension to all manifolds of the given kind.

* For *marked* manifolds, which are oriented manifolds carrying finitely many labelled points,
  the basic pieces are discs containing no more than one marked point. Embeddings are required to
  be bijective on marked points, and so the empty manifold fails to be initial.
* For manifolds *with boundary* the basic pieces are discs and half-spaces. Part of an algebra on
  these is a Swiss-cheese algebra, in which an `E₂`-algebra acts centrally on an algebra object.

## Main definitions

* `MarkedMfld`, `MarkedDisc`, `MarkedDiscAlgebra`, `MarkedMfld.factorizationHomology`: the
  theory with marked points.
* `OrientedMfldBd`, `BdDisc`, `BdDiscAlgebra`, `OrientedMfldBd.factorizationHomology`: the
  theory with boundary.
* `SwissCheeseAlgebra`: an `E₂`-algebra together with an algebra object on which it acts
  centrally.

## See more

* [D. Ben-Zvi, A. Brochier, D. Jordan, *Quantum character varieties and braided module
  categories*], Sections 2.2 and 2.3.
-/

open CategoryTheory MonoidalCategory Limits
open Topology TopologicalSpace
open scoped ContDiff

noncomputable section

local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-! ### Marked manifolds -/

/-- An oriented `n`-manifold in which finitely many points are marked by elements of `L`. The
marking is encoded as a function `mark` to `Option L` whose value is `none` off the marked
points. -/
structure MarkedMfld (n : ℕ) (L : Type)
    extends OrientedMfld n where
  /-- The label at a point, or `none` if the point carries no mark. -/
  mark : carrier → Option L
  /-- The set of marked points is finite. -/
  finite_mark : {p | mark p ≠ none}.Finite

namespace MarkedMfld

variable {n : ℕ} {L : Type}

/-- Marked manifolds form a category. A morphism is an oriented embedding which respects labels
and hits all marked points of its target, so it is a bijection between the marked points. -/
instance instCategory :
    Category (MarkedMfld n L) where
  Hom M N := {f : M.toOrientedMfld ⟶ N.toOrientedMfld //
    (∀ x, N.mark (f.1 x) = M.mark x) ∧ ∀ y, N.mark y ≠ none → y ∈ Set.range f.1}
  id M := ⟨𝟙 _, fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
  comp {M N P} f g := by
    refine ⟨f.1 ≫ g.1, fun x => (g.2.1 _).trans (f.2.1 x), fun z hz => ?_⟩
    obtain ⟨y, rfl⟩ := g.2.2 z hz
    obtain ⟨x, rfl⟩ := f.2.2 y fun hy => hz ((g.2.1 y).trans hy)
    exact ⟨x, rfl⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The marked embeddings between two marked manifolds carry the subspace topology from the
space of all oriented embeddings. -/
instance instTopologicalSpaceHom (X Y : MarkedMfld n L) :
    TopologicalSpace (X ⟶ Y) :=
  .induced (fun u => u.1) inferInstance

/-- The underlying smooth manifold of a marked manifold, as a functor: marks and orientation are
both dropped. -/
def forget (k : ℕ) (S : Type) :
    MarkedMfld k S ⥤ SmoothMfld k where
  obj X := X.toSmoothMfld
  map f := f.1.1

/-- Regard an oriented manifold as a marked one in which no point is marked. -/
def unmarked (X : OrientedMfld n) :
    MarkedMfld n L :=
  ⟨X, fun _ => none, by
    simp only [ne_eq, not_true_eq_false]
    simp only [Set.ofPred_false, Set.finite_empty]⟩

/-- The functor from oriented manifolds to marked manifolds given by the empty marking. -/
def unmarkedFunctor (k : ℕ) (S : Type) :
    OrientedMfld k ⥤ MarkedMfld k S where
  obj := unmarked
  map f := ⟨f, fun _ => rfl, fun _ hy => False.elim (hy rfl)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

open Classical in
/-- The model `ℝᵏ₀` with one marked point: Euclidean space, where the origin has label `c`. -/
def markedEuclidean (k : ℕ) (c : L) : MarkedMfld k L where
  toOrientedMfld := OrientedMfld.euclidean k
  mark (x : 𝔼 k) := if x = 0 then some c else none
  finite_mark := by
    refine Set.Finite.subset (Set.finite_singleton (0 : 𝔼 k)) ?_
    intro x hx
    exact (ite_ne_right_iff.1 hx).left

/-- The property of being a union of discs: the marked manifold is covered by finitely many
pairwise disjoint oriented open discs, none of which has two distinct marked points. -/
def IsDiscUnion : ObjectProperty (MarkedMfld n L) := fun X =>
  ∃ (m : ℕ) (d : Fin m → (OrientedMfld.euclidean n ⟶ X.toOrientedMfld)),
    Pairwise (fun i j => Disjoint (Set.range (d i).1) (Set.range (d j).1)) ∧
      ⋃ i, Set.range (d i).1 = Set.univ ∧
        ∀ i, {x ∈ Set.range (d i).1 | X.mark x ≠ none}.Subsingleton

/-- The marked manifold `Z` is the disjoint union of `X` and `Y` by way of two oriented
embeddings that respect labels and have complementary images. These embeddings need not be
morphisms of marked manifolds, because each one misses the marked points of the other piece. -/
def IsDisjointCover {X Y Z : MarkedMfld n L}
    (f : X.toOrientedMfld ⟶ Z.toOrientedMfld)
    (g : Y.toOrientedMfld ⟶ Z.toOrientedMfld) : Prop :=
  (∀ x, Z.mark (f.1 x) = X.mark x) ∧ (∀ y, Z.mark (g.1 y) = Y.mark y) ∧
    Disjoint (Set.range f.1) (Set.range g.1) ∧
      Set.range f.1 ∪ Set.range g.1 = Set.univ

end MarkedMfld

/-- The full subcategory of marked manifolds on the disjoint unions of discs, where a disc has
one marked point or none. -/
abbrev MarkedDisc (k : ℕ) (S : Type) : Type 1 :=
  (MarkedMfld.IsDiscUnion (n := k) (L := S)).FullSubcategory

instance {k : ℕ} {S : Type} (D E : MarkedDisc k S) :
    TopologicalSpace (D ⟶ E) :=
  .induced (fun u => u.hom) inferInstance

/-- Discs without marks sit inside marked discs. Restricting an algebra on marked discs along
this functor yields its underlying `Eₖ`-algebra. -/
def MarkedDisc.ofDisc (k : ℕ) (S : Type) :
    (OrientedMfld.IsDiscUnion (n := k)).FullSubcategory ⥤ MarkedDisc k S :=
  ObjectProperty.lift _ (OrientedMfld.IsDiscUnion.ι ⋙ MarkedMfld.unmarkedFunctor k S) fun D => by
    obtain ⟨m, d, hd, hc⟩ := D.property
    exact ⟨m, d, hd, hc, fun _ _ hx => (hx.2 rfl).elim⟩

/-! ### Manifolds with boundary and their orientations -/

section Boundary

open Manifold

namespace SmoothMfldBd

variable {n : ℕ} [NeZero n]

/-- An orientation of a smooth manifold with boundary, given by comparing it at every point `p`
with the preferred chart there; the outcome is `sign p`. Continuity is expressed chart by chart:
the sign of a chart `c` relative to the orientation does not change near any point of the source
of `c`. -/
structure Orientation (X : SmoothMfldBd n) where
  /-- How the preferred chart at a point compares with the orientation. -/
  sign : X.carrier → SignType
  /-- The comparison is never degenerate: its value is `1` or `-1`. -/
  sign_ne_zero (p : X.carrier) : sign p ≠ 0
  /-- Read in any chart, the orientation is locally constant. -/
  eventually_eq (c : OpenPartialHomeomorph X.carrier (EuclideanHalfSpace n))
    (hc : c ∈ atlas (EuclideanHalfSpace n) X.carrier) (p : X.carrier) (hp : p ∈ c.source) :
    ∀ᶠ q in 𝓝 p, sign q * SignType.sign (mfderiv (𝓡∂ n) (𝓡∂ n) c q : (𝔼 n) →L[ℝ] 𝔼 n).det =
      sign p * SignType.sign (mfderiv (𝓡∂ n) (𝓡∂ n) c p : (𝔼 n) →L[ℝ] 𝔼 n).det

/-- The sign of the determinant of the derivative of `u` at `p`, where the tangent spaces are
identified with `ℝⁿ` by the preferred charts. -/
def jacobianSign {M N : SmoothMfldBd n} (u : M.carrier → N.carrier) (p : M.carrier) :
    SignType :=
  SignType.sign (mfderiv (𝓡∂ n) (𝓡∂ n) u p : (𝔼 n) →L[ℝ] 𝔼 n).det

omit [NeZero n] in
theorem sign_det_id : SignType.sign (ContinuousLinearMap.id ℝ (𝔼 n)).det = 1 := by
  have hdet := LinearMap.det_id (A := ℝ) (M := 𝔼 n)
  exact (congrArg SignType.sign hdet).trans sign_one

omit [NeZero n] in
theorem sign_det_comp (S T : (𝔼 n) →L[ℝ] 𝔼 n) :
    SignType.sign (S.comp T).det = SignType.sign S.det * SignType.sign T.det := by
  have hdet := LinearMap.det_comp (S : (𝔼 n) →ₗ[ℝ] 𝔼 n) T
  exact (congrArg SignType.sign hdet).trans (sign_mul _ _)

theorem jacobianSign_id {M : SmoothMfldBd n} (p : M.carrier) :
    jacobianSign (M := M) (N := M) id p = 1 := by
  unfold jacobianSign
  erw [mfderiv_id]
  exact sign_det_id

theorem jacobianSign_comp {M N P : SmoothMfldBd n} (u : M ⟶ N) (v : N ⟶ P) (p : M.carrier) :
    jacobianSign (M := M) (N := P) (v.1 ∘ u.1) p =
      jacobianSign (M := N) v.1 (u.1 p) * jacobianSign (M := M) u.1 p := by
  have hsmooth : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  rw [jacobianSign]
  erw [mfderiv_comp p (v.2.2.contMDiff.mdifferentiableAt hsmooth)
    (u.2.2.contMDiff.mdifferentiableAt hsmooth)]
  exact sign_det_comp _ _

/-- If the atlas has a single chart, which is then preferred at every point, the manifold gets
the orientation of `ℝⁿ` pulled back along that chart. -/
def Orientation.ofSingleChart (X : SmoothMfldBd n)
    (hX : ∀ c ∈ atlas (EuclideanHalfSpace n) X.carrier,
      ∀ q, chartAt (EuclideanHalfSpace n) q = c) :
    Orientation X where
  sign _ := 1
  sign_ne_zero _ := one_ne_zero
  eventually_eq c hc x _ := by
    have key (p : X.carrier) :
        SignType.sign (mfderiv (𝓡∂ n) (𝓡∂ n) c p : (𝔼 n) →L[ℝ] 𝔼 n).det = 1 := by
      have hcoord : (tangentCoordChange (𝓡∂ n) p p p : (𝔼 n) →L[ℝ] 𝔼 n) =
          ContinuousLinearMap.id ℝ (𝔼 n) :=
        ContinuousLinearMap.ext fun w => tangentCoordChange_self (mem_extChartAt_source p)
      rw [← hX c hc p, mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ p)]
      exact (congrArg (fun A : (𝔼 n) →L[ℝ] 𝔼 n => SignType.sign A.det) hcoord).trans sign_det_id
    refine Filter.Eventually.of_forall fun y => ?_
    rw [key y, key x]

/-- The diffeomorphism between a manifold and its largest open subset. -/
def topDiffeomorph (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X] :
    (⊤ : Opens X) ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ X where
  toEquiv := (Homeomorph.Set.univ X).toEquiv
  contMDiff_toFun :=
    contMDiff_subtype_val
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff (⊤ : Opens X) (Homeomorph.Set.univ X).symm).1 contMDiff_id

theorem isFinitary_of_piece {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
    (hX : Nonempty ((⊤ : Opens X) ≃ₘ^∞⟮𝓡∂ n, 𝓘(ℝ, 𝔼 n)⟯ 𝔼 n) ∨
      Nonempty ((⊤ : Opens X) ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ EuclideanHalfSpace n)) :
    IsFinitaryWithBoundary n X := by
  refine ⟨Unit, inferInstance, fun _ => ⊤, iSup_const, fun S _ _ => ?_⟩
  rwa [show S.inf (fun _ => ⊤) = ⊤ from top_le_iff.1 (Finset.le_inf fun _ _ => le_rfl)]

/-- The smooth manifold with boundary `ℝ≥0 × ℝᵏ⁻¹`, that is, the closed half-space. -/
def halfSpace (k : ℕ) [NeZero k] : SmoothMfldBd k where
  carrier := EuclideanHalfSpace k
  t2 := by
    unfold EuclideanHalfSpace
    infer_instance
  isFinitary := isFinitary_of_piece (Or.inr ⟨topDiffeomorph _⟩)

/-- The interior of the closed half-space: the points of positive height. -/
def halfSpaceInterior (k : ℕ) [NeZero k] : Opens (EuclideanHalfSpace k) :=
  ⟨{p | 0 < p.1.ofLp 0}, isOpen_lt continuous_const (by fun_prop)⟩

/-- Change the height of a point of `ℝⁿ` by `ρ`. The height is the coordinate `0`, which measures
the distance to the boundary of the half-space; all other coordinates stay fixed. -/
def mapHeight (ρ : ℝ → ℝ) (v : 𝔼 n) : 𝔼 n :=
  WithLp.toLp 2 (Function.update v.ofLp 0 (ρ (v.ofLp 0)))

theorem mapHeight_zero (ρ : ℝ → ℝ) (v : 𝔼 n) :
    (mapHeight ρ v).ofLp 0 = ρ (v.ofLp 0) := by
  simp only [Function.update_self, mapHeight]

theorem mapHeight_comp (ρ σ : ℝ → ℝ) (v : 𝔼 n) :
    mapHeight ρ (mapHeight σ v) = mapHeight (ρ ∘ σ) v := by
  simp only [mapHeight, Function.comp_apply, Function.update_self, Function.update_idem]

theorem mapHeight_eq_self {φ : ℝ → ℝ} {x : 𝔼 n}
    (hfix : φ (x.ofLp 0) = x.ofLp 0) : mapHeight φ x = x := by
  simp only [mapHeight, hfix, Function.update_eq_self]

theorem contDiffAt_mapHeight {φ : ℝ → ℝ} {x : 𝔼 n}
    (hφ : ContDiffAt ℝ ∞ φ (x.ofLp 0)) : ContDiffAt ℝ ∞ (mapHeight φ) x := by
  have hcoord (j : Fin n) : ContDiff ℝ ∞ fun v : 𝔼 n => v.ofLp j :=
    (EuclideanSpace.proj j : (𝔼 n) →L[ℝ] ℝ).contDiff
  refine contDiffAt_euclidean.2 fun j => ?_
  by_cases hj : j = 0
  · subst hj
    simp only [Function.update_self, mapHeight]
    exact hφ.comp x (hcoord 0).contDiffAt
  · simpa only [mapHeight, Function.update_of_ne hj] using (hcoord j).contDiffAt

/-- Taking the logarithm of the height identifies the interior of the half-space with `ℝⁿ`. -/
def halfSpaceInteriorDiffeomorph (k : ℕ) [NeZero k] :
    halfSpaceInterior k ≃ₘ^∞⟮𝓡∂ k, 𝓘(ℝ, 𝔼 k)⟯ 𝔼 k where
  toFun p := mapHeight Real.log p.1.1
  invFun v :=
    ⟨⟨mapHeight Real.exp v, (Real.exp_pos _).le.trans_eq (mapHeight_zero Real.exp v).symm⟩,
      (Real.exp_pos _).trans_eq (mapHeight_zero Real.exp v).symm⟩
  left_inv p := by
    refine Subtype.ext (Subtype.ext ?_)
    exact (mapHeight_comp Real.exp Real.log p.1.1).trans (mapHeight_eq_self (Real.exp_log p.2))
  right_inv v :=
    (mapHeight_comp Real.log Real.exp v).trans (mapHeight_eq_self (Real.log_exp _))
  contMDiff_toFun p := by
    have hlog : ContDiffAt ℝ ∞ (mapHeight Real.log) p.1.1 :=
      contDiffAt_mapHeight (Real.contDiffAt_log.2 (ne_of_gt p.2))
    exact (hlog.contMDiffAt.comp _ ((𝓡∂ k).contMDiff _)).comp _
      contMDiff_subtype_val.contMDiffAt
  contMDiff_invFun := by
    have hsmooth : ContDiff ℝ ∞ (mapHeight (n := k) Real.exp) := by
      rw [contDiff_iff_contDiffAt]
      intro w
      exact contDiffAt_mapHeight Real.contDiff_exp.contDiffAt
    have hheight (v : 𝔼 k) : 0 ≤ (mapHeight Real.exp v).ofLp 0 := by
      rw [mapHeight_zero]
      exact (Real.exp_pos _).le
    have hmem (v : 𝔼 k) : mapHeight Real.exp v ∈ Set.range (𝓡∂ k) :=
      ⟨⟨mapHeight Real.exp v, hheight v⟩, rfl⟩
    refine (ContMDiff.subtypeVal_comp_iff (halfSpaceInterior k) _).mp ?_
    refine (((𝓡∂ k).contMDiffOn_symm).comp_contMDiff hsmooth.contMDiff hmem).congr fun v => ?_
    exact ((𝓡∂ k).left_inv _).symm

/-- The smooth manifold with (empty) boundary `ℝⁿ`, for which the interior of the half-space
serves as the model. -/
def euclidean (k : ℕ) [NeZero k] : SmoothMfldBd k where
  carrier := halfSpaceInterior k
  t2 := by
    have hausdorff : T2Space (EuclideanHalfSpace k) := by
      unfold EuclideanHalfSpace
      infer_instance
    infer_instance
  isFinitary := isFinitary_of_piece <| Or.inl
    ⟨(topDiffeomorph _).trans (halfSpaceInteriorDiffeomorph k)⟩

end SmoothMfldBd

/-- A smooth manifold with boundary together with an orientation of it. -/
structure OrientedMfldBd (k : ℕ) [NeZero k]
    extends SmoothMfldBd k where
  /-- The chosen orientation of the underlying manifold. -/
  orientation : toSmoothMfldBd.Orientation

namespace OrientedMfldBd

variable {n : ℕ} [NeZero n]

open SmoothMfldBd in
/-- Oriented manifolds with boundary form a category, whose morphisms are the open embeddings
that preserve orientations. -/
instance instCategory :
    Category (OrientedMfldBd n) where
  Hom X Y := {u : X.toSmoothMfldBd ⟶ Y.toSmoothMfldBd // ∀ p,
    Y.orientation.sign (u p) =
      X.orientation.sign p * jacobianSign (M := X.toSmoothMfldBd) u p}
  id X := ⟨𝟙 _, fun p => by
    have hid := jacobianSign_id (M := X.toSmoothMfldBd) p
    exact (mul_one _).symm.trans (congrArg _ hid.symm)⟩
  comp {X Y Z} u v := ⟨u.1 ≫ v.1, fun p => by
    have hchain := jacobianSign_comp u.1 v.1 p
    change Z.orientation.sign (v.1 (u.1 p)) = _ * jacobianSign (M := X.toSmoothMfldBd) (v.1 ∘ u.1) p
    rw [v.2, u.2, mul_assoc, mul_comm (jacobianSign _ p)]
    exact congrArg _ hchain.symm⟩

/-- The compact-open topology on the set of embeddings between two manifolds with boundary. -/
instance instTopologicalSpaceHom (X Y : OrientedMfldBd n) :
    TopologicalSpace (X ⟶ Y) :=
  .induced (fun φ => (⟨φ.1.1, φ.1.2.1.continuous⟩ : C(X.carrier, Y.carrier))) inferInstance

/-- The closed half-space, oriented in the standard way. -/
def halfSpace (k : ℕ) [NeZero k] : OrientedMfldBd k :=
  ⟨SmoothMfldBd.halfSpace k,
    .ofSingleChart _ fun _ hchart _ => (chartedSpaceSelf_atlas.1 hchart).symm⟩

/-- The standard orientation on `ℝⁿ`, regarded as a manifold whose boundary is empty. -/
def euclidean (k : ℕ) [NeZero k] : OrientedMfldBd k :=
  ⟨SmoothMfldBd.euclidean k, .ofSingleChart _ fun _ hatlas _ => by
    obtain ⟨_, ⟨_, rfl⟩, hmem⟩ := hatlas
    exact (Set.mem_singleton_iff.1 hmem).symm⟩

/-- A manifold has this property if it splits into finitely many disjoint open pieces, each of
them a disc or a half-space. -/
def IsDiscUnion :
    ObjectProperty (OrientedMfldBd n) := fun X =>
  ∃ (k : ℕ) (part : Fin k → Opens X.carrier), Pairwise (fun r s => Disjoint (part r) (part s)) ∧
    iSup part = ⊤ ∧ ∀ r, Nonempty (part r ≃ₘ^∞⟮𝓡∂ n, 𝓘(ℝ, 𝔼 n)⟯ 𝔼 n) ∨
      Nonempty (part r ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ EuclideanHalfSpace n)

end OrientedMfldBd

/-- The full subcategory of oriented manifolds with boundary on the finite disjoint unions of
discs and half-spaces. -/
abbrev BdDisc (k : ℕ) [NeZero k] : Type 1 :=
  (OrientedMfldBd.IsDiscUnion (n := k)).FullSubcategory

namespace BdDisc

variable {n : ℕ} [NeZero n]

instance (X Y : BdDisc n) : TopologicalSpace (X ⟶ Y) := .induced (fun φ => φ.hom) inferInstance

/-- The object of `BdDisc n` that consists of a single disc. -/
def euclidean (k : ℕ) [NeZero k] : BdDisc k :=
  ⟨OrientedMfldBd.euclidean k, 1, fun _ => ⊤,
    fun r s hrs => absurd (Subsingleton.elim r s) hrs, iSup_const,
    fun _ => Or.inl ⟨(SmoothMfldBd.topDiffeomorph _).trans
      (SmoothMfldBd.halfSpaceInteriorDiffeomorph k)⟩⟩

/-- The object of `BdDisc n` that consists of a single half-space. -/
def halfSpace (k : ℕ) [NeZero k] : BdDisc k :=
  ⟨OrientedMfldBd.halfSpace k, 1, fun _ => ⊤,
    fun r s hrs => absurd (Subsingleton.elim r s) hrs, iSup_const,
    fun _ => Or.inr ⟨SmoothMfldBd.topDiffeomorph (EuclideanHalfSpace k)⟩⟩

/-- The images of two embeddings are complementary, so that the common target is the disjoint
union of the two sources. -/
def IsDisjointCover {U V W : BdDisc n}
    (u : U ⟶ W) (v : V ⟶ W) : Prop :=
  Disjoint (Set.range u.hom.1.1) (Set.range v.hom.1.1) ∧
    Set.range u.hom.1.1 ∪ Set.range v.hom.1.1 = Set.univ

end BdDisc

end Boundary

/-! ### Algebras on model pieces, and how they extend to manifolds -/

variable {C : Type*} [Category C]
  [MonoidalCategory C] [SymmetricCategory C]

variable (C) in
/-- A `C`-valued algebra on discs and half-spaces. It is a functor out of `BdDisc n` that does
not distinguish isotopic embeddings, equipped with isomorphisms from tensor products of values
to values at disjoint unions; these are natural, symmetric, associative and unital. -/
structure BdDiscAlgebra (k : ℕ) [NeZero k] where
  /-- The underlying functor on discs and half-spaces. -/
  toFunctor : BdDisc k ⥤ C
  /-- The functor identifies embeddings that are isotopic. -/
  isotopy {X Y : BdDisc k} {u v : X ⟶ Y} : Joined u v → toFunctor.map u = toFunctor.map v
  /-- The map from the tensor unit to the value at an empty object. -/
  unit (X : BdDisc k) : IsEmpty X.obj.carrier → (𝟙_ C ⟶ toFunctor.obj X)
  /-- Empty objects are sent to the tensor unit. -/
  isIso_unit (X : BdDisc k) (hX : IsEmpty X.obj.carrier) : IsIso (unit X hX)
  /-- The map from the tensor product of two values to the value at the disjoint union. -/
  mul {X Y Z : BdDisc k} (u : X ⟶ Z) (v : Y ⟶ Z) : BdDisc.IsDisjointCover u v →
    (toFunctor.obj X ⊗ toFunctor.obj Y ⟶ toFunctor.obj Z)
  /-- Disjoint unions are sent to tensor products. -/
  isIso_mul {X Y Z : BdDisc k} (u : X ⟶ Z) (v : Y ⟶ Z) (hc : BdDisc.IsDisjointCover u v) :
    IsIso (mul u v hc)
  /-- Compatibility of `mul` with embeddings of the pieces. -/
  mul_natural {X Y Z X' Y' Z' : BdDisc k} (u : X ⟶ Z) (v : Y ⟶ Z) (u' : X' ⟶ Z')
    (v' : Y' ⟶ Z') (hc : BdDisc.IsDisjointCover u v) (hc' : BdDisc.IsDisjointCover u' v')
    (a : X ⟶ X') (b : Y ⟶ Y') (w : Z ⟶ Z') : u ≫ w = a ≫ u' → v ≫ w = b ≫ v' →
      (toFunctor.map a ⊗ₘ toFunctor.map b) ≫ mul u' v' hc' =
        mul u v hc ≫ toFunctor.map w
  /-- Exchanging the two summands corresponds to the braiding. -/
  mul_comm {X Y Z : BdDisc k} (u : X ⟶ Z) (v : Y ⟶ Z) (hc : BdDisc.IsDisjointCover u v)
    (hc' : BdDisc.IsDisjointCover v u) :
    (β_ _ _).hom ≫ mul v u hc' = mul u v hc
  /-- The two ways to assemble three summands agree up to the associator. -/
  mul_assoc {X Y Z P Q T : BdDisc k} (a : X ⟶ P) (b : Y ⟶ P) (p : P ⟶ T) (z : Z ⟶ T)
    (c : Y ⟶ Q) (d : Z ⟶ Q) (x : X ⟶ T) (q : Q ⟶ T) (h₁ : BdDisc.IsDisjointCover a b)
    (h₂ : BdDisc.IsDisjointCover p z) (h₃ : BdDisc.IsDisjointCover c d)
    (h₄ : BdDisc.IsDisjointCover x q) :
    a ≫ p = x → b ≫ p = c ≫ q → d ≫ q = z → (mul a b h₁ ▷ toFunctor.obj Z) ≫ mul p z h₂ =
      (α_ _ _ _).hom ≫ (toFunctor.obj X ◁ mul c d h₃) ≫ mul x q h₄
  /-- Adding an empty summand corresponds to the left unitor. -/
  unit_mul {X Z : BdDisc k} (e : X ⟶ Z) (hX : IsEmpty X.obj.carrier)
    (hc : BdDisc.IsDisjointCover e (𝟙 Z)) :
    (unit X hX ▷ toFunctor.obj Z) ≫ mul e (𝟙 Z) hc = (λ_ _).hom

variable (C) in
/-- A `C`-valued algebra on marked discs: the analogue of `BdDiscAlgebra` in which the pieces
are marked discs. The unmarked disc is sent to an algebra `A`, and a disc whose marked point
has the label `l` is sent to an `A`-module. -/
structure MarkedDiscAlgebra (k : ℕ) (S : Type) where
  /-- The underlying functor on marked discs. -/
  toFunctor : MarkedDisc k S ⥤ C
  /-- The functor identifies embeddings that are isotopic. -/
  isotopy {X Y : MarkedDisc k S} {u v : X ⟶ Y} : Joined u v → toFunctor.map u = toFunctor.map v
  /-- The map from the tensor unit to the value at an empty object. -/
  unit (X : MarkedDisc k S) : IsEmpty X.obj.carrier → (𝟙_ C ⟶ toFunctor.obj X)
  /-- Empty objects are sent to the tensor unit. -/
  isIso_unit (X : MarkedDisc k S) (hX : IsEmpty X.obj.carrier) : IsIso (unit X hX)
  /-- The map from the tensor product of two values to the value at the disjoint union. -/
  mul {X Y Z : MarkedDisc k S} (u : X.obj.toOrientedMfld ⟶ Z.obj.toOrientedMfld)
    (v : Y.obj.toOrientedMfld ⟶ Z.obj.toOrientedMfld) : MarkedMfld.IsDisjointCover u v →
    (toFunctor.obj X ⊗ toFunctor.obj Y ⟶ toFunctor.obj Z)
  /-- Disjoint unions are sent to tensor products. -/
  isIso_mul {X Y Z : MarkedDisc k S} (u : X.obj.toOrientedMfld ⟶ Z.obj.toOrientedMfld)
    (v : Y.obj.toOrientedMfld ⟶ Z.obj.toOrientedMfld) (hc : MarkedMfld.IsDisjointCover u v) :
    IsIso (mul u v hc)
  /-- Compatibility of `mul` with embeddings of the pieces. -/
  mul_natural {X Y Z X' Y' Z' : MarkedDisc k S} (u : X.obj.toOrientedMfld ⟶ Z.obj.toOrientedMfld)
    (v : Y.obj.toOrientedMfld ⟶ Z.obj.toOrientedMfld)
    (u' : X'.obj.toOrientedMfld ⟶ Z'.obj.toOrientedMfld)
    (v' : Y'.obj.toOrientedMfld ⟶ Z'.obj.toOrientedMfld) (hc : MarkedMfld.IsDisjointCover u v)
    (hc' : MarkedMfld.IsDisjointCover u' v') (a : X ⟶ X') (b : Y ⟶ Y') (w : Z ⟶ Z') :
    u ≫ w.hom.1 = a.hom.1 ≫ u' → v ≫ w.hom.1 = b.hom.1 ≫ v' →
      (toFunctor.map a ⊗ₘ toFunctor.map b) ≫ mul u' v' hc' =
        mul u v hc ≫ toFunctor.map w
  /-- Exchanging the two summands corresponds to the braiding. -/
  mul_comm {X Y Z : MarkedDisc k S} (u : X.obj.toOrientedMfld ⟶ Z.obj.toOrientedMfld)
    (v : Y.obj.toOrientedMfld ⟶ Z.obj.toOrientedMfld) (hc : MarkedMfld.IsDisjointCover u v)
    (hc' : MarkedMfld.IsDisjointCover v u) :
    (β_ _ _).hom ≫ mul v u hc' = mul u v hc
  /-- The two ways to assemble three summands agree up to the associator. -/
  mul_assoc {X Y Z P Q T : MarkedDisc k S} (a : X.obj.toOrientedMfld ⟶ P.obj.toOrientedMfld)
    (b : Y.obj.toOrientedMfld ⟶ P.obj.toOrientedMfld)
    (p : P.obj.toOrientedMfld ⟶ T.obj.toOrientedMfld)
    (z : Z.obj.toOrientedMfld ⟶ T.obj.toOrientedMfld)
    (c : Y.obj.toOrientedMfld ⟶ Q.obj.toOrientedMfld)
    (d : Z.obj.toOrientedMfld ⟶ Q.obj.toOrientedMfld)
    (x : X.obj.toOrientedMfld ⟶ T.obj.toOrientedMfld)
    (q : Q.obj.toOrientedMfld ⟶ T.obj.toOrientedMfld) (h₁ : MarkedMfld.IsDisjointCover a b)
    (h₂ : MarkedMfld.IsDisjointCover p z) (h₃ : MarkedMfld.IsDisjointCover c d)
    (h₄ : MarkedMfld.IsDisjointCover x q) :
    a ≫ p = x → b ≫ p = c ≫ q → d ≫ q = z → (mul a b h₁ ▷ toFunctor.obj Z) ≫ mul p z h₂ =
      (α_ _ _ _).hom ≫ (toFunctor.obj X ◁ mul c d h₃) ≫ mul x q h₄
  /-- Adding an empty summand corresponds to the left unitor. -/
  unit_mul {X Z : MarkedDisc k S} (e : X.obj.toOrientedMfld ⟶ Z.obj.toOrientedMfld)
    (hX : IsEmpty X.obj.carrier) (hc : MarkedMfld.IsDisjointCover e (𝟙 Z.obj.toOrientedMfld)) :
    (unit X hX ▷ toFunctor.obj Z) ≫ mul e (𝟙 _) hc = (λ_ _).hom

/-- The factorization homology of marked manifolds with coefficients in an algebra on marked
discs. It is the pointwise left Kan extension along the inclusion of marked discs into marked
manifolds. -/
def MarkedMfld.factorizationHomology {k : ℕ} {S : Type}
    (R : MarkedDiscAlgebra C k S)
    [MarkedMfld.IsDiscUnion.ι.HasPointwiseLeftKanExtension R.toFunctor] :
    MarkedMfld k S ⥤ C :=
  MarkedMfld.IsDiscUnion.ι.pointwiseLeftKanExtension R.toFunctor

/-- The factorization homology of manifolds with boundary with coefficients in an algebra on
discs and half-spaces. It is the pointwise left Kan extension along the inclusion of these
pieces into all oriented manifolds with boundary. -/
def OrientedMfldBd.factorizationHomology {k : ℕ} [NeZero k]
    (R : BdDiscAlgebra C k)
    [OrientedMfldBd.IsDiscUnion.ι.HasPointwiseLeftKanExtension R.toFunctor] :
    OrientedMfldBd k ⥤ C :=
  OrientedMfldBd.IsDiscUnion.ι.pointwiseLeftKanExtension R.toFunctor

variable (C) in
/-- A Swiss-cheese algebra with values in a symmetric monoidal category. Discs give an
`E₂`-algebra `A`, the half-space gives an algebra object `B`, and embedding a disc in the
half-space gives an algebra morphism `z` from `A` to `B` that lands in the center of `B`. As
`C` has equalities where one would otherwise ask for higher homotopies, centrality is a
condition on `z`, and `z` amounts to the map to the center. -/
structure SwissCheeseAlgebra where
  /-- The `E₂`-algebra given by discs in the interior. -/
  A : IsotopyDiscAlgebra
    (OrientedMfld.IsDiscUnion.ι ⋙ OrientedMfld.toSmooth 2) C
  /-- The object assigned to the half-space. -/
  B : C
  /-- The algebra structure on `B`, from placing half-spaces in a half-space. -/
  [monObj : MonObj B]
  /-- The morphism induced by a disc in the half-space. -/
  z : (A.toFunctor.obj <| Disc.euclidean 2) ⟶ B
  /-- `z` preserves the unit, which comes from the empty embedding. -/
  z_one (U : (OrientedMfld.IsDiscUnion (n := 2)).FullSubcategory)
    (hU : IsEmpty ((OrientedMfld.IsDiscUnion.ι ⋙ OrientedMfld.toSmooth 2).obj U).carrier)
    (e : U ⟶ Disc.euclidean 2) : A.unit U hU ≫ A.toFunctor.map e ≫ z = MonObj.one
  /-- `z` preserves the product, which comes from two discs inside one disc. -/
  z_mul (U : (OrientedMfld.IsDiscUnion (n := 2)).FullSubcategory) (u v : Disc.euclidean 2 ⟶ U)
    (hc : IsotopyDiscAlgebra.IsDisjointCover (OrientedMfld.IsDiscUnion.ι ⋙
      OrientedMfld.toSmooth 2) u v)
    (e : U ⟶ Disc.euclidean 2) :
    (z ⊗ₘ z) ≫ MonObj.mul = A.mul u v hc ≫ A.toFunctor.map e ≫ z
  /-- The image of `z` is central: multiplying by it on the left or on the right is the same. -/
  z_central : z ▷ B ≫ MonObj.mul =
    (β_ _ B).hom ≫ B ◁ z ≫ MonObj.mul

attribute [instance]
  SwissCheeseAlgebra.monObj
