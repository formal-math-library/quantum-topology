import Canon.Bordism.Higher.Interval
import Canon.HigherCat.NFold
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Lemmas on smooth families of ordered closed intervals

End point formulas for the restriction of the parameter and for the selection of intervals,
functoriality of the selection, and order relations between end points of different
intervals of one family.

The second part contracts the spaces of intervals: a family of intervals is moved towards the
constant family of unit intervals by convex combination of the end points, with a weight that
is a smooth transition function of an affine function of the parameter. This gives simplicial
homotopies from the identity of every level of `HigherBord.Int` and of `HigherBord.IntN n` to a
constant map, so that all these levels are weakly contractible.

The third part treats the Segal maps. The contractions are compatible with all structure maps,
so they also contract the homotopy fibre products of the levels; a map between weakly
contractible simplicial sets is a weak homotopy equivalence. Hence the comparison maps of the
Segal squares of `Int` and of `Int^n` are weak homotopy equivalences. No fibrancy of the levels
is used, and none is claimed: the levels carry the closed conditions `a_{j-1} ≤ a_j`.

The fourth part treats invertible arrows. Convex combination of two families, with the same
weights, joins any two simplices of a level compatibly with all structure maps; it follows that
the spaces of arrows of `Int` are connected, that every arrow is invertible up to homotopy, and
that the degeneracy map from the level `0` is a weak homotopy equivalence onto the space of
invertible arrows.

## Main results

* `HigherBord.IntSimplex.contract c I`: the family `I` moved towards the unit interval.
* `HigherBord.IntSimplex.conv c I J`: the convex combination of two families.
* `HigherBord.Int.homotopy`, `HigherBord.IntN.homotopy`: the contracting homotopies.
* `HigherBord.Int.isWeakEquivalence_toUnit`, `HigherBord.IntN.isWeakEquivalence_toUnit`: the
  levels of `Int` and of `Int^n` are weakly contractible.
* `HigherCat.exists_isWeakEquivalence_hoPullback_lift_of_contraction`: in a simplicial space
  whose levels are contracted compatibly with its structure maps, the comparison maps of the
  Segal squares are weak homotopy equivalences.
* `HigherCat.isInvertible_of_conv`: in a simplicial space whose levels carry compatible maps
  joining any two simplices, every arrow is invertible up to homotopy.
* `HigherBord.Int.exists_isWeakEquivalence_segal_lift`: the Segal maps of `Int` are weak
  homotopy equivalences.
* `HigherBord.Int.isInvertible`, `HigherBord.Int.exists_isWeakEquivalence_invSpace`: every
  arrow of `Int` is invertible, and the degeneracy map from the level `0` is a weak homotopy
  equivalence onto the space of invertible arrows.
* `HigherBord.IntN.exists_isWeakEquivalence_segal_lift`,
  `HigherBord.IntN.isEssentiallyConstant_freeze`: the Segal maps of `Int^n` in each direction are
  weak homotopy equivalences, and `Int^n` is essentially constant behind an index `0`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherBord

namespace ExtSimplex

variable {l m : ℕ}

/-- The affine function on the extended simplex with the values `c` at the vertices. -/
def affine (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  ∑ i, s.1 i * c i

/-- The affine function with values `c` at the vertices is smooth. -/
theorem isSmooth_affine (c : Fin (l + 1) → ℝ) : IsSmooth (affine c) :=
  ⟨fun x => ∑ i, x i * c i,
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const, fun _ => rfl⟩

/-- The affine function with values `c` at the vertices, restricted along the map of extended
simplices induced by `f`, is the affine function with values `c ∘ f`. -/
theorem affine_map (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ) (s : ExtSimplex m) :
    affine c (map f s) = affine (c ∘ f) s := by
  simp only [affine, map_val, pushforward_apply, Finset.sum_mul, Function.comp_apply]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- The affine function with the value `0` at all vertices vanishes. -/
theorem affine_zero (s : ExtSimplex l) : affine (fun _ => 0) s = 0 := by
  simp [affine]

/-- The affine function with the value `1` at all vertices is constant equal to `1`. -/
theorem affine_one (s : ExtSimplex l) : affine (fun _ => 1) s = 1 := by
  simp [affine, s.2]

end ExtSimplex

namespace IntSimplex

variable {k k' k'' l m : ℕ}

/-- The left end points of a restricted family. -/
@[simp]
theorem spatial_a (f : Fin (m + 1) → Fin (l + 1)) (I : IntSimplex k l) (j : Fin (k + 1))
    (s : ExtSimplex m) : (I.spatial f).a j s = I.a j (ExtSimplex.map f s) :=
  rfl

/-- The right end points of a restricted family. -/
@[simp]
theorem spatial_b (f : Fin (m + 1) → Fin (l + 1)) (I : IntSimplex k l) (j : Fin (k + 1))
    (s : ExtSimplex m) : (I.spatial f).b j s = I.b j (ExtSimplex.map f s) :=
  rfl

/-- The left end points of the family of selected intervals. -/
@[simp]
theorem reindex_a (g : Fin (k' + 1) →o Fin (k + 1)) (I : IntSimplex k l) (j : Fin (k' + 1))
    (s : ExtSimplex l) : (I.reindex g).a j s = I.a (g j) s :=
  rfl

/-- The right end points of the family of selected intervals. -/
@[simp]
theorem reindex_b (g : Fin (k' + 1) →o Fin (k + 1)) (I : IntSimplex k l) (j : Fin (k' + 1))
    (s : ExtSimplex l) : (I.reindex g).b j s = I.b (g j) s :=
  rfl

/-- Selecting all intervals in their order does nothing. -/
@[simp]
theorem reindex_id (I : IntSimplex k l) : I.reindex OrderHom.id = I :=
  rfl

/-- Selecting along a composite is selecting twice. -/
theorem reindex_comp (g : Fin (k' + 1) →o Fin (k + 1)) (h : Fin (k'' + 1) →o Fin (k' + 1))
    (I : IntSimplex k l) : I.reindex (g.comp h) = (I.reindex g).reindex h :=
  rfl

/-- Restricting the parameter and selecting intervals commute. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (k' + 1) →o Fin (k + 1))
    (I : IntSimplex k l) : (I.reindex g).spatial f = (I.spatial f).reindex g :=
  rfl

/-- The left end point of an interval is less than the right end point of every later
interval. -/
theorem a_lt_b_of_le (I : IntSimplex k l) {i j : Fin (k + 1)} (h : i ≤ j) (s : ExtSimplex l) :
    I.a i s < I.b j s :=
  lt_of_le_of_lt (I.a_mono i j h s) (I.lt j s)

/-- The left end point of the first interval is less than the right end point of the last. -/
theorem a_zero_lt_b_last (I : IntSimplex k l) (s : ExtSimplex l) :
    I.a 0 s < I.b (Fin.last k) s :=
  I.a_lt_b_of_le (Fin.zero_le _) s

/-- The family obtained from `I` by moving its intervals towards the unit interval: at the
parameter `s` the end points of `I` are replaced by their convex combinations with the end
points `0` and `1`, with weight on the unit interval the smooth transition function applied to
the affine function with the values `c` at the vertices. -/
noncomputable def contract (c : Fin (l + 1) → ℝ) (I : IntSimplex k l) : IntSimplex k l where
  a j s := (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.a j s
  b j s := (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.b j s +
    Real.smoothTransition (ExtSimplex.affine c s)
  smooth_a j :=
    ((ExtSimplex.isSmooth_const 1).sub
      ((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff)).mul
      (I.smooth_a j)
  smooth_b j :=
    (((ExtSimplex.isSmooth_const 1).sub
      ((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff)).mul
      (I.smooth_b j)).add
      ((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff)
  lt j s := by
    have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
    have h1 := Real.smoothTransition.le_one (ExtSimplex.affine c s)
    have hd := I.lt j s
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have := mul_le_mul_of_nonneg_left hd.le (sub_nonneg.2 h1)
      linarith
  a_mono i j h s :=
    mul_le_mul_of_nonneg_left (I.a_mono i j h s)
      (sub_nonneg.2 (Real.smoothTransition.le_one _))
  b_mono i j h s :=
    add_le_add_left (mul_le_mul_of_nonneg_left (I.b_mono i j h s)
      (sub_nonneg.2 (Real.smoothTransition.le_one _))) _

/-- Moving towards the unit interval commutes with restriction of the parameter. -/
theorem contract_spatial (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ)
    (I : IntSimplex k l) : (I.contract c).spatial f = (I.spatial f).contract (c ∘ f) := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · show (1 - Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s))) * _ =
      (1 - Real.smoothTransition (ExtSimplex.affine (c ∘ f) s)) * _
    rw [ExtSimplex.affine_map]
    rfl
  · show (1 - Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s))) * _ +
      Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s)) =
      (1 - Real.smoothTransition (ExtSimplex.affine (c ∘ f) s)) * _ +
      Real.smoothTransition (ExtSimplex.affine (c ∘ f) s)
    rw [ExtSimplex.affine_map]
    rfl

/-- With the value `0` at all vertices nothing moves. -/
theorem contract_zero (I : IntSimplex k l) : I.contract (fun _ => 0) = I := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · show (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s)) * I.a j s = I.a j s
    rw [ExtSimplex.affine_zero, Real.smoothTransition.zero]
    ring
  · show (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s)) * I.b j s +
      Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s) = I.b j s
    rw [ExtSimplex.affine_zero, Real.smoothTransition.zero]
    ring

/-- With the value `1` at all vertices every interval arrives at the unit interval. -/
theorem contract_one (I : IntSimplex k l) :
    I.contract (fun _ => 1) = const k l 0 1 zero_lt_one := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · show (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s)) * I.a j s = 0
    rw [ExtSimplex.affine_one, Real.smoothTransition.one]
    ring
  · show (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s)) * I.b j s +
      Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s) = 1
    rw [ExtSimplex.affine_one, Real.smoothTransition.one]
    ring

/-- Nothing moves when the values at all vertices vanish. -/
theorem contract_eq_self {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 0) (I : IntSimplex k l) :
    I.contract c = I := by
  obtain rfl : c = fun _ => 0 := funext hc
  exact contract_zero I

/-- Every interval arrives at the unit interval when the values at all vertices are `1`. -/
theorem contract_eq_unit {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 1) (I : IntSimplex k l) :
    I.contract c = const k l 0 1 zero_lt_one := by
  obtain rfl : c = fun _ => 1 := funext hc
  exact contract_one I

/-- The convex combination of two families of intervals: at the parameter `s` the end points
are the convex combinations of the end points of `I` and of `J`, with weight on `J` the smooth
transition function applied to the affine function with the values `c` at the vertices. -/
noncomputable def conv (c : Fin (l + 1) → ℝ) (I J : IntSimplex k l) : IntSimplex k l where
  a j s := (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.a j s +
    Real.smoothTransition (ExtSimplex.affine c s) * J.a j s
  b j s := (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.b j s +
    Real.smoothTransition (ExtSimplex.affine c s) * J.b j s
  smooth_a j :=
    (((ExtSimplex.isSmooth_const 1).sub
      ((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff)).mul
      (I.smooth_a j)).add
      (((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff).mul
        (J.smooth_a j))
  smooth_b j :=
    (((ExtSimplex.isSmooth_const 1).sub
      ((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff)).mul
      (I.smooth_b j)).add
      (((ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff).mul
        (J.smooth_b j))
  lt j s := by
    have h0 := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
    have h1 := Real.smoothTransition.le_one (ExtSimplex.affine c s)
    have hI := I.lt j s
    have hJ := J.lt j s
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have e1 := mul_le_mul_of_nonneg_left hI.le (sub_nonneg.2 h1)
      have e2 := mul_lt_mul_of_pos_left hJ h
      linarith
  a_mono i j h s :=
    add_le_add (mul_le_mul_of_nonneg_left (I.a_mono i j h s)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
      (mul_le_mul_of_nonneg_left (J.a_mono i j h s) (Real.smoothTransition.nonneg _))
  b_mono i j h s :=
    add_le_add (mul_le_mul_of_nonneg_left (I.b_mono i j h s)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
      (mul_le_mul_of_nonneg_left (J.b_mono i j h s) (Real.smoothTransition.nonneg _))

/-- Convex combination commutes with restriction of the parameter. -/
theorem conv_spatial (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ)
    (I J : IntSimplex k l) :
    (conv c I J).spatial f = conv (c ∘ f) (I.spatial f) (J.spatial f) := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · show (1 - Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s))) * _ +
      Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s)) * _ =
      (1 - Real.smoothTransition (ExtSimplex.affine (c ∘ f) s)) * _ +
      Real.smoothTransition (ExtSimplex.affine (c ∘ f) s) * _
    rw [ExtSimplex.affine_map]
    rfl
  · show (1 - Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s))) * _ +
      Real.smoothTransition (ExtSimplex.affine c (ExtSimplex.map f s)) * _ =
      (1 - Real.smoothTransition (ExtSimplex.affine (c ∘ f) s)) * _ +
      Real.smoothTransition (ExtSimplex.affine (c ∘ f) s) * _
    rw [ExtSimplex.affine_map]
    rfl

/-- With the value `0` at all vertices the convex combination is the first family. -/
theorem conv_eq_left {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 0) (I J : IntSimplex k l) :
    conv c I J = I := by
  obtain rfl : c = fun _ => 0 := funext hc
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · show (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s)) * I.a j s +
      Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s) * J.a j s = I.a j s
    rw [ExtSimplex.affine_zero, Real.smoothTransition.zero]
    ring
  · show (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s)) * I.b j s +
      Real.smoothTransition (ExtSimplex.affine (fun _ => 0) s) * J.b j s = I.b j s
    rw [ExtSimplex.affine_zero, Real.smoothTransition.zero]
    ring

/-- With the value `1` at all vertices the convex combination is the second family. -/
theorem conv_eq_right {c : Fin (l + 1) → ℝ} (hc : ∀ j, c j = 1) (I J : IntSimplex k l) :
    conv c I J = J := by
  obtain rfl : c = fun _ => 1 := funext hc
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · show (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s)) * I.a j s +
      Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s) * J.a j s = J.a j s
    rw [ExtSimplex.affine_one, Real.smoothTransition.one]
    ring
  · show (1 - Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s)) * I.b j s +
      Real.smoothTransition (ExtSimplex.affine (fun _ => 1) s) * J.b j s = J.b j s
    rw [ExtSimplex.affine_one, Real.smoothTransition.one]
    ring

/-- The convex combination of a family with itself is the family. -/
theorem conv_self (c : Fin (l + 1) → ℝ) (I : IntSimplex k l) : conv c I I = I := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · show (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.a j s +
      Real.smoothTransition (ExtSimplex.affine c s) * I.a j s = I.a j s
    ring
  · show (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.b j s +
      Real.smoothTransition (ExtSimplex.affine c s) * I.b j s = I.b j s
    ring

end IntSimplex

/-- The point of a level of `Int` all of whose intervals are the unit interval. -/
def Int.unit (K : SimplexCategoryᵒᵖ) : (Int.obj K) _⦋0⦌ :=
  IntSimplex.const K.unop.len 0 0 1 zero_lt_one

/-- The contraction of a level of `Int`: the map from its cylinder that moves all intervals
towards the unit interval, along the parameter of the cylinder. -/
noncomputable def Int.contraction (K : SimplexCategoryᵒᵖ) :
    Int.obj K ⊗ (Δ[1] : SSet.{0}) ⟶ Int.obj K where
  app L := TypeCat.ofHom fun p =>
    IntSimplex.contract (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) p.1
  naturality L L' f := by
    ext p : 3
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
    exact (IntSimplex.contract_spatial f.unop.toOrderHom
      (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) p.1).symm

/-- The contraction of a level of `Int` starts at the identity. -/
theorem Int.ι₀_contraction (K : SimplexCategoryᵒᵖ) : SSet.ι₀ ≫ Int.contraction K = 𝟙 _ := by
  ext L I
  exact IntSimplex.contract_eq_self
    (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L I).2).toOrderHom j : ℕ) : ℝ))
    (fun j => Nat.cast_zero) I

/-- The contraction of a level of `Int` ends at the constant map onto the unit point. -/
theorem Int.ι₁_contraction (K : SimplexCategoryᵒᵖ) :
    SSet.ι₁ ≫ Int.contraction K = SSet.const (Int.unit K) := by
  ext L I
  exact IntSimplex.contract_eq_unit
    (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L I).2).toOrderHom j : ℕ) : ℝ))
    (fun j => Nat.cast_one) I

/-- The identity of a level of `Int` is homotopic to the constant map onto the unit point. -/
noncomputable def Int.homotopy (K : SimplexCategoryᵒᵖ) :
    SSet.Homotopy (𝟙 (Int.obj K)) (SSet.const (Int.unit K)) where
  h := Int.contraction K
  h₀ := Int.ι₀_contraction K
  h₁ := Int.ι₁_contraction K
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Every level of the simplicial space of closed intervals is weakly contractible. -/
theorem Int.isWeakEquivalence_toUnit (K : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence (toUnit (Int.obj K)) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (SSet.const (Int.unit K)) ?_ ?_
  · exact (HigherCat.HomotopyClass.mk_eq_of_homotopy (Int.homotopy K)).symm
  · exact congrArg HigherCat.HomotopyClass.mk (toUnit_unique _ _)

/-- The convex combination on a level of `Int`: two simplices and a simplex of the interval go
to the convex combination of the two families, with weight along the parameter of the
cylinder. -/
noncomputable def Int.conv (K : SimplexCategoryᵒᵖ) :
    (Int.obj K ⊗ Int.obj K) ⊗ (Δ[1] : SSet.{0}) ⟶ Int.obj K where
  app L := TypeCat.ofHom fun p =>
    IntSimplex.conv (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ))
      p.1.1 p.1.2
  naturality L L' f := by
    ext p : 3
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
    exact (IntSimplex.conv_spatial f.unop.toOrderHom
      (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) p.1.1 p.1.2).symm

/-- The convex combination on a level of `Int` starts at the first projection. -/
theorem Int.ι₀_conv (K : SimplexCategoryᵒᵖ) : SSet.ι₀ ≫ Int.conv K = fst _ _ := by
  ext L I
  exact IntSimplex.conv_eq_left
    (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L I).2).toOrderHom j : ℕ) : ℝ))
    (fun j => Nat.cast_zero) I.1 I.2

/-- The convex combination on a level of `Int` ends at the second projection. -/
theorem Int.ι₁_conv (K : SimplexCategoryᵒᵖ) : SSet.ι₁ ≫ Int.conv K = snd _ _ := by
  ext L I
  exact IntSimplex.conv_eq_right
    (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L I).2).toOrderHom j : ℕ) : ℝ))
    (fun j => Nat.cast_one) I.1 I.2

/-- The convex combinations on the levels of `Int` are compatible with its simplicial
structure maps. -/
theorem Int.conv_naturality {K K' : SimplexCategoryᵒᵖ} (g : K ⟶ K') :
    Int.conv K ≫ Int.map g = ((Int.map g ⊗ₘ Int.map g) ▷ Δ[1]) ≫ Int.conv K' := by
  ext L p
  rfl

/-- The convex combination on a level of `Int` is constant on the diagonal. -/
theorem Int.diag_conv (K : SimplexCategoryᵒᵖ) :
    (lift (𝟙 (Int.obj K)) (𝟙 (Int.obj K)) ▷ Δ[1]) ≫ Int.conv K = fst _ _ := by
  ext L p
  exact IntSimplex.conv_self _ _

/-- The point of a level of the power `Int^n` all of whose intervals are the unit interval. -/
def IntN.unit (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) : ((IntN n).obj K) _⦋0⦌ :=
  fun i => IntSimplex.const (K.unop i).len 0 0 1 zero_lt_one

/-- The contraction of a level of the power `Int^n`: the map from its cylinder that moves all
intervals towards the unit interval, along the parameter of the cylinder. -/
noncomputable def IntN.contraction (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (IntN n).obj K ⊗ (Δ[1] : SSet.{0}) ⟶ (IntN n).obj K where
  app L := TypeCat.ofHom fun p i =>
    IntSimplex.contract (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) (p.1 i)
  naturality L L' f := by
    ext p : 3
    funext i
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
    exact (IntSimplex.contract_spatial f.unop.toOrderHom
      (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) (p.1 i)).symm

/-- The contraction of a level of the power `Int^n` starts at the identity. -/
theorem IntN.ι₀_contraction (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ IntN.contraction n K = 𝟙 _ := by
  ext L I
  funext i
  exact IntSimplex.contract_eq_self
    (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L I).2).toOrderHom j : ℕ) : ℝ))
    (fun j => Nat.cast_zero) (I i)

/-- The contraction of a level of the power `Int^n` ends at the constant map onto the unit
point. -/
theorem IntN.ι₁_contraction (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.ι₁ ≫ IntN.contraction n K = SSet.const (IntN.unit n K) := by
  ext L I
  funext i
  exact IntSimplex.contract_eq_unit
    (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L I).2).toOrderHom j : ℕ) : ℝ))
    (fun j => Nat.cast_one) (I i)

/-- The identity of a level of the power `Int^n` is homotopic to the constant map onto the
unit point. -/
noncomputable def IntN.homotopy (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Homotopy (𝟙 ((IntN n).obj K)) (SSet.const (IntN.unit n K)) where
  h := IntN.contraction n K
  h₀ := IntN.ι₀_contraction n K
  h₁ := IntN.ι₁_contraction n K
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Every level of the power `Int^n` of the simplicial space of closed intervals is weakly
contractible. -/
theorem IntN.isWeakEquivalence_toUnit (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (toUnit ((IntN n).obj K)) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (SSet.const (IntN.unit n K)) ?_ ?_
  · exact (HigherCat.HomotopyClass.mk_eq_of_homotopy (IntN.homotopy n K)).symm
  · exact congrArg HigherCat.HomotopyClass.mk (toUnit_unique _ _)

end HigherBord

namespace HigherCat

variable {X Y Z : SSet.{u}}

/-- A simplicial set with a homotopy from its identity to a constant map is weakly
contractible. -/
theorem isWeakEquivalence_toUnit_of_contraction {P : SSet.{u}} (H : P ⊗ Δ[1] ⟶ P)
    (h₀ : SSet.ι₀ ≫ H = 𝟙 P) (q : 𝟙_ SSet.{u} ⟶ P) (h₁ : SSet.ι₁ ≫ H = toUnit P ≫ q) :
    IsWeakEquivalence (toUnit P) := by
  refine isWeakEquivalence_of_homotopyInverse _ q ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy { h := H, h₀ := h₀, h₁ := h₁, rel := ?_ }).symm
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · exact congrArg HomotopyClass.mk (toUnit_unique _ _)

/-- The map of path spaces induced by a map `c : Z ⊗ Δ[1] ⟶ Z`: a path `p` and a time `t` go
to the path `s ↦ c (p s, t)`. -/
noncomputable def pathSpace.cyl (c : Z ⊗ Δ[1] ⟶ Z) : pathSpace Z ⊗ Δ[1] ⟶ pathSpace Z :=
  MonoidalClosed.curry ((α_ Δ[1] (pathSpace Z) Δ[1]).inv ≫ ((ihom.ev Δ[1]).app Z ▷ Δ[1]) ≫ c)

/-- The end points of the image of a path under the induced map of path spaces are the images
of its end points under `c`. -/
theorem pathSpace.cyl_ev (c : Z ⊗ Δ[1] ⟶ Z) (i : Fin 2) :
    pathSpace.cyl c ≫ pathSpace.ev Z i = (pathSpace.ev Z i ▷ Δ[1]) ≫ c := by
  rw [pathSpace.comp_ev, pathSpace.cyl, MonoidalClosed.uncurry_curry]
  have h : pathSpace.incl (pathSpace Z ⊗ Δ[1]) i ≫ (α_ Δ[1] (pathSpace Z) Δ[1]).inv =
      pathSpace.incl (pathSpace Z) i ▷ Δ[1] := by
    unfold pathSpace.incl
    ext : 1
    · ext : 1 <;> simp [SSet.comp_const]
    · simp
  rw [reassoc_of% h, ← comp_whiskerRight_assoc]
  rfl

/-- At time `0` the induced map of path spaces is the identity when `c` is. -/
theorem pathSpace.ι₀_cyl (c : Z ⊗ Δ[1] ⟶ Z) (h₀ : SSet.ι₀ ≫ c = 𝟙 Z) :
    SSet.ι₀ ≫ pathSpace.cyl c = 𝟙 _ := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.cyl, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_id_eq_ev]
  have h : Δ[1] ◁ (SSet.ι₀ : pathSpace Z ⟶ _) ≫ (α_ Δ[1] (pathSpace Z) Δ[1]).inv = SSet.ι₀ := by
    ext : 1
    · ext : 1 <;> simp
    · simp
  have h' : (SSet.ι₀ : Δ[1] ⊗ pathSpace Z ⟶ _) ≫ ((ihom.ev Δ[1]).app Z ▷ Δ[1]) =
      (ihom.ev Δ[1]).app Z ≫ SSet.ι₀ := by
    ext : 1 <;> simp
  rw [reassoc_of% h, reassoc_of% h', h₀, Category.comp_id]

/-- At time `1` the induced map of path spaces does not depend on the path when `c` is
constant at time `1`. -/
theorem pathSpace.comp_ι₁_cyl {K : SSet.{u}} (c : Z ⊗ Δ[1] ⟶ Z) (z : Z _⦋0⦌)
    (h₁ : SSet.ι₁ ≫ c = SSet.const z) (φ ψ : K ⟶ pathSpace Z) :
    φ ≫ SSet.ι₁ ≫ pathSpace.cyl c = ψ ≫ SSet.ι₁ ≫ pathSpace.cyl c := by
  have key : ∀ θ : K ⟶ pathSpace Z,
      MonoidalClosed.uncurry (θ ≫ SSet.ι₁ ≫ pathSpace.cyl c) = SSet.const z := by
    intro θ
    rw [pathSpace.cyl, ← Category.assoc, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    have h : Δ[1] ◁ (θ ≫ SSet.ι₁) ≫ (α_ Δ[1] (pathSpace Z) Δ[1]).inv =
        (Δ[1] ◁ θ) ≫ SSet.ι₁ := by
      ext : 1
      · ext : 1 <;> simp
      · simp
    have h' : (SSet.ι₁ : Δ[1] ⊗ pathSpace Z ⟶ _) ≫ ((ihom.ev Δ[1]).app Z ▷ Δ[1]) =
        (ihom.ev Δ[1]).app Z ≫ SSet.ι₁ := by
      ext : 1 <;> simp
    rw [reassoc_of% h, reassoc_of% h', h₁, SSet.comp_const, SSet.comp_const]
  apply MonoidalClosed.uncurry_injective
  rw [key, key]

section

variable (f : X ⟶ Z) (g : Y ⟶ Z) (cX : X ⊗ Δ[1] ⟶ X) (cY : Y ⊗ Δ[1] ⟶ Y) (cZ : Z ⊗ Δ[1] ⟶ Z)
  (hf : cX ≫ f = (f ▷ Δ[1]) ≫ cZ) (hg : cY ≫ g = (g ▷ Δ[1]) ≫ cZ)

/-- The map from the cylinder of a homotopy fibre product induced by compatible maps from the
cylinders of the three simplicial sets. -/
noncomputable def hoPullback.cyl : hoPullback f g ⊗ Δ[1] ⟶ hoPullback f g :=
  hoPullback.mk ((hoPullback.fst f g ▷ Δ[1]) ≫ cX) ((hoPullback.snd f g ▷ Δ[1]) ≫ cY)
    ((hoPullback.path f g ▷ Δ[1]) ≫ pathSpace.cyl cZ)
    (by
      rw [Category.assoc, Category.assoc, hf, pathSpace.cyl_ev, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, hoPullback.condition₀])
    (by
      rw [Category.assoc, Category.assoc, hg, pathSpace.cyl_ev, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, hoPullback.condition₁])

/-- If the three maps from the cylinders start at the identities, so does the induced map from
the cylinder of the homotopy fibre product. -/
theorem hoPullback.ι₀_cyl (hX₀ : SSet.ι₀ ≫ cX = 𝟙 X) (hY₀ : SSet.ι₀ ≫ cY = 𝟙 Y)
    (hZ₀ : SSet.ι₀ ≫ cZ = 𝟙 Z) : SSet.ι₀ ≫ hoPullback.cyl f g cX cY cZ hf hg = 𝟙 _ := by
  have h : ∀ {A B : SSet.{u}} (φ : A ⟶ B), (SSet.ι₀ : A ⟶ _) ≫ (φ ▷ Δ[1]) = φ ≫ SSet.ι₀ := by
    intro A B φ
    ext : 1 <;> simp
  apply hoPullback.hom_ext
  · rw [hoPullback.cyl, Category.assoc, hoPullback.mk_fst, reassoc_of% (h (hoPullback.fst f g)),
      hX₀, Category.comp_id, Category.id_comp]
  · rw [hoPullback.cyl, Category.assoc, hoPullback.mk_snd, reassoc_of% (h (hoPullback.snd f g)),
      hY₀, Category.comp_id, Category.id_comp]
  · rw [hoPullback.cyl, Category.assoc, hoPullback.mk_path,
      reassoc_of% (h (hoPullback.path f g)), pathSpace.ι₀_cyl cZ hZ₀, Category.comp_id,
      Category.id_comp]

/-- If the three maps from the cylinders end at constant maps, the induced map from the cylinder
of the homotopy fibre product ends at a map that factors through the point. -/
theorem hoPullback.ι₁_cyl (x : X _⦋0⦌) (y : Y _⦋0⦌) (z : Z _⦋0⦌)
    (hX₁ : SSet.ι₁ ≫ cX = SSet.const x) (hY₁ : SSet.ι₁ ≫ cY = SSet.const y)
    (hZ₁ : SSet.ι₁ ≫ cZ = SSet.const z) (q : 𝟙_ SSet.{u} ⟶ hoPullback f g) :
    SSet.ι₁ ≫ hoPullback.cyl f g cX cY cZ hf hg =
      toUnit _ ≫ q ≫ SSet.ι₁ ≫ hoPullback.cyl f g cX cY cZ hf hg := by
  have h : ∀ {A B : SSet.{u}} (φ : A ⟶ B), (SSet.ι₁ : A ⟶ _) ≫ (φ ▷ Δ[1]) = φ ≫ SSet.ι₁ := by
    intro A B φ
    ext : 1 <;> simp
  apply hoPullback.hom_ext
  · simp only [hoPullback.cyl, Category.assoc, hoPullback.mk_fst]
    rw [reassoc_of% (h (hoPullback.fst f g)), hX₁, SSet.comp_const, SSet.comp_const,
      SSet.comp_const]
  · simp only [hoPullback.cyl, Category.assoc, hoPullback.mk_snd]
    rw [reassoc_of% (h (hoPullback.snd f g)), hY₁, SSet.comp_const, SSet.comp_const,
      SSet.comp_const]
  · simp only [hoPullback.cyl, Category.assoc, hoPullback.mk_path]
    rw [reassoc_of% (h (hoPullback.path f g))]
    have e := pathSpace.comp_ι₁_cyl cZ z hZ₁ (hoPullback.path f g)
      (toUnit _ ≫ q ≫ hoPullback.path f g)
    simpa only [Category.assoc] using e

include hf hg in
/-- The homotopy fibre product of two maps is weakly contractible when it has a vertex and the
three simplicial sets are contracted to points by homotopies compatible with the two maps. -/
theorem isWeakEquivalence_toUnit_hoPullback_of_contraction
    (hX₀ : SSet.ι₀ ≫ cX = 𝟙 X) (hY₀ : SSet.ι₀ ≫ cY = 𝟙 Y) (hZ₀ : SSet.ι₀ ≫ cZ = 𝟙 Z)
    (x : X _⦋0⦌) (y : Y _⦋0⦌) (z : Z _⦋0⦌)
    (hX₁ : SSet.ι₁ ≫ cX = SSet.const x) (hY₁ : SSet.ι₁ ≫ cY = SSet.const y)
    (hZ₁ : SSet.ι₁ ≫ cZ = SSet.const z) (q : 𝟙_ SSet.{u} ⟶ hoPullback f g) :
    IsWeakEquivalence (toUnit (hoPullback f g)) :=
  isWeakEquivalence_toUnit_of_contraction (hoPullback.cyl f g cX cY cZ hf hg)
    (hoPullback.ι₀_cyl f g cX cY cZ hf hg hX₀ hY₀ hZ₀) _
    (hoPullback.ι₁_cyl f g cX cY cZ hf hg x y z hX₁ hY₁ hZ₁ q)

end

/-- In a simplicial space all of whose levels are contracted to points by homotopies compatible
with the simplicial structure maps, every Segal square commutes and its comparison map into the
homotopy fibre product of its two sides is a weak homotopy equivalence. -/
theorem exists_isWeakEquivalence_hoPullback_lift_of_contraction (X : SimplicialObject SSet.{u})
    (c : ∀ K : SimplexCategoryᵒᵖ, X.obj K ⊗ Δ[1] ⟶ X.obj K)
    (pt : ∀ K : SimplexCategoryᵒᵖ, (X.obj K) _⦋0⦌)
    (nat : ∀ {K K' : SimplexCategoryᵒᵖ} (g : K ⟶ K'), c K ≫ X.map g = (X.map g ▷ Δ[1]) ≫ c K')
    (h₀ : ∀ K, SSet.ι₀ ≫ c K = 𝟙 _) (h₁ : ∀ K, SSet.ι₁ ≫ c K = SSet.const (pt K)) (m n : ℕ) :
    ∃ w : X.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op ≫
          X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
        X.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op ≫
          X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op,
      IsWeakEquivalence (hoPullback.lift w) := by
  have w : X.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op ≫
        X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
      X.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op ≫
        X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, const_last_subinterval_eq]
  refine ⟨w, ?_⟩
  have hP := isWeakEquivalence_toUnit_hoPullback_of_contraction
    (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) (c _) (c _) (c _) (nat _) (nat _)
    (h₀ _) (h₀ _) (h₀ _) (pt _) (pt _) (pt _) (h₁ _) (h₁ _) (h₁ _)
    (SSet.const (pt (op ⦋m + n⦌)) ≫ hoPullback.lift w)
  refine IsWeakEquivalence.of_comp_right hP ?_
  rw [toUnit_unique (hoPullback.lift _ ≫ toUnit _) (toUnit _)]
  exact isWeakEquivalence_toUnit_of_contraction (c _) (h₀ _) (SSet.const (pt _))
    ((h₁ _).trans (SSet.comp_const _ _).symm)

/-- Any two vertices of a simplicial set `P` are joined by an edge when there is a map
`(P ⊗ P) ⊗ Δ[1] ⟶ P` that restricts to the first projection at the start of the cylinder and to
the second projection at its end. -/
theorem nonempty_edge_of_conv {P : SSet.{u}} (m : (P ⊗ P) ⊗ Δ[1] ⟶ P)
    (h₀ : SSet.ι₀ ≫ m = fst P P) (h₁ : SSet.ι₁ ≫ m = snd P P) (p q : P _⦋0⦌) :
    Nonempty (SSet.Edge p q) := by
  have e₀ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫
      lift (lift (SSet.const p) (SSet.const q)) (𝟙 Δ[1]) =
      lift (SSet.const p) (SSet.const q) ≫ SSet.ι₀ := by
    ext : 1
    · ext : 1 <;> simp
    · simp
  have e₁ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
      lift (lift (SSet.const p) (SSet.const q)) (𝟙 Δ[1]) =
      lift (SSet.const p) (SSet.const q) ≫ SSet.ι₁ := by
    ext : 1
    · ext : 1 <;> simp
    · simp
  exact (pathSpace.exists_hom_iff_nonempty_edge p q).1
    ⟨pathSpace.ofHom (lift (lift (SSet.const p) (SSet.const q)) (𝟙 Δ[1]) ≫ m), by
      rw [pathSpace.ofHom_ev, reassoc_of% e₀, h₀, lift_fst], by
      rw [pathSpace.ofHom_ev, reassoc_of% e₁, h₁, lift_snd]⟩

/-- The map of path spaces induced by `m : (Z ⊗ Z) ⊗ Δ[1] ⟶ Z`: two paths `p`, `p'` and a time
`t` go to the path `s ↦ m ((p s, p' s), t)`. -/
noncomputable def pathSpace.conv (m : (Z ⊗ Z) ⊗ Δ[1] ⟶ Z) :
    (pathSpace Z ⊗ pathSpace Z) ⊗ Δ[1] ⟶ pathSpace Z :=
  MonoidalClosed.curry
    (lift (lift ((Δ[1] ◁ (fst _ _ ≫ fst _ _)) ≫ (ihom.ev Δ[1]).app Z)
      ((Δ[1] ◁ (fst _ _ ≫ snd _ _)) ≫ (ihom.ev Δ[1]).app Z)) (snd _ _ ≫ snd _ _) ≫ m)

/-- The end points of the path made from two paths and a time are made from their end
points. -/
theorem pathSpace.conv_ev (m : (Z ⊗ Z) ⊗ Δ[1] ⟶ Z) (i : Fin 2) :
    pathSpace.conv m ≫ pathSpace.ev Z i =
      ((pathSpace.ev Z i ⊗ₘ pathSpace.ev Z i) ▷ Δ[1]) ≫ m := by
  rw [pathSpace.comp_ev, pathSpace.conv, MonoidalClosed.uncurry_curry]
  have key : ∀ {K : SSet.{u}} (φ : K ⟶ pathSpace Z),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) φ ≫ (ihom.ev Δ[1]).app Z =
        φ ≫ pathSpace.ev Z i := by
    intro K φ
    rw [pathSpace.ev, ← Category.assoc]
    congr 1
  have h : pathSpace.incl ((pathSpace Z ⊗ pathSpace Z) ⊗ Δ[1]) i ≫
      lift (lift ((Δ[1] ◁ (fst _ _ ≫ fst _ _)) ≫ (ihom.ev Δ[1]).app Z)
        ((Δ[1] ◁ (fst _ _ ≫ snd _ _)) ≫ (ihom.ev Δ[1]).app Z)) (snd _ _ ≫ snd _ _) =
      (pathSpace.ev Z i ⊗ₘ pathSpace.ev Z i) ▷ Δ[1] := by
    unfold pathSpace.incl
    ext : 1
    · ext : 1
      · simp only [Category.assoc, lift_fst, lift_whiskerLeft_assoc, whiskerRight_fst]
        rw [Category.id_comp, key, Category.assoc]
        congr 1
      · simp only [Category.assoc, lift_fst, lift_snd, lift_whiskerLeft_assoc, whiskerRight_fst]
        rw [Category.id_comp, key, Category.assoc]
        congr 1
    · simp
  rw [reassoc_of% h]

/-- The map made from two paths and a time starts at the first path when `m` starts at the
first projection. -/
theorem pathSpace.ι₀_conv (m : (Z ⊗ Z) ⊗ Δ[1] ⟶ Z) (h₀ : SSet.ι₀ ≫ m = fst Z Z) :
    SSet.ι₀ ≫ pathSpace.conv m = fst _ _ := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.conv, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have e : Δ[1] ◁ (SSet.ι₀ : pathSpace Z ⊗ pathSpace Z ⟶ _) ≫
      Δ[1] ◁ fst (pathSpace Z ⊗ pathSpace Z) Δ[1] = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, SSet.ι₀_fst, MonoidalCategory.whiskerLeft_id]
  have h : (Δ[1] ◁ (SSet.ι₀ : pathSpace Z ⊗ pathSpace Z ⟶ _)) ≫
      lift (lift ((Δ[1] ◁ (fst _ _ ≫ fst _ _)) ≫ (ihom.ev Δ[1]).app Z)
        ((Δ[1] ◁ (fst _ _ ≫ snd _ _)) ≫ (ihom.ev Δ[1]).app Z)) (snd _ _ ≫ snd _ _) =
      lift ((Δ[1] ◁ fst _ _) ≫ (ihom.ev Δ[1]).app Z)
        ((Δ[1] ◁ snd _ _) ≫ (ihom.ev Δ[1]).app Z) ≫ SSet.ι₀ := by
    ext : 1
    · ext : 1 <;> simp [reassoc_of% e]
    · simp
  rw [reassoc_of% h, h₀, lift_fst, MonoidalClosed.uncurry_eq]

/-- The map made from two paths and a time ends at the second path when `m` ends at the
second projection. -/
theorem pathSpace.ι₁_conv (m : (Z ⊗ Z) ⊗ Δ[1] ⟶ Z) (h₁ : SSet.ι₁ ≫ m = snd Z Z) :
    SSet.ι₁ ≫ pathSpace.conv m = snd _ _ := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.conv, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have e : Δ[1] ◁ (SSet.ι₁ : pathSpace Z ⊗ pathSpace Z ⟶ _) ≫
      Δ[1] ◁ fst (pathSpace Z ⊗ pathSpace Z) Δ[1] = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, SSet.ι₁_fst, MonoidalCategory.whiskerLeft_id]
  have h : (Δ[1] ◁ (SSet.ι₁ : pathSpace Z ⊗ pathSpace Z ⟶ _)) ≫
      lift (lift ((Δ[1] ◁ (fst _ _ ≫ fst _ _)) ≫ (ihom.ev Δ[1]).app Z)
        ((Δ[1] ◁ (fst _ _ ≫ snd _ _)) ≫ (ihom.ev Δ[1]).app Z)) (snd _ _ ≫ snd _ _) =
      lift ((Δ[1] ◁ fst _ _) ≫ (ihom.ev Δ[1]).app Z)
        ((Δ[1] ◁ snd _ _) ≫ (ihom.ev Δ[1]).app Z) ≫ SSet.ι₁ := by
    ext : 1
    · ext : 1 <;> simp [reassoc_of% e]
    · simp
  rw [reassoc_of% h, h₁, lift_snd, MonoidalClosed.uncurry_eq]

section

variable (f : X ⟶ Z) (g : Y ⟶ Z) (mX : (X ⊗ X) ⊗ Δ[1] ⟶ X) (mY : (Y ⊗ Y) ⊗ Δ[1] ⟶ Y)
  (mZ : (Z ⊗ Z) ⊗ Δ[1] ⟶ Z) (hf : mX ≫ f = ((f ⊗ₘ f) ▷ Δ[1]) ≫ mZ)
  (hg : mY ≫ g = ((g ⊗ₘ g) ▷ Δ[1]) ≫ mZ)

/-- The map `(P ⊗ P) ⊗ Δ[1] ⟶ P` on a homotopy fibre product `P` induced by such maps on the
three simplicial sets that are compatible with the two maps. -/
noncomputable def hoPullback.conv :
    (hoPullback f g ⊗ hoPullback f g) ⊗ Δ[1] ⟶ hoPullback f g :=
  hoPullback.mk (((hoPullback.fst f g ⊗ₘ hoPullback.fst f g) ▷ Δ[1]) ≫ mX)
    (((hoPullback.snd f g ⊗ₘ hoPullback.snd f g) ▷ Δ[1]) ≫ mY)
    (((hoPullback.path f g ⊗ₘ hoPullback.path f g) ▷ Δ[1]) ≫ pathSpace.conv mZ)
    (by
      rw [Category.assoc, Category.assoc, hf, pathSpace.conv_ev, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        hoPullback.condition₀])
    (by
      rw [Category.assoc, Category.assoc, hg, pathSpace.conv_ev, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        hoPullback.condition₁])

/-- The induced map on the homotopy fibre product starts at the first projection when the
three maps do. -/
theorem hoPullback.ι₀_conv (hX₀ : SSet.ι₀ ≫ mX = CartesianMonoidalCategory.fst X X)
    (hY₀ : SSet.ι₀ ≫ mY = CartesianMonoidalCategory.fst Y Y)
    (hZ₀ : SSet.ι₀ ≫ mZ = CartesianMonoidalCategory.fst Z Z) :
    SSet.ι₀ ≫ hoPullback.conv f g mX mY mZ hf hg = CartesianMonoidalCategory.fst _ _ := by
  have h : ∀ {A B : SSet.{u}} (φ : A ⟶ B), (SSet.ι₀ : A ⟶ _) ≫ (φ ▷ Δ[1]) = φ ≫ SSet.ι₀ := by
    intro A B φ
    ext : 1 <;> simp
  apply hoPullback.hom_ext
  · rw [hoPullback.conv, Category.assoc, hoPullback.mk_fst, reassoc_of% (h _), hX₀,
      tensorHom_fst]
  · rw [hoPullback.conv, Category.assoc, hoPullback.mk_snd, reassoc_of% (h _), hY₀,
      tensorHom_fst]
  · rw [hoPullback.conv, Category.assoc, hoPullback.mk_path, reassoc_of% (h _),
      pathSpace.ι₀_conv mZ hZ₀, tensorHom_fst]

/-- The induced map on the homotopy fibre product ends at the second projection when the
three maps do. -/
theorem hoPullback.ι₁_conv (hX₁ : SSet.ι₁ ≫ mX = CartesianMonoidalCategory.snd X X)
    (hY₁ : SSet.ι₁ ≫ mY = CartesianMonoidalCategory.snd Y Y)
    (hZ₁ : SSet.ι₁ ≫ mZ = CartesianMonoidalCategory.snd Z Z) :
    SSet.ι₁ ≫ hoPullback.conv f g mX mY mZ hf hg = CartesianMonoidalCategory.snd _ _ := by
  have h : ∀ {A B : SSet.{u}} (φ : A ⟶ B), (SSet.ι₁ : A ⟶ _) ≫ (φ ▷ Δ[1]) = φ ≫ SSet.ι₁ := by
    intro A B φ
    ext : 1 <;> simp
  apply hoPullback.hom_ext
  · rw [hoPullback.conv, Category.assoc, hoPullback.mk_fst, reassoc_of% (h _), hX₁,
      tensorHom_snd]
  · rw [hoPullback.conv, Category.assoc, hoPullback.mk_snd, reassoc_of% (h _), hY₁,
      tensorHom_snd]
  · rw [hoPullback.conv, Category.assoc, hoPullback.mk_path, reassoc_of% (h _),
      pathSpace.ι₁_conv mZ hZ₁, tensorHom_snd]

include hf hg in
/-- A homotopy fibre product has at most one path component when the three simplicial sets
carry maps from `(- ⊗ -) ⊗ Δ[1]` that join the two projections and are compatible with the two
maps. -/
theorem subsingleton_π₀_hoPullback_of_conv
    (hX₀ : SSet.ι₀ ≫ mX = fst X X) (hY₀ : SSet.ι₀ ≫ mY = fst Y Y) (hZ₀ : SSet.ι₀ ≫ mZ = fst Z Z)
    (hX₁ : SSet.ι₁ ≫ mX = snd X X) (hY₁ : SSet.ι₁ ≫ mY = snd Y Y)
    (hZ₁ : SSet.ι₁ ≫ mZ = snd Z Z) : Subsingleton (SSet.π₀ (hoPullback f g)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨e⟩ := nonempty_edge_of_conv (hoPullback.conv f g mX mY mZ hf hg)
    (hoPullback.ι₀_conv f g mX mY mZ hf hg hX₀ hY₀ hZ₀)
    (hoPullback.ι₁_conv f g mX mY mZ hf hg hX₁ hY₁ hZ₁) p q
  exact SSet.π₀.sound e

end

/-- The homotopy fibre of a map `f : X ⟶ Z` over a point has a vertex when `X` has one and any
two vertices of `Z` are joined by an edge. -/
theorem nonempty_hoPullback_of_edge (f : X ⟶ Z) (g : Δ[0] ⟶ Z)
    (hZ : ∀ p q : Z _⦋0⦌, Nonempty (SSet.Edge p q)) (a : X _⦋0⦌) :
    Nonempty ((hoPullback f g) _⦋0⦌) := by
  obtain ⟨p, hp₀, hp₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge (f.app _ a)
    (SSet.yonedaEquiv g)).2 (hZ _ _)
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const a) (𝟙 Δ[0]) p ?_ ?_)⟩
  · rw [hp₀, SSet.const_comp]
  · rw [hp₁, Category.id_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The componentwise map `((A ⊗ B) ⊗ (A ⊗ B)) ⊗ Δ[1] ⟶ A ⊗ B` made from two maps
`(A ⊗ A) ⊗ Δ[1] ⟶ A` and `(B ⊗ B) ⊗ Δ[1] ⟶ B`. -/
noncomputable def prodConv {A B : SSet.{u}} (mA : (A ⊗ A) ⊗ Δ[1] ⟶ A)
    (mB : (B ⊗ B) ⊗ Δ[1] ⟶ B) : ((A ⊗ B) ⊗ (A ⊗ B)) ⊗ Δ[1] ⟶ A ⊗ B :=
  lift (((fst A B ⊗ₘ fst A B) ▷ Δ[1]) ≫ mA) (((snd A B ⊗ₘ snd A B) ▷ Δ[1]) ≫ mB)

section

variable {A B W : SSet.{u}} (mA : (A ⊗ A) ⊗ Δ[1] ⟶ A) (mB : (B ⊗ B) ⊗ Δ[1] ⟶ B)

/-- The componentwise map starts at the first projection when both components do. -/
theorem ι₀_prodConv (hA : SSet.ι₀ ≫ mA = fst A A) (hB : SSet.ι₀ ≫ mB = fst B B) :
    SSet.ι₀ ≫ prodConv mA mB = fst _ _ := by
  have h : ∀ {A B : SSet.{u}} (φ : A ⟶ B), (SSet.ι₀ : A ⟶ _) ≫ (φ ▷ Δ[1]) = φ ≫ SSet.ι₀ := by
    intro A B φ
    ext : 1 <;> simp
  ext : 1
  · rw [prodConv, Category.assoc, lift_fst, reassoc_of% (h _), hA, tensorHom_fst]
  · rw [prodConv, Category.assoc, lift_snd, reassoc_of% (h _), hB, tensorHom_fst]

/-- The componentwise map ends at the second projection when both components do. -/
theorem ι₁_prodConv (hA : SSet.ι₁ ≫ mA = snd A A) (hB : SSet.ι₁ ≫ mB = snd B B) :
    SSet.ι₁ ≫ prodConv mA mB = snd _ _ := by
  have h : ∀ {A B : SSet.{u}} (φ : A ⟶ B), (SSet.ι₁ : A ⟶ _) ≫ (φ ▷ Δ[1]) = φ ≫ SSet.ι₁ := by
    intro A B φ
    ext : 1 <;> simp
  ext : 1
  · rw [prodConv, Category.assoc, lift_fst, reassoc_of% (h _), hA, tensorHom_snd]
  · rw [prodConv, Category.assoc, lift_snd, reassoc_of% (h _), hB, tensorHom_snd]

/-- A pair of maps compatible with the components is compatible with the componentwise
map. -/
theorem comp_lift_prodConv (mW : (W ⊗ W) ⊗ Δ[1] ⟶ W) (f₁ : W ⟶ A) (f₂ : W ⟶ B)
    (h₁ : mW ≫ f₁ = ((f₁ ⊗ₘ f₁) ▷ Δ[1]) ≫ mA) (h₂ : mW ≫ f₂ = ((f₂ ⊗ₘ f₂) ▷ Δ[1]) ≫ mB) :
    mW ≫ lift f₁ f₂ = ((lift f₁ f₂ ⊗ₘ lift f₁ f₂) ▷ Δ[1]) ≫ prodConv mA mB := by
  ext : 1
  · rw [Category.assoc, lift_fst, h₁, prodConv, Category.assoc, lift_fst,
      ← comp_whiskerRight_assoc, tensorHom_comp_tensorHom, lift_fst]
  · rw [Category.assoc, lift_snd, h₂, prodConv, Category.assoc, lift_snd,
      ← comp_whiskerRight_assoc, tensorHom_comp_tensorHom, lift_snd]

/-- The componentwise map is constant on the diagonal when both components are. -/
theorem diag_prodConv (hA : (lift (𝟙 A) (𝟙 A) ▷ Δ[1]) ≫ mA = fst A Δ[1])
    (hB : (lift (𝟙 B) (𝟙 B) ▷ Δ[1]) ≫ mB = fst B Δ[1]) :
    (lift (𝟙 (A ⊗ B)) (𝟙 (A ⊗ B)) ▷ Δ[1]) ≫ prodConv mA mB = fst (A ⊗ B) Δ[1] := by
  have e₁ : lift (𝟙 (A ⊗ B)) (𝟙 (A ⊗ B)) ≫ (fst A B ⊗ₘ fst A B) =
      fst A B ≫ lift (𝟙 A) (𝟙 A) := by
    ext : 1 <;> simp
  have e₂ : lift (𝟙 (A ⊗ B)) (𝟙 (A ⊗ B)) ≫ (snd A B ⊗ₘ snd A B) =
      snd A B ≫ lift (𝟙 B) (𝟙 B) := by
    ext : 1 <;> simp
  ext : 1
  · rw [prodConv, Category.assoc, lift_fst, ← comp_whiskerRight_assoc, e₁,
      comp_whiskerRight_assoc, hA, whiskerRight_fst]
  · rw [prodConv, Category.assoc, lift_snd, ← comp_whiskerRight_assoc, e₂,
      comp_whiskerRight_assoc, hB, whiskerRight_fst]

/-- A map from the point is compatible with a map `(A ⊗ A) ⊗ Δ[1] ⟶ A` that is constant on the
diagonal. -/
theorem comp_point_conv (hA : (lift (𝟙 A) (𝟙 A) ▷ Δ[1]) ≫ mA = fst A Δ[1]) (g : Δ[0] ⟶ A) :
    (fst (Δ[0] ⊗ Δ[0]) Δ[1] ≫ fst Δ[0] Δ[0]) ≫ g = ((g ⊗ₘ g) ▷ Δ[1]) ≫ mA := by
  have e : g ⊗ₘ g = (fst Δ[0] Δ[0] ≫ g) ≫ lift (𝟙 A) (𝟙 A) := by
    ext : 1
    · simp
    · simp only [tensorHom_snd, Category.assoc, lift_snd, Category.comp_id]
      congr 1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e, comp_whiskerRight_assoc, hA, whiskerRight_fst, Category.assoc]

end

section Invertible

variable (X : SimplicialObject SSet.{u})
  (m : ∀ K : SimplexCategoryᵒᵖ, (X.obj K ⊗ X.obj K) ⊗ Δ[1] ⟶ X.obj K)
  (nat : ∀ {K K' : SimplexCategoryᵒᵖ} (g : K ⟶ K'),
    m K ≫ X.map g = ((X.map g ⊗ₘ X.map g) ▷ Δ[1]) ≫ m K')
  (h₀ : ∀ K, SSet.ι₀ ≫ m K = fst _ _) (h₁ : ∀ K, SSet.ι₁ ≫ m K = snd _ _)
  (hd : ∀ K, (lift (𝟙 (X.obj K)) (𝟙 (X.obj K)) ▷ Δ[1]) ≫ m K = fst _ _)

include nat h₀ h₁ hd in
/-- In a simplicial space whose levels carry maps `(X_k ⊗ X_k) ⊗ Δ[1] ⟶ X_k` joining the two
projections, constant on the diagonal and compatible with the simplicial structure maps, every
space of arrows has at most one path component. -/
theorem subsingleton_π₀_mapSpace_of_conv (x y : (X _⦋0⦌) _⦋0⦌) :
    Subsingleton (SSet.π₀ (mapSpace X x y)) := by
  have hfst : SSet.ι₁ ≫ (fst ((Δ[0] : SSet.{u}) ⊗ Δ[0]) Δ[1] ≫ fst Δ[0] Δ[0]) =
      snd Δ[0] Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact subsingleton_π₀_hoPullback_of_conv _ _ (m _) (fst _ _ ≫ fst _ _)
    (prodConv (m _) (m _)) (comp_lift_prodConv _ _ _ _ _ (nat _) (nat _))
    (comp_point_conv _ (diag_prodConv _ _ (hd _) (hd _)) _) (h₀ _) rfl
    (ι₀_prodConv _ _ (h₀ _) (h₀ _)) (h₁ _) hfst (ι₁_prodConv _ _ (h₁ _) (h₁ _))

include h₀ h₁ in
/-- In such a simplicial space every space of composition witnesses has a vertex. -/
theorem nonempty_compSpace_of_conv (x y z : (X _⦋0⦌) _⦋0⦌) :
    Nonempty ((compSpace X x y z) _⦋0⦌) :=
  nonempty_hoPullback_of_edge _ _
    (nonempty_edge_of_conv (prodConv (m _) (prodConv (m _) (m _)))
      (ι₀_prodConv _ _ (h₀ _) (ι₀_prodConv _ _ (h₀ _) (h₀ _)))
      (ι₁_prodConv _ _ (h₁ _) (ι₁_prodConv _ _ (h₁ _) (h₁ _))))
    ((X.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app _ x)

include nat h₀ h₁ hd in
/-- In such a simplicial space every arrow is invertible up to homotopy. -/
theorem isInvertible_of_conv (e : (X _⦋1⦌) _⦋0⦌) : IsInvertible X e := by
  have hs := subsingleton_π₀_mapSpace_of_conv X m nat h₀ h₁ hd
  obtain ⟨t⟩ := nonempty_compSpace_of_conv X m h₀ h₁ (edgeSource X e) (edgeTarget X e)
    (edgeSource X e)
  obtain ⟨t'⟩ := nonempty_compSpace_of_conv X m h₀ h₁ (edgeTarget X e) (edgeSource X e)
    (edgeTarget X e)
  exact ⟨⟨SSet.π₀.mk ((compSpace.second X _ _ _).app _ t), t, (hs _ _).elim _ _, rfl,
    (hs _ _).elim _ _⟩, ⟨SSet.π₀.mk ((compSpace.first X _ _ _).app _ t'), t', rfl,
    (hs _ _).elim _ _, (hs _ _).elim _ _⟩⟩

include nat h₀ h₁ hd in
/-- In such a simplicial space all arrows are invertible, and if the degeneracy map
`X_0 ⟶ X_1` is a weak homotopy equivalence, then it is one onto the space of invertible
arrows. -/
theorem exists_isWeakEquivalence_invSpace_of_conv (hσ : IsWeakEquivalence (X.σ (n := 0) 0)) :
    ∃ φ : X _⦋0⦌ ⟶ (invSpace X : SSet.{u}),
      φ ≫ (invSpace X).ι = X.σ 0 ∧ IsWeakEquivalence φ := by
  have htop : invSpace X = ⊤ := by
    ext n s
    simp only [invSpace, Set.mem_ofPred_eq]
    exact ⟨fun _ => trivial, fun _ i => isInvertible_of_conv X m nat h₀ h₁ hd _⟩
  have hι : IsWeakEquivalence (invSpace X).ι := by
    rw [htop, ← SSet.Subcomplex.topIso_hom]
    exact isWeakEquivalence_of_isIso _
  refine ⟨SSet.Subcomplex.lift (X.σ 0) (by rw [htop]; exact le_top), rfl, ?_⟩
  exact IsWeakEquivalence.of_comp_right hι hσ

end Invertible

end HigherCat

namespace HigherBord

open HigherCat

/-- The contractions of the levels of `Int` are compatible with its simplicial structure
maps. -/
theorem Int.contraction_naturality {K K' : SimplexCategoryᵒᵖ} (g : K ⟶ K') :
    Int.contraction K ≫ Int.map g = (Int.map g ▷ Δ[1]) ≫ Int.contraction K' := by
  ext L p
  rfl

/-- The Segal maps of the simplicial space of closed intervals are weak homotopy equivalences:
every Segal square commutes and its comparison map from the level `m + n` into the homotopy
fibre product of the levels `m` and `n` over the level `0` is a weak homotopy equivalence,
because all levels are contractible. -/
theorem Int.exists_isWeakEquivalence_segal_lift (m n : ℕ) :
    ∃ w : Int.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op ≫
          Int.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
        Int.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op ≫
          Int.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op,
      IsWeakEquivalence (hoPullback.lift w) :=
  exists_isWeakEquivalence_hoPullback_lift_of_contraction Int Int.contraction Int.unit
    Int.contraction_naturality Int.ι₀_contraction Int.ι₁_contraction m n

/-- Every simplicial structure map of the simplicial space of closed intervals is a weak
homotopy equivalence. -/
theorem Int.isWeakEquivalence_map {K K' : SimplexCategoryᵒᵖ} (g : K ⟶ K') :
    IsWeakEquivalence (Int.map g) := by
  refine IsWeakEquivalence.of_comp_right (Int.isWeakEquivalence_toUnit K') ?_
  rw [toUnit_unique (Int.map g ≫ toUnit _) (toUnit _)]
  exact Int.isWeakEquivalence_toUnit K

/-- Every arrow of the simplicial space of closed intervals is invertible up to homotopy. -/
theorem Int.isInvertible (e : (Int _⦋1⦌) _⦋0⦌) : IsInvertible Int e :=
  isInvertible_of_conv Int Int.conv Int.conv_naturality Int.ι₀_conv Int.ι₁_conv Int.diag_conv e

/-- The degeneracy map from the level `0` of the simplicial space of closed intervals is a weak
homotopy equivalence onto its space of invertible arrows. -/
theorem Int.exists_isWeakEquivalence_invSpace :
    ∃ φ : Int _⦋0⦌ ⟶ (invSpace Int : SSet.{0}),
      φ ≫ (invSpace Int).ι = SimplicialObject.σ Int 0 ∧ IsWeakEquivalence φ :=
  exists_isWeakEquivalence_invSpace_of_conv Int Int.conv Int.conv_naturality Int.ι₀_conv
    Int.ι₁_conv Int.diag_conv (Int.isWeakEquivalence_map _)

/-- The contractions of the levels of `Int^n` are compatible with its structure maps. -/
theorem IntN.contraction_naturality (n : ℕ) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    IntN.contraction n K ≫ (IntN n).map g = ((IntN n).map g ▷ Δ[1]) ≫ IntN.contraction n K' := by
  ext L p
  rfl

/-- The Segal maps of the power `Int^n` in each direction are weak homotopy equivalences: in the
simplicial space obtained by fixing all indices but the `i`-th at the values `k`, every Segal
square commutes and its comparison map into the homotopy fibre product is a weak homotopy
equivalence. -/
theorem IntN.exists_isWeakEquivalence_segal_lift (n : ℕ) (i : Fin n)
    (k : Fin n → SimplexCategory) (m l : ℕ) :
    ∃ w : (NUpleSimplicialSpace.slice (IntN n) i k).map
            (SimplexCategory.subinterval (n := m + l) 0 m (by omega)).op ≫
          (NUpleSimplicialSpace.slice (IntN n) i k).map
            (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
        (NUpleSimplicialSpace.slice (IntN n) i k).map
            (SimplexCategory.subinterval (n := m + l) m l le_rfl).op ≫
          (NUpleSimplicialSpace.slice (IntN n) i k).map
            (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op,
      IsWeakEquivalence (hoPullback.lift w) := by
  refine exists_isWeakEquivalence_hoPullback_lift_of_contraction
    (NUpleSimplicialSpace.slice (IntN n) i k)
    (fun K => IntN.contraction n ((sliceFunctor i k).op.obj K))
    (fun K => IntN.unit n ((sliceFunctor i k).op.obj K)) ?_ ?_ ?_ m l
  · intro K K' g
    exact IntN.contraction_naturality n ((sliceFunctor i k).op.map g)
  · intro K
    exact IntN.ι₀_contraction n _
  · intro K
    exact IntN.ι₁_contraction n _

/-- Every structure map of the power `Int^n` is a weak homotopy equivalence. -/
theorem IntN.isWeakEquivalence_map (n : ℕ) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    IsWeakEquivalence ((IntN n).map g) := by
  refine IsWeakEquivalence.of_comp_right (IntN.isWeakEquivalence_toUnit n K') ?_
  rw [toUnit_unique ((IntN n).map g ≫ toUnit _) (toUnit _)]
  exact IntN.isWeakEquivalence_toUnit n K

/-- The power `Int^n` is globular: behind an index `0` it is essentially constant in the later
indices. -/
theorem IntN.isEssentiallyConstant_freeze (n : ℕ) (i : Fin n) (k : Fin n → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ IntN n) :=
  fun _ => IntN.isWeakEquivalence_map n _

end HigherBord
