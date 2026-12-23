import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Isometries
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Topology.Separation.Hausdorff

/-!
# Point systems

A spectrum of compactly generated spaces with an action of the linear isometries is determined by
its points together with their levels, the structure maps, the action, and the families of points
that are continuous over compact Hausdorff spaces. Maps out of smash products are bilinear maps of
such point systems.

## Main definitions

* `ComplementaryLemmas.LinearSmash.PointSystem`: point systems, a category.
* `ComplementaryLemmas.LinearSmash.IsBilinear`: bilinear maps of point systems, for an isometric
  isomorphism `U ⊕ U ≅ U`.
* `ComplementaryLemmas.LinearSmash.IsSemilinear`: the functions `y ↦ b(x, y)`, for `b` bilinear.
* `ComplementaryLemmas.LinearSmash.SmashData`: smash products, function spectra and a sphere, on points.
-/

universe u v w

open CategoryTheory CoordinateFree
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The points of a spectrum with an action of the isometries of `U`, with their levels, the
structure maps, the action, and the families of points that are continuous over compact Hausdorff
spaces. The structure map takes a point of the level `V` and a vector `a` of `W - V` to a point of
the level `W`; if `a` is not a vector of `W - V`, it is understood to take the base point for
value. -/
structure PointSystem where
  /-- The points. -/
  Point : Type u
  /-- The level of a point. -/
  level : Point → Level U
  /-- The value at `x` and `a` of the structure map to the level `W`. -/
  push : Level U → U → Point → Point
  /-- The action of the isometries. -/
  act : (U →ₗᵢ[ℝ] U) → Point → Point
  /-- The families that are continuous. -/
  IsFamily : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K], (K → Point) → Prop
  nonempty : Nonempty Point
  level_push : ∀ W a x, level (push W a x) = W
  push_self : ∀ x, push (level x) 0 x = x
  level_act : ∀ k x, level (act k x) = mapIsometry k (level x)
  act_push : ∀ k W a x, act k (push W a x) = push (mapIsometry k W) (k a) (act k x)
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ h k x, act (h * k) x = act h (act k x)
  isFamily_const : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] x,
    IsFamily fun _ : K => x
  isFamily_comp : ∀ {K L : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L] {x : K → Point} {f : L → K},
    IsFamily x → Continuous f → IsFamily fun l => x (f l)
  isFamily_act : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] {x : K → Point}
    (k : U →ₗᵢ[ℝ] U), IsFamily x → IsFamily fun l => act k (x l)

attribute [simp] PointSystem.level_push PointSystem.push_self PointSystem.level_act
  PointSystem.act_push PointSystem.act_one

variable {U}

namespace PointSystem

/-- The maps of point systems. -/
@[ext]
structure Hom (X Y : PointSystem U) where
  /-- The function on points. -/
  toFun : X.Point → Y.Point
  level_toFun : ∀ x, Y.level (toFun x) = X.level x
  toFun_push : ∀ W a x, toFun (X.push W a x) = Y.push W a (toFun x)
  toFun_act : ∀ k x, toFun (X.act k x) = Y.act k (toFun x)
  isFamily : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] {x : K → X.Point},
    X.IsFamily x → Y.IsFamily fun l => toFun (x l)

instance : Category (PointSystem U) where
  Hom := Hom
  id X := ⟨id, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun h => h⟩
  comp f g := ⟨fun x => g.toFun (f.toFun x), fun x => (g.level_toFun _).trans (f.level_toFun x),
    fun W a x => by rw [f.toFun_push, g.toFun_push], fun k x => by rw [f.toFun_act, g.toFun_act],
    fun h => g.isFamily (f.isFamily h)⟩

end PointSystem

variable (e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U) {M N P : PointSystem U}

/-- The functions `b(x, y)` of two points that are linear in both: the maps out of the smash product
`M ∧ N` along `e` that respect the action. -/
structure IsBilinear (b : M.Point → N.Point → P.Point) : Prop where
  level : ∀ x y, P.level (b x y) = sumLevel e (M.level x) (N.level y)
  push : ∀ V W a c x y,
    b (M.push V a x) (N.push W c y) = P.push (sumLevel e V W) (pair e a c) (b x y)
  act : ∀ h k x y, b (M.act h x) (N.act k y) = P.act (sum e h k) (b x y)
  isFamily : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] {x : K → M.Point}
    {y : K → N.Point}, M.IsFamily x → N.IsFamily y → P.IsFamily fun l => b (x l) (y l)

/-- The functions `f = b(x, -)` for a bilinear `b` and a point `x` of the level `V`. -/
structure IsSemilinear (V : Level U) (f : N.Point → P.Point) : Prop where
  level : ∀ y, P.level (f y) = sumLevel e V (N.level y)
  push : ∀ W c y, f (N.push W c y) = P.push (sumLevel e V W) (pair e 0 c) (f y)
  act : ∀ k y, f (N.act k y) = P.act (sum e 1 k) (f y)
  isFamily : ∀ {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] {y : K → N.Point},
    N.IsFamily y → P.IsFamily fun l => f (y l)

variable {𝒜 : Type v} [Category.{w} 𝒜] (pts : 𝒜 ⥤ PointSystem U)

/-- Smash products, function spectra and a sphere in a category of spectra with an action of the
isometries, given on points. -/
structure SmashData where
  /-- The smash product `M ∧ N`. -/
  tensor : 𝒜 → 𝒜 → 𝒜
  /-- The point `x ∧ y` of `M ∧ N`. -/
  tmul : ∀ {M N : 𝒜}, (pts.obj M).Point → (pts.obj N).Point → (pts.obj (tensor M N)).Point
  isBilinear_tmul : ∀ {M N : 𝒜}, IsBilinear e (tmul (M := M) (N := N))
  /-- Bilinear maps are maps out of the smash product. -/
  existsUnique_hom : ∀ {M N P : 𝒜} {b : (pts.obj M).Point → (pts.obj N).Point → (pts.obj P).Point},
    IsBilinear e b → ∃! φ : tensor M N ⟶ P, ∀ x y, (pts.map φ).toFun (tmul x y) = b x y
  /-- The function spectrum `F(N, P)`. -/
  function : 𝒜 → 𝒜 → 𝒜
  /-- The evaluation `F(N, P) ∧ N → P`. -/
  eval : ∀ {N P : 𝒜}, (pts.obj (function N P)).Point → (pts.obj N).Point → (pts.obj P).Point
  isBilinear_eval : ∀ {N P : 𝒜}, IsBilinear e (eval (N := N) (P := P))
  eval_injective : ∀ {N P : 𝒜}, Function.Injective (eval (N := N) (P := P))
  /-- The points of `F(N, P)` are the semilinear functions. -/
  exists_eval_eq : ∀ {N P : 𝒜} {V : Level U} {f : (pts.obj N).Point → (pts.obj P).Point},
    IsSemilinear e V f → ∃ x, eval x = f
  /-- A family in `F(N, P)` is continuous if its values on continuous families are. -/
  isFamily_function : ∀ {N P : 𝒜} {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {f : K → (pts.obj (function N P)).Point},
    (∀ {L : Type u} [TopologicalSpace L] [CompactSpace L] [T2Space L] {y : L → (pts.obj N).Point},
      (pts.obj N).IsFamily y → (pts.obj P).IsFamily fun p : K × L => eval (f p.1) (y p.2)) →
    (pts.obj (function N P)).IsFamily f
  /-- The sphere. -/
  sphere : 𝒜
  /-- The point `1` of the sphere. -/
  one : (pts.obj sphere).Point
  level_one : (pts.obj sphere).level one = zeroLevel
  act_one : ∀ k, (pts.obj sphere).act k one = one
  /-- The maps out of the sphere are the points of the level `0` that the isometries fix. -/
  existsUnique_hom_sphere : ∀ {P : 𝒜} {p : (pts.obj P).Point}, (pts.obj P).level p = zeroLevel →
    (∀ k, (pts.obj P).act k p = p) → ∃! φ : sphere ⟶ P, (pts.map φ).toFun one = p
  /-- Semilinear functions on the sphere with the same value at `1` are equal. -/
  semilinear_ext : ∀ {P : 𝒜} {f g : (pts.obj sphere).Point → (pts.obj P).Point},
    IsSemilinear e zeroLevel f → IsSemilinear e zeroLevel g → f one = g one → f = g
  /-- The isometries fix `1 ∧ 1`. -/
  act_tmul_one : ∀ k, (pts.obj (tensor sphere sphere)).act k (tmul one one) = tmul one one

end ComplementaryLemmas.LinearSmash
