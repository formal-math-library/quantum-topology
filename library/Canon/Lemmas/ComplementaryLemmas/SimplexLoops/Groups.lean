/-
The homotopy groups of the space of maps from a simplex modulo its boundary.
-/
import Canon.Lemmas.ComplementaryLemmas.SimplexLoops.FaceSum

/-!
# The homotopy groups of the space of maps from a simplex modulo its boundary

Let `S(m)` be the space of maps `Δᵐ → Z` that send the boundary to the base point. Its homotopy
groups are those of `Z`, with the degrees moved by `m`. Based maps `fᵢ : Z → Z'`, one for each face
of `Δᵐ⁺¹`, turn a loop of `S(m)` into a point of the space `S(m + 1)` of `Z'`. On homotopy groups
this is the alternating sum of the `fᵢ`.

## Main definitions

* `ComplementaryLemmas.simplexLoopsClass`: the bijection from `πₙ S(m)` to `πₙ₊ₘ(Z)`.
* `ComplementaryLemmas.faceMap`: the map that a family of based maps defines.

## Main results

* `ComplementaryLemmas.simplexLoopsClass_faceMap`: on homotopy groups it is the alternating sum.
-/

universe u

open CategoryTheory unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The map `πₙ(ΩX) → πₙ₊₁(X)` that makes the time of a loop the last coordinate of a cube. -/
def ofBasedLoops (X : PointedTop.{u}) (n : ℕ) :
    HomotopyGroup (Fin n) (pointedLoops X) (pointedLoops X).base →
      HomotopyGroup (Fin (n + 1)) X X.base :=
  Quotient.map GenLoop.ofLoops fun _ _ h => GenLoop.ofLoops_homotopic h

/-- The two identifications of `πₙ(ΩX)` with `πₙ₊₁(X)` are inverse to each other. -/
theorem ofBasedLoops_toBasedLoops (X : PointedTop.{u}) (n : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) X X.base) : ofBasedLoops X n (toBasedLoops X n x) = x :=
  Quotient.inductionOn x fun γ => congrArg Quotient.mk' (GenLoop.ofLoops_toLoops γ)

/-- The two identifications of `πₙ(ΩX)` with `πₙ₊₁(X)` are inverse to each other. -/
theorem toBasedLoops_ofBasedLoops (X : PointedTop.{u}) (n : ℕ)
    (x : HomotopyGroup (Fin n) (pointedLoops X) (pointedLoops X).base) :
    toBasedLoops X n (ofBasedLoops X n x) = x :=
  Quotient.inductionOn x fun γ => congrArg Quotient.mk' (GenLoop.toLoops_ofLoops γ)

/-- The identification of `πₙ(ΩX)` with `πₙ₊₁(X)` is natural. -/
theorem ofBasedLoops_map {X Y : PointedTop.{u}} (f : X ⟶ Y) (n : ℕ)
    (x : HomotopyGroup (Fin n) (pointedLoops X) (pointedLoops X).base) :
    ofBasedLoops Y n (basedHomotopyMap (basedLoopMap f) n x) =
      basedHomotopyMap f (n + 1) (ofBasedLoops X n x) := by
  induction x using Quotient.inductionOn with
  | _ γ => rfl

/-- In positive degrees the identification of `πₙ(ΩX)` with `πₙ₊₁(X)` is multiplicative. -/
theorem ofBasedLoops_mul (X : PointedTop.{u}) (n : ℕ)
    (x y : HomotopyGroup (Fin (n + 1)) (pointedLoops X) (pointedLoops X).base) :
    ofBasedLoops X (n + 1) (x * y) = ofBasedLoops X (n + 1) x * ofBasedLoops X (n + 1) y :=
  map_mul (HomotopyGroup.loopsEquiv (w := X.base) (n + 1)) x y

/-- Based maps that are inverse to each other induce bijections of homotopy groups. -/
theorem bijective_basedHomotopyMap {X Y : PointedTop.{u}} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (h' : g ≫ f = 𝟙 Y) (n : ℕ) : Function.Bijective (basedHomotopyMap f n) :=
  Function.bijective_iff_has_inverse.2 ⟨basedHomotopyMap g n,
    fun x => by rw [← basedHomotopyMap_comp, h, basedHomotopyMap_id],
    fun x => by rw [← basedHomotopyMap_comp, h', basedHomotopyMap_id]⟩

/-- The value of a map from a point. -/
def evalPoint (Z : PointedTop.{u}) : simplexLoops 0 Z ⟶ Z :=
  ⟨⟨fun g => g.1 (stdSimplex.vertex 0), (continuous_eval_const _).comp continuous_subtype_val⟩, rfl⟩

/-- The points of a space as maps from a point. -/
def loopConstPoint (Z : PointedTop.{u}) : Z ⟶ simplexLoops 0 Z :=
  ⟨⟨fun z => ⟨.const _ z, fun w ⟨i, hi⟩ =>
      absurd ((stdSimplex.eq_one_of_unique (X := Fin 1) w i).symm.trans hi) one_ne_zero⟩,
    ContinuousMap.continuous_const'.subtype_mk _⟩, rfl⟩

/-- Points are the same as maps from a point. -/
theorem loopConstPoint_evalPoint (Z : PointedTop.{u}) : loopConstPoint Z ≫ evalPoint Z = 𝟙 Z := rfl

/-- Maps from a point are the same as points. -/
theorem evalPoint_loopConstPoint (Z : PointedTop.{u}) : evalPoint Z ≫ loopConstPoint Z = 𝟙 _ :=
  Subtype.ext (ContinuousMap.ext fun g => Subtype.ext (ContinuousMap.ext fun w =>
    congrArg g.1 (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ w)))

/-- The element of `πₙ₊ₘ(Z)` that an element of `πₙ S(m)` defines. -/
def simplexLoopsClass (Z : PointedTop.{u}) : ∀ (m n k : ℕ), n + m = k →
    HomotopyGroup (Fin n) (simplexLoops m Z) (simplexLoops m Z).base →
      HomotopyGroup (Fin k) Z Z.base
  | 0, n, _, rfl => basedHomotopyMap (evalPoint Z) n
  | m + 1, n, k, h => fun x => simplexLoopsClass Z m (n + 1) k ((Nat.succ_add n m).trans h)
      (ofBasedLoops _ n (basedHomotopyMap (isPrism_conePrism m).toLoops n x))

/-- The homotopy groups of `S(m)` are those of `Z`, with the degrees moved by `m`. -/
theorem bijective_simplexLoopsClass (Z : PointedTop.{u}) (m n k : ℕ) (h : n + m = k) :
    Function.Bijective (simplexLoopsClass Z m n k h) := by
  induction m generalizing n k with
  | zero =>
    subst h
    exact bijective_basedHomotopyMap (evalPoint_loopConstPoint Z) (loopConstPoint_evalPoint Z) n
  | succ m ih =>
    exact (ih (n + 1) k _).comp ((Function.bijective_iff_has_inverse.2
      ⟨toBasedLoops _ n, toBasedLoops_ofBasedLoops _ n, ofBasedLoops_toBasedLoops _ n⟩).comp
        (bijective_basedHomotopyMap (IsPrism.toLoops_ofLoops _) (IsPrism.ofLoops_toLoops _) n))

/-- In positive degrees the bijection is an isomorphism of groups. -/
theorem simplexLoopsClass_mul (Z : PointedTop.{u}) (m n k : ℕ) (h : n + 1 + m = k + 1)
    (x y : HomotopyGroup (Fin (n + 1)) (simplexLoops m Z) (simplexLoops m Z).base) :
    simplexLoopsClass Z m (n + 1) (k + 1) h (x * y) =
      simplexLoopsClass Z m (n + 1) (k + 1) h x * simplexLoopsClass Z m (n + 1) (k + 1) h y := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = k := Nat.succ_injective h
    exact map_mul (basedHomotopyHom (evalPoint Z) n) x y
  | succ m ih =>
    refine (congrArg (fun a => simplexLoopsClass Z m (n + 2) (k + 1) _ (ofBasedLoops _ (n + 1) a))
      (map_mul (basedHomotopyHom (isPrism_conePrism m).toLoops n) x y)).trans ?_
    exact (congrArg (simplexLoopsClass Z m (n + 2) (k + 1) _) (ofBasedLoops_mul _ n _ _)).trans
      (ih (n + 1) _ _ _)

/-- The isomorphism from `πₙ S(m)` to `πₙ₊ₘ(Z)` in positive degrees. -/
def simplexLoopsHom (Z : PointedTop.{u}) (m n k : ℕ) (h : n + 1 + m = k + 1) :
    HomotopyGroup (Fin (n + 1)) (simplexLoops m Z) (simplexLoops m Z).base →*
      HomotopyGroup (Fin (k + 1)) Z Z.base :=
  MonoidHom.mk' (simplexLoopsClass Z m (n + 1) (k + 1) h) (simplexLoopsClass_mul Z m n k h)

variable {Z Z' : PointedTop.{u}}

/-- The bijection from `πₙ S(m)` to `πₙ₊ₘ(Z)` is natural. -/
theorem simplexLoopsClass_map (f : Z ⟶ Z') (m n k : ℕ) (h : n + m = k)
    (x : HomotopyGroup (Fin n) (simplexLoops m Z) (simplexLoops m Z).base) :
    simplexLoopsClass Z' m n k h (basedHomotopyMap (simplexLoopsMap m f) n x) =
      basedHomotopyMap f k (simplexLoopsClass Z m n k h x) := by
  induction m generalizing n k with
  | zero =>
    subst h
    exact (basedHomotopyMap_comp ..).symm.trans (basedHomotopyMap_comp (evalPoint Z) f n x)
  | succ m ih =>
    refine Eq.trans (congrArg (simplexLoopsClass Z' m (n + 1) k _) ?_) (ih (n + 1) k _ _)
    refine Eq.trans (congrArg (ofBasedLoops _ n) ?_) (ofBasedLoops_map _ n _)
    exact (basedHomotopyMap_comp ..).symm.trans (basedHomotopyMap_comp
      (isPrism_conePrism m).toLoops (basedLoopMap (simplexLoopsMap m f)) n x)

/-- Based maps `fᵢ : Z → Z'`, one for each face of `Δᵐ⁺¹`, turn a loop of maps `Δᵐ → Z` into a map
`Δᵐ⁺¹ → Z'`. -/
def faceMap {m : ℕ} (f : Fin (m + 2) → (Z ⟶ Z')) :
    pointedLoops (simplexLoops m Z) ⟶ simplexLoops (m + 1) Z' :=
  basedPiLift (fun i => basedLoopMap (simplexLoopsMap m (f i))) ≫ faceLoops Z' m

/-- The value of the map `Δᵐ⁺¹ → Z'` at the point `t dⁱ(z) + (1 - t) c`, where `c` is the centre, is
that of the loop of maps `Δᵐ → Z` at time `t` and the point `z`, followed by `fᵢ`. -/
theorem faceMap_apply {m : ℕ} (f : Fin (m + 2) → (Z ⟶ Z')) (p : pointedLoops (simplexLoops m Z))
    (i : Fin (m + 2)) (t : I) (z : stdSimplex ℝ (Fin (m + 1))) :
    ((faceMap f).1 p).1 (facePoint m (i, t, z)) = (f i).1 ((loopPath p t).1 z) :=
  faceLoops_apply Z' _ i t z

/-- On homotopy groups of positive degree the map from loops of `S(m)` for `Z` to `S(m + 1)` for
`Z'` that a family of based maps `fᵢ : Z → Z'` defines is the alternating sum of the `fᵢ`. -/
theorem simplexLoopsClass_faceMap {m : ℕ} (f : Fin (m + 2) → (Z ⟶ Z')) (n : ℕ)
    (x : HomotopyGroup (Fin (n + 2)) (simplexLoops m Z) (simplexLoops m Z).base) :
    simplexLoopsClass Z' (m + 1) (n + 1) (n + m + 2) (by omega)
      (basedHomotopyMap (faceMap f) (n + 1) (toBasedLoops _ (n + 1) x)) =
        ∏ i : Fin (m + 2), basedHomotopyMap (f i) (n + m + 2)
          (simplexLoopsClass Z m (n + 2) (n + m + 2) (by omega) x) ^ (-1 : ℤ) ^ (i : ℕ) := by
  let a := basedHomotopyMap (basedPiLift fun i => basedLoopMap (simplexLoopsMap m (f i))) (n + 1)
    (toBasedLoops _ (n + 1) x)
  have h₁ : ofBasedLoops _ (n + 1) (basedHomotopyMap (isPrism_conePrism m).toLoops (n + 1)
      (basedHomotopyMap (faceMap f) (n + 1) (toBasedLoops _ (n + 1) x))) =
        ∏ i : Fin (m + 2), basedHomotopyMap (simplexLoopsMap m (f i)) (n + 2) x ^
          (-1 : ℤ) ^ (i : ℕ) := by
    rw [← basedHomotopyMap_comp, faceMap, Category.assoc, basedHomotopyMap_comp]
    refine (basedHomotopyMap_faceLoops Z' n a).trans (Finset.prod_congr rfl fun i _ => ?_)
    refine congrArg (· ^ (-1 : ℤ) ^ (i : ℕ)) ?_
    refine Eq.trans ?_ (ofBasedLoops_toBasedLoops _ (n + 1) _)
    refine congrArg (ofBasedLoops _ (n + 1)) ?_
    rw [toBasedLoops_map]
    exact (basedHomotopyMap_comp ..).symm
  refine (congrArg (simplexLoopsHom Z' m (n + 1) (n + m + 1) (by omega)) h₁).trans ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow]
  exact congrArg (· ^ (-1 : ℤ) ^ (i : ℕ)) (simplexLoopsClass_map (f i) m (n + 2) (n + m + 2) _ x)

end ComplementaryLemmas
