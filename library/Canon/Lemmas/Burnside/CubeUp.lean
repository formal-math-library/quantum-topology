/-
The functor of the cube category that sets one coordinate to `1`.
-/
import Canon.Lemmas.Burnside.CubeFace
import Canon.Lemmas.HomotopyCoherent.Restrict

/-!
# Setting a coordinate of the cube to `1`

For a coordinate `c` of the cube `2^n`, the functor `Burnside.Cube.up c` from `2^n` to itself
sets the coordinate `c` of a vertex to `1` and keeps the other coordinates. It fixes the
vertices whose coordinate `c` is `1`, and it sends the face of `2^n` cut out by the coordinate
`c = 0` isomorphically onto the opposite face. The vertices with coordinate `c = 0` form a set
that no morphism of the cube leaves.

## Main definitions

* `Burnside.Cube.up c`: the functor that sets the coordinate `c` to `1`.
* `Burnside.Cube.zeroFace c`: the set of the vertices whose coordinate `c` is `0`.

## Main results

* `Burnside.Cube.up_obj_face_obj`: the functor `up c` sends the face with the coordinate `c`
  fixed to `0` to the face with the coordinate `c` fixed to `1`.
* `Burnside.Cube.isForwardClosedIn_zeroFace`: no morphism leaves the set of the vertices whose
  coordinate `c` is `0`.
-/

open CategoryTheory HomotopyCoherentDiagram

namespace Burnside

namespace Cube

variable {n n' : ℕ}

/-- The functor from the cube `2^n` to itself that sets the coordinate `c` of a vertex to `1`
and keeps the other coordinates. -/
def up (c : Fin n) : Cube n ⥤ Cube n where
  obj w := ⟨Function.update w.vertex c true⟩
  map {v w} g := ⟨⟨fun i => by
    by_cases hi : i = c
    · subst hi
      change Function.update w.vertex i true i ≤ Function.update v.vertex i true i
      rw [Function.update_self, Function.update_self]
    · change Function.update w.vertex c true i ≤ Function.update v.vertex c true i
      rw [Function.update_of_ne hi, Function.update_of_ne hi]
      exact g.down.down i⟩⟩

/-- The coordinate `c` of the image of a vertex under `up c` is `1`. -/
@[simp]
theorem up_obj_apply_self (c : Fin n) (w : Cube n) : ((up c).obj w).vertex c = true := by
  change Function.update w.vertex c true c = true
  rw [Function.update_self]

/-- The functor `up c` keeps the coordinates other than `c`. -/
theorem up_obj_apply_of_ne (c : Fin n) (w : Cube n) {i : Fin n} (hi : i ≠ c) :
    ((up c).obj w).vertex i = w.vertex i := by
  change Function.update w.vertex c true i = w.vertex i
  rw [Function.update_of_ne hi]

/-- The functor `up c` fixes the vertices whose coordinate `c` is `1`. -/
theorem up_obj_of_apply_eq_true (c : Fin n) {w : Cube n} (hw : w.vertex c = true) :
    (up c).obj w = w := by
  obtain ⟨w⟩ := w
  exact congrArg Cube.mk (Function.update_eq_self_iff.2 hw.symm)

/-- A vertex fixed by `up c` has the coordinate `c` equal to `1`. -/
theorem apply_eq_true_of_up_obj (c : Fin n) {w : Cube n} (hw : (up c).obj w = w) :
    w.vertex c = true := by
  rw [← hw]
  exact up_obj_apply_self c w

/-- If the functor `up c` fixes the target of a morphism of the cube, it fixes its source. -/
theorem up_obj_eq_self_of_hom (c : Fin n) {u v : Cube n} (g : u ⟶ v) (hv : (up c).obj v = v) :
    (up c).obj u = u := by
  refine up_obj_of_apply_eq_true c ?_
  have h1 := g.down.down c
  rw [apply_eq_true_of_up_obj c hv] at h1
  exact le_antisymm (Bool.le_true _) h1

/-- The functor `up c` sends the face of an injection of the coordinates that misses `c`, with
the coordinate `c` fixed to `0`, to the face with the coordinate `c` fixed to `1` and the same
other coordinates. -/
theorem up_obj_face_obj (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) {c : Fin n'}
    (hc : c ∉ Set.range f) (hσ : σ c = true) (v : Cube n) :
    (up c).obj ((face f (Function.update σ c false)).obj v) = (face f σ).obj v := by
  refine congrArg Cube.mk (funext fun i => ?_)
  by_cases hi : i = c
  · subst hi
    exact (up_obj_apply_self i _).trans ((face_obj_apply_of_notMem f σ v hc).trans hσ).symm
  · refine (up_obj_apply_of_ne c _ hi).trans ?_
    by_cases hif : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hif
      exact (face_obj_apply f _ v k).trans (face_obj_apply f σ v k).symm
    · refine (face_obj_apply_of_notMem f _ v hif).trans ?_
      rw [Function.update_of_ne hi]
      exact (face_obj_apply_of_notMem f σ v hif).symm

/-- The set of the vertices of the cube whose coordinate `c` is `0`. -/
def zeroFace (c : Fin n) : Set (Cube n) :=
  {w | w.vertex c = false}

/-- A vertex lies in the set `zeroFace c` exactly when its coordinate `c` is `0`. -/
@[simp]
theorem mem_zeroFace (c : Fin n) (w : Cube n) : w ∈ zeroFace c ↔ w.vertex c = false :=
  Iff.rfl

/-- A vertex lies outside the set `zeroFace c` exactly when its coordinate `c` is `1`. -/
theorem mem_univ_diff_zeroFace (c : Fin n) (w : Cube n) :
    w ∈ (Set.univ : Set (Cube n)) \ zeroFace c ↔ w.vertex c = true := by
  simp

/-- No morphism of the cube leaves the set of the vertices whose coordinate `c` is `0`. -/
theorem isForwardClosedIn_zeroFace (c : Fin n) :
    IsForwardClosedIn (zeroFace c) (Set.univ : Set (Cube n)) :=
  ⟨Set.subset_univ _, fun x y g hx _ => by
    obtain ⟨g⟩ := g
    have h1 := g.down.down c
    rw [(mem_zeroFace c x).1 hx] at h1
    exact le_antisymm h1 (Bool.false_le _)⟩

end Cube

end Burnside
