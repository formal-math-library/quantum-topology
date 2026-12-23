/-
Faces of the cube category, and diagrams concentrated on a face through the terminal vertex.
-/
import Canon.Lemmas.Burnside.CubeLaxIso
import Canon.Lemmas.Burnside.RealizationMap
import Canon.Lemmas.Burnside.RefinementPullback
import Canon.Lemmas.HomotopyCoherent.PathCast

/-!
# Faces of the cube category

An injection `f` of the coordinates of the cube `2^n` into those of the cube `2^n'` and a
choice `σ` of the remaining coordinates give the face functor `Burnside.Cube.face f σ` from
`2^n` to `2^n'`: the coordinate `f i` of the image of a vertex is its coordinate `i`, and the
other coordinates are those of `σ`. The functor `Burnside.Cube.proj f` from `2^n'` to `2^n`
restricts the coordinates along `f`, and is inverse to the face functor on the left.

The face functor extends to the categories `2^n_+`. When all the fixed coordinates are `0`, the
extension is fully faithful and a morphism from the face ends in the face, so that a homotopy
coherent diagram on `2^n'` whose spaces outside the face have one point has the same
realisation as its restriction to the face.

## Main definitions

* `Burnside.Cube.face f σ`: the face functor.
* `Burnside.Cube.proj f`: the restriction of the coordinates along `f`.
* `Burnside.CubePlus.face f σ`: the extension of the face functor to `2^n_+`.

## Main results

* `Burnside.CubePlus.exists_homeomorph_hocolim_extend_of_face`: the homotopy colimit of the
  extension to `2^n'_+` of a diagram concentrated on a face with fixed coordinates `0` is the
  homotopy colimit of the extension of the diagram on the face.
-/

universe v₁ u₁ v₂ u₂ w

open CategoryTheory HomotopyCoherentDiagram

namespace Burnside

/-- The image of a sequence of composable morphisms under a functor is its image under the
underlying map of quivers. -/
theorem mapPath_eq_toPrefunctor_mapPath {C : Type u₁} [Category.{v₁} C] {C' : Type u₂}
    [Category.{v₂} C'] (G : C' ⥤ C) :
    ∀ {x y : C'} (p : Quiver.Path x y), mapPath G p = G.toPrefunctor.mapPath p
  | _, _, .nil => rfl
  | _, _, .cons p f => congrArg (fun r => r.cons (G.map f)) (mapPath_eq_toPrefunctor_mapPath G p)

namespace Cube

variable {n n' : ℕ}

/-- The face functor of an injection `f` of the coordinates of the cube `2^n` into those of the
cube `2^n'` and of a choice `σ` of coordinates: the vertex `v` goes to the vertex whose
coordinate `f i` is the coordinate `i` of `v`, for every `i`, and whose other coordinates are
those of `σ`. -/
noncomputable def face (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) : Cube n ⥤ Cube n' where
  obj v := ⟨Function.extend f v.vertex σ⟩
  map {v w} g := ⟨⟨fun i => by
    by_cases hi : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := hi
      change Function.extend f w.vertex σ (f k) ≤ Function.extend f v.vertex σ (f k)
      rw [f.injective.extend_apply, f.injective.extend_apply]
      exact g.down.down k
    · change Function.extend f w.vertex σ i ≤ Function.extend f v.vertex σ i
      rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]⟩⟩

/-- The coordinate `f i` of the image of a vertex under the face functor. -/
theorem face_obj_apply (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) (v : Cube n) (i : Fin n) :
    ((face f σ).obj v).vertex (f i) = v.vertex i :=
  f.injective.extend_apply _ _ i

/-- The coordinates of the image of a vertex under the face functor outside the range of the
injection. -/
theorem face_obj_apply_of_notMem (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) (v : Cube n)
    {i : Fin n'} (hi : i ∉ Set.range f) : ((face f σ).obj v).vertex i = σ i :=
  Function.extend_apply' _ _ _ hi

/-- The functor from the cube `2^n'` to the cube `2^n` that restricts the coordinates along a
map `f` of the indices: the coordinate `i` of the image of a vertex `w` is the coordinate `f i`
of `w`. -/
def proj (f : Fin n → Fin n') : Cube n' ⥤ Cube n where
  obj w := ⟨fun i => w.vertex (f i)⟩
  map g := ⟨⟨fun i => g.down.down (f i)⟩⟩

/-- The restriction of the coordinates of a vertex of a face is the vertex of the small cube. -/
theorem proj_obj_face_obj (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) (v : Cube n) :
    (proj f).obj ((face f σ).obj v) = v :=
  congrArg Cube.mk (funext fun i => face_obj_apply f σ v i)

/-- A vertex whose coordinates outside the range of `f` are those of `σ` lies on the face: it
is the image of the restriction of its coordinates. -/
theorem face_obj_proj_obj (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) (w : Cube n')
    (hw : ∀ i, i ∉ Set.range f → w.vertex i = σ i) : (face f σ).obj ((proj f).obj w) = w := by
  obtain ⟨w⟩ := w
  refine congrArg Cube.mk (funext fun i => ?_)
  by_cases hi : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hi
    exact face_obj_apply f σ _ k
  · exact (face_obj_apply_of_notMem f σ _ hi).trans (hw i hi).symm

/-- A vertex on a face has the coordinates of `σ` outside the range of `f`. -/
theorem apply_eq_of_face_obj_proj_obj (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) {w : Cube n'}
    (hw : (face f σ).obj ((proj f).obj w) = w) {i : Fin n'} (hi : i ∉ Set.range f) :
    w.vertex i = σ i := by
  rw [← hw]
  exact face_obj_apply_of_notMem f σ _ hi

end Cube

namespace CubePlus

variable {n n' : ℕ}

/-- The image of an object of `2^n_+` under the extension of a face functor: the image of a
vertex is its image under the face functor, and the image of `∗` is `∗`. -/
noncomputable def faceObj (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) : CubePlus n → CubePlus n'
  | vertex v => vertex ((Cube.face f σ).obj v)
  | star => star

/-- The image of an object of `2^n'_+` under the restriction of the coordinates along `f`. -/
def projObj (f : Fin n → Fin n') : CubePlus n' → CubePlus n
  | vertex w => vertex ((Cube.proj f).obj w)
  | star => star

/-- The extension of a face functor respects the morphisms of `2^n_+`. -/
theorem arrow_faceObj (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) :
    ∀ {x y : CubePlus n}, Arrow x y → Arrow (faceObj f σ x) (faceObj f σ y)
  | vertex _, vertex _, ⟨g⟩ => ⟨(Cube.face f σ).map g⟩
  | vertex v, star, h => fun h0 => h (by
      obtain ⟨v⟩ := v
      refine congrArg Cube.mk (funext fun i => ?_)
      have h1 := Cube.face_obj_apply f σ ⟨v⟩ i
      rw [h0] at h1
      exact h1.symm)
  | star, star, _ => trivial

/-- When the fixed coordinates of a face are `0`, the extension of the face functor reflects
the morphisms of `2^n_+`. -/
theorem arrow_of_faceObj (f : Fin n ↪ Fin n') (σ : Fin n' → Bool)
    (hσ : ∀ i, i ∉ Set.range f → σ i = false) :
    ∀ {x y : CubePlus n}, Arrow (faceObj f σ x) (faceObj f σ y) → Arrow x y
  | vertex v, vertex w, ⟨g⟩ => ⟨⟨⟨fun i => by
      have h1 := g.down.down (f i)
      rwa [Cube.face_obj_apply, Cube.face_obj_apply] at h1⟩⟩⟩
  | vertex v, star, h => fun h0 => h (by
      subst h0
      refine congrArg Cube.mk (funext fun i => ?_)
      by_cases hi : i ∈ Set.range f
      · obtain ⟨k, rfl⟩ := hi
        exact Cube.face_obj_apply f σ _ k
      · exact (Cube.face_obj_apply_of_notMem f σ _ hi).trans (hσ i hi))
  | star, star, _ => trivial

/-- The extension to the categories `2^n_+` of the face functor of an injection `f` of the
coordinates and a choice `σ` of the other coordinates: the face functor on the vertices, and
`∗` goes to `∗`. -/
noncomputable def face (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) : CubePlus n ⥤ CubePlus n' where
  obj := faceObj f σ
  map g := ⟨⟨arrow_faceObj f σ g.down.down⟩⟩

/-- Two morphisms of `2^n_+` with the same source and the same target are equal. -/
instance instSubsingletonHom (x y : CubePlus n) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (ULift (PLift (Arrow x y))))

/-- When the fixed coordinates of a face are `0`, the extension of the face functor to `2^n_+`
is fully faithful. -/
noncomputable def faceFullyFaithful (f : Fin n ↪ Fin n') (σ : Fin n' → Bool)
    (hσ : ∀ i, i ∉ Set.range f → σ i = false) : (face f σ).FullyFaithful where
  preimage g := ⟨⟨arrow_of_faceObj f σ hσ g.down.down⟩⟩
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := Subsingleton.elim _ _

/-- The restriction of the coordinates is inverse on the left to the extension of the face
functor, on objects. -/
theorem projObj_faceObj (f : Fin n ↪ Fin n') (σ : Fin n' → Bool) :
    ∀ x : CubePlus n, projObj f (faceObj f σ x) = x
  | vertex v => congrArg vertex (Cube.proj_obj_face_obj f σ v)
  | star => rfl

/-- When the fixed coordinates of a face are `0`, a morphism of `2^n'_+` from an object of the
face ends at an object of the face. -/
theorem faceObj_projObj_of_arrow (f : Fin n ↪ Fin n') (σ : Fin n' → Bool)
    (hσ : ∀ i, i ∉ Set.range f → σ i = false) :
    ∀ {x y : CubePlus n'}, Arrow x y → faceObj f σ (projObj f x) = x →
      faceObj f σ (projObj f y) = y
  | vertex v, vertex w, ⟨g⟩, hv => by
    have hv' : (Cube.face f σ).obj ((Cube.proj f).obj v) = v := Option.some.inj hv
    refine congrArg vertex (Cube.face_obj_proj_obj f σ w fun i hi => ?_)
    have h1 := g.down.down i
    rw [Cube.apply_eq_of_face_obj_proj_obj f σ hv' hi, hσ i hi] at h1
    rw [hσ i hi]
    exact le_antisymm h1 (Bool.false_le _)
  | vertex _, star, _, _ => rfl
  | star, star, _, _ => rfl

/-- When the fixed coordinates of a face are `0`, the face functor, followed by the functor to
the cube that sends `∗` to the vertex `(0, …, 0)`, agrees on objects with the latter functor
followed by the face functor. -/
theorem toCube_obj_faceObj (f : Fin n ↪ Fin n') (σ : Fin n' → Bool)
    (hσ : ∀ i, i ∉ Set.range f → σ i = false) :
    ∀ x : CubePlus n, (face f σ ⋙ toCube n').obj x = (toCube n ⋙ Cube.face f σ).obj x
  | vertex _ => rfl
  | star => by
    refine congrArg Cube.mk (funext fun i => ?_)
    by_cases hi : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi
      exact (Cube.face_obj_apply f σ ⟨fun _ => false⟩ k).symm
    · exact ((Cube.face_obj_apply_of_notMem f σ ⟨fun _ => false⟩ hi).trans (hσ i hi)).symm

section Homeomorph

variable {X : Cube n → Type w} {Y : Cube n' → Type w} [∀ v, TopologicalSpace (X v)]
  [∀ v, TopologicalSpace (Y v)] {bX : ∀ v, X v} {bY : ∀ v, Y v}
  (f : Fin n ↪ Fin n') (σ : Fin n' → Bool)

/-- The homeomorphisms between the spaces of the extension of a diagram on the cube `2^n` and
the spaces of the extension of a diagram on `2^n'` at the objects of a face, given by
homeomorphisms at the vertices: the given homeomorphism at a vertex, and the identity of the
point at `∗`. -/
def faceSpaceHomeomorph (h : ∀ v, X v ≃ₜ Y ((Cube.face f σ).obj v)) :
    ∀ x : CubePlus n, Space X x ≃ₜ Space Y ((face f σ).obj x)
  | vertex v => h v
  | star => Homeomorph.refl PUnit

variable (G : HomotopyCoherentDiagram X bX) (G' : HomotopyCoherentDiagram Y bY)

/-- **A diagram concentrated on a face through the terminal vertex.** Let `f` be an injection
of the coordinates of the cube `2^n` into those of the cube `2^n'`, and let the other
coordinates be fixed to `0`. Let `G'` be a homotopy coherent diagram on `2^n'` whose spaces at
the vertices outside the face have at most one point, and let `G` be a diagram on `2^n` with
homeomorphisms from its spaces to the spaces of `G'` at the vertices of the face that keep the
base points and commute with the maps of the two diagrams. Then the homotopy colimits of the
extensions of `G` and `G'` to `2^n_+` and `2^n'_+` are homeomorphic as pointed spaces. -/
theorem exists_homeomorph_hocolim_extend_of_face (hσ : ∀ i, i ∉ Set.range f → σ i = false)
    (h : ∀ v, X v ≃ₜ Y ((Cube.face f σ).obj v))
    (hbase : ∀ v, h v (bX v) = bY ((Cube.face f σ).obj v))
    (hnat : ∀ {v v' : Cube n} (p : Quiver.Path v v') (t : ℕ → unitInterval) (a : X v),
      G'.map (mapPath (Cube.face f σ) p) (fun j => t j, h v a) =
        h v' (G.map p (fun j => t j, a)))
    (htriv : ∀ u : Cube n', (∃ i, i ∉ Set.range f ∧ u.vertex i ≠ σ i) → Subsingleton (Y u)) :
    ∃ e : (Hocolim (extend G)).right ≃ₜ (Hocolim (extend G')).right,
      e (Hocolim (extend G)).pt = (Hocolim (extend G')).pt := by
  have hcl : ∀ {x y : CubePlus n'}, (x ⟶ y) → (face f σ).obj (projObj f x) = x →
      (face f σ).obj (projObj f y) = y :=
    fun g hx => faceObj_projObj_of_arrow f σ hσ g.down.down hx
  have hpt : ∀ x : CubePlus n', (face f σ).obj (projObj f x) ≠ x →
      ∀ a : Space Y x, a = Space.base bY x := by
    intro x hx a
    cases x with
    | star => exact (hx rfl).elim
    | vertex u =>
      have hs : Subsingleton (Y u) := htriv u (by
        by_contra hcon
        exact hx (congrArg vertex (Cube.face_obj_proj_obj f σ u fun i hi =>
          by_contra fun hne => hcon ⟨i, hi, hne⟩)))
      exact hs.elim _ _
  have hpt₂ : ∀ x : CubePlus n, faceSpaceHomeomorph f σ h x (Space.base bX x) =
      Space.base bY ((face f σ).obj x) := by
    intro x
    cases x with
    | star => rfl
    | vertex v => exact hbase v
  have hmap₂ : ∀ {x y : CubePlus n} (p : Quiver.Path x y)
      (t : Fin (p.length - 1) → unitInterval) (a : Space X x),
      ((extend G').pullback (face f σ)).map p (t, faceSpaceHomeomorph f σ h x a) =
        faceSpaceHomeomorph f σ h y ((extend G).map p (t, a)) := by
    intro x y p t a
    cases y with
    | star => rfl
    | vertex v' =>
      cases x with
      | star => cases eq_star_of_path p
      | vertex v =>
        obtain ⟨t', rfl⟩ := exists_eq_restrict t
        have key := map_mapPath_of_obj_eq G' (face f σ ⋙ toCube n') (toCube n ⋙ Cube.face f σ)
          (toCube_obj_faceObj f σ hσ) p t' (h v a)
        have e₁ : (face f σ ⋙ toCube n').toPrefunctor.mapPath p =
            (toCube n').toPrefunctor.mapPath ((face f σ).toPrefunctor.mapPath p) :=
          Prefunctor.mapPath_comp_apply (face f σ).toPrefunctor (toCube n').toPrefunctor p
        have e₂ : (toCube n ⋙ Cube.face f σ).toPrefunctor.mapPath p =
            mapPath (Cube.face f σ) ((toCube n).toPrefunctor.mapPath p) :=
          (Prefunctor.mapPath_comp_apply (toCube n).toPrefunctor (Cube.face f σ).toPrefunctor
            p).trans (mapPath_eq_toPrefunctor_mapPath (Cube.face f σ) _).symm
        rw [e₁, e₂] at key
        exact key.trans (hnat ((toCube n).toPrefunctor.mapPath p) t' a)
  exact ⟨(Hocolim.homeomorph (extend G) ((extend G').pullback (face f σ))
    (faceSpaceHomeomorph f σ h) hpt₂ hmap₂).trans
      (Hocolim.pullbackHomeomorph (faceFullyFaithful f σ hσ) (projObj f) hcl (extend G') hpt
        (projObj_faceObj f σ)), rfl⟩

end Homeomorph

end CubePlus

end Burnside
