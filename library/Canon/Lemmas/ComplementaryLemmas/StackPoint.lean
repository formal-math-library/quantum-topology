import Canon.AlgebraicGeometry.Stack.Artin

/-!
# The groupoid of points of a stack

The points over the base of an Artin stack given by a smooth groupoid presentation, as far as they
lift to the atlas, form a groupoid, and a map of presentations gives a functor between these
groupoids. Over an algebraically closed field every point lifts to the atlas.

## Main definitions

* `ComplementaryLemmas.StackPoint`: the points, with their arrows.
* `ComplementaryLemmas.StackPoint.map`: the functor of a map of presentations.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace ComplementaryLemmas

variable {S : Scheme.{u}}

namespace StackPoint

section

variable (𝒳 : ArtinStack S) {T : Scheme.{u}}

/-- A unit of the groupoid, composed on the left. -/
theorem lift_unit_comp (r u : T ⟶ 𝒳.arr) (hu : u = r ≫ 𝒳.tgt ≫ 𝒳.unit)
    (h : u ≫ 𝒳.src = r ≫ 𝒳.tgt) : pullback.lift u r h ≫ 𝒳.comp = r := by
  have e : pullback.lift u r h = r ≫ pullback.lift (𝒳.tgt ≫ 𝒳.unit) (𝟙 𝒳.arr)
      (by rw [Category.assoc, 𝒳.unit_src, Category.comp_id, Category.id_comp]) :=
    pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, hu])
      (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id])
  rw [e, Category.assoc, 𝒳.unit_comp, Category.comp_id]

/-- A unit of the groupoid, composed on the right. -/
theorem lift_comp_unit (r u : T ⟶ 𝒳.arr) (hu : u = r ≫ 𝒳.src ≫ 𝒳.unit)
    (h : r ≫ 𝒳.src = u ≫ 𝒳.tgt) : pullback.lift r u h ≫ 𝒳.comp = r := by
  have e : pullback.lift r u h = r ≫ pullback.lift (𝟙 𝒳.arr) (𝒳.src ≫ 𝒳.unit)
      (by rw [Category.assoc, 𝒳.unit_tgt, Category.comp_id, Category.id_comp]) :=
    pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst,
        Category.comp_id])
      (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, hu])
  rw [e, Category.assoc, 𝒳.comp_unit, Category.comp_id]

/-- Composition in the groupoid is associative on points. -/
theorem lift_comp_assoc (f g h : T ⟶ 𝒳.arr) (hfg : f ≫ 𝒳.src = g ≫ 𝒳.tgt)
    (hgh : g ≫ 𝒳.src = h ≫ 𝒳.tgt) :
    pullback.lift (pullback.lift f g hfg ≫ 𝒳.comp) h
        (by rw [Category.assoc, 𝒳.comp_src, pullback.lift_snd_assoc, hgh]) ≫ 𝒳.comp =
      pullback.lift f (pullback.lift g h hgh ≫ 𝒳.comp)
        (by rw [Category.assoc, 𝒳.comp_tgt, pullback.lift_fst_assoc, hfg]) ≫ 𝒳.comp := by
  have key := congrArg ((pullback.lift (pullback.lift f g hfg) h
    (by rw [pullback.lift_snd_assoc, hgh]) :
      T ⟶ pullback (pullback.snd 𝒳.src 𝒳.tgt ≫ 𝒳.src) 𝒳.tgt) ≫ ·) 𝒳.assoc
  simp only [← Category.assoc] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [Category.assoc, pullback.lift_snd]
  · congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
      · simp only [Category.assoc, pullback.lift_snd]

end

end StackPoint

/-- The points over `S` of a stack with given presentation, as far as they lift to the atlas: over
an algebraically closed field these are all. -/
@[ext]
structure StackPoint (𝒳 : ArtinStack S) where
  /-- The lift to the atlas. -/
  val : S ⟶ 𝒳.obj
  val_toBase : val ≫ 𝒳.toBase = 𝟙 S

namespace StackPoint

variable {𝒳 𝒴 : ArtinStack S}

/-- An arrow between two points. -/
@[ext]
structure Hom (x y : StackPoint 𝒳) where
  /-- The arrow, as a point of the scheme of arrows. -/
  val : S ⟶ 𝒳.arr
  val_src : val ≫ 𝒳.src = x.val
  val_tgt : val ≫ 𝒳.tgt = y.val

instance : Category (StackPoint 𝒳) where
  Hom := Hom
  id x := ⟨x.val ≫ 𝒳.unit, by rw [Category.assoc, 𝒳.unit_src, Category.comp_id],
    by rw [Category.assoc, 𝒳.unit_tgt, Category.comp_id]⟩
  comp r s := ⟨pullback.lift s.val r.val (s.val_src.trans r.val_tgt.symm) ≫ 𝒳.comp,
    by rw [Category.assoc, 𝒳.comp_src, pullback.lift_snd_assoc, r.val_src],
    by rw [Category.assoc, 𝒳.comp_tgt, pullback.lift_fst_assoc, s.val_tgt]⟩
  id_comp r := Hom.ext (lift_comp_unit 𝒳 _ _
    ((congrArg (· ≫ 𝒳.unit) r.val_src.symm).trans (Category.assoc _ _ _)) _)
  comp_id r := Hom.ext (lift_unit_comp 𝒳 _ _
    ((congrArg (· ≫ 𝒳.unit) r.val_tgt.symm).trans (Category.assoc _ _ _)) _)
  assoc r s t := Hom.ext (lift_comp_assoc 𝒳 t.val s.val r.val _ _).symm

/-- A map of presentations on points. -/
def map (φ : 𝒳.Hom 𝒴) : StackPoint 𝒳 ⥤ StackPoint 𝒴 where
  obj x := ⟨x.val ≫ φ.obj, by rw [Category.assoc, φ.obj_toBase, x.val_toBase]⟩
  map r := ⟨r.val ≫ φ.arr,
    by rw [Category.assoc, ← φ.src_obj]
       exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.obj) r.val_src),
    by rw [Category.assoc, ← φ.tgt_obj]
       exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.obj) r.val_tgt)⟩
  map_id x := Hom.ext (by
    change (x.val ≫ 𝒳.unit) ≫ φ.arr = (x.val ≫ φ.obj) ≫ 𝒴.unit
    rw [Category.assoc, Category.assoc, φ.unit_arr])
  map_comp r s := Hom.ext (by
    change (pullback.lift s.val r.val _ ≫ 𝒳.comp) ≫ φ.arr =
      pullback.lift (s.val ≫ φ.arr) (r.val ≫ φ.arr) _ ≫ 𝒴.comp
    rw [Category.assoc, φ.comp_arr, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc])

end StackPoint

end ComplementaryLemmas
