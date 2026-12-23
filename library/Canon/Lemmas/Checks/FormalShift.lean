/-
The upgrade of a category with graded groups of morphisms is the free graded category on it.
-/
import Canon.Topology.Knot.Khovanov.BarNatan.Grading

/-!
# The upgrade of a category with graded groups of morphisms

Bar-Natan calls a preadditive category graded when its groups of morphisms are graded and, in
addition, the integers act on the objects, so that a morphism of degree `d` from `X` to `Y` has
degree `d + m₂ - m₁` from `X{m₁}` to `Y{m₂}`.  From a category with graded groups of morphisms
alone he makes a graded one by adjoining the symbols `X{m}`.

Here it is shown that this is the free way to do so: a functor that preserves degrees, from the
given category to any graded category, extends to the upgrade in exactly one way that commutes
with the grading shifts of objects and of morphisms, and the extension preserves degrees.

* `Checks.FormalShift.IsShiftFunctor`: functors that commute with the grading shifts.
* `Checks.FormalShift.existsUnique_extension`: the universal property.
* `Checks.FormalShift.mem_homDeg_of_extension`: the extension preserves degrees.
-/

universe v u v' u'

namespace Checks.FormalShift

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- A functor between graded categories commutes with the grading shifts: it takes `X{k}` to the
shift by `k` of the image of `X`, and a morphism `f`, read from `X{a}` to `Y{b}`, to its image,
read between the shifted images. -/
structure IsShiftFunctor (G : GradedShiftCategory C) (H : GradedShiftCategory D) (K : C ⥤ D) :
    Prop where
  /-- The functor commutes with the shifts of objects. -/
  obj_shift (k : ℤ) (X : C) : K.obj (G.shift k X) = H.shift k (K.obj X)
  /-- The functor commutes with the shifts of morphisms. -/
  map_shiftHom (a b : ℤ) {X Y : C} (f : X ⟶ Y) : K.map (G.shiftHom a b X Y f) =
    eqToHom (obj_shift a X) ≫ H.shiftHom a b _ _ (K.map f) ≫ eqToHom (obj_shift b Y).symm

/-- The embedding `X ↦ X{0}` of a category into its upgrade. -/
def unshifted : C ⥤ CategoryTheory.FormalShift C where
  obj X := ⟨X, 0⟩
  map f := f

/-- The extension to the upgrade of a functor `F` to a graded category: it takes `X{m}` to the
shift of `F X` by `m`. -/
def extend (H : GradedShiftCategory D) (F : C ⥤ D) : CategoryTheory.FormalShift C ⥤ D where
  obj P := H.shift P.shift (F.obj P.obj)
  map {P Q} f := H.shiftHom P.shift Q.shift _ _ (F.map f)
  map_id P := (congrArg _ (F.map_id P.obj)).trans (H.shiftHom_id _ _)
  map_comp {_ Q _} f g := (congrArg _ (F.map_comp (Y := Q.obj) f g)).trans (H.shiftHom_comp ..)

/-- In a graded category the shift of a morphism only depends on the integers and on the
morphism. -/
theorem shiftHom_congr (H : GradedShiftCategory D) {a a' b b' : ℤ} (ha : a = a') (hb : b = b')
    {X Y : D} (f : X ⟶ Y) : H.shiftHom a b X Y f =
      eqToHom (congrArg (H.shift · X) ha) ≫ H.shiftHom a' b' X Y f ≫
        eqToHom (congrArg (H.shift · Y) hb.symm) := by
  subst ha hb
  simp

/-- The extension of a functor to the upgrade commutes with the grading shifts. -/
theorem isShiftFunctor_extend (G : HomGrading C) (H : GradedShiftCategory D) (F : C ⥤ D) :
    IsShiftFunctor G.upgrade H (extend H F) where
  obj_shift k P := by
    change H.shift (P.shift + k) _ = _
    rw [add_comm, H.shift_add]
    rfl
  map_shiftHom a b P Q f := by
    change H.shiftHom (P.shift + a) (Q.shift + b) _ _ (F.map f) = _
    rw [shiftHom_congr H (add_comm P.shift a) (add_comm Q.shift b), H.shiftHom_add]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl

omit [Preadditive C] in
/-- The extension of a functor to the upgrade restricts to the given functor. -/
theorem unshifted_comp_extend (H : GradedShiftCategory D) (F : C ⥤ D) :
    unshifted ⋙ extend H F = F :=
  CategoryTheory.Functor.ext (fun _ => H.shift_zero _) fun _ _ f => H.shiftHom_zero _ _ (F.map f)

/-- **The upgrade is the free graded category.**  A functor `F` from a category `C` with graded
groups of morphisms to a graded category `D` has exactly one extension to the upgrade of `C` that
commutes with the grading shifts. -/
theorem existsUnique_extension (G : HomGrading C) (H : GradedShiftCategory D) (F : C ⥤ D) :
    ∃! K : CategoryTheory.FormalShift C ⥤ D,
      IsShiftFunctor G.upgrade H K ∧ unshifted ⋙ K = F := by
  refine ⟨extend H F, ⟨isShiftFunctor_extend G H F, unshifted_comp_extend H F⟩, ?_⟩
  rintro K ⟨hK, rfl⟩
  have hobj (P : CategoryTheory.FormalShift C) : G.upgrade.shift P.shift ⟨P.obj, 0⟩ = P :=
    CategoryTheory.FormalShift.ext rfl (zero_add _)
  refine CategoryTheory.Functor.ext
    (fun P => (congrArg K.obj (hobj P)).symm.trans (hK.obj_shift _ _)) ?_
  intro P Q f
  have hf : f = eqToHom (hobj P).symm ≫
      G.upgrade.shiftHom P.shift Q.shift ⟨P.obj, 0⟩ ⟨Q.obj, 0⟩ f ≫ eqToHom (hobj Q) := by
    have key : ∀ {P Q : CategoryTheory.FormalShift C} (h : P = Q),
        (eqToHom h : P ⟶ Q) = (eqToHom (congrArg CategoryTheory.FormalShift.obj h) :
          P.obj ⟶ Q.obj) := by
      rintro P _ rfl
      rfl
    rw [key, key]
    exact ((Category.id_comp (obj := C) _).trans (Category.comp_id (obj := C) f)).symm
  conv_lhs => rw [hf]
  rw [K.map_comp, K.map_comp, hK.map_shiftHom, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

/-- The extension of a functor `F` that preserves degrees preserves degrees: a morphism of degree
`d` of the upgrade goes to one of degree `d`. -/
theorem extend_map_mem_homDeg (G : HomGrading C) (H : GradedShiftCategory D) (F : C ⥤ D)
    (hF : ∀ {X Y : C} {f : X ⟶ Y} {d : ℤ}, f ∈ G.homDeg X Y d → F.map f ∈ H.homDeg _ _ d)
    {P Q : CategoryTheory.FormalShift C} {f : P ⟶ Q} {d : ℤ} (hf : f ∈ G.upgrade.homDeg P Q d) :
    (extend H F).map f ∈ H.homDeg _ _ d := by
  have h := (H.shiftHom_mem_iff P.shift Q.shift (F.map f)
    (d - HomGrading.shiftedDegree 0 P.shift Q.shift)).2 (hF hf)
  have hd : HomGrading.shiftedDegree (d - HomGrading.shiftedDegree 0 P.shift Q.shift) P.shift
      Q.shift = d := by
    simp only [HomGrading.shiftedDegree]
    ring
  rwa [hd] at h

/-- An extension to the upgrade, commuting with the grading shifts, of a functor that preserves
degrees preserves degrees. -/
theorem mem_homDeg_of_extension (G : HomGrading C) (H : GradedShiftCategory D) (F : C ⥤ D)
    (hF : ∀ {X Y : C} {f : X ⟶ Y} {d : ℤ}, f ∈ G.homDeg X Y d → F.map f ∈ H.homDeg _ _ d)
    {K : CategoryTheory.FormalShift C ⥤ D} (hK : IsShiftFunctor G.upgrade H K)
    (hKF : unshifted ⋙ K = F) {P Q : CategoryTheory.FormalShift C} {f : P ⟶ Q} {d : ℤ}
    (hf : f ∈ G.upgrade.homDeg P Q d) : K.map f ∈ H.homDeg _ _ d := by
  obtain rfl : K = extend H F := (existsUnique_extension G H F).unique ⟨hK, hKF⟩
    ⟨isShiftFunctor_extend G H F, unshifted_comp_extend H F⟩
  exact extend_map_mem_homDeg G H F hF hf

end Checks.FormalShift
