import Canon.DerivedGeometry.ClassicalStack
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.RingTheory.RingHom.Etale

/-!
# Maps of points into an open subfunctor

Let `L` be a subfunctor of a functor `X` of algebras such that each point of `X` has a universal
map into `L`, étale on algebras: the inclusion of an open whose preimage in every spectrum is
affine is one.  These universal maps give adjunctions between the categories of points.

## Main definitions and results

* `DerivedGeometry.OpenSubfunctor.HasEtaleLocalisations`: the hypothesis.
* `DerivedGeometry.OpenSubfunctor.Pairs`: maps of points into the subfunctor.
* `DerivedGeometry.OpenSubfunctor.localiseAdjunction`, `OpenSubfunctor.constantAdjunction`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.OpenSubfunctor

variable {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u} (L : Subfunctor X)

/-- Every point has an étale map of algebras into the subfunctor through which all its maps into
the subfunctor factor uniquely. -/
def HasEtaleLocalisations : Prop :=
  ∀ t : X.Elements, ∃ (A : CommAlgCat.{u} k) (f : t.1 ⟶ A), f.hom.toRingHom.Etale ∧
    X.map f t.2 ∈ L.obj A ∧
      ∀ (B : CommAlgCat.{u} k) (g : t.1 ⟶ B), X.map g t.2 ∈ L.obj B → ∃! h, f ≫ h = g

/-- The points of the subfunctor, among the points. -/
abbrev points : L.toFunctor.Elements ⥤ X.Elements :=
  CategoryOfElements.map L.ι

/-- The maps of points into the subfunctor. -/
abbrev Pairs : Type (u + 1) := Comma (𝟭 X.Elements) (points L)

variable {L} (hL : HasEtaleLocalisations L)

/-- The algebra of the universal map into the subfunctor. -/
def localAlgebra (t : X.Elements) : CommAlgCat.{u} k := (hL t).choose

/-- The universal map of algebras. -/
def localisationMap (t : X.Elements) : t.1 ⟶ localAlgebra hL t := (hL t).choose_spec.choose

theorem etale_localisationMap (t : X.Elements) :
    (localisationMap hL t).hom.toRingHom.Etale :=
  (hL t).choose_spec.choose_spec.1

theorem map_localisationMap_mem (t : X.Elements) :
    X.map (localisationMap hL t) t.2 ∈ L.obj (localAlgebra hL t) :=
  (hL t).choose_spec.choose_spec.2.1

theorem existsUnique_factor {t : X.Elements} {B : CommAlgCat.{u} k} (g : t.1 ⟶ B)
    (hg : X.map g t.2 ∈ L.obj B) : ∃! h, localisationMap hL t ≫ h = g :=
  (hL t).choose_spec.choose_spec.2.2 B g hg

/-- The universal map is epi. -/
theorem localisationMap_ext {t : X.Elements} {B : CommAlgCat.{u} k}
    {h h' : localAlgebra hL t ⟶ B}
    (w : localisationMap hL t ≫ h = localisationMap hL t ≫ h') : h = h' := by
  have hg : X.map (localisationMap hL t ≫ h) t.2 ∈ L.obj B := by
    rw [Functor.map_comp_apply]
    exact L.map h (map_localisationMap_mem hL t)
  exact (existsUnique_factor hL _ hg).unique rfl w.symm

/-- The universal image of a point in the subfunctor. -/
def localisation (t : X.Elements) : L.toFunctor.Elements :=
  L.toFunctor.elementsMk (localAlgebra hL t)
    ⟨X.map (localisationMap hL t) t.2, map_localisationMap_mem hL t⟩

/-- A point with its universal map into the subfunctor. -/
def localisePair (t : X.Elements) : Pairs L where
  left := t
  right := localisation hL t
  hom := CategoryOfElements.homMk _ _ (localisationMap hL t) rfl

/-- The value at the point of a map into the subfunctor lies in it. -/
theorem map_mem {t : X.Elements} {s : L.toFunctor.Elements} (g : t ⟶ (points L).obj s) :
    X.map g.1 t.2 ∈ L.obj s.1 :=
  Set.mem_of_eq_of_mem g.2 s.2.2

/-- The map out of the universal image. -/
def desc {t : X.Elements} {s : L.toFunctor.Elements} (g : t ⟶ (points L).obj s) :
    localAlgebra hL t ⟶ s.1 :=
  (existsUnique_factor hL g.1 (map_mem g)).choose

theorem localisationMap_desc {t : X.Elements} {s : L.toFunctor.Elements}
    (g : t ⟶ (points L).obj s) : localisationMap hL t ≫ desc hL g = g.1 :=
  (existsUnique_factor hL g.1 (map_mem g)).choose_spec.1

/-- Maps of pairs out of the universal one are maps out of the point. -/
def localiseEquiv (t : X.Elements) (d : Pairs L) :
    (localisePair hL t ⟶ d) ≃ (t ⟶ (Comma.fst _ _).obj d) where
  toFun φ := φ.left
  invFun φ :=
    { left := φ
      right := CategoryOfElements.homMk _ _ (desc hL (φ ≫ d.hom)) (Subtype.ext (by
        change X.map (desc hL (φ ≫ d.hom)) (X.map (localisationMap hL t) t.2) = _
        rw [← CategoryTheory.Functor.map_comp_apply, localisationMap_desc]
        exact (φ ≫ d.hom).2))
      w := CategoryOfElements.ext _ _ _ (localisationMap_desc hL (φ ≫ d.hom)).symm }
  left_inv φ := by
    refine CommaMorphism.ext rfl (CategoryOfElements.ext _ _ _ (localisationMap_ext hL ?_))
    exact (localisationMap_desc hL _).trans (congrArg Subtype.val φ.w)
  right_inv _ := rfl

/-- The universal maps into the subfunctor, functorially. -/
def localise : X.Elements ⥤ Pairs L :=
  Adjunction.leftAdjointOfEquiv (G := Comma.fst _ _) (localiseEquiv hL) fun _ _ _ _ _ => rfl

/-- The universal maps are left adjoint to the point. -/
def localiseAdjunction : localise hL ⊣ Comma.fst _ _ :=
  Adjunction.adjunctionOfEquivLeft (G := Comma.fst _ _) (localiseEquiv hL) fun _ _ _ _ _ => rfl

/-- The universal maps keep the point. -/
theorem localise_fst : localise hL ⋙ Comma.fst _ _ = 𝟭 X.Elements :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.comp_id f)

variable (L)

/-- A point of the subfunctor with its identity. -/
def constantPair : L.toFunctor.Elements ⥤ Pairs L where
  obj s := { left := (points L).obj s, right := s, hom := 𝟙 _ }
  map f :=
    { left := (points L).map f
      right := f
      w := (Category.comp_id _).trans (Category.id_comp _).symm }

/-- The endpoint is left adjoint to the constant pairs. -/
def constantAdjunction : Comma.snd _ _ ⊣ constantPair L :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun d s =>
        { toFun := fun g =>
            { left := d.hom ≫ (points L).map g
              right := g
              w := Category.comp_id _ }
          invFun := fun φ => φ.right
          left_inv := fun _ => rfl
          right_inv := fun φ => CommaMorphism.ext
            ((φ.w.symm.trans (Category.comp_id _))) rfl } }

end DerivedGeometry.OpenSubfunctor
