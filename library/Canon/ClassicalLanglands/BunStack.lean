import Canon.ClassicalLanglands.TorsorMap
import Canon.DerivedGeometry.ClassicalStack
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The stack of bundles on algebras

For a scheme `X` and a group scheme `G` over `Spec k`, a point over a `k`-algebra `R` of the stack
of bundles is a `G`-torsor on `X_R`.  This is the category of families of torsors restricted to
affine test schemes, in the form in which half-twisted crystals on it are taken.

## Main definitions

* `ClassicalLanglands.BunPoint`: the category of torsors on the `X_R`.
* `ClassicalLanglands.bunStack`: the stack of bundles as a prestack in groupoids on algebras.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} (X G : Over (Spec k)) [GrpObj G]

/-- An `R`-point of the stack of `G`-bundles on `X`: a torsor on `X_R`.

See more: gaitsgory-outline-gl2 p.34
Convention: torsors are fppf torsors that are schemes. -/
structure BunPoint : Type (u + 1) where
  /-- The algebra over which the bundle is defined. -/
  algebra : CommAlgCat.{u} k
  /-- The bundle. -/
  torsor : SchemeTorsor G (X ⊗ (algSpec k).obj (op algebra))

namespace BunPoint

variable {X G}

/-- A morphism of points over a map of algebras `R ⟶ S`: a cartesian map of the torsors. -/
structure Hom (A C : BunPoint X G) where
  /-- The map of algebras. -/
  map : A.algebra ⟶ C.algebra
  /-- The map of torsors over it. -/
  torsor : SchemeTorsor.MapOver (X ◁ (algSpec k).map map.op) C.torsor A.torsor

/-- A morphism is determined by its two maps. -/
theorem Hom.ext {A C : BunPoint X G} {m n : Hom A C} (h : m.map = n.map)
    (ht : m.torsor.hom = n.torsor.hom) : m = n := by
  obtain ⟨f, T⟩ := m
  obtain ⟨f', T'⟩ := n
  obtain rfl : f = f' := h
  obtain rfl : T = T' := SchemeTorsor.MapOver.ext ht
  rfl

instance category : Category.{u} (BunPoint X G) where
  Hom := Hom
  id A := { map := 𝟙 A.algebra, torsor := .idMap A.torsor (by simp) }
  comp m n := { map := m.map ≫ n.map, torsor := n.torsor.compOver m.torsor (by simp) }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

variable (X G) in
/-- The algebra under a point. -/
def toAlgebra : BunPoint X G ⥤ CommAlgCat.{u} k where
  obj A := A.algebra
  map m := m.map
  map_id _ := rfl
  map_comp _ _ := rfl

theorem exists_lift (A : BunPoint X G) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    ∃ (C : BunPoint X G) (m : A ⟶ C), (toAlgebra X G).IsHomLift f m :=
  let m : A ⟶ ⟨R, A.torsor.pullback (X ◁ (algSpec k).map f.op)⟩ :=
    { map := f, torsor := .ofPullback _ _ }
  ⟨_, m, IsHomLift.map (toAlgebra X G) m⟩

theorem isStronglyCocartesian {A C : BunPoint X G} (m : A ⟶ C) :
    (toAlgebra X G).IsStronglyCocartesian ((toAlgebra X G).map m) m :=
  DerivedGeometry.ClassicalPrestack.isStronglyCocartesian_of_unique _ m
    fun {D} (g : C.algebra ⟶ D.algebra) n h => by
    replace h : n.map = m.map ≫ g := h
    have hw : (X ◁ (algSpec k).map g.op) ≫ X ◁ (algSpec k).map m.map.op =
        X ◁ (algSpec k).map n.map.op := by simp [h]
    refine ⟨⟨g, m.torsor.lift n.torsor _ hw⟩, ⟨rfl,
      Hom.ext h.symm (SchemeTorsor.MapOver.lift_hom_fst m.torsor n.torsor _ hw)⟩, ?_⟩
    rintro χ ⟨hχ, hc⟩
    replace hχ : χ.map = g := hχ
    refine Hom.ext hχ (m.torsor.isPullback.hom_ext ?_ ?_)
    · exact (congrArg (fun z => z.torsor.hom) hc).trans
        (SchemeTorsor.MapOver.lift_hom_fst m.torsor n.torsor _ hw).symm
    · rw [χ.torsor.isPullback.w, (m.torsor.lift n.torsor _ hw).isPullback.w, hχ]

end BunPoint

/-- The stack `Bun_G` of `G`-bundles on `X`, on algebras.

See more: gaitsgory-outline-gl2 p.34
Convention: torsors are fppf torsors that are schemes; stated for any scheme `X` over `k` and any group scheme `G`. -/
def bunStack : DerivedGeometry.ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (BunPoint.toAlgebra X G)
  exists_lift A _ f := BunPoint.exists_lift A f
  isStronglyCocartesian m := BunPoint.isStronglyCocartesian m

end ClassicalLanglands
