import Canon.ClassicalLanglands.AffineFppf
import Canon.Lemmas.CategoryTheory.FiberedCategory.Restriction
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Stack
import Canon.Lemmas.LanglandsStatement.Whittaker.BunCharts

/-!
# Bundles over algebras form a stack for the fppf topology

The prestack of bundles on algebras is the restriction to affine test schemes of the category of
families of bundles, so torsors under an affine group descend along the fppf coverings of algebras.

## Main results

* `ClassicalLanglands.BunPoint.isStackInGroupoids`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry Opposite

namespace AlgebraicGeometry

/-- The spectra of the members of an fppf covering sieve of an algebra generate one. -/
theorem coverPreserving_algSpec (k : CommRingCat.{u}) :
    CoverPreserving (affineFppfTopology k) (Scheme.fppfTopology.over (Spec k)) (algSpec k) := by
  have : (algSpec k).IsContinuous (affineFppfTopology k) (Scheme.fppfTopology.over (Spec k)) := by
    rw [affineFppfTopology, Precoverage.comap_comp, Scheme.fppfTopology,
      over_toGrothendieck_eq_toGrothendieck_comap_forget]
    exact Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ _ le_rfl
  exact .of_isContinuous _ _ _

end AlgebraicGeometry

namespace ClassicalLanglands.BunPoint

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G]

variable (X G) in
/-- Points over algebras as families over their spectra. -/
def toBun : (BunPoint X G)ᵒᵖ ⥤ Bun X G where
  obj A := A.unop.family
  map m := familyMap m.unop
  map_id A := by
    refine Bun.Hom.ext' ?_ ?_
    · change (algSpec k).map (𝟙 A.unop.algebra).op = 𝟙 _
      rw [op_id, CategoryTheory.Functor.map_id]
    · change (𝟙 A.unop : A.unop ⟶ A.unop).torsor.hom = 𝟙 A.unop.torsor.tot
      rfl
  map_comp {A C D} m n := by
    refine Bun.Hom.ext' ?_ ?_
    · change (algSpec k).map (n.unop.map ≫ m.unop.map).op = _
      rw [op_comp, CategoryTheory.Functor.map_comp]
      rfl
    · change (n.unop ≫ m.unop).torsor.hom = m.unop.torsor.hom ≫ n.unop.torsor.hom
      rfl

instance : (toBun X G).Full where
  map_surjective f := by
    obtain ⟨m, hm⟩ := exists_familyMap_eq f
    exact ⟨m.op, hm⟩

instance : (toBun X G).Faithful where
  map_injective {A C _ _} h := Quiver.Hom.unop_inj (Hom.ext
    (Quiver.Hom.op_inj ((algSpec k).map_injective (congrArg Bun.Hom.base h)))
    (congrArg (fun φ : A.unop.family ⟶ C.unop.family ↦ φ.map.hom) h))

/-- **Bundles under an affine group over algebras form a stack for the fppf topology.** -/
theorem isStackInGroupoids [IsAffineHom G.hom] :
    (toAlgebra X G).op.IsStackInGroupoids (affineFppfTopology k) := by
  let δ (A : (BunPoint X G)ᵒᵖ) :
      Bun.toBase.obj ((toBun X G).obj A) ≅ (algSpec k).obj ((toAlgebra X G).op.obj A) :=
    Iso.refl ((algSpec k).obj (op A.unop.algebra))
  have hδ : ∀ {A C : (BunPoint X G)ᵒᵖ} (f : A ⟶ C), Bun.toBase.map ((toBun X G).map f) ≫ (δ C).hom =
      (δ A).hom ≫ (algSpec k).map ((toAlgebra X G).op.map f) := fun {A C} f ↦ by
    change (algSpec k).map f.unop.map.op ≫ 𝟙 _ = 𝟙 _ ≫ (algSpec k).map f.unop.map.op
    rw [Category.comp_id, Category.id_comp]
  have hΦ : ∀ (t : (CommAlgCat.{u} k)ᵒᵖ) (x : Bun X G) (hx : Bun.toBase.obj x = (algSpec k).obj t),
      ∃ (A : (BunPoint X G)ᵒᵖ) (hA : (toAlgebra X G).op.obj A = t) (ε : (toBun X G).obj A ≅ x),
        Bun.toBase.map ε.hom ≫ eqToHom hx = (δ A).hom ≫ (algSpec k).map (eqToHom hA) := by
    rintro t ⟨S, T⟩ hx
    obtain rfl : S = (algSpec k).obj t := hx
    refine ⟨op ⟨t.unop, T⟩, rfl, Iso.refl _, ?_⟩
    change 𝟙 ((algSpec k).obj t) ≫ 𝟙 _ = 𝟙 _ ≫ (algSpec k).map (𝟙 t)
    rw [CategoryTheory.Functor.map_id]
  exact Functor.isStackInGroupoids_of_restriction δ hδ hΦ Bun.gluesHom_fppf Bun.gluesObj_fppf
    (coverPreserving_algSpec k)

end ClassicalLanglands.BunPoint
