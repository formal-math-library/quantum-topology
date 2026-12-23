import Canon.AlgebraicGeometry.Perverse.Semismall.Classical
import Canon.AlgebraicGeometry.Stack.Artin
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The simplicial space of complex points of an algebraic stack

For an algebraic stack `[U/R]` over the complex numbers the complex points of `U` are the objects,
and the complex points of `R` the arrows, of a groupoid. Its nerve is a simplicial space for the
analytic topology: the `n`-simplices are the chains of `n` composable arrows.

## Main definitions

* `ComplementaryLemmas.ArtinStack.atlas 𝒳`, `ComplementaryLemmas.ArtinStack.arrows 𝒳`: the schemes `U` and `R`.
* `ComplementaryLemmas.ComplexStackPoint 𝒳`: the category of complex points of a presentation.
* `ComplementaryLemmas.ComplexStackPoint.nerveSpace 𝒳`: its nerve, as a simplicial space.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas

namespace ArtinStack

variable {k : Type u} [Field k] (𝒳 : ArtinStack (Spec (.of k)))

/-- The atlas `U` of an algebraic stack `[U/R]` over a field, as a scheme over this field. -/
abbrev atlas : Over (Spec (.of k)) := Over.mk 𝒳.toBase

/-- The scheme of arrows `R` of an algebraic stack `[U/R]` over a field. -/
abbrev arrows : Over (Spec (.of k)) := Over.mk (𝒳.src ≫ 𝒳.toBase)

/-- The source map `R ⟶ U`. -/
abbrev source : arrows 𝒳 ⟶ atlas 𝒳 := Over.homMk 𝒳.src

/-- The target map `R ⟶ U`. -/
abbrev target : arrows 𝒳 ⟶ atlas 𝒳 := Over.homMk 𝒳.tgt 𝒳.src_toBase.symm

/-- The map `U ⟶ R` to the identity arrows. -/
abbrev identity : atlas 𝒳 ⟶ arrows 𝒳 :=
  Over.homMk 𝒳.unit (by simp only [Over.mk_hom, reassoc_of% 𝒳.unit_src])

end ArtinStack

/-- A complex point of the atlas `U` of an algebraic stack `[U/R]`. -/
structure ComplexStackPoint (𝒳 : ArtinStack (Spec (.of ℂ))) where
  /-- The point of the atlas. -/
  point : Scheme.ComplexPoints (R := ℂ) 𝒳.obj 𝒳.toBase

namespace ComplexStackPoint

variable {𝒳 : ArtinStack (Spec (.of ℂ))}

/-- An arrow between complex points of the atlas: a complex point of `R` with this source and this
target. -/
@[ext]
structure Hom (x y : ComplexStackPoint 𝒳) where
  /-- The point of the scheme of arrows. -/
  arrow : Scheme.ComplexPoints (R := ℂ) 𝒳.arr (𝒳.src ≫ 𝒳.toBase)
  source : arrow.1 ≫ 𝒳.src = x.point.1
  target : arrow.1 ≫ 𝒳.tgt = y.point.1

/-- The composite of two arrows, by the composition of the presentation. -/
def Hom.comp {x y z : ComplexStackPoint 𝒳} (f : Hom x y) (g : Hom y z) : Hom x z where
  arrow := ⟨pullback.lift g.arrow.1 f.arrow.1 (g.source.trans f.target.symm) ≫ 𝒳.comp, by
    rw [Category.assoc, reassoc_of% 𝒳.comp_src, pullback.lift_snd_assoc, f.arrow.2]⟩
  source := by rw [Category.assoc, 𝒳.comp_src, pullback.lift_snd_assoc, f.source]
  target := by rw [Category.assoc, 𝒳.comp_tgt, pullback.lift_fst_assoc, g.target]

/-- The complex points of a presentation of an algebraic stack form a category. -/
instance : SmallCategory (ComplexStackPoint 𝒳) where
  Hom := Hom
  id x := ⟨⟨x.point.1 ≫ 𝒳.unit, by rw [Category.assoc, reassoc_of% 𝒳.unit_src, x.point.2]⟩,
    by rw [Category.assoc, 𝒳.unit_src, Category.comp_id],
    by rw [Category.assoc, 𝒳.unit_tgt, Category.comp_id]⟩
  comp := Hom.comp
  id_comp {x y} f := Hom.ext (Subtype.ext (by
    refine Eq.trans ?_ ((congrArg (f.arrow.1 ≫ ·) 𝒳.comp_unit).trans (Category.comp_id _))
    change pullback.lift _ _ _ ≫ _ = _
    rw [← Category.assoc f.arrow.1]
    congr 1
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.assoc, Category.comp_id]
    · simp only [pullback.lift_snd, Category.assoc, reassoc_of% f.source]))
  comp_id {x y} f := Hom.ext (Subtype.ext (by
    refine Eq.trans ?_ ((congrArg (f.arrow.1 ≫ ·) 𝒳.unit_comp).trans (Category.comp_id _))
    change pullback.lift _ _ _ ≫ _ = _
    rw [← Category.assoc f.arrow.1]
    congr 1
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.assoc, reassoc_of% f.target]
    · simp only [pullback.lift_snd, Category.assoc, Category.comp_id]))
  assoc {x y z t} f g h := Hom.ext (Subtype.ext (by
    have e := congrArg (pullback.lift (pullback.lift h.arrow.1 g.arrow.1
      (h.source.trans g.target.symm)) f.arrow.1
        (by rw [pullback.lift_snd_assoc, g.source, f.target]) ≫ ·) 𝒳.assoc
    change pullback.lift _ _ _ ≫ _ = pullback.lift _ _ _ ≫ _
    simp only [← Category.assoc] at e
    refine Eq.trans ?_ (e.symm.trans ?_)
    · congr 1
      apply pullback.hom_ext
      · simp only [pullback.lift_fst, Category.assoc, pullback.lift_fst_assoc]
      · simp only [pullback.lift_snd, Category.assoc]
        change pullback.lift _ _ _ ≫ _ = _
        rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext <;>
          simp only [pullback.lift_fst, pullback.lift_snd, Category.assoc, pullback.lift_fst_assoc]
    · congr 1
      apply pullback.hom_ext
      · simp only [pullback.lift_fst, Category.assoc, pullback.lift_fst_assoc]
        rfl
      · simp only [pullback.lift_snd, Category.assoc]))

/-- The arrow from the `i`-th to the `j`-th vertex of a chain of composable arrows. -/
def chainArrow {n : SimplexCategoryᵒᵖ} (F : (nerve (ComplexStackPoint 𝒳)).obj n)
    (p : {p : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) // p.1 ≤ p.2}) :
    Scheme.ComplexPoints (R := ℂ) 𝒳.arr (𝒳.src ≫ 𝒳.toBase) :=
  Hom.arrow (F.map (homOfLE p.2))

/-- The chains of composable arrows have the topology of a subspace of a product of copies of
`R(ℂ)`. -/
instance (n : SimplexCategoryᵒᵖ) : TopologicalSpace ((nerve (ComplexStackPoint 𝒳)).obj n) :=
  .induced chainArrow inferInstance

theorem continuous_chainArrow {n : SimplexCategoryᵒᵖ}
    (p : {p : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) // p.1 ≤ p.2}) :
    Continuous fun F : (nerve (ComplexStackPoint 𝒳)).obj n => chainArrow F p :=
  (continuous_apply (A := fun _ => Scheme.ComplexPoints (R := ℂ) 𝒳.arr (𝒳.src ≫ 𝒳.toBase)) p).comp
    (continuous_induced_dom (f := chainArrow))

variable (𝒳) in
/-- The simplicial space of complex points of an algebraic stack `[U/R]`: the nerve of the groupoid
of complex points. -/
def nerveSpace : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj n := TopCat.of ((nerve (ComplexStackPoint 𝒳)).obj n)
  map {m n} θ := TopCat.ofHom ⟨(nerve (ComplexStackPoint 𝒳)).map θ, continuous_induced_rng.2
    (continuous_pi fun p => continuous_chainArrow (n := m)
      ⟨(θ.unop.toOrderHom p.1.1, θ.unop.toOrderHom p.1.2), θ.unop.toOrderHom.monotone p.2⟩)⟩

variable (𝒳) in
/-- The map that identifies the complex points of the atlas with the vertices of the nerve. -/
def atlasToNerve :
    TopCat.of (Scheme.ComplexPoints (R := ℂ) (ArtinStack.atlas 𝒳).left (ArtinStack.atlas 𝒳).hom) ⟶
      (nerveSpace 𝒳).obj (op (.mk 0)) :=
  TopCat.ofHom ⟨fun x => ComposableArrows.mk₀ ⟨x⟩, continuous_induced_rng.2
    (continuous_pi fun _ => Scheme.continuous_complexPointsMap (ArtinStack.identity 𝒳).left
      (Over.w (ArtinStack.identity 𝒳)))⟩

end ComplexStackPoint

end ComplementaryLemmas
