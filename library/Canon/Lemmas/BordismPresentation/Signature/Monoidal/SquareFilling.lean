/-
The diffeomorphisms of squares are fillable.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.CompanionFilling
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.RegroupFilling
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SquareDiffeo

/-!
# Squares of fillable maps

A companion is a product, so pushing it into the collar of a 1-morphism is fillable over the
diffeomorphism of the bounding surfaces.  Hence the square of a fillable map over two
diffeomorphisms of objects has structural 2-morphisms of weight zero in both directions.

## Main results

* `GluingData.isFillable_outUnitDiffeo`, `GluingData.isFillable_inUnitDiffeo`.
* `GluingData.extendsOverBounding_cellDiffeo`, `GluingData.isOverMap_of_isFillable`.
-/

open scoped Manifold ContDiff
open Set Function
open Oriented (CobBicat)
open Oriented.CobBicat (companionDiffeo IsCellMap squareDiffeo squareDiffeo_apply)

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A A' B B' : Obj}

/-- A product over the cylinder read through a diffeomorphism, in the chart of the cylinder. -/
theorem exists_chart_ofDiffeo {u : A.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ B.manifold.carrier}
    {hu : A.manifold.orientation.Preserves B.manifold.orientation u}
    {d : HomOver A B (BordismB.ofDiffeo u hu)} {Φ : A.bounding.carrier → B.bounding.carrier}
    (hd : d.toHom.IsProductOver Φ) :
    ∃ e : Icc (0 : ℝ) 1 × A.bounding.carrier ≃ₜ d.bounding.carrier,
      (∀ p, e (0, p) = d.toHom.boundaryIncl (d.inclIn p)) ∧
      (∀ p, e (1, p) = d.toHom.boundaryIncl (d.inclOut (Φ p))) ∧
      ∀ v y, e (v, A.bounding.outEnd y) =
        d.toHom.boundaryIncl (d.inclBordism ((cylinderDiffeomorph A.manifold).symm (v, y))) := by
  obtain ⟨φ, c, e, hc, -, e0, e1, eS⟩ := hd
  obtain ⟨rfl, rfl⟩ := hc.unique (isProduct_ofDiffeoChart u hu)
  exact ⟨e, e0, e1, eS⟩

namespace GluingData

variable (G : GluingData) (T : CompanionData G.operations)

/-- A companion at the target pushed into the outgoing collar is fillable. -/
theorem isFillable_outUnitDiffeo (ψ : TightMap B B') (f : CSig.Hom A B) :
    IsFillable (G.compData f (T.data ψ).toHom).toHom f id ψ.bound.symm
      (outUnitDiffeo (X := CobBicat.of A.manifold) (Y := CobBicat.of B.manifold)
        (Y' := CobBicat.of B'.manifold) ψ.under f.bordism) := by
  obtain ⟨e, e0, e1, eS⟩ := exists_chart_ofDiffeo (T.isProductOver_data ψ)
  obtain ⟨φ, c, e', hc, -, e0', e1', eS'⟩ := G.isProductOver_idData B
  obtain ⟨rfl, rfl⟩ := hc.unique (isProduct_cylinderChart B.manifold)
  have hp : IsFillable (T.data ψ).toHom (G.idData B).toHom id ψ.bound.symm id :=
    IsFillable.product e e' e0 e1 eS e0' e1' eS' (cylinderDiffeomorph B.manifold).symm.surjective
      ψ.bound.surjective (Homeomorph.refl _) (φ := id) (fun _ => rfl) ψ.bound.symm_apply_apply
      fun _ _ => rfl
  exact (IsFillable.glue (G.isCollaredGluing f (T.data ψ).toHom).isGluing
    (G.isCollaredGluing f (G.idData B).toHom).isGluing (IsFillable.refl f) hp surjective_id
    (m := id) (fun _ => rfl) fun _ => rfl).comp
      (isFillable_id_iff.2 (G.extendsOverBounding_rightUnit f))

/-- A companion at the source pushed into the incoming collar is fillable. -/
theorem isFillable_inUnitDiffeo (φ : TightMap A A') (g : CSig.Hom A' B) :
    IsFillable (G.compData (T.data φ).toHom g).toHom g φ.bound id
      (inUnitDiffeo (X := CobBicat.of A.manifold) (X' := CobBicat.of A'.manifold)
        (Y' := CobBicat.of B.manifold) φ.under g.bordism) := by
  obtain ⟨e, e0, e1, eS⟩ := exists_chart_ofDiffeo (T.isProductOver_data φ)
  obtain ⟨φ', c, e', hc, -, e0', e1', eS'⟩ := G.isProductOver_idData A'
  obtain ⟨rfl, rfl⟩ := hc.unique (isProduct_cylinderChart A'.manifold)
  have hp : IsFillable (T.data φ).toHom (G.idData A').toHom φ.bound id
      (companionDiffeo (X := CobBicat.of A.manifold) (Y := CobBicat.of A'.manifold) φ.under) :=
    IsFillable.product e e' e0 e1 eS e0' e1' eS' (cylinderDiffeomorph A.manifold).symm.surjective
      φ.bound.surjective φ.bound.toHomeomorph (φ := φ.under.1) φ.bound_outEnd (fun _ => rfl)
      fun _ _ => rfl
  exact (IsFillable.glue (G.isCollaredGluing (T.data φ).toHom g).isGluing
    (G.isCollaredGluing (G.idData A').toHom g).isGluing hp (IsFillable.refl g) surjective_id
    (glueDiffeo_glueL (companionDiffeo (X := CobBicat.of A.manifold) (Y := CobBicat.of A'.manifold)
      φ.under) (CollarDiffeo.refl g.bordism))
    (glueDiffeo_glueR (companionDiffeo (X := CobBicat.of A.manifold) (Y := CobBicat.of A'.manifold)
      φ.under) (CollarDiffeo.refl g.bordism))).comp
    (isFillable_id_iff.2 (G.extendsOverBounding_leftUnit g))

/-- The diffeomorphism of the square of a fillable map extends over the bounding
3-manifolds. -/
theorem extendsOverBounding_cellDiffeo {hO : OperationLaws G.operations} {a b a' b' : SigCat hO}
    {f : a ⟶ b} {g : a' ⟶ b'} (φ : TightMap a.as a'.as) (ψ : TightMap b.as b'.as)
    {p : (baseHom f).carrier → (baseHom g).carrier}
    (h : IsCellMap (baseTight φ) (baseTight ψ) p)
    (hp : IsFillable (A := a.as) (B := b.as) (A' := a'.as) (B' := b'.as) f g φ.bound ψ.bound p) :
    ExtendsOverBounding (f := (G.compData f (T.data ψ).toHom).toHom)
      (g := (G.compData (T.data φ).toHom g).toHom) (cellDiffeo h) := by
  let q := inUnitDiffeo (X := base a) (X' := base a') (Y' := base b') (baseTight φ) (baseHom g)
  have hout := G.isFillable_outUnitDiffeo T ψ f
  have hin := (G.isFillable_inUnitDiffeo T φ g).of_rightInverse (Φ' := φ.bound.symm) (Ψ' := id)
    (ψ' := q.symm.toDiffeomorph) φ.bound.apply_symm_apply (fun _ => rfl)
    q.toDiffeomorph.apply_symm_apply
  refine isFillable_id_iff.1 ?_
  have hall := (hout.comp hp).comp hin
  have hΦ : φ.bound.symm ∘ φ.bound ∘ id = id := funext φ.bound.symm_apply_apply
  have hΨ : id ∘ ψ.bound ∘ ψ.bound.symm = id := funext ψ.bound.apply_symm_apply
  have hq : q.symm.toDiffeomorph ∘ p ∘
      ⇑(outUnitDiffeo (baseTight ψ) (baseHom f)).toDiffeomorph =
      ⇑(cellDiffeo h).toDiffeomorph :=
    funext fun x => congrArg q.symm.toDiffeomorph (squareDiffeo_apply h _).symm
  rw [hΦ, hΨ] at hall
  exact hq ▸ hall

/-- **The square of a fillable map over two diffeomorphisms of objects is structural.** -/
theorem isOverMap_of_isFillable {hO : OperationLaws G.operations} {a b a' b' : SigCat hO}
    {f : a ⟶ b} {g : a' ⟶ b'} (φ : TightMap a.as a'.as) (ψ : TightMap b.as b'.as)
    {p : (baseHom f).carrier → (baseHom g).carrier}
    (h : IsCellMap (baseTight φ) (baseTight ψ) p)
    (hp : IsFillable (A := a.as) (B := b.as) (A' := a'.as) (B' := b'.as) f g φ.bound ψ.bound p) :
    IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) φ ψ p := by
  have hext := G.extendsOverBounding_cellDiffeo T φ ψ h hp
  have e := cell_hom_eq_ofDiffeo h
  have e' := CobBicat.inv_eq_ofDiffeo (X := base a) (Y := base b')
    (CobBicat.cell (baseTight φ) (baseTight ψ) (squareDiffeo h)) (cellDiffeo h) e
  refine ⟨h, ?_, ?_⟩
  · show IsStructuralCell (G.operations.lift _ _ _)
    rw [show ((CobBicat.companions 1).cell (baseTight φ) (baseTight ψ) p h).hom = _ from e]
    exact G.isStructuralCell_cyl hext
  · show IsStructuralCell (G.operations.lift _ _ _)
    rw [show ((CobBicat.companions 1).cell (baseTight φ) (baseTight ψ) p h).inv = _ from e']
    exact G.isStructuralCell_cyl hext.symm

end GluingData

end BordismPresentation.Signature

end
