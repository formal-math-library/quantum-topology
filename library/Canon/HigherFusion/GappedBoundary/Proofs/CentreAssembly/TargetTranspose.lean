/-
Transposition of 2-morphisms into an endomorphism of the target, read in a monoidal category.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.BoundaryTriple
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.ArrowSplitting

/-!
# Transposes read in the endomorphisms of a 1-morphism

At a triple around `f : a ⟶ b` with composite `p` of its last two arrows, the arrows from `p` to
an endomorphism `o` of `b` are whiskered by `f` and composed with a fixed arrow into the triple.
Read in a category of endomorphisms of `f`, they give a functor out of the 1-morphisms from `p` to
`o` in the homotopy bicategory of the endomorphisms of `b`.

* `HigherFusion.BoundaryTriple.transpose`, `HigherFusion.BoundaryTriple.transposeReading`.
* `HigherFusion.BoundaryTriple.nonempty_precomp_transposeReading`: after precomposition it is
  whiskering by `f`.
-/

universe v' w'

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading BraidedDualizability.ThreeCells
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Precomposition

section Bicategory

universe w₁ v₁ u₁ v u

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {s m t : K} {A C E : Type u} [Category.{v} A]
  [Category.{v} C] [Category.{v} E]

/-- Precomposition read through functors that carry it to `H`. -/
theorem nonempty_precomp_of_natural (F : A ⥤ (m ⟶ t)) [F.IsEquivalence] (G : C ⥤ (s ⟶ t))
    (H : A ⥤ C) (x : s ⟶ m) (app : ∀ k, G.obj (H.obj k) ≅ x ≫ F.obj k)
    (nat : ∀ {k k'} (f : k ⟶ k'), G.map (H.map f) ≫ (app k').hom =
      (app k).hom ≫ x ◁ F.map f) :
    Nonempty (Bicategory.precomp t x ≅ F.inv ⋙ H ⋙ G) := by
  let J : H ⋙ G ≅ F ⋙ Bicategory.precomp t x := NatIso.ofComponents app fun f => nat f
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ J.symm⟩

/-- Whiskering the image of an identity does nothing. -/
theorem comp_whiskerRight_map_id (P : E ⥤ (s ⟶ m)) (e : E) {q : m ⟶ t} {y z : s ⟶ t}
    (a : y ⟶ P.obj e ≫ q) (b : P.obj e ≫ q ⟶ z) : a ≫ P.map (𝟙 e) ▷ q ≫ b = a ≫ b := by
  simp

end Bicategory

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {p o o' : Y.Obj}

/-- Precomposition in the homotopy bicategory is composition with a fixed arrow first. -/
theorem nonempty_precomp_markedHom (e : hoCat (Y.homSpace p o)) :
    Nonempty (Bicategory.precomp (markedObj hY o') ((markedHom hY p o).obj e) ≅
      (markedHom hY o o').inv ⋙ compLeft hY o' e ⋙ markedHom hY p o') :=
  nonempty_precomp_of_natural (markedHom hY o o') (markedHom hY p o') (compLeft hY o' e)
    ((markedHom hY p o).obj e) (fun k => markedCompIsoApp hY e k) fun f =>
      (markedCompIso_natural hY (𝟙 e) f).trans
        (comp_whiskerRight_map_id (markedHom hY p o) e _ _)

end Precomposition

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {hX : IsCompleteNFoldSegal X} {a b : X.Obj}
  {f : (X.homSpace a b).Obj} (D : BoundaryTriple hX f) {o : (X.homSpace b b).Obj}
  (σx : (arrowSpan hX a b b).Point f o f) (L : hoCat ((X.homSpace a b).homSpace f D.r))

namespace BoundaryTriple

/-- Whiskering by `f`, then a fixed arrow into the triple: the transposes. -/
abbrev transpose :
    hoCat ((X.homSpace b b).homSpace D.p o) ⥤ hoCat ((X.homSpace a b).homSpace f f) :=
  D.whisker σx ⋙ compLeft (isCompleteNFoldSegal_homSpace hX a b) f L

variable {Φ : Type w'} [Category.{v'} Φ] (R : hoCat ((X.homSpace a b).homSpace f f) ⥤ Φ)

/-- The transposes of the 1-morphisms of the homotopy bicategory, read by `R`. -/
abbrev transposeReading :
    (markedObj (isCompleteNFoldSegal_homSpace hX b b) D.p ⟶
      markedObj (isCompleteNFoldSegal_homSpace hX b b) o) ⥤ Φ :=
  (markedHom (isCompleteNFoldSegal_homSpace hX b b) D.p o).inv ⋙ D.transpose σx L ⋙ R

/-- **Transposes after precomposition.** When the transpose of `e` is an identity, precomposition
with `e` followed by transposition is whiskering by `f`. -/
theorem nonempty_precomp_transposeReading (e : hoCat ((X.homSpace b b).homSpace D.p o))
    (he : Nonempty ((D.transpose σx L).obj e ≅ hoCat.mk ((X.homSpace a b).idHom f))) :
    Nonempty (Bicategory.precomp (markedObj (isCompleteNFoldSegal_homSpace hX b b) o)
        ((markedHom (isCompleteNFoldSegal_homSpace hX b b) D.p o).obj e) ⋙
          D.transposeReading σx L R ≅
      (markedHom (isCompleteNFoldSegal_homSpace hX b b) o o).inv ⋙
        (arrowSpan hX a b b).whiskerFst σx σx (hoCat.mk ((X.homSpace a b).idHom f)) ⋙ R) := by
  have hY := isCompleteNFoldSegal_homSpace hX b b
  have hA := isCompleteNFoldSegal_homSpace hX a b
  obtain ⟨i⟩ := he
  obtain ⟨J⟩ := nonempty_precomp_markedHom hY (o' := o) e
  obtain ⟨u⟩ := nonempty_compFunctor_rightUnit hA (a := D.f₁) (b := f)
  obtain ⟨I⟩ := (arrowSpan hX a b b).nonempty_whiskerFst_compLeft hA D.τ₂ σx σx (u.app D.k₁) e
  obtain ⟨c⟩ := nonempty_compLeft_comp hA (d := f) L (((arrowSpan hX a b b).comp D.τ₂ σx).obj
    (D.k₁, e))
  obtain ⟨v⟩ := nonempty_compFunctor_leftUnit hA (a := f) (b := f)
  let H := markedHom hY D.p o
  let G := (arrowSpan hX a b b).whiskerFst σx σx (hoCat.mk ((X.homSpace a b).idHom f))
  let K : compLeft hA f ((compFunctor hA f D.r f).obj
      (L, ((arrowSpan hX a b b).comp D.τ₂ σx).obj (D.k₁, e))) ≅ 𝟭 _ :=
    Functor.isoWhiskerRight (NatIso.ofComponents (fun z => i.prod (Iso.refl z)) fun {z z'} φ =>
      Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) _ ≪≫ v
  let M : compLeft hY o e ⋙ D.transpose σx L ≅ G :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight I.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G (c ≪≫ K) ≪≫ Functor.rightUnitor G
  exact ⟨Functor.isoWhiskerRight J _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight H.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight M R)⟩

end BoundaryTriple

end HigherFusion

end
