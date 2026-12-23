/-
A product at two strips which is the tensor product in given objects.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ReadingStripCells
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripMultiplication
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedReading

/-!
# The product at strips in given objects

A multiplication at two strips is a given one in given objects at one and two planes, when
isomorphisms with the coordinates carry one to the other.  The readings of a map on surfaces
without marks and of the map on marked surfaces it comes from give the same tensor product there.

* `StripMultiplication.IsProductOf`: the product is a given one in given objects.
* `arr_unmarkedFamilies`: a morphism of families without marks reads as its image.
* `comp_totalCast_heq`, `tensorIn_heq`: equal readings give the same objects and tensor product.
-/

universe w v u uA vA

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve PrTensor
  PrTensor.PrOp.Fam FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor PlaneCoordinates

section Product

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A}

/-- In the objects `I` at one plane and `J` at two, the product at strips is `μ`. -/
def StripMultiplication.IsProductOf (T : StripMultiplication K)
    {J : (Fin 2 → A) ⥤ F.obj (K.planesObj 2)} {I : A ⥤ F.obj (K.planesObj 1)}
    (μ : J ⋙ F.app (X := K.planesObj 2) (Y := K.planesObj 1) mulMap.toHom ≅ tensorAt 0 1 ⋙ I)
    (η : K.one ≅ I) : Prop :=
  ∃ η₂ : K.mult 2 ≅ J, ∀ x, T.mul.hom.app x =
    (F.app (X := K.planesObj 2) (Y := K.planesObj 1) mulMap.toHom).map (η₂.hom.app x) ≫
      μ.hom.app x ≫ η.inv.app ((tensorAt (0 : Fin 2) 1).obj x)

end Product

section Reading

variable {k : Type w} [CommRing k]

/-- A morphism of families without marks reads as its image. -/
theorem arr_unmarkedFamilies (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)
    {X Y : {_X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) // True}} (f : X.1 ⟶ Y.1) :
    (⟨_, _, readHom (familiesData (Mkd2Op.unmarked ≫ 𝔾)) f⟩ : Arr k) =
      ⟨_, _, readHom (markedData 𝔾) (X := ⟨unmarkedFamilies.obj X.1, trivial⟩)
        (Y := ⟨unmarkedFamilies.obj Y.1, trivial⟩) (unmarkedFamilies.map f)⟩ := by
  refine (congrArg (fun D => (⟨readObj D X, readObj D Y, readHom D f⟩ : Arr k)) (CellMap.ofHom_comp 𝔾
    ((familyPart IsFamily.{w}).ι ≫ Mkd2Op.unmarked))).trans ?_
  exact congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k))
    (tri_comap_partTriangle (P := fullPart IsFamily.{w}) (P₂ := coveringPart.{w})
      (CellMap.ofHom 𝔾) ((familyPart IsFamily.{w}).ι ≫ Mkd2Op.unmarked) unmarkedFamilies
      continuous_unmarkedFamilies_map (fun _ _ => trivial) app_unmarked_partTriangle f (𝟙 Y.1)
      ((Path.refl f).cast rfl (Category.comp_id f))
      ((Path.refl (unmarkedFamilies.map f)).cast rfl
        ((unmarkedFamilies.map_comp _ _).symm.trans
          (congrArg unmarkedFamilies.map (Category.comp_id f))))
      rfl rfl fun _ => rfl)

/-- Objects placed in equal readings agree. -/
theorem comp_totalCast_heq {C : Type*} [Category C] {X Y X₀ : PrOp.Fam.{w} k} (eX : X = X₀)
    (eY : Y = X₀) (G : C ⥤ X₀.total) : G ⋙ totalCast eX.symm ≍ G ⋙ totalCast eY.symm := by
  subst eX eY
  rfl

variable {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]

/-- Equal readings of the tensor product give the same comparison. -/
theorem tensorIn_heq {X₁ X₂ Y₁ Y₂ : PrOp.Fam.{w} k} {m : X₂ ⟶ X₁} {n : Y₂ ⟶ Y₁}
    {hA hA' : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
    (hm : (⟨X₂, X₁, m⟩ : Arr k) = ⟨pair A A, single A, tensorHom A hA⟩)
    (hn : (⟨Y₂, Y₁, n⟩ : Arr k) = ⟨pair A A, single A, tensorHom A hA'⟩)
    (e₂ : X₂ = pair A A) (e₁ : X₁ = single A) (f₂ : Y₂ = pair A A) (f₁ : Y₁ = single A) :
    tensorIn hm e₂ e₁ ≍ tensorIn hn f₂ f₁ := by
  subst e₂ e₁ f₂ f₁
  obtain rfl : m = n := by simpa using hm.trans hn.symm
  rfl

end Reading

end FactorizationHomology.Bridge

end
