/-
The readings of the standard morphisms and triangles of planes in a disk algebra.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProjections
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingTransport
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Split
import Canon.FactorizationHomology.Coefficient

/-!
# The structure cells in the reading of a disk algebra

For the algebra of a braided category, the readings of the families of one, two and three planes
are that category, two copies of it and three copies, the standard morphisms of planes read as
the unit and the tensor product, and the triangles of the standard isotopies are read as the
given homotopies.

## Main results

* `FactorizationHomology.Bridge.tri_compositeSimplex`, `tri_homotopySimplex`: the readings of the
  standard triangles.
* `planesReadObj_one`, `planesReadObj_two`, `planesReadObj_three`: the readings of the families.
* `exists_tri_unitLeft`, `exists_tri_unitRight`, `exists_tri_swap`, `exists_tri_mul`: the
  triangles of the structure cells.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite PrTensor
  PrTensor.PrOp.Fam InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {k : Type w} [CommRing k] {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- The categories read at a family of planes. -/
abbrev planesReadObj (𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k) (n : ℕ) :
    PrOp.Fam.{w} k :=
  readObj (diskData 𝔸) (planesObj isDiskFamily_planes n)

/-- The morphism read at a morphism of families of planes. -/
abbrev planesReadHom (𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k) {m n : ℕ}
    (f : planes.{w + 1} m ⟶ planes n) : planesReadObj 𝔸 m ⟶ planesReadObj 𝔸 n :=
  readHom (diskData 𝔸) (X := planesObj isDiskFamily_planes m)
    (Y := planesObj isDiskFamily_planes n) f

/-- The triangle of the composite of two standard morphisms, read as the given triangle. -/
theorem tri_compositeSimplex {l m n : ℕ} (f : PlanesEmbedding l m) (g : PlanesEmbedding m n)
    {X₀ Y₀ Z₀ : PrOp.Fam.{w} k} {f₀ : X₀ ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀} {h₀ : X₀ ⟶ Z₀}
    {a₀ : h₀ ⟶ f₀ ≫ g₀}
    (hS : 𝔸.app (op ⦋2⦌) (compositeSimplex f g) = PrOp.triangle f₀ g₀ a₀) :
    (diskData 𝔸).tri (partTriangle (X := planesObj isDiskFamily_planes.{w} l)
        (Y := planesObj isDiskFamily_planes m) (Z := planesObj isDiskFamily_planes n)
        f.toHom g.toHom ((Path.refl (f.comp g).toHom).cast rfl
          (PlanesEmbedding.toHom_comp f g).symm)) =
      ⟨X₀, Y₀, Z₀, f₀, g₀, h₀, a₀⟩ := by
  refine CellMap.tri_eq_of_app_triangle 𝔸 _ f₀ g₀ a₀ (Eq.trans ?_ hS)
  refine congrArg (fun z => 𝔸.app (op ⦋2⦌) z) (Subtype.ext ?_)
  exact congrArg (OperadicNerve.triangle f.toHom g.toHom) (Path.ext (funext fun _ => rfl))

/-- The triangle of an isotopy, read as the given homotopy. -/
theorem tri_homotopySimplex {m n : ℕ} (H : I → PlanesEmbedding m n)
    (hindex : ∀ t, (H t).index = (H 1).index)
    (hcont : ∀ i, Continuous fun q : I × EuclideanSpace ℝ (Fin 2) => (H q.1).map i q.2)
    {h e : planes.{w + 1} m ⟶ planes n} (hh : h = (H 1).toHom) (he : e = (H 0).toHom)
    (γ : Path e (h ≫ (PlanesEmbedding.refl n).toHom)) (hγ : ∀ t, γ t = (H t).toHom)
    {X₀ Z₀ : PrOp.Fam.{w} k} {h₀ e₀ : X₀ ⟶ Z₀} {p₀ : e₀ ⟶ h₀}
    (hT : 𝔸.app (op ⦋2⦌) (homotopySimplex H hindex hcont) = PrOp.homotopy p₀) :
    (diskData 𝔸).tri (partTriangle (X := planesObj isDiskFamily_planes.{w} m)
        (Y := planesObj isDiskFamily_planes n) (Z := planesObj isDiskFamily_planes n)
        h (PlanesEmbedding.refl n).toHom γ) =
      ⟨X₀, Z₀, Z₀, h₀, 𝟙 Z₀, e₀, p₀ ≫ eqToHom (Category.comp_id h₀).symm⟩ := by
  subst hh he
  refine CellMap.tri_eq_of_app_triangle 𝔸 _ _ _ _ (Eq.trans ?_ (hT.trans
    (congrArg (fun q => PrOp.triangle h₀ (𝟙 Z₀) q) ?_)))
  · refine congrArg (fun z => 𝔸.app (op ⦋2⦌) z) (Subtype.ext ?_)
    exact congrArg (OperadicNerve.triangle (H 1).toHom (PlanesEmbedding.refl n).toHom)
      (Path.ext (funext hγ))
  · exact (Category.comp_id p₀).symm.trans (congrArg (p₀ ≫ ·) (eqToHom_refl _ rfl).symm)

section Readings

variable (hA : IsDiskAlgebraOf 𝔸 A θ)

include hA

/-- The tensor product is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_tensor :
    IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)) :=
  hA.2.2.2.choose

/-- The tensor product of the algebra, as a morphism of families. -/
abbrev readTensor : pair A A ⟶ single A :=
  tensorHom A (isCocontinuousMultilinear_tensor hA)

/-- The triangle of the unit on the left. -/
theorem exists_tri_unitLeft : ∃ (h : single A ⟶ single A) (a : h ⟶ unitLeftHom A ≫ (readTensor hA))
    (p : 𝟙 (single A) ⟶ h),
    𝔸.app (op ⦋2⦌) unitLeftCell = PrOp.triangle (unitLeftHom A) (readTensor hA) a ∧
      𝔸.app (op ⦋2⦌) leftUnitCell = PrOp.homotopy p ∧
        p ≫ a = Groupoid.inv (leftUnitorCell A (isCocontinuousMultilinear_tensor hA)) := by
  obtain ⟨-, -, tensor, -, -, h, -, -⟩ := hA.2
  exact h

/-- The triangle of the unit on the right. -/
theorem exists_tri_unitRight : ∃ (h : single A ⟶ single A) (a : h ⟶ unitRightHom A ≫ (readTensor hA))
    (p : 𝟙 (single A) ⟶ h),
    𝔸.app (op ⦋2⦌) unitRightCell = PrOp.triangle (unitRightHom A) (readTensor hA) a ∧
      𝔸.app (op ⦋2⦌) rightUnitCell = PrOp.homotopy p ∧
        p ≫ a = Groupoid.inv (rightUnitorCell A (isCocontinuousMultilinear_tensor hA)) := by
  obtain ⟨-, -, tensor, -, -, -, h, -⟩ := hA.2
  exact h

/-- The triangles of the exchange. -/
theorem exists_tri_swap : ∃ (h : pair A A ⟶ single A) (a : h ⟶ Hom.swap A A ≫ (readTensor hA))
    (p : (readTensor hA) ⟶ h),
    𝔸.app (op ⦋2⦌) swapMulCell = PrOp.triangle (Hom.swap A A) (readTensor hA) a ∧
      𝔸.app (op ⦋2⦌) halfTurnCell = PrOp.homotopy p ∧
        p ≫ a = braidingCell A (isCocontinuousMultilinear_tensor hA) := by
  obtain ⟨-, -, tensor, -, -, -, -, h⟩ := hA.2
  exact h

/-- The triangles of associativity. -/
theorem exists_tri_mul : ∃ (h : triple A A A ⟶ single A)
    (a : h ⟶ tensorLeftHom A (isCocontinuousMultilinear_tensor hA) ≫ (readTensor hA))
    (h' : triple A A A ⟶ single A)
    (a' : h' ⟶ tensorRightHom A (isCocontinuousMultilinear_tensor hA) ≫ (readTensor hA)) (p : h ⟶ h'),
    𝔸.app (op ⦋2⦌) mulLeftCell =
        PrOp.triangle (tensorLeftHom A (isCocontinuousMultilinear_tensor hA)) (readTensor hA) a ∧
      𝔸.app (op ⦋2⦌) mulRightCell =
        PrOp.triangle (tensorRightHom A (isCocontinuousMultilinear_tensor hA)) (readTensor hA) a' ∧
      𝔸.app (op ⦋2⦌) assocCell = PrOp.homotopy p ∧
        p ≫ a' = a ≫ associatorCell A (isCocontinuousMultilinear_tensor hA) := by
  obtain ⟨-, -, tensor, -, ⟨h, a, hL, h', a', p, hR, hT, e⟩, -⟩ := hA.2
  exact ⟨h, a, h', a', p, hL, hR, hT, e⟩

/-- The multiplication reads as the tensor product of two categories. -/
theorem arr_mulMap : (⟨_, _, planesReadHom 𝔸 mulMap.toHom⟩ : Arr k) = ⟨_, _, (readTensor hA)⟩ := by
  obtain ⟨h, a, p, hS, -, -⟩ := exists_tri_unitLeft hA
  exact congrArg (fun T : Tri k => (⟨T.pt₁, T.pt₂, T.hom₁₂⟩ : Arr k))
    (tri_compositeSimplex unitLeftMap mulMap hS)

/-- The empty embedding reads as the unit. -/
theorem arr_unitMap : (⟨_, _, planesReadHom 𝔸 unitMap.toHom⟩ : Arr k) = ⟨_, _, unitHom A⟩ := by
  obtain ⟨-, -, tensor, hu, -⟩ := hA.2
  exact CellMap.arr_eq_of_app_edge 𝔸 (partEdge (P := fullPart IsDiskFamily.{w})
    (X := planesObj isDiskFamily_planes.{w} 0)
    (Y := planesObj isDiskFamily_planes 1) unitMap.toHom) (unitHom A) hu

/-- The multiplication of the first two planes reads as that of the first two variables. -/
theorem arr_mulLeftMap : (⟨_, _, planesReadHom 𝔸 mulLeftMap.toHom⟩ : Arr k) =
    ⟨_, _, tensorLeftHom A (isCocontinuousMultilinear_tensor hA)⟩ := by
  obtain ⟨h, a, h', a', p, hS, -, -, -⟩ := exists_tri_mul hA
  exact congrArg (fun T : Tri k => (⟨T.pt₀, T.pt₁, T.hom₀₁⟩ : Arr k))
    (tri_compositeSimplex mulLeftMap mulMap hS)

/-- One plane reads as the category. -/
theorem planesReadObj_one : planesReadObj 𝔸 1 = single A :=
  congrArg Arr.tgt (arr_mulMap hA)

/-- Two planes read as two copies of the category. -/
theorem planesReadObj_two : planesReadObj 𝔸 2 = pair A A :=
  congrArg Arr.src (arr_mulMap hA)

/-- Three planes read as three copies of the category. -/
theorem planesReadObj_three : planesReadObj 𝔸 3 = triple A A A :=
  congrArg Arr.src (arr_mulLeftMap hA)

end Readings

end FactorizationHomology.Bridge

end
