/-
A balanced multiplication in the reading of the algebra of a balanced braided category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ReadingStripCells
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Untwisting
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnionProducts

/-!
# A balanced multiplication in the reading of a disk algebra

The reading of the disk algebra of a balanced braided category has a balanced multiplication at
families of planes, and its one coordinate is a cocontinuous linear equivalence. In the objects of
given labels it is the tensor product itself at two planes as strips, carried to round discs.

## Main results

* `FactorizationHomology.Bridge.exists_labels_retwist`: automorphisms of the variables of a
  multiplication are absorbed by the isomorphism with given labels.
* `FactorizationHomology.Bridge.exists_hasCells_labels`: the coordinates with the cells of strips.
* `FactorizationHomology.Bridge.exists_isBalanced_labels`: the coordinates and the
  multiplication, with their comparisons to given labels.
* `FactorizationHomology.Bridge.exists_isBalanced_readFunctor`: the coordinates and the
  multiplication.
-/

universe w v u

open CategoryTheory MonoidalCategory Canon PrTensor PrTensor.PrOp.Fam InfinityCat
  InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

section Retwist

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A}

/-- Automorphisms of the variables are absorbed by the isomorphism with given labels. -/
theorem exists_labels_retwist (S : StripMultiplication K) (p q : 𝟭 A ≅ 𝟭 A)
    (k : 𝟙_ A ≅ 𝟙_ A) {L : (Fin 2 → A) ⥤ F.obj (K.planesObj 2)} (η : K.mult 2 ≅ L)
    (t : ∀ x, (planesMap F K.mem mulMap.toHom).obj (L.obj x) ⟶
      K.one.obj ((tensorPair A).obj x))
    (h : ∀ x, S.mul.hom.app x = (planesMap F K.mem mulMap.toHom).map (η.hom.app x) ≫ t x) :
    ∃ η' : K.mult 2 ≅ L, ∀ x, (S.retwist p q k).mul.hom.app x =
      (planesMap F K.mem mulMap.toHom).map (η'.hom.app x) ≫ t x := by
  let e : ∀ x : Fin 2 → A, x ≅ x := fun x => Pi.isoMk
    (Fin.cases (motive := fun i => x i ≅ x i) (p.app (x 0))
      (Fin.cases (motive := fun i => x i.succ ≅ x i.succ) (q.app (x 1)) fun i => i.elim0))
  have he : ∀ x, (e x).hom = StripMultiplication.pairAuto p q x := fun x =>
    funext fun j => by fin_cases j <;> rfl
  let a : 𝟭 (Fin 2 → A) ≅ 𝟭 (Fin 2 → A) := NatIso.ofComponents e fun φ => funext fun j => by
    fin_cases j
    · exact p.hom.naturality (φ 0)
    · exact q.hom.naturality (φ 1)
  refine ⟨(K.mult 2).leftUnitor.symm ≪≫ Functor.isoWhiskerRight a (K.mult 2) ≪≫
    (K.mult 2).leftUnitor ≪≫ η, fun x => ?_⟩
  rw [S.retwist_mul_app p q k x, h x, ← he x]
  erw [← Category.assoc, ← (planesMap F K.mem mulMap.toHom).map_comp]
  simp [a]

end Retwist

variable {k : Type w} [CommRing k]
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [BalancedBraided A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- **The cells of strips in the reading, with labels**: in the objects of given labels the
multiplication is the tensor product at two strips, and the isotopies of strips act as the
associator, the unitors, the braiding and the twist. -/
theorem exists_hasCells_labels (hA : IsDiskAlgebraOf 𝔸 A θ)
    (hθ : ∀ x, θ.hom.app x = (BalancedBraided.twist x).hom) :
    ∃ (K : PlaneCoordinates (readFunctor (diskData 𝔸)) A.carrier)
      (eB : readObj (diskData 𝔸) ⟨Disk2Op.planes 1, K.mem 1⟩ = single A)
      (S : StripMultiplication K)
      (η₁ : K.one ≅ singleIn A ⋙ totalCast (planesReadObj_one hA).symm)
      (η₂ : K.mult 2 ≅ pairLabels A ⋙ totalCast (planesReadObj_two hA).symm),
      S.HasCells (fun a b c => α_ a b c) (fun a => λ_ a) (fun a => ρ_ a) (fun a b => β_ a b)
          (fun a => BalancedBraided.twist a) ∧ ((K.one ⋙ oneEval eB).IsEquivalence ∧
        Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB)) ∧
      ∀ x, S.mul.hom.app x =
        (planesMap (readFunctor (diskData 𝔸)) isDiskFamily_planes.{w} mulMap.toHom).map
          (η₂.hom.app x) ≫
        (tensorIn (arr_mulMap hA) (planesReadObj_two hA) (planesReadObj_one hA)).hom.app x ≫
          η₁.inv.app ((tensorPair A.carrier).obj x) := by
  obtain ⟨K, eB, C, η₁, η₂, ⟨he, hl⟩, hC'⟩ := exists_stripCells_readFunctor hA hθ
  have : K.one.IsEquivalence :=
    @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ K.one (oneEval eB)
      (isEquivalence_oneEval eB) he
  obtain ⟨p, q, c, hS⟩ := C.exists_hasCells_retwist fun _ _ => ⟨0⟩
  obtain ⟨η₂', hη⟩ := exists_labels_retwist (⟨C.mul, C.unit⟩ : StripMultiplication K) p q c η₂ _ hC'
  exact ⟨K, eB, _, η₁, η₂', hS, ⟨he, hl⟩, hη⟩

/-- **A balanced multiplication in the reading, with labels**: in the objects of given labels it
is the tensor product at two strips, carried to round discs. -/
theorem exists_isBalanced_labels (hA : IsDiskAlgebraOf 𝔸 A θ)
    (hθ : ∀ x, θ.hom.app x = (BalancedBraided.twist x).hom) :
    ∃ (K : PlaneCoordinates (readFunctor (diskData 𝔸)) A.carrier)
      (eB : readObj (diskData 𝔸) ⟨Disk2Op.planes 1, K.mem 1⟩ = single A)
      (S : StripMultiplication K)
      (η₁ : K.one ≅ singleIn A ⋙ totalCast (planesReadObj_one hA).symm)
      (η₂ : K.mult 2 ≅ pairLabels A ⋙ totalCast (planesReadObj_two hA).symm),
      S.toPlane.IsBalanced ∧ ((K.one ⋙ oneEval eB).IsEquivalence ∧
        Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB)) ∧
      ∀ x, S.mul.hom.app x =
        (planesMap (readFunctor (diskData 𝔸)) isDiskFamily_planes.{w} mulMap.toHom).map
          (η₂.hom.app x) ≫
        (tensorIn (arr_mulMap hA) (planesReadObj_two hA) (planesReadObj_one hA)).hom.app x ≫
          η₁.inv.app ((tensorPair A.carrier).obj x) := by
  obtain ⟨K, eB, S, η₁, η₂, hS, he, hx⟩ := exists_hasCells_labels hA hθ
  have : K.one.IsEquivalence :=
    @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ K.one (oneEval eB)
      (isEquivalence_oneEval eB) he.1
  exact ⟨K, eB, S, η₁, η₂, hS.isBalanced_toPlane, he, hx⟩

/-- **A balanced multiplication in the reading** of the disk algebra of a balanced braided
category, on coordinates whose one coordinate is a cocontinuous linear equivalence. -/
theorem exists_isBalanced_readFunctor (hA : IsDiskAlgebraOf 𝔸 A θ)
    (hθ : ∀ x, θ.hom.app x = (BalancedBraided.twist x).hom) :
    ∃ (K : PlaneCoordinates (readFunctor (diskData 𝔸)) A.carrier)
      (eB : readObj (diskData 𝔸) ⟨Disk2Op.planes 1, K.mem 1⟩ = single A)
      (O : PlaneMultiplication K),
      O.IsBalanced ∧ (K.one ⋙ oneEval eB).IsEquivalence ∧
        Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB) :=
  let ⟨K, eB, S, _, _, hS, ⟨he, hl⟩, _⟩ := exists_isBalanced_labels hA hθ
  ⟨K, eB, S.toPlane, hS, he, hl⟩

end FactorizationHomology.Bridge

end
