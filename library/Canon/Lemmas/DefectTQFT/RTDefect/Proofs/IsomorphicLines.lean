/-
The labels of lines of one ribbon category up to isomorphism.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Proofs.OneCategory
import Canon.Lemmas.FurtherTheory.RTDefect.RenamedMultimodules

/-!
# The lines of one ribbon category up to isomorphism

Products of ribbon categories are determined up to equivalence only.  Whichever are chosen, the
labels of lines at the surfaces `A ⊠ 1` of a region are, up to isomorphism, the cyclic multimodules
over lists of the algebras `A` with signs.

## Main definitions

* `DefectTQFT.RTDefect.LineLabel.IsIsomorphic`: isomorphic labels of lines.
* `DefectTQFT.RTDefect.lineFunctor`: the multimodules over a list of algebras as labels of lines.

## Main results

* `DefectTQFT.RTDefect.exists_defectMap_isIsomorphic`: the comparison of the defect data.
-/

open CategoryTheory MonoidalCategory TensorCat Limits

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect
open CyclicMultimodule

section Family

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- Two labels of lines are isomorphic if they have the same regions, surfaces and signs and
isomorphic multimodules. -/
def LineLabel.IsIsomorphic (x y : LineLabel P E) : Prop :=
  ∃ M, y = { x with multimodule := M } ∧ Nonempty (x.multimodule ≅ M)

attribute [local instance] regionPivotal

variable (P E) [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
  [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i)) (r : ι)

omit [∀ i, Preadditive (C i)] [∀ i, MonoidalPreadditive (C i)] in
/-- The Δ-separable symmetric Frobenius algebras of a region. -/
abbrev RegionAlgebra : Type (v + 1) :=
  letI := twistPivotal (θ r) (h r).1
  SymmetricFrobeniusAlgebra (C r)

variable {n : ℕ} (l : Fin n → RegionAlgebra h r × ℤˣ)
  (hl : ∀ i j, algebraWall P h r (l i).1 = algebraWall P h r (l j).1 → (l i).1 = (l j).1)

/-- The cyclic multimodules over algebras `A` of a region as the multimodules of lines at the walls
`A ⊠ 1`. -/
def lineFunctor :
    letI := twistPivotal (θ r) (h r).1
    CyclicMultimodule (regionCat (k := k) r (h r)) (fun A => ⟨A.obj⟩) l ⥤
    WallMultimodule (P := P) (E := E) (insideRegions r n) (isRibbon_regionProduct _ fun _ => h _)
      fun i => (⟨algebraWall P h r (l i).1, mem_insideRegions r n, mem_insideRegions r n⟩,
        (l i).2) :=
  let _ := twistPivotal (θ r) (h r).1
  let S := insideRegions r n
  have hr : r ∈ S := mem_insideRegions r n
  have hE : IsRibbon (regionProduct E S).twist := isRibbon_regionProduct _ fun _ => h _
  let F : C r ⥤ (regionRibbon E S hE).Obj := regionFunctor E S hr
  let w (A : RegionAlgebra h r) : WallAmong P S := ⟨algebraWall P h r A, hr, hr⟩
  let alg (A : WallAmong P S) : Mon (regionRibbon E S hE).Obj := ⟨(A.algebra E hE).obj⟩
  mapFunctor (B := regionCat (k := k) r (h r)) (B' := regionRibbon E S hE)
    (alg' := fun A => alg (w A)) F
    (twist_factorFunctor E _ _ _) (fun A : RegionAlgebra h r =>
      (pairOneIso F F (P r r) _ (wallFunctorIso P E S hr hr)
        (isMonoidal_wallFunctorIso P E S hr hr) ⟨A.obj⟩).hom) ⋙
    renameFunctor (alg := alg) w fun i j hij => hl i j (congrArg Subtype.val hij)

instance [HasFiniteBiproducts (C r)] : (lineFunctor P E h r l hl).IsEquivalence := by
  let _ := twistPivotal (θ r) (h r).1
  let S := insideRegions r n
  have hr : r ∈ S := mem_insideRegions r n
  have hE : IsRibbon (regionProduct E S).twist := isRibbon_regionProduct _ fun _ => h _
  let F : (regionCat (k := k) r (h r)).Obj ⥤ (regionRibbon E S hE).Obj := regionFunctor E S hr
  let _ : F.Braided := factorFunctorBraided E S.toList.get _ _
  have hb := bijective_regionFunctor_map (E := E) (insideRegions_eq r n) hr
  have : F.Full := ⟨fun f => (hb _ _).2 f⟩
  have : F.Faithful := ⟨fun h => (hb _ _).1 h⟩
  have : F.EssSurj := ⟨fun Z => exists_regionFunctor_iso (E := E) (insideRegions_eq r n) hr Z⟩
  have : F.IsEquivalence := {}
  let _ : F.asEquivalence.functor.Braided := inferInstanceAs F.Braided
  have h₁ := isEquivalence_mapFunctor (list := l) F.asEquivalence
    (fun X => (twist_factorFunctor E _ _ _ X).symm)
    fun A : RegionAlgebra h r => pairOneIso F F (P r r) _ (wallFunctorIso P E S hr hr)
        (isMonoidal_wallFunctorIso P E S hr hr) ⟨A.obj⟩
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ inferInstance

variable {P E} in
/-- Every line at walls `A ⊠ 1` inside a region is isomorphic to that of a cyclic multimodule over a
list of the algebras, different algebras of which have different walls. -/
theorem exists_isIsomorphic_lineFunctor [HasFiniteBiproducts (C r)] (x : LineLabel P E)
    (hr : ∀ a, x.region a = r) (hx : ∀ i, (x.wall i).1 ∈ Set.range (algebraWall P h r)) :
    letI := twistPivotal (θ r) (h r).1
    ∃ (n : ℕ) (l : Fin n → RegionAlgebra h r × ℤˣ) (hl : _)
      (M : CyclicMultimodule (regionCat (k := k) r (h r)) (fun A => ⟨A.obj⟩) l),
      (regionLine _ _ ((lineFunctor P E h r l hl).obj M)).IsIsomorphic x := by
  let _ := twistPivotal (θ r) (h r).1
  obtain ⟨n, hE, list, N, rfl⟩ := exists_eq_regionLine x r hr
  obtain ⟨l, hl, rfl⟩ : ∃ l : Fin n → RegionAlgebra h r × ℤˣ,
      (∀ i j, algebraWall P h r (l i).1 = algebraWall P h r (l j).1 → (l i).1 = (l j).1) ∧
        list = fun i => (⟨algebraWall P h r (l i).1, mem_insideRegions r n,
          mem_insideRegions r n⟩, (l i).2) := by
    have h₁ (i : Fin n) : algebraWall P h r (Set.rangeSplitting _ ⟨_, hx i⟩) = (list i).1.1 :=
      Set.apply_rangeSplitting _ _
    refine ⟨fun i => (Set.rangeSplitting _ ⟨_, hx i⟩, (list i).2), fun i j hij => ?_,
      funext fun i => Prod.ext (Subtype.ext (h₁ i).symm) rfl⟩
    exact congrArg (Set.rangeSplitting _) (Subtype.ext ((h₁ i).symm.trans (hij.trans (h₁ j))))
  exact ⟨n, l, hl, _, N, rfl, ⟨(lineFunctor P E h r l hl).objObjPreimageIso N⟩⟩

variable (hP : Function.Injective (algebraWall P h r))

/-- If all algebras have different walls, these are the lines of the category of the region. -/
theorem exists_isIsomorphic_categoryMapLine [HasFiniteBiproducts (C r)] (x : LineLabel P E)
    (hr : ∀ a, x.region a = r) (hx : ∀ i, (x.wall i).1 ∈ Set.range (algebraWall P h r)) :
    ∃ y, (categoryMapLine P E h r hP y).IsIsomorphic x := by
  obtain ⟨n, l, _, M, hM⟩ := exists_isIsomorphic_lineFunctor h r x hr hx
  exact ⟨⟨n, l, M⟩, hM⟩

/-- Isomorphic lines at walls `A ⊠ 1` come from isomorphic multimodules over the algebras. -/
theorem isIsomorphic_categoryMapLine_iff [HasFiniteBiproducts (C r)]
    (y y' : CategoryLine (regionCat (k := k) r (h r))) :
    (categoryMapLine P E h r hP y).IsIsomorphic (categoryMapLine P E h r hP y') ↔
      ∃ M, y' = { y with multimodule := M } ∧ Nonempty (y.multimodule ≅ M) := by
  constructor
  · obtain ⟨n, l, N⟩ := y
    obtain ⟨n', l', N'⟩ := y'
    rintro ⟨M, hM, ⟨e⟩⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := LineLabel.mk.inj hM
    obtain rfl : n' = n := h₁
    have h₃ := eq_of_heq h₃
    have h₄ := eq_of_heq h₄
    obtain rfl : l' = l := funext fun i =>
      Prod.ext (hP (congrArg Subtype.val (congrFun h₃ i))) (congrFun h₄ i)
    obtain rfl := eq_of_heq h₅
    exact ⟨N', rfl, ⟨(lineFunctor P E h r l' fun _ _ e => hP e).preimageIso e⟩⟩
  · rintro ⟨M, rfl, ⟨e⟩⟩
    exact ⟨_, rfl, ⟨(lineFunctor P E h r y.list fun _ _ e => hP e).mapIso e⟩⟩

end Family

section OneCategory

/-- Two labels of lines of one category are isomorphic if they have the same algebras and signs and
isomorphic multimodules. -/
def CategoryLine.IsIsomorphic {k : Type v} [Field k] {B : LinearRibbonCat.{v + 1, v} k}
    (x y : CategoryLine B) : Prop :=
  ∃ M, y = { x with multimodule := M } ∧ Nonempty (x.multimodule ≅ M)

/-- **The defect data of one ribbon category, for all products.**  Whichever products are chosen, as
long as different algebras `A` have different surfaces `A ⊠ 1`, the defect data with these surfaces
alone are those of the category up to isomorphism: there is one label of regions, the labels of
surfaces are the Δ-separable symmetric Frobenius algebras, and the labels of lines are the images of
the cyclic multimodules over lists of algebras with signs.  Up to isomorphism there are no others,
and isomorphic labels come from isomorphic multimodules.  The spheres around the labels are the
same. -/
theorem exists_defectMap_isIsomorphic {k : Type v} [Field k] (B : LinearRibbonCat.{v + 1, v} k)
    [HasFiniteBiproducts B.Obj] (P : ∀ _ _ : PUnit.{v + 2}, FoldedProduct k B.twist B.twist)
    (hP : Function.Injective (algebraWall P (fun _ => B.isRibbon) ⟨⟩))
    (E : ∀ {n : ℕ} (_ : Fin n → PUnit.{v + 2}), RegionProduct k fun _ : Fin n => B.twist) :
    ∃ (W : Set (WallLabel P)) (f : DefectMap (categoryData B) (rtDefectData P E (some W))),
      W = Set.range (algebraWall P (fun _ => B.isRibbon) ⟨⟩) ∧
      (f.label 3).Bijective ∧ (f.label 2).Bijective ∧
      (∀ A, (f.label 2 A).1 = algebraWall P (fun _ => B.isRibbon) ⟨⟩ A) ∧
      (∀ x, (f.label 1 x).1 = (categoryMapLine P E (fun _ => B.isRibbon) ⟨⟩ hP x : LineLabel P E)) ∧
      (∀ y : (rtDefectData P E (some W)).Label 1, ∃ x, (f.label 1 x).1.IsIsomorphic y.1) ∧
      ∀ x x', (f.label 1 x).1.IsIsomorphic (f.label 1 x').1 ↔ x.IsIsomorphic x' :=
  ⟨_, categoryDefectMap (C := fun _ => B.Obj) (θ := fun _ => B.twist) P E (fun _ => B.isRibbon) ⟨⟩
      hP, rfl, ⟨fun _ _ _ => rfl, fun _ => ⟨⟨⟩, rfl⟩⟩,
    ⟨fun _ _ e => hP (congrArg Subtype.val e), fun ⟨_, A, hA⟩ => ⟨A, Subtype.ext hA⟩⟩,
    fun _ => rfl, fun _ => rfl, fun y => exists_isIsomorphic_categoryMapLine (C := fun _ => B.Obj)
      (θ := fun _ => B.twist) P E (fun _ => B.isRibbon) ⟨⟩ hP y.1 (fun _ => rfl) y.2,
    isIsomorphic_categoryMapLine_iff _ _ _ _ hP⟩

end OneCategory

end DefectTQFT.RTDefect

end
