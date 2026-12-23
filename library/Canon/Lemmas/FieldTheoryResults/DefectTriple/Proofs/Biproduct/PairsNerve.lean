/-
Symmetric monoidal functors on pairs of objects are pairs of symmetric monoidal functors.
-/
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.DoubledFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.Equivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.ObjectPairs

/-!
# The operadic nerve of pairs

For two topological categories with disjoint unions and empty objects, restriction to the pairs
with an empty partner is an equivalence from the symmetric monoidal functors on the operadic
nerve of pairs to pairs of symmetric monoidal functors on the two operadic nerves.

See more: Lurie, *Higher algebra*, 2.2.4.9 and 3.2.4.

## Main results

* `FieldTheoryResults.DefectTriple.operadicNerveMap_comp_map`, `operadicNerveMap_id_map`
* `FieldTheoryResults.DefectTriple.isUnitFamily_constFunctor`
* `FieldTheoryResults.DefectTriple.isSymMonFunctor_leftPair`, `isSymMonFunctor_rightPair`
* `FieldTheoryResults.DefectTriple.isEquivalence_restrictionPair_objectPairs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.OperadicNerve ChainFactorization Topology

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {A : Type (u + 1)} [Category.{u} A] [∀ X Y : A, TopologicalSpace (X ⟶ Y)]
  {U : A ⥤ Type u} {hA : ∀ X Y Z : A, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {B : Type (u + 1)} [Category.{u} B] [∀ X Y : B, TopologicalSpace (X ⟶ Y)]
  {U' : B ⥤ Type u} {hB : ∀ X Y Z : B, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U'' : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] [∀ X Y : B, TopologicalSpace (X ⟶ Y)]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- A composite of functors that keep embeddings disjoint does so. -/
theorem keepsDisjoint_comp_functor {G : A ⥤ B} {H : B ⥤ C} (hG : KeepsDisjoint U U' G)
    (hH : KeepsDisjoint U' U'' H) : KeepsDisjoint U U'' (G ⋙ H) :=
  ⟨fun _ h => hH.1 _ (hG.1 _ h), fun _ _ h => hH.2 _ _ (hG.2 _ _ h)⟩

/-- Equal functors of families give equal maps of nerves. -/
theorem famNerveMap_congr {G H : Fam U hA ⥤ Fam U' hB} (e : G = H) (hG : IsContinuousOnHoms G)
    (hH : IsContinuousOnHoms H) : famNerveMap hG = famNerveMap hH := by
  subst e
  rfl

/-- Nerve maps of functors compose to the nerve map of their composite. -/
theorem operadicNerveMap_comp_map {G : A ⥤ B} {H : B ⥤ C} (hG : KeepsDisjoint U U' G)
    (hH : KeepsDisjoint U' U'' H) (cG : ∀ X Y : A, Continuous fun f : X ⟶ Y => G.map f)
    (cH : ∀ X Y : B, Continuous fun f : X ⟶ Y => H.map f) :
    operadicNerveMap (hC := hA) (hC' := hB) hG cG ≫ operadicNerveMap (hC' := hC) hH cH =
      operadicNerveMap (keepsDisjoint_comp_functor hG hH)
        (fun X Y => (cH _ _).comp (cG X Y)) := by
  have h : familyFunctor (hC := hA) (hC' := hB) hG ⋙ familyFunctor (hC' := hC) hH =
      familyFunctor (keepsDisjoint_comp_functor hG hH) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq <| Subtype.ext <|
      funext fun i => by
        change componentMap H (componentMap G (F.1 i)) = componentMap (G ⋙ H) (F.1 i)
        rcases F.1 i with c | ⟨j, f⟩ <;> rfl
  have hc : IsContinuousOnHoms (familyFunctor (hC := hA) (hC' := hB) hG ⋙
      familyFunctor (hC' := hC) hH) := fun X Y =>
    (continuous_familyFunctor_map hH cH _ _).comp (continuous_familyFunctor_map hG cG X Y)
  exact (famNerveMap_comp (continuous_familyFunctor_map hG cG)
    (continuous_familyFunctor_map hH cH) hc).trans (famNerveMap_congr h _ _)

/-- The nerve map of the identity functor is the identity. -/
theorem operadicNerveMap_id_map (h : KeepsDisjoint U U (𝟭 A))
    (hc : ∀ X Y : A, Continuous fun f : X ⟶ Y => (𝟭 A).map f) :
    operadicNerveMap (hC := hA) (hC' := hA) h hc = 𝟙 _ := by
  have e : familyFunctor (hC := hA) (hC' := hA) h = 𝟭 _ :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq <| Subtype.ext <|
      funext fun i => by
        change componentMap (𝟭 A) (F.1 i) = F.1 i
        rcases F.1 i with c | ⟨j, f⟩ <;> rfl
  exact (famNerveMap_congr e (continuous_familyFunctor_map h hc)
    fun _ _ => continuous_id).trans (famNerveMap_id _)

/-- The nerve map of a functor that is constant at an empty object is a family of units. -/
theorem isUnitFamily_constFunctor (e : EmptyObject U')
    (h : KeepsDisjoint U U' ((Functor.const A).obj e.obj))
    (hc : ∀ X Y : A, Continuous fun f : X ⟶ Y => ((Functor.const A).obj e.obj).map f) :
    IsUnitFamily (proj U' hB) (proj U hA) (operadicNerveMap h hc) := by
  let Z : Fam U' hB := ⟨0, Fin.elim0⟩
  let η : (Functor.const (Fam U hA)).obj Z ⟶ familyFunctor (hC' := hB) h :=
    { app := fun X => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      naturality := fun X Y F => Subtype.ext (funext fun i => i.elim0) }
  have hZ : IsContinuousOnHoms ((Functor.const (Fam U hA)).obj Z) := fun _ _ => continuous_const
  refine ⟨famNerveMap hZ, isPushforward_famNerveHomotopy hZ
    (continuous_familyFunctor_map h hc) η fromPoint.{u + 1}
    (famNerveMap_comp_proj hZ fun F => (proj_app_edge _).trans
      (congrArg ComposableArrows.mk₁ (funext fun i => i.elim0))) ?_
    (fun X => (proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (funext fun i => i.elim0)))
    fun X => ?_⟩
  · rw [indexMap_id, Category.comp_id]
    exact operadicNerveMap_comp_proj h hc
  · refine isCoCartesianEdge_edge_of_isDisjointUnion _ (fun j i => i.1.elim0)
      (fun j i => i.1.elim0) fun j => ?_
    have he := e.isEmpty
    refine ⟨fun i => i.1.elim0, fun i => i.1.elim0,
      Set.eq_univ_of_forall fun x => (he.false x).elim, fun W => ?_,
      fun W f _ _ => ⟨(e.unique W).default, fun i => i.1.elim0⟩⟩
    exact Function.LeftInverse.isEmbedding (f := fun _ => (e.unique W).default)
      (fun g => ((e.unique W).uniq g).symm) continuous_const
      (continuous_pi fun i => i.1.elim0)

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] [∀ X Y : B, TopologicalSpace (X ⟶ Y)] in
/-- A functor that is constant at an empty object keeps embeddings disjoint. -/
theorem keepsDisjoint_constFunctor (e : EmptyObject U') :
    KeepsDisjoint U U' ((Functor.const A).obj e.obj) :=
  ⟨fun _ _ x => (e.isEmpty.false x).elim, fun _ _ _ => Set.disjoint_left.2 fun _ ⟨x, _⟩ =>
    (e.isEmpty.false x).elim⟩

/-- Empty objects have a disjoint union: an empty object. -/
theorem isDisjointUnion_emptyObject (e : EmptyObject U) {ι : Type} {S : A}
    {inc : ι → (e.obj ⟶ S)} [IsEmpty (U.obj S)] (hS : ∀ Z, Nonempty (Unique (S ⟶ Z))) :
    IsDisjointUnion U (fun _ => e.obj) S inc := by
  refine ⟨fun i x => (e.isEmpty.false x).elim, fun i j _ => Set.disjoint_left.2 fun _ ⟨x, _⟩ =>
    (e.isEmpty.false x).elim, Set.eq_univ_of_forall isEmptyElim, fun Z => ?_, fun Z f _ _ => ?_⟩
  · obtain ⟨u⟩ := hS Z
    exact Function.LeftInverse.isEmbedding (f := fun _ => u.default)
      (fun g => (u.uniq g).symm) continuous_const
      (continuous_pi fun i => by
        have : Subsingleton (S ⟶ Z) := ⟨fun a b => (u.uniq a).trans (u.uniq b).symm⟩
        exact continuous_of_const fun a b => congrArg (inc i ≫ ·) (Subsingleton.elim a b))
  · obtain ⟨u⟩ := hS Z
    exact ⟨u.default, fun i => e.hom_ext _ _⟩

section Pairs

variable (eA : EmptyObject U) (eB : EmptyObject U')
  (hUA : ∀ {a b : A} (f : a ⟶ b), Function.Injective (U.map f))
  (hUB : ∀ {a b : B} (f : a ⟶ b), Function.Injective (U'.map f))
  (hdA : ∀ (ι : Type) [Finite ι] (M : ι → A),
    ∃ (S : A) (inc : ∀ i, M i ⟶ S), IsDisjointUnion U M S inc)
  (hdB : ∀ (ι : Type) [Finite ι] (M : ι → B),
    ∃ (S : B) (inc : ∀ i, M i ⟶ S), IsDisjointUnion U' M S inc)

/-- The first object depends continuously on a morphism of pairs. -/
theorem continuous_pairFst_map (a b : ObjectPairs A B) :
    Continuous fun f : a ⟶ b => pairFst.map f :=
  continuous_fst

/-- The second object depends continuously on a morphism of pairs. -/
theorem continuous_pairSnd_map (a b : ObjectPairs A B) :
    Continuous fun f : a ⟶ b => pairSnd.map f :=
  continuous_snd

/-- Pairing with an empty second object is continuous. -/
theorem continuous_leftPair_map (a b : A) :
    Continuous fun f : a ⟶ b => (leftPair (C := A) eB).map f :=
  continuous_id.prodMk continuous_const

/-- Pairing with an empty first object is continuous. -/
theorem continuous_rightPair_map (a b : B) :
    Continuous fun f : a ⟶ b => (rightPair (D := B) eA).map f :=
  continuous_const.prodMk continuous_id

variable (hA hB) in
/-- The operadic nerve of pairs. -/
abbrev pairsProj :
    OperadicNerve (pairPoints U U') (continuous_pairComp hA hB) ⟶ NFin.{u + 1} :=
  proj (pairPoints U U') (continuous_pairComp hA hB)

variable (hA hB) in
/-- The map of nerves that adds an empty second object to each member. -/
abbrev leftPairMap : OperadicNerve U hA ⟶
    OperadicNerve (pairPoints U U') (continuous_pairComp hA hB) :=
  operadicNerveMap (keepsDisjoint_leftPair eB) (continuous_leftPair_map eB)

variable (hA hB) in
/-- The map of nerves that adds an empty first object to each member. -/
abbrev rightPairMap : OperadicNerve U' hB ⟶
    OperadicNerve (pairPoints U U') (continuous_pairComp hA hB) :=
  operadicNerveMap (keepsDisjoint_rightPair eA) (continuous_rightPair_map eA)

include hdA in
/-- Adding an empty second object is symmetric monoidal. -/
theorem isSymMonFunctor_leftPair :
    IsSymMonFunctor (proj U hA) (pairsProj hA hB) (leftPairMap (U := U) hA hB eB) := by
  refine isSymMonFunctor_operadicNerveMap _ _ fun ι _ M => ?_
  obtain ⟨S, inc, h⟩ := hdA ι M
  refine ⟨S, inc, h, isDisjointUnion_objectPairs h ?_⟩
  have : IsEmpty (U'.obj ((leftPair (C := A) eB).obj S).2) := eB.isEmpty
  exact isDisjointUnion_emptyObject eB fun Z => ⟨eB.unique Z⟩

include hdB in
/-- Adding an empty first object is symmetric monoidal. -/
theorem isSymMonFunctor_rightPair :
    IsSymMonFunctor (proj U' hB) (pairsProj hA hB) (rightPairMap (U' := U') hA hB eA) := by
  refine isSymMonFunctor_operadicNerveMap _ _ fun ι _ M => ?_
  obtain ⟨S, inc, h⟩ := hdB ι M
  refine ⟨S, inc, h, isDisjointUnion_objectPairs ?_ h⟩
  have : IsEmpty (U.obj ((rightPair (D := B) eA).obj S).1) := eA.isEmpty
  exact isDisjointUnion_emptyObject eA fun Z => ⟨eA.unique Z⟩

include hdA hdB in
/-- Finitely many pairs have a disjoint union. -/
theorem exists_isDisjointUnion_objectPairs (ι : Type) [Finite ι] (M : ι → ObjectPairs A B) :
    ∃ (S : ObjectPairs A B) (inc : ∀ i, M i ⟶ S), IsDisjointUnion (pairPoints U U') M S inc ∧
      IsDisjointUnion U (fun i => (M i).1) S.1 (fun i => (inc i).1) ∧
      IsDisjointUnion U' (fun i => (M i).2) S.2 (fun i => (inc i).2) := by
  obtain ⟨S, inc, h⟩ := hdA ι fun i => (M i).1
  obtain ⟨S', inc', h'⟩ := hdB ι fun i => (M i).2
  exact ⟨(S, S'), fun i => (inc i, inc' i), isDisjointUnion_objectPairs h h', h, h'⟩

/-- A pair has its two parts with empty partners as parts. -/
def pairSide (k : Fin 2) : ObjectPairs A B ⥤ ObjectPairs A B :=
  if k = 0 then pairFst ⋙ leftPair eB else pairSnd ⋙ rightPair eA

/-- The parts of a pair map to it. -/
def pairIncl : ∀ k, pairSide eA eB k ⟶ 𝟭 (ObjectPairs A B) :=
  Fin.cases
    { app := fun a => ((𝟙 a.1, (eB.unique a.2).default) : (a.1 ⟶ a.1) × (eB.obj ⟶ a.2))
      naturality := fun _ _ f =>
        Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) (eB.hom_ext _ _) }
    (Fin.cases
      { app := fun a => (((eA.unique a.1).default, 𝟙 a.2) : (eA.obj ⟶ a.1) × (a.2 ⟶ a.2))
        naturality := fun _ _ f =>
          Prod.ext (eA.hom_ext _ _) ((Category.comp_id f.2).trans (Category.id_comp f.2).symm) }
      fun i => i.elim0)

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] [∀ X Y : B, TopologicalSpace (X ⟶ Y)] in
/-- The parts of pairs keep embeddings disjoint. -/
theorem keepsDisjoint_pairSide :
    ∀ k, KeepsDisjoint (pairPoints U U') (pairPoints U U') (pairSide eA eB k) :=
  Fin.cases (keepsDisjoint_comp_functor keepsDisjoint_pairFst (keepsDisjoint_leftPair eB))
    (Fin.cases (keepsDisjoint_comp_functor keepsDisjoint_pairSnd (keepsDisjoint_rightPair eA))
      fun i => i.elim0)

/-- The parts of pairs are continuous. -/
theorem continuous_pairSide_map : ∀ k (a b : ObjectPairs A B),
    Continuous fun f : a ⟶ b => (pairSide eA eB k).map f :=
  Fin.cases (fun a b => (continuous_leftPair_map eB _ _).comp (continuous_pairFst_map a b))
    (Fin.cases (fun a b => (continuous_rightPair_map eA _ _).comp (continuous_pairSnd_map a b))
      fun i => i.elim0)

/-- An object is the disjoint union of itself and empty objects. -/
theorem isDisjointUnion_id_empty
    (hA : ∀ X Y Z : A, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) {S : A}
    {M : Fin 2 → A} {inc : ∀ i, M i ⟶ S} (k : Fin 2) [IsIso (inc k)]
    (he : ∀ i, i ≠ k → IsEmpty (U.obj (M i)) ∧ ∀ Z, Subsingleton (M i ⟶ Z)) :
    IsDisjointUnion U M S inc := by
  have hb : Function.Bijective (U.map (inc k)) := (isIso_iff_bijective _).1 inferInstance
  refine ⟨fun i => ?_, fun i j hij => ?_,
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨k, hb.2 x⟩, fun Z => ?_, fun Z f _ _ => ?_⟩
  · by_cases hi : i = k
    · exact hi ▸ hb.1
    · exact fun x => ((he i hi).1.false x).elim
  · by_cases hi : i = k
    · exact Set.disjoint_left.2 fun _ _ ⟨x, _⟩ =>
        (he j fun hj => hij (hi.trans hj.symm)).1.false x
    · exact Set.disjoint_left.2 fun _ ⟨x, _⟩ => ((he i hi).1.false x).elim
  · refine Function.LeftInverse.isEmbedding (f := fun g : ∀ i, M i ⟶ Z => inv (inc k) ≫ g k)
      (fun g => IsIso.inv_hom_id_assoc _ g) ?_ ?_
    · exact (hA S (M k) Z).comp ((continuous_const (y := inv (inc k))).prodMk
        (continuous_apply (A := fun i => M i ⟶ Z) k))
    · exact continuous_pi fun i => (hA _ _ _).comp
        ((continuous_const (y := inc i)).prodMk continuous_id)
  · refine ⟨inv (inc k) ≫ f k, fun i => ?_⟩
    by_cases hi : i = k
    · subst hi
      exact IsIso.hom_inv_id_assoc _ _
    · exact ((he i hi).2 Z).elim _ _

include hA hB in
/-- A pair is the disjoint union of its parts. -/
theorem isDisjointUnion_pairIncl (a : ObjectPairs A B) :
    IsDisjointUnion (pairPoints U U') (fun k => (pairSide eA eB k).obj a) a
      fun k => (pairIncl eA eB k).app a := by
  refine isDisjointUnion_objectPairs ?_ ?_
  · have : IsIso ((pairIncl eA eB 0).app a).1 := inferInstanceAs (IsIso (𝟙 a.1))
    refine isDisjointUnion_id_empty hA 0 fun i hi => ?_
    obtain rfl : i = 1 := by revert hi; revert i; decide
    exact ⟨eA.isEmpty, fun Z => ⟨eA.hom_ext⟩⟩
  · have : IsIso ((pairIncl eA eB 1).app a).2 := inferInstanceAs (IsIso (𝟙 a.2))
    refine isDisjointUnion_id_empty hB 1 fun i hi => ?_
    obtain rfl : i = 0 := by revert hi; revert i; decide
    exact ⟨eB.isEmpty, fun Z => ⟨eB.hom_ext⟩⟩

include hUA hUB hdA hdB in
/-- **Symmetric monoidal functors on pairs are pairs of symmetric monoidal functors.** -/
theorem isEquivalence_restrictionPair_objectPairs {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    (hq : IsSymmetricMonoidal q)
    {R₁ : (FunTensor (pairsProj hA hB) q : SSet.{u + 1}) ⟶
      (FunTensor (proj U hA) q : SSet.{u + 1})}
    (hR₁ : R₁ ≫ (FunTensor (proj U hA) q).ι = (FunTensor (pairsProj hA hB) q).ι ≫
      (MonoidalClosed.pre (leftPairMap (U := U) hA hB eB)).app V)
    {R₂ : (FunTensor (pairsProj hA hB) q : SSet.{u + 1}) ⟶
      (FunTensor (proj U' hB) q : SSet.{u + 1})}
    (hR₂ : R₂ ≫ (FunTensor (proj U' hB) q).ι = (FunTensor (pairsProj hA hB) q).ι ≫
      (MonoidalClosed.pre (rightPairMap (U' := U') hA hB eA)).app V) :
    IsEquivalence (lift R₁ R₂) := by
  have hu := exists_isDisjointUnion_objectPairs hdA hdB
  have hπ₁ : IsSymMonFunctor (pairsProj hA hB) (proj U hA)
      (operadicNerveMap keepsDisjoint_pairFst continuous_pairFst_map) :=
    isSymMonFunctor_operadicNerveMap _ _ fun ι _ M =>
      let ⟨S, inc, h, h', _⟩ := hu ι M
      ⟨S, inc, h, h'⟩
  have hπ₂ : IsSymMonFunctor (pairsProj hA hB) (proj U' hB)
      (operadicNerveMap keepsDisjoint_pairSnd continuous_pairSnd_map) :=
    isSymMonFunctor_operadicNerveMap _ _ fun ι _ M =>
      let ⟨S, inc, h, _, h'⟩ := hu ι M
      ⟨S, inc, h, h'⟩
  have : InnerFibration (proj U hA) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  have : InnerFibration (proj U' hB) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  have hid₁ : leftPairMap (U := U) hA hB eB ≫
      operadicNerveMap (hC' := hA) keepsDisjoint_pairFst continuous_pairFst_map = 𝟙 _ := by
    rw [operadicNerveMap_comp_map]
    exact operadicNerveMap_id_map (hA := hA) _ _
  have hid₂ : rightPairMap (U' := U') hA hB eA ≫
      operadicNerveMap (hC' := hB) keepsDisjoint_pairSnd continuous_pairSnd_map = 𝟙 _ := by
    rw [operadicNerveMap_comp_map]
    exact operadicNerveMap_id_map (hA := hB) _ _
  refine isEquivalence_restrictionPair_of_isTensor hq hπ₁ hπ₂
    (isSymMonFunctor_leftPair eB hdA) (isSymMonFunctor_rightPair eA hdB) ?_ ?_ ?_ ?_ ?_ hR₁ hR₂
  · rw [hid₁]
    exact CatTransfer.areNaturallyEquivalentOver_rfl (q := proj U hA) _
  · rw [hid₂]
    exact CatTransfer.areNaturallyEquivalentOver_rfl (q := proj U' hB) _
  · rw [operadicNerveMap_comp_map]
    exact isUnitFamily_constFunctor eB (keepsDisjoint_constFunctor eB) fun _ _ => continuous_const
  · rw [operadicNerveMap_comp_map]
    exact isUnitFamily_constFunctor eA (keepsDisjoint_constFunctor eA) fun _ _ => continuous_const
  · rw [operadicNerveMap_comp_map, operadicNerveMap_comp_map]
    exact isTensor_of_parts (keepsDisjoint_pairSide eA eB) (injective_pairPoints_map hUA hUB)
      (isDisjointUnion_pairIncl (hA := hA) (hB := hB) eA eB) (continuous_pairSide_map eA eB)

end Pairs

end FieldTheoryResults.DefectTriple
