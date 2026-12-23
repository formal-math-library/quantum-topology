import Canon.HigherCat.MoritaGamma.Witnesses.IteratedDelooping
import Canon.HigherCat.PointedMorita.Witnesses.Labelled.BimoduleObject
import Canon.HigherCat.PointedMorita.Witnesses.Labelled.Steps
import Canon.Lemmas.HigherCat.OrderedBar

/-!
# The bimodules of labelled families form complete fold Segal spaces

The levels of chains of labelled families indexed by cells are, in a direction of the shapes,
families of chains of one number indexed by cells, which compose by addition; in the direction
of the morphisms they are the nerve of a category without nontrivial isomorphisms, and in the
direction of the labels the levels of the labelled cells.  So they form a complete fold Segal
space.

## Main definitions and results

* `HigherCat.chainsOf`: the chains of labelled families along three varying indices.
* `HigherCat.bimoduleSliceShapeIso`, `HigherCat.bimoduleSliceNerveIso`,
  `HigherCat.bimoduleSliceCellsIso`: the three kinds of slices.
* `HigherCat.isCompleteNFoldSegal_labelledBimodules`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.LabFam
  InfinityCat.SymmetricMonoidalSanity

namespace HigherCat

section ChainsOf

variable {J : Type*} [Category J]

/-- The chains of families, whose labels, indices and lengths vary along three functors. -/
noncomputable abbrev chainsOf (L : J ⥤ SimplexCategoryᵒᵖ) (S : J ⥤ FinPtd.{0})
    (T : J ⥤ SimplexCategoryᵒᵖ) : J ⥤ Type :=
  Functor.prod' (Functor.prod' L S ⋙ Functor.uncurry.obj fibreNerve) T ⋙
    Functor.uncurry.obj (𝟭 SSet.{0})

/-- With fixed labels and length only the pushforwards remain. -/
noncomputable def chainsOfShapeIso (l : SimplexCategoryᵒᵖ) (S : J ⥤ FinPtd.{0})
    (j : SimplexCategoryᵒᵖ) :
    chainsOf ((Functor.const J).obj l) S ((Functor.const J).obj j) ≅
      S ⋙ fibreNerve.obj l ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj j :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    ext x
    simp

/-- With fixed labels and indices the chains form the nerve of the category of families. -/
noncomputable def chainsOfNerveIso (l : SimplexCategoryᵒᵖ) (a : FinPtd.{0}) :
    chainsOf ((Functor.const SimplexCategoryᵒᵖ).obj l) ((Functor.const _).obj a) (𝟭 _) ≅
      nerve (Fibre (Differences l.unop) a.card) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    ext x
    simp
    rfl

/-- With fixed indices the chains are the levels of the labelled cells. -/
noncomputable def chainsOfCellsIso (N : ℕ) :
    cellsType N ≅ chainsOf (Pi.eval (fun _ : Fin (0 + 1 + 1) => SimplexCategory) 1).op
      ((Functor.const _).obj (FinPtd.of.{0} N))
      (Pi.eval (fun _ : Fin (0 + 1 + 1) => SimplexCategory) 0).op :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {K K'} f => by
    ext x
    simp
    exact (NatTrans.naturality_apply
      (nerveMap (mapFibre (Differences.restrict (f.unop 1)) N)) (f.unop 0).op x)

end ChainsOf

variable (n : ℕ)

/-- The first `n` indices. -/
abbrev shapeIndexFunctor : (Fin (n + 1 + 1) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  initFunctor (n + 1) ⋙ initFunctor n

/-- The index of the lengths of the chains. -/
abbrev lengthIndexFunctor : (Fin (n + 1 + 1) → SimplexCategory) ⥤ SimplexCategory :=
  initFunctor (n + 1) ⋙ Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) (Fin.last n)

/-- The index of the labels. -/
abbrev labelIndexFunctor : (Fin (n + 1 + 1) → SimplexCategory) ⥤ SimplexCategory :=
  Pi.eval (fun _ : Fin (n + 1 + 1) => SimplexCategory) (Fin.last (n + 1))

/-- The levels of the bimodules at a pointed set of points, along a functor of multi-indices. -/
noncomputable abbrev bimoduleLevels (a : FinPtd.{0}) {J : Type*} [Category J]
    (F : J ⥤ (Fin (n + 1 + 1) → SimplexCategory)) : Jᵒᵖ ⥤ Type :=
  chainsOf (F ⋙ labelIndexFunctor n).op
    (((F ⋙ shapeIndexFunctor n) ⋙ DeltaN.lift.{0} n).op ⋙ cutSmash n a)
    (F ⋙ lengthIndexFunctor n).op

variable {n}

/-- The levels of the bimodules. -/
noncomputable def bimoduleLevelsIso (k : SegalGamma) :
    (bimoduleChains n).obj k ≅ bimoduleLevels n (FinPtd.ofGamma.{0}.obj k) (𝟭 _) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {K K'} f => by
    ext x
    simp [bimoduleChains]
    rfl

variable (a : FinPtd.{0})

/-- In a direction of the shapes the levels are families indexed by cells of chains of one
number. -/
noncomputable def bimoduleSliceShapeIso (i : Fin n) (K : Fin (n + 1 + 1) → SimplexCategory) :
    bimoduleLevels n a (sliceFunctor i.castSucc.castSucc K) ≅
      monoidSlice (Fin a.card → Multiplicative
          (steps (Differences ((labelIndexFunctor n).obj K))
            ((lengthIndexFunctor n).obj K).len)) i ((shapeIndexFunctor n).obj K) :=
  eqToIso (by
      have h1 : sliceFunctor i.castSucc.castSucc K ⋙ shapeIndexFunctor n =
          sliceFunctor i ((shapeIndexFunctor n).obj K) := by
        rw [← Functor.assoc, sliceFunctor_castSucc_comp_initFunctor,
          sliceFunctor_castSucc_comp_initFunctor]
        rfl
      have h2 : sliceFunctor i.castSucc.castSucc K ⋙ lengthIndexFunctor n =
          (Functor.const _).obj ((lengthIndexFunctor n).obj K) := by
        rw [← Functor.assoc, sliceFunctor_castSucc_comp_initFunctor,
          sliceFunctor_castSucc_comp_eval]
        rfl
      change chainsOf _ _ _ = chainsOf ((Functor.const _).obj _) _ ((Functor.const _).obj _)
      rw [h1, h2, sliceFunctor_castSucc_comp_eval]
      rfl) ≪≫
    chainsOfShapeIso (op ((labelIndexFunctor n).obj K))
      ((sliceFunctor i ((shapeIndexFunctor n).obj K) ⋙ DeltaN.lift.{0} n).op ⋙ cutSmash n a)
      (op ((lengthIndexFunctor n).obj K)) ≪≫
    Functor.isoWhiskerLeft _ (chainsIso (op ((labelIndexFunctor n).obj K))
      ((lengthIndexFunctor n).obj K).len) ≪≫
    Functor.isoWhiskerLeft (sliceFunctor i ((shapeIndexFunctor n).obj K) ⋙ DeltaN.lift.{0} n).op
      (monoidPowerCutIso _ n a)

/-- In the direction of the morphisms the levels are the nerve of a category of families. -/
noncomputable def bimoduleSliceNerveIso (K : Fin (n + 1 + 1) → SimplexCategory) :
    bimoduleLevels n a (sliceFunctor (Fin.last n).castSucc K) ≅
      nerve (Fibre (Differences ((labelIndexFunctor n).obj K))
        ((cutSmash n a).obj (op (DeltaN.of ((shapeIndexFunctor n).obj K)))).card) :=
  eqToIso (by
      have h1 : sliceFunctor (Fin.last n).castSucc K ⋙ shapeIndexFunctor n =
          (Functor.const _).obj ((shapeIndexFunctor n).obj K) := by
        rw [← Functor.assoc, sliceFunctor_castSucc_comp_initFunctor,
          sliceFunctor_last_comp_initFunctor]
        rfl
      have h2 : sliceFunctor (Fin.last n).castSucc K ⋙ lengthIndexFunctor n = 𝟭 _ := by
        rw [← Functor.assoc, sliceFunctor_castSucc_comp_initFunctor, sliceFunctor_last_comp_eval]
      change chainsOf _ _ _ = chainsOf ((Functor.const _).obj _) ((Functor.const _).obj _) (𝟭 _)
      rw [h1, h2, sliceFunctor_castSucc_comp_eval]
      refine congrArg (fun S => chainsOf _ S _) ?_
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f =>
        ((cutSmash n a).map_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm) ≪≫
    chainsOfNerveIso (op ((labelIndexFunctor n).obj K))
      ((cutSmash n a).obj (op (DeltaN.of ((shapeIndexFunctor n).obj K))))

/-- In the direction of the labels the levels are those of the labelled cells. -/
noncomputable def bimoduleSliceCellsIso (K : Fin (n + 1 + 1) → SimplexCategory) :
    bimoduleLevels n a (sliceFunctor (Fin.last (n + 1)) K) ≅
      (sliceFunctor (1 : Fin (0 + 1 + 1)) fun _ => (lengthIndexFunctor n).obj K).op ⋙
        cellsType ((cutSmash n a).obj (op (DeltaN.of ((shapeIndexFunctor n).obj K)))).card :=
  eqToIso (by
      have h1 : sliceFunctor (Fin.last (n + 1)) K ⋙ shapeIndexFunctor n =
          (Functor.const _).obj ((shapeIndexFunctor n).obj K) := by
        rw [← Functor.assoc, sliceFunctor_last_comp_initFunctor]
        rfl
      have h2 : sliceFunctor (Fin.last (n + 1)) K ⋙ lengthIndexFunctor n =
          (Functor.const _).obj ((lengthIndexFunctor n).obj K) := by
        rw [← Functor.assoc, sliceFunctor_last_comp_initFunctor]
        rfl
      change chainsOf _ _ _ = chainsOf
        (sliceFunctor (1 : Fin (0 + 1 + 1)) (fun _ => (lengthIndexFunctor n).obj K) ⋙
          Pi.eval (fun _ : Fin (0 + 1 + 1) => SimplexCategory) 1).op
        ((Functor.const _).obj
          (FinPtd.of.{0} ((cutSmash n a).obj (op (DeltaN.of ((shapeIndexFunctor n).obj K)))).card))
        (sliceFunctor (1 : Fin (0 + 1 + 1)) (fun _ => (lengthIndexFunctor n).obj K) ⋙
          Pi.eval (fun _ : Fin (0 + 1 + 1) => SimplexCategory) 0).op
      rw [h1, h2, sliceFunctor_last_comp_eval]
      refine congrArg₂ (fun S T => chainsOf _ S T) ?_ rfl
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f =>
        ((cutSmash n a).map_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm) ≪≫
    (Functor.isoWhiskerLeft (sliceFunctor (1 : Fin (0 + 1 + 1))
      fun _ => (lengthIndexFunctor n).obj K).op (chainsOfCellsIso _)).symm

/-- The levels of every slice are those of the bimodules. -/
noncomputable def bimoduleSliceIso (k : SegalGamma) (i : Fin (n + 1 + 1))
    (K : Fin (n + 1 + 1) → SimplexCategory) :
    (sliceFunctor i K).op ⋙ (bimoduleChains n).obj k ≅
      bimoduleLevels n (FinPtd.ofGamma.{0}.obj k) (sliceFunctor i K) :=
  Functor.isoWhiskerLeft _ (bimoduleLevelsIso k)

/-- A sum of two chains without numbers and labels has only such chains. -/
theorem steps_mul_eq_one {l : SimplexCategory} {p N : ℕ}
    (x y : Fin N → Multiplicative (steps (Differences l) p)) (h : x * y = 1) : x = 1 := by
  funext b
  refine Multiplicative.toAdd.injective (Subtype.ext ?_)
  have h' : (Multiplicative.toAdd (x b)).1 + (Multiplicative.toAdd (y b)).1 = 0 :=
    congrArg (fun z => (Multiplicative.toAdd z).1) (congrFun h b)
  refine Prod.ext (Nat.add_eq_zero_iff.1 (congrArg Prod.fst h')).1
    (funext fun r => ?_)
  have hs := congrFun (congrArg Prod.snd h') r
  rw [Prod.snd_add, Pi.add_apply] at hs
  have hg : ((Multiplicative.toAdd (x b)).1.2 r).gap + ((Multiplicative.toAdd (y b)).1.2 r).gap =
      0 := congrArg Step.gap hs
  have hl := congrArg Step.lab hs
  rw [Step.lab_add, if_pos hg] at hl
  exact Step.ext (Nat.add_eq_zero_iff.1 hg).1 (Differences.eq_zero_of_add_eq_zero _ _ hl)

/-- A morphism between simplices of dimension `0` is an isomorphism. -/
theorem isIso_of_len_eq_zero {a b : SimplexCategory} (f : a ⟶ b) (ha : a.len = 0)
    (hb : b.len = 0) : IsIso f := by
  obtain rfl : a = ⦋0⦌ := SimplexCategory.ext ha
  obtain rfl : b = ⦋0⦌ := SimplexCategory.ext hb
  exact ⟨⟨𝟙 _, SimplexCategory.isTerminalZero.hom_ext _ _,
    SimplexCategory.isTerminalZero.hom_ext _ _⟩⟩

/-- An index `0` before the labels leaves no choice of labels. -/
theorem bijective_mapFibre_mk₀ {l l' : SimplexCategory} (φ : l' ⟶ l) {p : ℕ} (hp : p = 0)
    (N : ℕ) : Function.Bijective fun x : ComposableArrows (Fibre (Differences l) N) p =>
      x ⋙ mapFibre (Differences.restrict φ) N := by
  subst hp
  refine ⟨fun x y h => chain_ext (fun r => ?_) fun r hr => absurd hr (Nat.not_lt_zero r),
    fun y => ⟨ComposableArrows.mk₀ ⟨(y.obj 0).mem⟩, chain_ext (fun r => ?_)
      fun r hr => absurd hr (Nat.not_lt_zero r)⟩⟩
  · exact congrArg (fun z : ComposableArrows (Fibre (Differences l') N) 0 => (z.obj r).mem) h
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

variable (n) in
/-- The levels do not vary behind an index `0`. -/
theorem bijective_bimoduleChains_freeze (k : SegalGamma) (i : Fin (n + 1 + 1))
    (K L : Fin (n + 1 + 1) → SimplexCategory) :
    Function.Bijective
      (((bimoduleChains n).obj k).map ((freezeFunctor i K).map (toZero L)).op) := by
  let a := FinPtd.ofGamma.{0}.obj k
  have hfix : ∀ j, j < i → IsIso ((freezeFunctor i K).map (toZero L) j) := fun j hj => by
    have key : ∀ (F : (Fin (n + 1 + 1) → SimplexCategory) ⥤ SimplexCategory),
        F = (Functor.const _).obj (K j) → IsIso (F.map (toZero L)) := by
      rintro F rfl
      exact inferInstanceAs (IsIso (𝟙 (K j)))
    exact key (if j < i then (Functor.const _).obj (K j)
      else if j = i then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + 1 + 1) => SimplexCategory) j) (if_pos hj)
  induction i using Fin.lastCases with
  | cast i =>
    induction i using Fin.lastCases with
    | cast i =>
      have hcard : ∀ L, IsEmpty (Fin (shapeCard n k (bimoduleShape
          ((freezeFunctor i.castSucc.castSucc K).obj L)))) := fun L => ⟨fun z => by
        obtain ⟨⟨_, z⟩, -⟩ := finProdFinEquiv.surjective z
        obtain ⟨c, -⟩ := (DeltaN.cellEquiv _).surjective z
        exact absurd (c i).2 (not_lt.2
          ((len_freezeFunctor_obj_self i.castSucc.castSucc K L).le.trans (Nat.zero_le _)))⟩
      have hs : ∀ L, Subsingleton (((bimoduleChains n).obj k).obj
          (op ((freezeFunctor i.castSucc.castSucc K).obj L))) := fun L => by
        have := hcard L
        exact (chainsEquiv _ _ (shapeCard n k (bimoduleShape
          ((freezeFunctor i.castSucc.castSucc K).obj L)))).subsingleton
      exact ⟨fun x y _ => (hs _).elim x y,
        fun y => ⟨(chainsEquiv _ _ _).symm fun _ => 1, (hs _).elim _ y⟩⟩
    | last =>
      let f := (freezeFunctor (Fin.last n).castSucc K).map (toZero L)
      have hI : IsIso ((cutSmash n a).map ((DeltaN.lift.{0} n).map
          ((shapeIndexFunctor n).map f)).op) := by
        have : IsIso ((shapeIndexFunctor n).map f) :=
          (isIso_pi_iff _).2 fun j => hfix j.castSucc.castSucc
            (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last j))
        infer_instance
      have hj : ∀ L', ((lengthIndexFunctor n).obj
          ((freezeFunctor (Fin.last n).castSucc K).obj L')).len = 0 := fun L' =>
        len_freezeFunctor_obj_self (Fin.last n).castSucc K L'
      have hT : IsIso ((lengthIndexFunctor n).map f) :=
        isIso_of_len_eq_zero _ (hj _) (hj _)
      have h1 : Function.Bijective ((bimoduleLevels n a (𝟭 _)).map f.op) := by
        change Function.Bijective ((nerve _).map ((lengthIndexFunctor n).map f).op ∘
          ((fibreNerve.obj _).map ((cutSmash n a).map ((DeltaN.lift.{0} n).map
            ((shapeIndexFunctor n).map f)).op)).app _ ∘
          fun x : ComposableArrows (Fibre _ _) _ => x ⋙ mapFibre _ _)
        exact ((isIso_iff_bijective _).1 inferInstance).comp
          (((isIso_iff_bijective _).1 inferInstance).comp (bijective_mapFibre_mk₀ _ (hj _) _))
      refine (congrArg Function.Bijective (funext fun x => ?_)).mpr h1
      exact NatTrans.naturality_apply (bimoduleLevelsIso k).hom f.op x
  | last =>
    have : IsIso ((freezeFunctor (Fin.last (n + 1)) K).map (toZero L)) :=
      (isIso_pi_iff _).2 (Fin.lastCases
        (motive := fun j => IsIso ((freezeFunctor (Fin.last (n + 1)) K).map (toZero L) j))
        (isIso_of_len_eq_zero _ (len_freezeFunctor_obj_self _ K _)
          (len_freezeFunctor_obj_self _ K _)) fun j => hfix _ (Fin.castSucc_lt_last j))
    exact (isIso_iff_bijective _).1 inferInstance

variable (n) in
/-- The bimodules of labelled families form, at every `⟨k⟩`, a complete fold Segal space. -/
theorem isCompleteNFoldSegal_labelledBimodules (k : SegalGamma) :
    IsCompleteNFoldSegal ((labelledBimodules n).obj k) := by
  let a := FinPtd.ofGamma.{0}.obj k
  have hc : ∀ (i : Fin (n + 1 + 1)) (K : Fin (n + 1 + 1) → SimplexCategory),
      IsCompleteSegalSpace (((sliceFunctor i K).op ⋙ (bimoduleChains n).obj k) ⋙ discrete) := by
    intro i K
    refine IsCompleteSegalSpace.of_iso
      (Functor.isoWhiskerRight (bimoduleSliceIso k i K) discrete).symm ?_
    induction i using Fin.lastCases with
    | cast i =>
      induction i using Fin.lastCases with
      | cast i =>
        exact IsCompleteSegalSpace.of_iso
          (Functor.isoWhiskerRight (bimoduleSliceShapeIso a i K) discrete).symm
          (isCompleteSegalSpace_monoidSlice steps_mul_eq_one i _)
      | last =>
        exact IsCompleteSegalSpace.of_iso
          (Functor.isoWhiskerRight (bimoduleSliceNerveIso a K) discrete).symm
          ((isCompleteSegalSpace_nerve_comp_discrete_iff _).2 fun x y f hf =>
            fibre_iso_eq_eqToHom Differences.eq_zero_of_add_eq_zero x y f hf)
    | last =>
      exact IsCompleteSegalSpace.of_iso
        (Functor.isoWhiskerRight (bimoduleSliceCellsIso a K) discrete).symm
        (isCompleteSegalSpace_cells_one _ _)
  exact ⟨(isNFoldSegal_comp_discrete_iff _).2
    ⟨fun i K => ((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible _).1 (hc i K)).1,
      bijective_bimoduleChains_freeze n k⟩, fun _ => discrete_kanComplex _,
    fun i => (satisfiesCSS_comp_discrete_iff _ i).2 fun K => hc i (zeroAfter i K)⟩

end HigherCat
