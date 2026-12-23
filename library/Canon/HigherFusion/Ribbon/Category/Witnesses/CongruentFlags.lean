import Canon.HigherCat.DwyerKan.Witnesses.Discrete
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherCat.KMonoidal.Witnesses.DwyerKan
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherFusion.Ribbon.ColourLevels
import Canon.Lemmas.HigherFusion.Ribbon.Examples.FlaggedExample

/-!
# A flagged ribbon category whose flags come from no monoidal category

For a surjective homomorphism `f : A → B` of abelian groups label the gaps by elements of `A` at
the intervals of heights, so that all the labels of a gap have one image in `B`.  These sequences
of labellings form a flagged ribbon category that is completed by the twice delooped group `B`.

A Dwyer–Kan equivalence from a 2-monoidal complete category to it would lift the elements of `B`
to `A` compatibly with sums.  There is none if `b + b = 0` for some `b`, but not for any element of
`A` over `b`, as in the reduction of the integers modulo `4` to those modulo `2`.

## Main definitions and results

* `HigherFusion.CongruentFlags.category`, `HigherFusion.CongruentFlags.isDwyerKanEquivalence_image`
* `HigherFusion.CongruentFlags.ribbon`: the flagged ribbon category.
* `HigherFusion.CongruentFlags.not_exists_isKMonoidal`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat Limits NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherFusion

/-! ### Levels with one element behind a `0` -/

section BehindOne

universe u

variable {n : ℕ} {S T : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u} (φ : S ⟶ T)

/-- A map of diagrams of sets, behind a `1` at the first place. -/
def behindOneMap : behindOne S ⟶ behindOne T where
  app K := φ.app (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  naturality _ _ _ := φ.naturality _

/-- Over levels with one element behind a `0` at the first place a map is a Dwyer–Kan equivalence
if it is one behind a `1`. -/
theorem isDwyerKanEquivalence_of_behindOneMap [hne : Nonempty (S.obj (op (zeroIndex _)))]
    (hS : ∀ K, Subsingleton (S.obj (op ((consFunctor n).obj (⦋0⦌, K)))))
    (hT : ∀ K, Subsingleton (T.obj (op ((consFunctor n).obj (⦋0⦌, K)))))
    (h : IsDwyerKanEquivalence (Functor.whiskerRight (behindOneMap φ) discrete)) :
    IsDwyerKanEquivalence (n := n + 1) (Functor.whiskerRight φ discrete) := by
  refine ⟨fun y => ⟨hne.some, ?_⟩, fun x x' => ?_⟩
  · have h₀ : (consFunctor n).obj (⦋0⦌, zeroIndex n) = zeroIndex (n + 1) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have : Subsingleton (T.obj (op (zeroIndex (n + 1)))) := h₀ ▸ hT _
    exact this.elim (φ.app _ hne.some) y ▸ IsEquivalentObj.refl (T ⋙ discrete) _
  · let e {F : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u} :
        (curry (F ⋙ discrete)) _⦋1⦌ ≅ behindOne F ⋙ discrete :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun {K L} φ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
    have w : homSpaceMap (Functor.whiskerRight φ discrete) x x' ≫
        (homSpaceFstIso (T ⋙ discrete) (fun K _ => hT K) _ _).hom ≫ e.hom =
      ((homSpaceFstIso (S ⋙ discrete) (fun K _ => hS K) x x').hom ≫ e.hom) ≫
        Functor.whiskerRight (behindOneMap φ) discrete :=
      congrArg (· ≫ e.hom) (hoPullbackFunctor.map_fst _ _ _ _ _)
    refine IsDwyerKanEquivalence.of_comp_isIso
      ((homSpaceFstIso (T ⋙ discrete) (fun K _ => hT K) _ _).hom ≫ e.hom) ?_
    rw [w]
    exact h.isIso_comp _

end BehindOne

namespace CongruentFlags

/-! ### The category -/

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- The labellings by elements of `A`, ordered by having the same image in `B`. -/
@[ext]
structure Labelling (_ : A →+ B) (m : (Fin 2 → SimplexCategory)ᵒᵖ) where
  /-- The labelling. -/
  as : (barSet 2 A).obj m

variable (f : A →+ B)

instance (m : (Fin 2 → SimplexCategory)ᵒᵖ) : Preorder (Labelling f m) where
  le x y := ∀ P Q, f (x.as.1 P Q) = f (y.as.1 P Q)
  le_refl _ _ _ := rfl
  le_trans _ _ _ h h' P Q := (h P Q).trans (h' P Q)

/-- The sequences of labellings with one image, with the operators acting termwise and on the
index. -/
def flagSet : ((Fin 2 → SimplexCategory) × SimplexCategory)ᵒᵖ ⥤ Type where
  obj y := ComposableArrows (Labelling f (op y.unop.1)) y.unop.2.len
  map {y z} g := TypeCat.ofHom fun c => (SimplexCategory.toCat.map g.unop.2).toFunctor ⋙ c ⋙
    Monotone.functor (f := fun β : Labelling f (op y.unop.1) =>
      (⟨(barSet 2 A).map g.unop.1.op β.as⟩ : Labelling f (op z.unop.1))) fun _ _ h _ _ => h _ _
  map_id y := by
    ext c
    exact functor_ext_of_preorder fun t => rfl
  map_comp g h := by
    ext c
    exact functor_ext_of_preorder fun t => rfl

/-- The category on the labellings, delooped twice. -/
def category : NUpleSimplicialSpace.{0} 3 :=
  (splitLast 2).op ⋙ flagSet f ⋙ discrete

/-- Without cells in one of the first directions there is one sequence of labellings. -/
theorem subsingleton_flagSet {m : Fin 2 → SimplexCategory} {i : Fin 2} (h : (m i).len = 0)
    (n : SimplexCategory) : Subsingleton ((flagSet f).obj (op (m, n))) :=
  ⟨fun _ _ => functor_ext_of_preorder fun _ => Labelling.ext
    ((barSet.eq_zero_of_len_eq_zero h _).trans (barSet.eq_zero_of_len_eq_zero h _).symm)⟩

/-- The sequence of zero labellings. -/
def zeroFlags (y : ((Fin 2 → SimplexCategory) × SimplexCategory)ᵒᵖ) : (flagSet f).obj y :=
  (Functor.const _).obj ⟨barSet.zero A _⟩

/-- A slice in the last direction is the nerve of a preorder. -/
theorem category_slice_last (x : Fin 3 → SimplexCategory) :
    (category f).slice (Fin.last 2) x =
      nerve (Labelling f (op ((initFunctor 2).obj x))) ⋙ discrete := by
  have e₁ : sliceFunctor (Fin.last 2) x ⋙ splitLast 2 =
      ((Functor.const SimplexCategory).obj ((initFunctor 2).obj x)).prod'
        (𝟭 SimplexCategory) := by
    show (sliceFunctor (Fin.last 2) x ⋙ initFunctor 2).prod'
      (sliceFunctor (Fin.last 2) x ⋙ Pi.eval _ (Fin.last 2)) = _
    rw [sliceFunctor_last_comp_initFunctor, sliceFunctor_last_comp_eval]
  have e₂ : (((Functor.const SimplexCategory).obj ((initFunctor 2).obj x)).prod'
      (𝟭 SimplexCategory)).op ⋙ flagSet f = nerve (Labelling f (op ((initFunctor 2).obj x))) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun l l' g => ?_
    show _ = 𝟙 _ ≫ (nerve (Labelling f (op ((initFunctor 2).obj x)))).map g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    ext c
    exact functor_ext_of_preorder fun t => rfl
  show ((sliceFunctor (Fin.last 2) x ⋙ splitLast 2).op ⋙ flagSet f) ⋙ discrete = _
  rw [e₁, e₂]

/-- In the first directions sequences of labellings glue term by term. -/
theorem flagSet_slice_isStrictSegal (i : Fin 2) (m : Fin 2 → SimplexCategory)
    (n : SimplexCategory) :
    SSet.IsStrictSegal (((sliceFunctor i m).prod' ((Functor.const SimplexCategory).obj n)).op ⋙
      flagSet f : SSet.{0}) := by
  rw [isStrictSegal_iff_forall_isPullback]
  intro a b
  rw [isPullback_glue_iff]
  intro y z _
  choose g hg using fun t => (barSet_slice_existsUnique_glue A i m a b (y.obj t).as
    (z.obj t).as).exists
  have hmono : Monotone fun t => (⟨g t⟩ : Labelling f _) := fun t t' h P Q => by
    have key := fun s => (congrArg f (barSet.apply_eq_add _ _ i a
      (sliceFunctor_map_front_val i m a b) (sliceFunctor_map_back_val i m a b)
      (sliceFunctor_len_front i m a b) (sliceFunctor_len_back i m a b) (g s) P Q)).trans
        (map_add f _ _)
    have part {k : SimplexCategory} {u v u' v' : (barSet 2 A).obj (op ((sliceFunctor i m).obj k))}
        (e : u = v) (e' : u' = v') (h : (⟨v⟩ : Labelling f _) ≤ ⟨v'⟩) P Q :
        f (u.1 P Q) = f (u'.1 P Q) := by
      subst e e'
      exact h P Q
    exact (key t).trans ((congrArg₂ (· + ·) (part (hg t).1 (hg t').1 (y.map (homOfLE h)).le _ _)
      (part (hg t).2 (hg t').2 (z.map (homOfLE h)).le _ _)).trans (key t').symm)
  refine ⟨hmono.functor, ⟨?_, ?_⟩, fun x' hx' => ?_⟩
  · exact functor_ext_of_preorder fun t => Labelling.ext (hg t).1
  · exact functor_ext_of_preorder fun t => Labelling.ext (hg t).2
  · exact functor_ext_of_preorder fun t => Labelling.ext <|
      (barSet_slice_existsUnique_glue A i m a b (y.obj t).as (z.obj t).as).unique
        ⟨congrArg (fun c : ComposableArrows _ _ => (c.obj t).as) hx'.1,
          congrArg (fun c : ComposableArrows _ _ => (c.obj t).as) hx'.2⟩ (hg t)

/-- It is a triple Segal space. -/
theorem isNFoldSegal_category : IsNFoldSegal (category f) := by
  refine ⟨fun i x => ?_, fun i x => ?_⟩ <;> induction i using Fin.lastCases
  · rw [category_slice_last]
    exact isSegalSpace_comp_discrete_of_isStrictSegal _
  · rename_i i
    have e : sliceFunctor i.castSucc x ⋙ splitLast 2 =
        (sliceFunctor i ((initFunctor 2).obj x)).prod'
          ((Functor.const SimplexCategory).obj (x (Fin.last 2))) := by
      show (sliceFunctor i.castSucc x ⋙ initFunctor 2).prod'
        (sliceFunctor i.castSucc x ⋙ Pi.eval _ (Fin.last 2)) = _
      rw [sliceFunctor_castSucc_comp_initFunctor, sliceFunctor_castSucc_comp_eval]
    show IsSegalSpace (((sliceFunctor i.castSucc x ⋙ splitLast 2).op ⋙ flagSet f) ⋙ discrete)
    rw [e]
    have := flagSet_slice_isStrictSegal f i ((initFunctor 2).obj x) (x (Fin.last 2))
    exact isSegalSpace_comp_discrete_of_isStrictSegal _
  · exact isEssentiallyConstant_freeze_last _ x
  · rename_i i
    intro y
    have := fun z => subsingleton_flagSet f (i := i)
      (m := (initFunctor 2).obj ((freezeFunctor i.castSucc x).obj z))
      (freezeFunctor_len_self i.castSucc x z) ((freezeFunctor i.castSucc x).obj z (Fin.last 2))
    exact (isWeakEquivalence_discrete_map_iff _).2
      ⟨fun a b _ => (this _).elim a b, fun b => ⟨zeroFlags f _, (this _).elim _ b⟩⟩

/-- It is connected in the delooping directions. -/
theorem isJConnected_category : IsJConnected 1 (category f) := fun i hi k => by
  obtain rfl : i = (1 : Fin 2).castSucc := Fin.ext hi
  have := subsingleton_flagSet f (i := 1)
    (m := (initFunctor 2).obj ((freezeFunctor (1 : Fin 2).castSucc fun _ => ⦋1⦌).obj k))
    (freezeFunctor_len_self (1 : Fin 2).castSucc (fun _ => ⦋1⦌) k)
    ((freezeFunctor (1 : Fin 2).castSucc fun _ => ⦋1⦌).obj k (Fin.last 2))
  exact (isWeakEquivalence_toUnit_discrete_iff _).2
    ⟨{ default := zeroFlags f _, uniq := fun _ => this.elim _ _ }⟩

/-! ### The completion -/

/-- The image of a labelling. -/
def imageOf {m : (Fin 2 → SimplexCategory)ᵒᵖ} (β : (barSet 2 A).obj m) : (barSet 2 B).obj m :=
  ⟨fun P Q => f (β.1 P Q), fun P Q h => (congrArg f (β.2.1 P Q h)).trans (map_zero f),
    fun i P Q y hP hQ => (congrArg f (β.2.2 i P Q y hP hQ)).trans (map_add f _ _)⟩

/-- The common image of a sequence of labellings. -/
def image : (splitLast 2).op ⋙ flagSet f ⟶ (initFunctor 2).op ⋙ barSet 2 B where
  app K := TypeCat.ofHom fun c => imageOf f (c.obj 0).as
  naturality K L g := by
    ext c
    exact Subtype.ext (funext fun P => funext fun Q =>
      ((c.map (homOfLE (Fin.zero_le ((g.unop (Fin.last 2)).toOrderHom 0)))).le _ _).symm)

/-- Taking the common image is a Dwyer–Kan equivalence to the twice delooped group `B`. -/
theorem isDwyerKanEquivalence_image (hf : Function.Surjective f) : IsDwyerKanEquivalence
    (Functor.whiskerRight (image f) discrete : category f ⟶ GroupExample.category B) := by
  have hB {m : Fin 2 → SimplexCategory} {i : Fin 2} (h : (m i).len = 0) :
      Subsingleton ((barSet 2 B).obj (op m)) :=
    ⟨fun a b => (barSet.eq_zero_of_len_eq_zero h a).trans (barSet.eq_zero_of_len_eq_zero h b).symm⟩
  have : Nonempty (((splitLast 2).op ⋙ flagSet f).obj (op (zeroIndex 3))) := ⟨zeroFlags f _⟩
  refine isDwyerKanEquivalence_of_behindOneMap (image f)
    (fun K => subsingleton_flagSet f (i := 0) rfl _) (fun K => hB (i := 0) rfl) ?_
  have : Nonempty ((behindOne ((splitLast 2).op ⋙ flagSet f)).obj (op (zeroIndex 2))) :=
    ⟨zeroFlags f _⟩
  refine isDwyerKanEquivalence_of_behindOneMap (behindOneMap (image f))
    (fun K => subsingleton_flagSet f (i := 1) rfl _) (fun K => hB (i := 1) rfl) ?_
  -- behind two `1` a labelling is an element
  let grid (K : Fin 1 → SimplexCategory) : Fin 2 → SimplexCategory :=
    (initFunctor 2).obj ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, K)))
  have hg K j : (grid K j).len = 1 := by fin_cases j <;> rfl
  let S := behindOne (behindOne ((splitLast 2).op ⋙ flagSet f))
  let v {K : Fin 1 → SimplexCategory} (c : ComposableArrows (Labelling f (op (grid K))) (K 0).len)
    (t : Fin ((K 0).len + 1)) : A := (c.obj t).as.1 (GridVertex.low _) (GridVertex.high _)
  have ext {K : Fin 1 → SimplexCategory} (c c' : S.obj (op K))
      (h : ∀ t, v (K := K) c t = v (K := K) c' t) : c = c' :=
    functor_ext_of_preorder fun t => Labelling.ext (barSet.ext_of_len_eq_one (hg K) (h t))
  have map {K L : Fin 1 → SimplexCategory} (g : L ⟶ K) (c : S.obj (op K)) (t) :
      v (K := L) (S.map g.op c) t = v (K := K) c ((g 0).toOrderHom t) := by
    let c' : ComposableArrows (Labelling f (op (grid K))) (K 0).len := c
    exact congrArg₂ (c'.obj ((g 0).toOrderHom t)).as.1 (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
  have real {K : Fin 1 → SimplexCategory} (w : Fin ((K 0).len + 1) → A)
      (hw : ∀ t t', f (w t) = f (w t')) : ∃ c : S.obj (op K), ∀ t, v (K := K) c t = w t := by
    choose β hβ using fun t => barSet.exists_apply_low_high_eq (hg K) (w t)
    have hm : Monotone fun t => (⟨β t⟩ : Labelling f (op (grid K))) := fun t t' _ P Q =>
      congrArg (fun β : (barSet 2 B).obj _ => β.1 P Q) (barSet.ext_of_len_eq_one (hg K)
        (x := imageOf f (β t)) (y := imageOf f (β t'))
        ((congrArg f (hβ t)).trans ((hw t t').trans (congrArg f (hβ t')).symm)))
    exact ⟨hm.functor, hβ⟩
  let T := behindOne (behindOne ((initFunctor 2).op ⋙ barSet 2 B))
  let u {K : Fin 1 → SimplexCategory} (c : (barSet 2 B).obj (op (grid K))) : B :=
    c.1 (GridVertex.low _) (GridVertex.high _)
  have map' {K L : Fin 1 → SimplexCategory} (g : L ⟶ K) (c : T.obj (op K)) :
      u (K := L) (T.map g.op c) = u (K := K) c := by
    let c' : (barSet 2 B).obj (op (grid K)) := c
    exact congrArg₂ c'.1 (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
  refine isDwyerKanEquivalence_whiskerRight_discrete _ (fun y => ?_) fun x x' K e' h => ?_
  · obtain ⟨a, ha⟩ := hf (u (K := zeroIndex 1) y)
    obtain ⟨c, hc⟩ := real (K := zeroIndex 1) (fun _ => a) fun _ _ => rfl
    exact ⟨c, barSet.ext_of_len_eq_one (hg _) ((congrArg f (hc 0)).trans ha)⟩
  · have h₀ := (map' _ e').symm.trans ((congrArg (u (K := (consFunctor 0).obj (⦋0⦌, K))) h.1).trans
      (map' _ _))
    have h₁ := (map' _ e').symm.trans ((congrArg (u (K := (consFunctor 0).obj (⦋0⦌, K))) h.2).trans
      (map' _ _))
    let w : Fin (((consFunctor 0).obj (⦋1⦌, K) 0).len + 1) → A := fun t =>
      if t = 0 then v (K := zeroIndex 1) x 0 else v (K := zeroIndex 1) x' 0
    have hw t : f (w t) = u (K := (consFunctor 0).obj (⦋1⦌, K)) e' := by
      dsimp only [w]
      split_ifs
      exacts [h₀.symm, h₁.symm]
    have joins (e : S.obj (op ((consFunctor 0).obj (⦋1⦌, K)))) :
        JoinsObjects x x' K e ↔ ∀ t, v (K := (consFunctor 0).obj (⦋1⦌, K)) e t = w t := by
      refine ⟨fun h t => ?_, fun h => ⟨ext _ _ fun t => ?_, ext _ _ fun t => ?_⟩⟩
      · fin_cases t
        · exact (map _ e 0).symm.trans ((congrArg
            (v (K := (consFunctor 0).obj (⦋0⦌, K)) · 0) h.1).trans (map _ x 0))
        · exact (map _ e 0).symm.trans ((congrArg
            (v (K := (consFunctor 0).obj (⦋0⦌, K)) · 0) h.2).trans (map _ x' 0))
      · obtain rfl : t = 0 := Fin.ext (Nat.lt_one_iff.1 t.2)
        exact (map _ e 0).trans ((h 0).trans (map (toZero _) x 0).symm)
      · obtain rfl : t = 0 := Fin.ext (Nat.lt_one_iff.1 t.2)
        exact (map _ e 0).trans ((h (1 : Fin 2)).trans (map (toZero _) x' 0).symm)
    obtain ⟨c, hc⟩ := real w fun t t' => (hw t).trans (hw t').symm
    exact ⟨c, ⟨(joins c).2 hc, barSet.ext_of_len_eq_one (hg _) ((congrArg f (hc 0)).trans (hw 0))⟩,
      fun e he => ext _ _ fun t => ((joins e).1 he.1 t).trans (hc t).symm⟩

/-! ### The ribbon category -/

/-- The image of a pulled back sequence of labellings with one image is pulled back by fluxes. -/
theorem map_pullAt {J K : Cell} (g : TubeMap J K)
    (φ : Fin (K.len 2 + 1) → (GroupExample.boxes A).obj (op K))
    (hφ : ∀ k P Q, f ((φ k).1 P Q) = f ((φ 0).1 P Q)) (j : Fin (J.len 2 + 1)) (P Q : J.GridPoint) :
    f ((FlaggedExample.pullAt g φ j).1 P Q) = ∑ q, g.flux q P Q • f ((φ 0).1 q.lo q.hi) := by
  change f (∑ k, ∑ q : K.GapIndex, g.slabFlux j k q P Q • (φ k).1 q.lo q.hi) = _
  simp only [map_sum, map_zsmul, hφ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_smul, g.sum_slabFlux]

/-- The sequences of labellings with one image on cells, pulled back along tubes. -/
def flags : Cellᵒᵖ ⥤ Type where
  obj J := ComposableArrows (Labelling f (op fun i : Fin 2 => ⦋J.unop.len i.castSucc⦌))
    (J.unop.len 2)
  map {J K} g := TypeCat.ofHom fun c => Monotone.functor (f := fun j =>
    (⟨FlaggedExample.pullAt g.unop (fun k => (c.obj k).as) j⟩ :
      Labelling f (op fun i : Fin 2 => ⦋K.unop.len i.castSucc⦌))) fun j j' _ P Q => by
    have h := map_pullAt f g.unop (fun k => (c.obj k).as)
      fun k P Q => ((c.map (homOfLE (Fin.zero_le k))).le P Q).symm
    exact (h j P Q).trans (h j' P Q).symm
  map_id J := by
    ext c
    exact functor_ext_of_preorder fun j => Labelling.ext
      (congrArg (fun d : ComposableArrows _ _ => (d.obj j).as) (ConcreteCategory.congr_hom
        ((FlaggedExample.flags A).map_id J) (Codiscrete.functor fun k => (c.obj k).as)))
  map_comp g h := by
    ext c
    exact functor_ext_of_preorder fun j => Labelling.ext
      (congrArg (fun d : ComposableArrows _ _ => (d.obj j).as) (ConcreteCategory.congr_hom
        ((FlaggedExample.flags A).map_comp g h) (Codiscrete.functor fun k => (c.obj k).as)))

/-- On the operators of cells the sequences are those of the category. -/
def flagsIso : BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ flags f ≅
    BoxCell.toIndex.op ⋙ (splitLast 2).op ⋙ flagSet f :=
  NatIso.ofComponents (fun J => Iso.refl _) fun {J K} e => by
    exact ConcreteCategory.hom_ext _ _ fun c => functor_ext_of_preorder fun j =>
      Labelling.ext (Subtype.ext (funext fun P => funext fun Q =>
        FlaggedExample.pullAt_tube e.unop (fun k => (c.obj k).as) j P Q))

/-- The flagged ribbon category. -/
def ribbon (hf : Function.Surjective f) : RotatedPictureExtension where
  Y := category f
  isPresentation := ⟨isNFoldSegal_category f, isJConnected_category f, GroupExample.category B, _,
    isDwyerKanEquivalence_image f hf, GroupExample.isKMonoidal_category B,
    GroupExample.hasAdjoints_category B⟩
  G := Picture.forget.op ⋙ flags f ⋙ discrete
  kanComplex _ := discrete_kanComplex _
  comparison := coherentNat.ofNatTrans (Functor.whiskerRight (flagsIso f).hom discrete)
  isWeakEquivalence_comparison J := by
    have : IsIso ((Functor.whiskerRight (flagsIso f).hom discrete).app J) :=
      inferInstanceAs (IsIso (discrete.map ((flagsIso f).hom.app J)))
    have h : coherentNat.component
        (coherentNat.ofNatTrans (Functor.whiskerRight (flagsIso f).hom discrete)) J =
        (Functor.whiskerRight (flagsIso f).hom discrete).app J := by
      let F := BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ flags f ⋙ discrete
      ext c x
      exact congrArg (fun g : F.obj J ⟶ F.obj J =>
        ((Functor.whiskerRight (flagsIso f).hom discrete).app J).app c (g.app c x)) (F.map_id J)
    exact h ▸ @isWeakEquivalence_of_isIso _ _ _ this

/-! ### No monoidal category is completed to it -/

/-- In a connected triple Segal space a component at one colour is at all colours of some
component. -/
theorem exists_mapπ₀_colourEdge {Y : NUpleSimplicialSpace.{0} 3} (hY : IsNFoldSegal Y)
    (hc : IsJConnected 1 Y) (k : Fin 3 → SimplexCategory)
    (s : SSet.π₀ (Y.obj (op (colourIndex (k 2))))) :
    ∃ t : SSet.π₀ (Y.obj (op k)), ∀ i, SSet.mapπ₀ (Y.map (colourEdge k i).op) t = s := by
  obtain ⟨t, ht⟩ := (isWeakEquivalence_toColourLevels hY hc k).bijective_mapπ₀.2
    (SSet.mapπ₀ (Pi.lift fun _ => 𝟙 _) s)
  refine ⟨t, fun i => ?_⟩
  have h := congrArg (SSet.mapπ₀ (Pi.π _ i)) ht
  rwa [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, toColourLevels, Pi.lift_π, Pi.lift_π,
    SSet.mapπ₀_id_apply] at h

/-- There is no Dwyer–Kan equivalence from a 2-monoidal complete category if some `b` with
`b + b = 0` has no lift with this property. -/
theorem not_exists_isKMonoidal (hf : Function.Surjective f) {b : B} (hb : b + b = 0)
    (h : ∀ a, f a = b → a + a ≠ 0) : ¬ ∃ (T : NUpleSimplicialSpace.{0} 3) (c : T ⟶ category f),
      IsDwyerKanEquivalence c ∧ IsKMonoidal 2 0 T := by
  rintro ⟨T, c, hc, hT⟩
  have hB := GroupExample.isKMonoidal_category B
  obtain ⟨x, -⟩ := hc.1 (zeroFlags f _)
  let k₁ := colourIndex ⦋0⦌
  let k₂ : Fin 3 → SimplexCategory := ![⦋2⦌, ⦋1⦌, ⦋0⦌]
  let p : category f ⟶ GroupExample.category B := Functor.whiskerRight (image f) discrete
  have hw : Function.Bijective (SSet.mapπ₀ ((c ≫ p).app (op k₁))) := by
    have h := hT.isWeakEquivalence_app_loopIndex (n := 1) hB
      (hc.comp_of_isNFoldSegal (isDwyerKanEquivalence_image f hf) hB.1.1) x fun _ => ⦋0⦌
    rw [show loopIndex (n := 1) 2 (fun _ => ⦋0⦌) = k₁ from funext fun j => by
        fin_cases j <;> rfl] at h
    exact h.bijective_mapπ₀
  have hk (j : Fin 2) : ((initFunctor 2).obj k₁ j).len = 1 := by fin_cases j <;> rfl
  -- the labelling of a component, and its value at an index of one colour
  let β (K : Fin 3 → SimplexCategory) (s : SSet.π₀ (T.obj (op K))) :
      (barSet 2 A).obj (op ((initFunctor 2).obj K)) :=
    ((π₀DiscreteEquiv (((splitLast 2).op ⋙ flagSet f).obj (op K))
      (SSet.mapπ₀ (c.app (op K)) s)).obj 0).as
  have hβ {K L : Fin 3 → SimplexCategory} (g : L ⟶ K) (s : SSet.π₀ (T.obj (op K)))
      (hg : (g 2).toOrderHom 0 = 0) :
      β L (SSet.mapπ₀ (T.map g.op) s) = (barSet 2 A).map ((initFunctor 2).map g).op (β K s) := by
    induction s with | _ s
    have h := congrArg (fun φ : T.obj (op K) ⟶ (category f).obj (op L) => φ.app (op ⦋0⦌) s)
      (c.naturality g.op)
    refine (congrArg (fun γ : ComposableArrows (Labelling f (op ((initFunctor 2).obj L)))
      (L (Fin.last 2)).len => (γ.obj 0).as) h).trans ?_
    let γ : ComposableArrows (Labelling f (op ((initFunctor 2).obj K))) (K (Fin.last 2)).len :=
      (c.app (op K)).app (op ⦋0⦌) s
    exact congrArg (fun i => (barSet 2 A).map ((initFunctor 2).map g).op (γ.obj i).as) hg
  let v (s : SSet.π₀ (T.obj (op k₁))) : A := (β k₁ s).1 (GridVertex.low _) (GridVertex.high _)
  have hinj {s s'} (e : f (v s) = f (v s')) : s = s' := by
    refine hw.1 ((π₀DiscreteEquiv _).injective ?_)
    induction s with | _ s
    induction s' with | _ s'
    exact barSet.ext_of_len_eq_one hk e
  obtain ⟨s, hs⟩ : ∃ s, f (v s) = b := by
    obtain ⟨γ, hγ⟩ := barSet.exists_apply_low_high_eq hk b
    obtain ⟨s, hs⟩ := hw.2 ((π₀DiscreteEquiv _).symm γ)
    have h := (congrArg (π₀DiscreteEquiv _) hs).trans (Equiv.apply_symm_apply _ γ)
    refine ⟨s, (Eq.trans ?_ (congrArg (fun γ : (barSet 2 B).obj _ =>
      γ.1 (GridVertex.low _) (GridVertex.high _)) h)).trans hγ⟩
    induction s with | _ s
    rfl
  obtain ⟨t, ht⟩ := exists_mapπ₀_colourEdge hT.1.1 (hT.2 1 rfl) k₂ s
  let l : k₁ ⟶ k₂ := Fin.cases (SimplexCategory.δ 1) (Fin.cases (𝟙 ⦋1⦌) (Fin.cases (𝟙 ⦋0⦌)
    fun i => i.elim0))
  let t' := SSet.mapπ₀ (T.map l.op) t
  have hl : v t' = v s + v s := by
    let pt (i : Fin 3) (j : Fin 2) : GridVertex ((initFunctor 2).obj k₂) := fun m => match m with
      | 0 => i
      | 1 => j
    have key (g : k₁ ⟶ k₂) (hg : (g 2).toOrderHom 0 = 0) :
        v (SSet.mapπ₀ (T.map g.op) t) = (β k₂ t).1 (GridVertex.map ((initFunctor 2).map g)
          (GridVertex.low _)) (GridVertex.map ((initFunctor 2).map g) (GridVertex.high _)) :=
      congrArg (fun β : (barSet 2 A).obj _ => β.1 (GridVertex.low _) (GridVertex.high _))
        (hβ g t hg)
    have h₀ := (congrArg v (ht ((0 : Fin 2), (0 : Fin 1)))).symm.trans (key _ rfl)
    have h₁ := (congrArg v (ht ((1 : Fin 2), (0 : Fin 1)))).symm.trans (key _ rfl)
    have h := (β k₂ t).2.2 0 (pt 0 0) (pt 2 1) (1 : Fin 3) (by decide) (by decide)
    refine (key l rfl).trans (Eq.trans ?_ (h.trans (congrArg₂ (· + ·) (Eq.trans ?_ h₀.symm)
      (Eq.trans ?_ h₁.symm))))
    all_goals
      exact congrArg₂ (β k₂ t).1 (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)
  let x' := SSet.mapπ₀ (T.map (toZero k₁).op) (SSet.π₀.mk x)
  have hx : v x' = 0 := by
    have h := (hβ (toZero k₁) (SSet.π₀.mk x) rfl).trans (congrArg _
      (barSet.eq_zero_of_len_eq_zero (i := 0) rfl (β (zeroIndex 3) (SSet.π₀.mk x))))
    exact congrArg (fun β : (barSet 2 A).obj _ => β.1 (GridVertex.low _) (GridVertex.high _)) h
  have h' := congrArg v (hinj (s := t') (s' := x') (by rw [hl, hx, map_add, map_zero, hs, hb]))
  exact h _ hs (hl.symm.trans (h'.trans hx))

end CongruentFlags

end HigherFusion
