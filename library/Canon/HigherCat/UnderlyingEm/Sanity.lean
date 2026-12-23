import Canon.HigherCat.UnderlyingEm
import Canon.Lemmas.HigherCat.StrictModel
import Canon.HigherCat.KTuplyMonoidal
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.Gamma.Sanity
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.UnderlyingEmInsert
import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal
import Canon.HigherCat.GammaComplete.Sanity
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the `E_m`-monoidal structures under a symmetric monoidal `(∞, k)`-category

* Lowering the degrees by `m` gives back `C⟨1⟩`.
* The levels with a `0` in one of the first `m` places are weakly contractible.
* For `m = 1` the index functor is Segal's functor, and for `m = 0` the space is `C⟨1⟩`.
* The level `([2], [3], b)` belongs to `C⟨6⟩`, and for a commutative monoid the inner face of
  the first place adds the two rows of a `2 × 3` table, column by column.
* The unit map starts at weakly contractible levels and is the map from `C⟨0⟩`.
* For a symmetric monoidal complete `C` the space is an `m`-monoidal complete k-fold Segal space
  in delooped form, and the structure for `m + 1` restricts to the one for `m`.
* The vector spaces over a field are delooped; the constant functor on two points is not.
* A commutative monoid `M` is delooped twice: the level `([2], [3], [5])` holds the `2 × 3`
  tables of elements of `M`, so `64` of them for `ZMod 2`; the inner face of the first place
  adds the rows and an outer face forgets the row at its end.
-/

namespace HigherCat

namespace UnderlyingEmSanity

open CategoryTheory Simplicial Opposite InfinityCat

universe u

variable {k : ℕ}

/-- The entries in front of a lowered multi-index are the corolla. -/
theorem shift_comp_head (m k : ℕ) :
    shiftIndexFunctor m k ⋙ headIndex m k ⋙ DeltaN.lift.{0} m =
      (Functor.const _).obj (DeltaN.corolla.{0} m) := by
  have h : shiftIndexFunctor m k ⋙ headIndex m k =
      (Functor.const _).obj (fun _ : Fin m => ⦋1⦌) := by
    refine Functor.pi_ext _ _ fun i => ?_
    rw [Functor.assoc, headIndex, selectIndex_comp_eval]
    show shiftIndexFunctor m k ⋙ Pi.eval _ (Fin.castAdd k i) = _
    rw [shiftIndexFunctor, Functor.pi'_eval, Fin.addCases_left]
    rfl
  exact congrArg (· ⋙ DeltaN.lift.{0} m) h

/-- The last entries of a lowered multi-index are the multi-index itself. -/
theorem shift_comp_tail (m k : ℕ) : shiftIndexFunctor m k ⋙ tailIndex m k = 𝟭 _ := by
  refine Functor.pi_ext _ _ fun j => ?_
  rw [Functor.assoc, tailIndex, selectIndex_comp_eval]
  show shiftIndexFunctor m k ⋙ Pi.eval _ (Fin.natAdd m j) = _
  rw [shiftIndexFunctor, Functor.pi'_eval, Fin.addCases_right]
  rfl

/-- The `(∞, k)`-category which carries the `E_m`-monoidal structure is `C⟨1⟩`, with all its
maps. -/
theorem shiftIndexFunctor_comp_underlyingEm (m : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) :
    (shiftIndexFunctor m k).op ⋙ underlyingEm m C = C.obj (1 : ℕ) := by
  have h1 : ((shiftIndexFunctor m k ⋙ headIndex m k ⋙ DeltaN.lift.{0} m).op ⋙
      DeltaN.cut.{0} m) ⋙ FinPtd.toGamma.{0} =
        (Functor.const (C := SegalGamma) _).obj (1 : ℕ) := by
    rw [shift_comp_head]
    refine CategoryTheory.Functor.hext (fun K => ?_) fun K K' f => ?_
    · exact congrArg (fun j : FinPtd.{0} => (j.card : SegalGamma))
        (congrArg FinPtd.of (DeltaN.numCells_corolla.{0} m))
    · have e : ∀ (j : ℕ), j = 1 →
          HEq (@CategoryStruct.id SegalGamma _ j) (@CategoryStruct.id SegalGamma _ (1 : ℕ)) := fun j h => by subst h; rfl
      refine HEq.trans (heq_of_eq ?_) (e _ (DeltaN.numCells_corolla.{0} m))
      exact (congrArg (FinPtd.toGamma.{0}).map
        ((DeltaN.cut.{0} m).map_id (op (DeltaN.corolla.{0} m)))).trans
          ((FinPtd.toGamma.{0}).map_id _)
  have h2 : (shiftIndexFunctor m k).op ⋙ deloopIndex m k =
      Functor.prod' ((Functor.const (C := SegalGamma) _).obj (1 : ℕ)) (𝟭 _) := by
    show Functor.prod'
      (((shiftIndexFunctor m k ⋙ headIndex m k ⋙ DeltaN.lift.{0} m).op ⋙
        DeltaN.cut.{0} m) ⋙ FinPtd.toGamma.{0})
      (shiftIndexFunctor m k ⋙ tailIndex m k).op = _
    rw [h1, shift_comp_tail]
    rfl
  refine (congrArg (· ⋙ Functor.uncurry.obj C) h2).trans ?_
  refine CategoryTheory.Functor.hext (fun K => rfl) fun K K' f => heq_of_eq ?_
  show (C.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app K ≫ (C.obj (1 : ℕ)).map f =
    (C.obj (1 : ℕ)).map f
  rw [C.map_id]
  exact Category.id_comp _

/-- A level with a `0` in one of the first `m` places is a level of `C⟨0⟩`. -/
theorem underlyingEm_obj_of_len_eq_zero (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k)
    (K : Fin (m + k) → SimplexCategory) (i : Fin m) (h : (K (Fin.castAdd k i)).len = 0) :
    (underlyingEm m C).obj (op K) =
      (C.obj (0 : ℕ)).obj (op fun j => K (Fin.natAdd m j)) :=
  congrArg (fun j : ℕ => (C.obj (j : SegalGamma)).obj (op fun j => K (Fin.natAdd m j)))
    (Finset.prod_eq_zero (Finset.mem_univ i) h)

/-- A level with a `0` in one of the first `m` places is weakly contractible. -/
theorem isWeakEquivalence_toUnit_underlyingEm (m : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) (hC : IsSymmetricMonoidalComplete C)
    (K : Fin (m + k) → SimplexCategory) (i : Fin m) (h : (K (Fin.castAdd k i)).len = 0) :
    IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((underlyingEm m C).obj (op K))) := by
  rw [underlyingEm_obj_of_len_eq_zero m C K i h]
  exact hC.1.isWeakEquivalence_toUnit_obj_zero _

/-- The level at which the first two entries are `2` and `3` belongs to `C⟨6⟩`. -/
theorem underlyingEm_two_obj (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) :
    (underlyingEm 2 C).obj (op ![⦋2⦌, ⦋3⦌, ⦋5⦌]) = (C.obj (6 : ℕ)).obj (op fun _ => ⦋5⦌) :=
  congrArg₂ (fun (j : ℕ) (b : Fin 1 → SimplexCategory) => (C.obj (j : SegalGamma)).obj (op b))
    (by rfl) (funext fun i => by fin_cases i; rfl)

/-- For `m = 1` the first component of the index functor is Segal's functor on the first
entry. -/
theorem deloopIndex_one_comp_fst (k : ℕ) :
    deloopIndex 1 k ⋙ CategoryTheory.Prod.fst SegalGamma (Fin k → SimplexCategory)ᵒᵖ =
      (Pi.eval (fun _ : Fin (1 + k) => SimplexCategory) (Fin.castAdd k 0)).op ⋙
        SegalGamma.ofSimplex := by
  have hobj : ∀ K : (Fin (1 + k) → SimplexCategory)ᵒᵖ,
      (deloopIndex 1 k ⋙ CategoryTheory.Prod.fst SegalGamma (Fin k → SimplexCategory)ᵒᵖ).obj K =
        ((Pi.eval (fun _ : Fin (1 + k) => SimplexCategory) (Fin.castAdd k 0)).op ⋙
          SegalGamma.ofSimplex).obj K :=
    fun K => Fin.prod_univ_one fun i => (K.unop (Fin.castAdd k i)).len
  have hom_heq : ∀ {a a' b b' : ℕ} (g : @Quiver.Hom SegalGamma _ a b)
      (g' : @Quiver.Hom SegalGamma _ a' b'), a = a' → b = b' →
      (∀ (i : Fin (a + 1)) (i' : Fin (a' + 1)), (i : ℕ) = i' →
        ((g.hom.toFun i : Fin (b + 1)) : ℕ) = ((g'.hom.toFun i' : Fin (b' + 1)) : ℕ)) →
      HEq g g' := by
    intro a a' b b' g g' ha hb h
    subst ha hb
    refine heq_of_eq (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i => Fin.ext ?_)))
    exact h i i rfl
  refine CategoryTheory.Functor.hext hobj fun K K' f => hom_heq _ _ (hobj K) (hobj K') ?_
  intro i i' hi
  let I : Fin 1 → SimplexCategory := (headIndex 1 k).obj K.unop
  let J : Fin 1 → SimplexCategory := (headIndex 1 k).obj K'.unop
  let φ : DeltaN.of.{0} J ⟶ DeltaN.of I := (headIndex 1 k).map f.unop
  show ((FinPtd.gammaHom ((DeltaN.cut 1).map φ.op)).hom.toFun i : ℕ) =
    ((cutIndex (φ 0).toOrderHom i' : Fin ((J 0).len + 1)) : ℕ)
  obtain ⟨_ | n, hn⟩ := i
  · have : i' = 0 := Fin.ext hi.symm
    subst this
    exact (congrArg Fin.val (cutIndex_zero (φ 0).toOrderHom)).symm
  · obtain ⟨c, hc⟩ := (DeltaN.cellEquiv I).surjective ⟨n, Nat.lt_of_succ_lt_succ hn⟩
    have hcn : (c 0 : ℕ) = n := (DeltaN.cellEquiv_one I c).symm.trans (congrArg Fin.val hc)
    have hi' : i' = (c 0).succ :=
      Fin.ext (hi.symm.trans (congrArg Nat.succ hcn.symm))
    have hin : (⟨n + 1, hn⟩ : Fin (_ + 1)) = (DeltaN.cellEquiv I c).succ := Fin.ext (by simp [hc])
    refine Eq.trans (congrArg Fin.val ((congrArg
      (FinPtd.gammaHom ((DeltaN.cut.{0} 1).map φ.op)).hom.toFun hin).trans
        (FinPtd.gammaHom_succ _ _))) ?_
    rw [hi']
    show (((DeltaN.cutCell φ ((DeltaN.cellEquiv I).symm (DeltaN.cellEquiv I c))).map
      (DeltaN.cellEquiv J)).elim 0 Fin.succ : Fin (DeltaN.numCells J + 1)).val = _
    rw [Equiv.symm_apply_apply, DeltaN.cutCell]
    by_cases h0 : cutIndex (φ 0).toOrderHom (c 0).succ = 0
    · rw [dif_neg fun h => h 0 h0, h0]
      rfl
    · rw [dif_pos fun j => by rw [Subsingleton.elim j 0]; exact h0]
      simp only [Option.map_some, Option.elim_some, Fin.val_succ, DeltaN.cellEquiv_one]
      have := Fin.pos_iff_ne_zero.2 h0
      simp only [Fin.val_pred]
      omega

/-- The inner face of the first place, from `([2], [3])` to `([1], [3])`, sends the point
`3 a + c + 1` of `⟨6⟩`, row `a` and column `c`, to the point `c + 1` of `⟨3⟩`. -/
theorem inner_face_toFun (i : Fin 6) :
    ((((deloopIndex 2 0).map (X := op (![⦋2⦌, ⦋3⦌] : Fin 2 → SimplexCategory))
      (Y := op ![⦋1⦌, ⦋3⦌])
      (Quiver.Hom.op (X := (![⦋1⦌, ⦋3⦌] : Fin 2 → SimplexCategory)) (Y := ![⦋2⦌, ⦋3⦌])
        (Fin.cases (SimplexCategory.δ 1) fun i => (Fin.cases (𝟙 _) (·.elim0) i)))).1).hom.toFun
          (i.succ : Fin 7) : Fin 4).val = i.val % 3 + 1 := by
  let g : DeltaN.of.{0} ![⦋1⦌, ⦋3⦌] ⟶ DeltaN.of ![⦋2⦌, ⦋3⦌] :=
    Fin.cases (SimplexCategory.δ 1) fun i => (Fin.cases (𝟙 _) (·.elim0) i)
  have key : ∀ i : Fin (DeltaN.numCells ![⦋2⦌, ⦋3⦌]),
      (DeltaN.cutCell g ((DeltaN.cellEquiv (DeltaN.of.{0} ![⦋2⦌, ⦋3⦌]).shape).symm i)).map
          (fun d => (DeltaN.cellEquiv _ d).val) = some (i.val % 3) := by
    decide +kernel
  have h := key i
  revert h
  show _ → ((((DeltaN.cutCell g
    ((DeltaN.cellEquiv (DeltaN.of.{0} ![⦋2⦌, ⦋3⦌]).shape).symm i)).map
      (DeltaN.cellEquiv _)).elim 0 Fin.succ : Fin (DeltaN.numCells ![⦋1⦌, ⦋3⦌] + 1))).val = _
  rcases DeltaN.cutCell g ((DeltaN.cellEquiv (DeltaN.of.{0} ![⦋2⦌, ⦋3⦌]).shape).symm i) with _ | d
  · exact fun h => nomatch h
  · exact fun h => congrArg Nat.succ (Option.some.inj h)

/-- For a commutative monoid the inner face of the first place, from `(2, 3)` to `(1, 3)`, adds
the two rows of three entries, column by column. -/
theorem monoid_inner_face (M : Type u) [AddCommMonoid M] (x : Fin 6 → M) :
    (gammaOfMonoid M).map
        ((deloopIndex 2 0).map (Y := op ![⦋1⦌, ⦋3⦌])
          (Quiver.Hom.op (X := (![⦋1⦌, ⦋3⦌] : Fin 2 → SimplexCategory)) (Y := ![⦋2⦌, ⦋3⦌])
            (Fin.cases (SimplexCategory.δ 1) fun i => (Fin.cases (𝟙 _) (·.elim0) i)))).1 x =
      ![x 0 + x 3, x 1 + x 4, x 2 + x 5] := by
  funext j
  let g : DeltaN.of.{0} ![⦋1⦌, ⦋3⦌] ⟶ DeltaN.of ![⦋2⦌, ⦋3⦌] :=
    Fin.cases (SimplexCategory.δ 1) fun i => (Fin.cases (𝟙 _) (·.elim0) i)
  have key : ∀ i : Fin (DeltaN.numCells ![⦋2⦌, ⦋3⦌]),
      (DeltaN.cutCell g ((DeltaN.cellEquiv (DeltaN.of.{0} ![⦋2⦌, ⦋3⦌]).shape).symm i)).map
          (fun d => (DeltaN.cellEquiv _ d).val) = some (i.val % 3) := by
    decide +kernel
  let cutg : Fin 6 → Option (Fin 3) := fun i =>
    (DeltaN.cutCell g ((DeltaN.cellEquiv (DeltaN.of.{0} ![⦋2⦌, ⦋3⦌]).shape).symm i)).map
      (DeltaN.cellEquiv _)
  have key' : ∀ i : Fin 6, cutg i = some ⟨(i : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ := by
    intro i
    have h := key i
    revert h
    show (Option.map (fun d => (DeltaN.cellEquiv _ d).val) _ = some (i.val % 3)) →
      Option.map (DeltaN.cellEquiv _) _ = _
    rcases DeltaN.cutCell g ((DeltaN.cellEquiv (DeltaN.of.{0} ![⦋2⦌, ⦋3⦌]).shape).symm i) with _ | d
    · exact fun h => nomatch h
    · exact fun h => congrArg some (Fin.ext (Option.some.inj h))
  revert j
  show ∀ j : Fin 3, (∑ i : Fin 6,
    if ((cutg i).elim (0 : Fin 4) Fin.succ : Fin 4) = (j.succ : Fin 4) then x i else 0) =
      ![x 0 + x 3, x 1 + x 4, x 2 + x 5] j
  intro j
  simp only [key', Option.elim_some, Fin.succ_inj, Fin.sum_univ_six]
  fin_cases j <;> simp [Fin.ext_iff]

/-- The unit map starts at weakly contractible levels. -/
theorem isWeakEquivalence_toUnit_pointed_zero (m : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) (hC : IsSymmetricMonoidalComplete C)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((underlyingEm.pointed m C).obj (0, K))) :=
  hC.1.isWeakEquivalence_toUnit_obj_zero _

/-- The pointed structure is the structure on `1` and the map induced by `⟨0⟩ ⟶ ⟨j⟩` from `0` to
`1`. -/
theorem pointed_obj_one_and_map (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k)
    (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    (underlyingEm.pointed m C).obj (1, K) = (underlyingEm m C).obj K ∧
      (underlyingEm.pointed m C).map (X := (0, K)) (Y := (1, K))
          (Prod.mkHom (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (𝟙 K)) =
        (C.map (SegalGamma.unitHom ((deloopIndex m k).obj K).1)).app
          (op ((tailIndex m k).obj K.unop)) := by
  refine ⟨rfl, ?_⟩
  show (C.map (SegalGamma.unitHom _ ≫ 𝟙 _)).app _ ≫
    (C.obj ((deloopIndex m k).obj K).1).map (𝟙 _ ≫ ((deloopIndex m k).map (𝟙 K)).2) = _
  rw [Category.comp_id, CategoryTheory.Functor.map_id, prod_id_snd, Category.comp_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- For `m = 0` the structure is `C⟨1⟩`, read on the last `k` entries. -/
theorem underlyingEm_zero_obj (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k)
    (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    (underlyingEm 0 C).obj K = (C.obj (1 : ℕ)).obj (op fun j => K.unop (Fin.natAdd 0 j)) :=
  congrArg (fun j : ℕ => (C.obj (j : SegalGamma)).obj (op fun j => K.unop (Fin.natAdd 0 j)))
    (Fin.prod_univ_zero fun i => (K.unop (Fin.castAdd k i)).len)

/-- For a symmetric monoidal complete `C` the delooped structure is, up to levelwise weak homotopy
equivalence, an `m`-monoidal complete k-fold Segal space. -/
theorem isKMonoidal_underlyingEm (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k)
    (hC : IsSymmetricMonoidalComplete C) : ∃ (X : NUpleSimplicialSpace.{u} (m + k))
      (φ : underlyingEm m C ⟶ X), (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal m 0 X :=
  exists_isKMonoidal_of_isHybrid ((Nat.zero_add m).symm ▸ underlyingEm.isHybrid m hC) fun j hj =>
    underlyingEm.isJConnected hC.1 (by omega)

/-- The structure for `m + 1` restricts to the one for `m`. -/
theorem insertIndex_comp_underlyingEm_succ (m : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) :
    (insertIndex m k).op ⋙ underlyingEm (m + 1) C = underlyingEm m C :=
  insertIndex_comp_underlyingEm m C

/-- Going from `m = 2` to `m = 3` turns the index `([2], [3], [5])` into `([2], [3], [1], [5])`: the
new direction is the last of the collapsed ones. -/
theorem insertIndex_two_obj :
    (insertIndex 2 1).obj ![⦋2⦌, ⦋3⦌, ⦋5⦌] = ![⦋2⦌, ⦋3⦌, ⦋1⦌, ⦋5⦌] := by
  funext i
  fin_cases i <;> rfl

/-- A commutative monoid, as a symmetric monoidal `(∞, 1)`-category with identities only, has a
double delooping. -/
theorem isKMonoidal_underlyingEm_monoidGamma (M : Type u) [AddCommMonoid M] :
    IsKMonoidal 2 0 (underlyingEm 2 (monoidGamma 1 M)) :=
  underlyingEm.isKMonoidal 2 (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 1 M)

/-- The vector spaces over a field under the tensor product, an `(∞, 1)`-category with morphisms
that are not invertible, are delooped as often as one likes. -/
theorem isKMonoidal_underlyingEm_vectGamma (K : Type u) [Field K] (m : ℕ) :
    ∃ (X : NUpleSimplicialSpace.{_} (m + 1)) (φ : underlyingEm m (vectGamma K) ⟶ X),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal m 0 X :=
  isKMonoidal_underlyingEm m _ (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)

/-- Without the Segal condition on `C` there is no delooping: for the constant functor on two
points the space of objects is not weakly contractible. -/
theorem not_isKMonoidal_underlyingEm_const :
    ¬ IsKMonoidal 1 0 (underlyingEm 1 ((Functor.const SegalGamma).obj
      ((Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const Type).obj Bool)))) := by
  intro h
  have hw := (isWeakEquivalence_toUnit_discrete_iff Bool).1
    (h.2 0 rfl 0 rfl fun _ => ⦋1⦌)
  obtain ⟨hu⟩ := hw
  exact Bool.false_ne_true (hu.uniq false |>.trans (hu.uniq true).symm)

/-- The points of the level `([2], [3], [5])` of the double delooping of a monoid are the
`2 × 3` tables of its elements. -/
theorem natCard_underlyingEm_monoidGamma (M : Type u) [AddCommMonoid M] :
    Nat.card (((underlyingEm 2 (monoidGamma 1 M)).obj (op ![⦋2⦌, ⦋3⦌, ⦋5⦌])).obj (op ⦋0⦌)) =
      Nat.card M ^ 6 :=
  (Nat.card_fun (α := Fin 6) (β := M)).trans (by rw [Nat.card_fin])

/-- There are `64` points at `([2], [3], [5])` in the double delooping of the integers modulo
`2`. -/
theorem natCard_underlyingEm_zmodTwo :
    Nat.card (((underlyingEm 2 (monoidGamma 1 (ZMod 2))).obj
      (op ![⦋2⦌, ⦋3⦌, ⦋5⦌])).obj (op ⦋0⦌)) = 64 := by
  rw [natCard_underlyingEm_monoidGamma, Nat.card_zmod]
  norm_num

/-- In the double delooping of a monoid the inner face of the first place adds the two rows of
a table. -/
theorem underlyingEm_monoidGamma_inner_face (M : Type u) [AddCommMonoid M] (x : Fin 6 → M) :
    ((underlyingEm 2 (monoidGamma 0 M)).map (Y := op ![⦋1⦌, ⦋3⦌])
        (Quiver.Hom.op (X := (![⦋1⦌, ⦋3⦌] : Fin 2 → SimplexCategory)) (Y := ![⦋2⦌, ⦋3⦌])
          (Fin.cases (SimplexCategory.δ 1) fun i => (Fin.cases (𝟙 _) (·.elim0) i)))).app
            (op ⦋0⦌) x =
      ![x 0 + x 3, x 1 + x 4, x 2 + x 5] :=
  monoid_inner_face M x

/-- In the delooping of the `Γ`-set corepresented by `⟨6⟩` the inner face of the first place takes
the identity to the map that sends row `a`, column `c` to the point `c + 1` of `⟨3⟩`. -/
theorem underlyingEm_corepresented_inner_face :
    ∀ i : Fin 6, ((((underlyingEm 2 (coyoneda.obj (op ((6 : ℕ) : SegalGamma)) ⋙
        SimplicialObject.const Type ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ)).map
          (X := op (![⦋2⦌, ⦋3⦌] : Fin 2 → SimplexCategory)) (Y := op ![⦋1⦌, ⦋3⦌])
          (Quiver.Hom.op (X := (![⦋1⦌, ⦋3⦌] : Fin 2 → SimplexCategory)) (Y := ![⦋2⦌, ⦋3⦌])
            (Fin.cases (SimplexCategory.δ 1) fun i => (Fin.cases (𝟙 _) (·.elim0) i)))).app (op ⦋0⦌)
          (@CategoryStruct.id SegalGamma _ (6 : ℕ))).hom.toFun (i.succ : Fin 7) : Fin 4).val =
      i.val % 3 + 1 :=
  fun i => inner_face_toFun i

/-- For a commutative monoid the outer face of the first place which skips its starting vertex
forgets the first row. -/
theorem monoid_outer_face (M : Type u) [AddCommMonoid M] (x : Fin 6 → M) :
    (gammaOfMonoid M).map
        ((deloopIndex 2 0).map (Y := op ![⦋1⦌, ⦋3⦌])
          (Quiver.Hom.op (X := (![⦋1⦌, ⦋3⦌] : Fin 2 → SimplexCategory)) (Y := ![⦋2⦌, ⦋3⦌])
            (Fin.cases (SimplexCategory.δ 0) fun i => (Fin.cases (𝟙 _) (·.elim0) i)))).1 x =
      ![x 3, x 4, x 5] := by
  funext j
  let g : DeltaN.of.{0} ![⦋1⦌, ⦋3⦌] ⟶ DeltaN.of ![⦋2⦌, ⦋3⦌] :=
    Fin.cases (SimplexCategory.δ 0) fun i => (Fin.cases (𝟙 _) (·.elim0) i)
  have key : ∀ i : Fin (DeltaN.numCells ![⦋2⦌, ⦋3⦌]),
      (DeltaN.cutCell g ((DeltaN.cellEquiv (DeltaN.of.{0} ![⦋2⦌, ⦋3⦌]).shape).symm i)).map
          (fun d => (DeltaN.cellEquiv _ d).val) =
        if i.val < 3 then none else some (i.val % 3) := by
    decide +kernel
  let cutg : Fin 6 → Option (Fin 3) := fun i =>
    (DeltaN.cutCell g ((DeltaN.cellEquiv (DeltaN.of.{0} ![⦋2⦌, ⦋3⦌]).shape).symm i)).map
      (DeltaN.cellEquiv _)
  have e : ∀ i : Fin 6, cutg i =
      if i.val < 3 then none else some ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩ := fun i => by
    refine Option.map_injective Fin.val_injective
      ((Option.map_map Fin.val _ _).trans ((key i).trans ?_))
    split_ifs <;> rfl
  revert j
  show ∀ j : Fin 3, (∑ i : Fin 6,
    if ((cutg i).elim (0 : Fin 4) Fin.succ : Fin 4) = (j.succ : Fin 4) then x i else 0) =
      ![x 3, x 4, x 5] j
  intro j
  simp only [e, Fin.sum_univ_six]
  fin_cases j <;> simp [Fin.ext_iff]

/-- In the double delooping of a monoid the outer face of the first place which skips its
starting vertex forgets the first row. -/
theorem underlyingEm_monoidGamma_outer_face (M : Type u) [AddCommMonoid M] (x : Fin 6 → M) :
    ((underlyingEm 2 (monoidGamma 0 M)).map (Y := op ![⦋1⦌, ⦋3⦌])
        (Quiver.Hom.op (X := (![⦋1⦌, ⦋3⦌] : Fin 2 → SimplexCategory)) (Y := ![⦋2⦌, ⦋3⦌])
          (Fin.cases (SimplexCategory.δ 0) fun i => (Fin.cases (𝟙 _) (·.elim0) i)))).app
            (op ⦋0⦌) x =
      ![x 3, x 4, x 5] :=
  monoid_outer_face M x

end UnderlyingEmSanity

end HigherCat
