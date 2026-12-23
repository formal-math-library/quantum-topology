import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Lemmas.HigherCat.TerminalLevels
import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal

/-!
# Adjoints in the underlying `E_m`-monoidal structures

Let `C` be a symmetric monoidal complete k-fold Segal space with duals.  In `underlyingEm m C`
the morphisms of dimension `j < m` form a connected space, so each is isomorphic to an identity;
those of dimension `m` are the objects of `C`, in the bisimplicial space of the bar construction;
those of higher dimension are the morphisms of `C⟨1⟩`.  So `underlyingEm m C` has adjoints.

## Main results

* `HigherCat.underlyingEm.hasAdjoints`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

universe u

namespace HigherCat

open InfinityCat

/-- The cut index only depends on the values. -/
theorem cutIndex_val_congr {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {f : Fin (a + 1) →o Fin (b + 1)} {f' : Fin (a' + 1) →o Fin (b' + 1)}
    (hf : ∀ (x : Fin (a + 1)) (x' : Fin (a' + 1)), (x : ℕ) = (x' : ℕ) →
      (f x : ℕ) = (f' x' : ℕ))
    {j : Fin (b + 1)} {j' : Fin (b' + 1)} (hj : (j : ℕ) = (j' : ℕ)) :
    (cutIndex f j : ℕ) = (cutIndex f' j' : ℕ) := by
  subst ha hb
  obtain rfl : f = f' := OrderHom.ext _ _ (funext fun x => Fin.ext (hf x x rfl))
  obtain rfl : j = j' := Fin.ext hj
  rfl

/-- The cut functor on multi-indices with one free entry and all other entries `⦋1⦌` is Segal's
functor. -/
theorem cut_axis_eq_ofSimplex {p : ℕ} {Q : SimplexCategory ⥤ (Fin p → SimplexCategory)}
    (i : Fin p) (hi : Q ⋙ Pi.eval _ i = 𝟭 SimplexCategory)
    (ht : ∀ j, j ≠ i → Q ⋙ Pi.eval _ j = (Functor.const _).obj ⦋1⦌) :
    ((Q ⋙ DeltaN.lift.{0} p).op ⋙ DeltaN.cut.{0} p) ⋙ FinPtd.toGamma.{0} =
      SegalGamma.ofSimplex := by
  have hlen : ∀ x, (Q.obj x i).len = x.len := fun x =>
    congrArg SimplexCategory.len (Functor.congr_obj hi x)
  have hlen1 : ∀ x j, j ≠ i → (Q.obj x j).len = 1 := fun x j hj =>
    congrArg SimplexCategory.len (Functor.congr_obj (ht j hj) x)
  have hnum : ∀ x, DeltaN.numCells (Q.obj x) = x.len := fun x =>
    (Finset.prod_eq_single i (fun j _ hj => hlen1 x j hj)
      fun h => absurd (Finset.mem_univ i) h).trans (hlen x)
  have hcell : ∀ x (c : DeltaN.Cell (Q.obj x)), (DeltaN.cellEquiv _ c : ℕ) = c i := by
    intro x c
    rw [DeltaN.cellEquiv_val, Finset.sum_eq_single (Fin.rev i)]
    · rw [Fin.rev_rev, Finset.prod_eq_one, mul_one]
      intro j _
      refine hlen1 x _ fun h => ?_
      have h' := congrArg (fun y : Fin p => (Fin.rev y : ℕ)) h
      simp only [Fin.rev_rev, Fin.val_castLE] at h'
      exact absurd h' (Nat.ne_of_lt j.2)
    · intro j _ hj
      have hne : Fin.rev j ≠ i := fun h => hj (by rw [← h, Fin.rev_rev])
      have := (c (Fin.rev j)).isLt
      have := hlen1 x _ hne
      rw [show (c (Fin.rev j) : ℕ) = 0 by omega, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hom_heq : ∀ {a a' b b' : ℕ} (g : @Quiver.Hom SegalGamma _ a b)
      (g' : @Quiver.Hom SegalGamma _ a' b'), a = a' → b = b' →
      (∀ (s : Fin (a + 1)) (s' : Fin (a' + 1)), (s : ℕ) = s' →
        ((g.hom.toFun s : Fin (b + 1)) : ℕ) = ((g'.hom.toFun s' : Fin (b' + 1)) : ℕ)) →
      HEq g g' := by
    intro a a' b b' g g' ha hb h
    subst ha hb
    exact heq_of_eq (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun s =>
      Fin.ext (h s s rfl))))
  refine CategoryTheory.Functor.hext (fun a => hnum a.unop) fun a b g =>
    hom_heq _ _ (hnum a.unop) (hnum b.unop) ?_
  intro s s' hs
  let X : DeltaN.{0} p := DeltaN.of (Q.obj b.unop)
  let Y : DeltaN.{0} p := DeltaN.of (Q.obj a.unop)
  let φ : X ⟶ Y := Q.map g.unop
  change ((FinPtd.gammaHom ((DeltaN.cut.{0} p).map φ.op)).hom.toFun s :
    Fin (DeltaN.numCells X.shape + 1)).val =
      ((cutIndex g.unop.toOrderHom s' : Fin (b.unop.len + 1)) : ℕ)
  obtain ⟨_ | n, hn⟩ := s
  · obtain rfl : s' = 0 := Fin.ext hs.symm
    exact (congrArg Fin.val (cutIndex_zero g.unop.toOrderHom)).symm
  · obtain ⟨c, hc⟩ := (DeltaN.cellEquiv Y.shape).surjective ⟨n, Nat.lt_of_succ_lt_succ hn⟩
    have hcn : (c i : ℕ) = n := (hcell _ c).symm.trans (congrArg Fin.val hc)
    have hval : ((cutIndex (φ i).toOrderHom (c i).succ : Fin _) : ℕ) =
        (cutIndex g.unop.toOrderHom s' : Fin _) := by
      refine cutIndex_val_congr (hlen b.unop) (hlen a.unop) (fun x x' hx => ?_) ?_
      · refine (val_map_of_comp_eval_eq_id hi g.unop x).trans
          (congrArg (fun y : Fin (b.unop.len + 1) => (g.unop.toOrderHom y : ℕ)) (Fin.ext hx))
      · exact (congrArg Nat.succ hcn).trans hs
    have hin : (⟨n + 1, hn⟩ : Fin (DeltaN.numCells Y.shape + 1)) =
        (DeltaN.cellEquiv Y.shape c).succ := Fin.ext (by simp [hc])
    refine Eq.trans (congrArg Fin.val ((congrArg
      (FinPtd.gammaHom ((DeltaN.cut.{0} p).map φ.op)).hom.toFun hin).trans
        (FinPtd.gammaHom_succ _ _))) ?_
    change (((DeltaN.cutCell φ ((DeltaN.cellEquiv Y.shape).symm (DeltaN.cellEquiv Y.shape c))).map
      (DeltaN.cellEquiv X.shape)).elim 0 Fin.succ : Fin (DeltaN.numCells X.shape + 1)).val = _
    rw [Equiv.symm_apply_apply, DeltaN.cutCell, ← hval]
    by_cases h0 : cutIndex (φ i).toOrderHom (c i).succ = 0
    · rw [dif_neg fun h => h i h0, h0]
      rfl
    · have hall : ∀ j, cutIndex (φ j).toOrderHom (c j).succ ≠ 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          exact h0
        · intro hz
          have hc1 := (c j).isLt
          have hX : (X.down j).len = 1 := hlen1 b.unop j hj
          have hY : (Y.shape j).len = 1 := hlen1 a.unop j hj
          have hv : ∀ x, ((φ j).toOrderHom x : ℕ) = (x : ℕ) :=
            val_map_of_comp_eval_eq_const (ht j hj) g.unop
          rw [cutIndex_eq_zero_iff, Fin.le_def, Fin.lt_def, hv, hv] at hz
          simp only [Fin.val_succ, Fin.val_zero, Fin.val_last] at hz
          omega
      rw [dif_pos hall]
      refine (congrArg (· + 1) (hcell b.unop _)).trans ?_
      exact congrArg Fin.val (Fin.succ_pred _ h0)

variable {k : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k} {m j : ℕ}

/-- The first entries of the indices of the morphisms of dimension above `m` are `⦋1⦌`. -/
theorem cellIndexFunctor_comp_headIndex_of_lt (h : m < j) :
    cellIndexFunctor j (m + k) ⋙ headIndex m k = (Functor.const _).obj fun _ => ⦋1⦌ := by
  refine Functor.pi_ext _ _ fun a => ?_
  rw [comp_headIndex_eval, cellIndexFunctor, Functor.pi'_eval, if_pos (by simp; omega)]
  rfl

/-- The last entries of the indices of the morphisms of dimension above `m` are the indices of
morphisms of dimension lowered by `m`. -/
theorem cellIndexFunctor_comp_tailIndex_of_lt (h : m < j) :
    cellIndexFunctor j (m + k) ⋙ tailIndex m k = cellIndexFunctor (j - m) k := by
  refine Functor.pi_ext _ _ fun a => ?_
  rw [comp_tailIndex_eval, cellIndexFunctor, Functor.pi'_eval, cellIndexFunctor,
    Functor.pi'_eval]
  refine if_congr (by simp; omega) rfl (if_congr (by simp; omega) rfl
    (if_congr (by simp; omega) rfl rfl))

/-- Above dimension `m` the morphisms are those of `C⟨1⟩`. -/
theorem underlyingEm.cells_of_lt (h : m < j) :
    (underlyingEm m C).cells j = (C.obj (1 : ℕ)).cells (j - m) := by
  have e : (cellIndexFunctor j (m + k)).op ⋙ underlyingEm m C =
      (cellIndexFunctor (j - m) k).op ⋙ C.obj (1 : ℕ) := by
    rw [comp_underlyingEm_of_head_eq_const _ _ (cellIndexFunctor_comp_headIndex_of_lt h),
      cellIndexFunctor_comp_tailIndex_of_lt h]
    exact congrArg (fun N : ℕ => (cellIndexFunctor (j - m) k).op ⋙ C.obj (N : SegalGamma))
      (Finset.prod_eq_one fun _ _ => rfl)
  exact congrArg (fun T => Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ T)) e

/-- In dimension `m ≥ 1` the morphisms are the objects of `C`, as in its bar construction. -/
theorem underlyingEm.cells_self (hm : 0 < m) :
    (underlyingEm m C).cells m = (deloopingSpace C).cells 1 := by
  let P : SimplexCategory ⥤ (Fin m → SimplexCategory) :=
    Functor.pi' fun a => if (a : ℕ) + 1 = m then 𝟭 _ else (Functor.const _).obj ⦋1⦌
  have hhead : cellIndexFunctor m (m + k) ⋙ headIndex m k =
      CategoryTheory.Prod.fst _ _ ⋙ P := by
    refine Functor.pi_ext _ _ fun a => ?_
    rw [comp_headIndex_eval, cellIndexFunctor, Functor.pi'_eval, Functor.assoc]
    change _ = CategoryTheory.Prod.fst _ _ ⋙
      (Functor.pi' fun a : Fin m => if (a : ℕ) + 1 = m then 𝟭 SimplexCategory
        else (Functor.const _).obj ⦋1⦌) ⋙ Pi.eval _ a
    rw [Functor.pi'_eval]
    by_cases ha : (a : ℕ) + 1 = m
    · rw [if_neg (by simp; omega), if_pos (by simpa using ha), if_pos ha]
      rfl
    · rw [if_pos (by simp; omega), if_neg ha]
      rfl
  have haxis : ((P ⋙ DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m) ⋙ FinPtd.toGamma.{0} =
      SegalGamma.ofSimplex :=
    cut_axis_eq_ofSimplex (Q := P) ⟨m - 1, by omega⟩
      (by rw [Functor.pi'_eval]; exact if_pos (by simp; omega))
      (fun a ha => by
        rw [Functor.pi'_eval]
        exact if_neg fun h => ha (Fin.ext (by simp; omega)))
  have htail : cellIndexFunctor m (m + k) ⋙ tailIndex m k = cellIndexFunctor 1 (k + 1) ⋙
      Functor.pi' fun a : Fin k => Pi.eval (fun _ : Fin (k + 1) => SimplexCategory) a.succ := by
    refine Functor.pi_ext _ _ fun a => ?_
    rw [comp_tailIndex_eval, cellIndexFunctor, Functor.pi'_eval, Functor.assoc, Functor.pi'_eval,
      cellIndexFunctor, Functor.pi'_eval]
    simp only [Fin.val_natAdd, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  have hfst : cellIndexFunctor 1 (k + 1) ⋙ Pi.eval _ 0 = CategoryTheory.Prod.fst _ _ := by
    rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by simp), if_pos (by simp)]
  refine congrArg (fun T => Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ T)) ?_
  change Functor.prod' ((((cellIndexFunctor m (m + k) ⋙ headIndex m k) ⋙
      DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m) ⋙ FinPtd.toGamma.{0})
      (cellIndexFunctor m (m + k) ⋙ tailIndex m k).op ⋙ Functor.uncurry.obj C =
    Functor.prod' ((cellIndexFunctor 1 (k + 1) ⋙ Pi.eval _ 0).op ⋙ SegalGamma.ofSimplex)
      (cellIndexFunctor 1 (k + 1) ⋙ Functor.pi' fun a : Fin k =>
        Pi.eval (fun _ : Fin (k + 1) => SimplexCategory) a.succ).op ⋙ Functor.uncurry.obj C
  rw [hhead, htail, hfst]
  exact congrArg (fun T => Functor.prod' ((CategoryTheory.Prod.fst _ _).op ⋙ T) _ ⋙
    Functor.uncurry.obj C) haxis

/-- The underlying `E_m`-monoidal structure of a symmetric monoidal complete k-fold Segal space
with duals has adjoints. -/
theorem underlyingEm.hasAdjoints (m : ℕ) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) : HasAdjoints (underlyingEm m C) := by
  intro j hj hjN
  rcases lt_trichotomy j m with h | rfl | h
  · refine Bridge.AdmitsAdjointCells.admitsAdjoints (fun K => (hC.2 _).2.1 _) fun f => ?_
    have hw : IsWeakEquivalence (toUnit ((((underlyingEm m C).cells j) _⦋1⦌) _⦋0⦌)) := by
      refine underlyingEm.isWeakEquivalence_toUnit_obj hC.1 _ ⟨j, h⟩ ?_
      have e : cellIndexFunctor j (m + k) ⋙ Pi.eval _ (Fin.castAdd k ⟨j, h⟩) =
          CategoryTheory.Prod.snd _ _ := by
        rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by simp), if_neg (by simp),
          if_pos (by simp)]
      exact congrArg SimplexCategory.len (Functor.congr_obj e (⦋1⦌, ⦋0⦌))
    have : Subsingleton (SSet.π₀ (𝟙_ SSet.{u})) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
      rw [(subsingleton_vertices_of_isTerminal isTerminalTensorUnit).elim a b]
    have : Subsingleton (SSet.π₀ ((((underlyingEm m C).cells j) _⦋1⦌) _⦋0⦌)) :=
      (hw.bijective_mapπ₀.1).subsingleton
    let x := ((((underlyingEm m C).cells j).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f
    have hω : AdmitsAdjoints.IsAdjunctionCell _
        (degenerateSimplex ((underlyingEm m C).cells j) 4 x) :=
      unitCounitCell_degenerateSimplex x
    exact ⟨⟨_, hω, Subsingleton.elim _ _⟩, ⟨_, hω, Subsingleton.elim _ _⟩⟩
  · have hd1 := hd.1
    unfold AdmitsAdjoints at hd1 ⊢
    rw [underlyingEm.cells_self hj]
    exact hd1
  · have hd2 := hd.2 (j - m) (by omega) (by omega)
    unfold AdmitsAdjoints at hd2 ⊢
    rw [underlyingEm.cells_of_lt h]
    exact hd2

end HigherCat
