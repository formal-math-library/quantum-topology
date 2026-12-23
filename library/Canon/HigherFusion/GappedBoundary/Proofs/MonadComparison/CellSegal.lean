import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellFillers
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellSteps
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StepProduct
import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.StrictSegalGlue

/-!
# The cells of the walking monad and right module are Segal

The walking monad and right module are 2-categories, so their cells form a strict Segal set in
each of the two indices: cells sharing a vertex, or sharing a row, glue in exactly one way.

## Main results

* `HigherFusion.isNUpleSegal_moduleCells₂`
* `HigherFusion.hasConstantColumns_moduleCells₂`
-/

noncomputable section

open CategoryTheory Simplicial Opposite SimplexCategory HigherCat

namespace HigherFusion

namespace MonadModulesCell

variable {a b a' b' : ℕ} (w : MonadModulesCell a b)

/-- The words over equal segments have equal lengths. -/
theorem len_congr {r r' : Fin (b + 1)} {i i' j j' : Fin (a + 1)} (hr : r = r') (hi : i = i')
    (hj : j = j') (h : i ≤ j) (h' : i' ≤ j') : w.len r i j h = w.len r' i' j' h' := by
  subst hr hi hj
  rfl

/-- A successive segment of a restriction. -/
theorem len_restrict (θ : ⦋a'⦌ ⟶ ⦋a⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌) {i : Fin a'} {i' : Fin a}
    {r : Fin (b' + 1)} {r' : Fin (b + 1)} (hi : mkOfSucc i ≫ θ = mkOfSucc i')
    (hr : φ.toOrderHom r = r') :
    (restrict (a := ⦋a⦌) (b := ⦋b⦌) (a' := ⦋a'⦌) (b' := ⦋b'⦌) θ φ w).len r i.castSucc i.succ
        (Fin.castSucc_le_succ i) = w.len r' i'.castSucc i'.succ (Fin.castSucc_le_succ i') :=
  w.len_congr hr (congrArg (fun g : ⦋1⦌ ⟶ ⦋a⦌ => g.toOrderHom 0) hi)
    (congrArg (fun g : ⦋1⦌ ⟶ ⦋a⦌ => g.toOrderHom 1) hi) _ _

end MonadModulesCell

/-- A step of a restriction. -/
theorem stepOf_restrict {a b a' b' : ℕ} (w : MonadModulesCell a b) (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (φ : ⦋b'⦌ ⟶ ⦋b⦌) {i : Fin a'} {i' : Fin a} {r : Fin b'} {r' : Fin b}
    (hi : mkOfSucc i ≫ θ = mkOfSucc i') (hr : mkOfSucc r ≫ φ = mkOfSucc r') :
    stepOf (MonadModulesCell.restrict (a := ⦋a⦌) (b := ⦋b⦌) (a' := ⦋a'⦌) (b' := ⦋b'⦌) θ φ w) i r =
      stepOf w i' r' := by
  change MonadModulesCell.restrict (mkOfSucc i ≫ θ) (mkOfSucc r ≫ φ) w = _
  rw [hi, hr]
  rfl

/-- The first segments of a string of one more segment. -/
theorem mkOfSucc_subinterval_zero {m : ℕ} (i : Fin m) :
    mkOfSucc i ≫ subinterval (n := m + 1) 0 m (by omega) = mkOfSucc i.castSucc :=
  Hom.ext_one_left _ _ (Fin.ext rfl) (Fin.ext rfl)

/-- The last segment of a string of one more segment. -/
theorem mkOfSucc_subinterval_last {m : ℕ} :
    mkOfSucc (0 : Fin 1) ≫ subinterval (n := m + 1) m 1 le_rfl = mkOfSucc (Fin.last m) :=
  Hom.ext_one_left _ _ (Fin.ext (Nat.zero_add m)) (Fin.ext (Nat.add_comm 1 m))

/-- The restriction of a grid to its first segments. -/
abbrev frontSegments {m b : ℕ} (x : MonadModulesCell (m + 1) b) : MonadModulesCell m b :=
  MonadModulesCell.restrict (a := ⦋m + 1⦌) (b := ⦋b⦌) (a' := ⦋m⦌) (b' := ⦋b⦌)
    (subinterval 0 m (by omega)) (𝟙 _) x

/-- The restriction of a grid to its last segment. -/
abbrev lastSegment {m b : ℕ} (x : MonadModulesCell (m + 1) b) : MonadModulesCell 1 b :=
  MonadModulesCell.restrict (a := ⦋m + 1⦌) (b := ⦋b⦌) (a' := ⦋1⦌) (b' := ⦋b⦌)
    (subinterval m 1 le_rfl) (𝟙 _) x

/-- The restriction of a grid to its first rows. -/
abbrev frontRows {a m : ℕ} (x : MonadModulesCell a (m + 1)) : MonadModulesCell a m :=
  MonadModulesCell.restrict (a := ⦋a⦌) (b := ⦋m + 1⦌) (a' := ⦋a⦌) (b' := ⦋m⦌)
    (𝟙 _) (subinterval 0 m (by omega)) x

/-- The restriction of a grid to its last rows. -/
abbrev lastRows {a m : ℕ} (x : MonadModulesCell a (m + 1)) : MonadModulesCell a 1 :=
  MonadModulesCell.restrict (a := ⦋a⦌) (b := ⦋m + 1⦌) (a' := ⦋a⦌) (b' := ⦋1⦌)
    (𝟙 _) (subinterval m 1 le_rfl) x

/-- The marked letter of a segment into the module object, and none after it. -/
theorem MonadModulesCell.len_pos_and_idle {a b : ℕ} (w : MonadModulesCell a b) (r : Fin (b + 1))
    (i : Fin a) : (w.obj i.castSucc = 1 → w.obj i.succ = 2 →
        0 < w.len r i.castSucc i.succ (Fin.castSucc_le_succ i)) ∧
      (w.obj i.castSucc = 2 → w.len r i.castSucc i.succ (Fin.castSucc_le_succ i) = 0) := by
  refine ⟨fun h₁ h₂ => w.last_pos r _ _ _ (by rw [h₁]; decide) h₂, fun h => w.len_idle r _ _ _
    (by rw [h]; decide) ?_⟩
  have e := w.obj_monotone (Fin.castSucc_le_succ i)
  rw [h] at e
  rw [h]
  revert e
  generalize w.obj i.succ = o
  revert o
  decide

/-- **Two grids that share a vertex glue in one way.** -/
theorem existsUnique_grid_append {m b : ℕ} (y : MonadModulesCell m b) (z : MonadModulesCell 1 b)
    (hy : ∀ i, y.obj i ≠ 0) (hz : ∀ i, z.obj i ≠ 0) (h : y.obj (Fin.last m) = z.obj 0) :
    ∃! x : MonadModulesCell (m + 1) b, frontSegments x = y ∧ lastSegment x = z := by
  have hfront : ∀ (x : MonadModulesCell (m + 1) b) (k : Fin (m + 1)),
      (frontSegments x).obj k = x.obj k.castSucc := fun x k => congrArg x.obj (Fin.ext rfl)
  have hlast : ∀ (x : MonadModulesCell (m + 1) b),
      (lastSegment x).obj 0 = x.obj (Fin.last m).castSucc ∧
        (lastSegment x).obj 1 = x.obj (Fin.last m).succ := fun x =>
    ⟨congrArg x.obj (Fin.ext (Nat.zero_add m)), congrArg x.obj (Fin.ext (Nat.add_comm 1 m))⟩
  let o : Fin (m + 2) → Fin 3 := Fin.lastCases (z.obj 1) y.obj
  have ho₀ : ∀ k : Fin (m + 1), o k.castSucc = y.obj k := fun k => Fin.lastCases_castSucc k
  have ho₁ : o (Fin.last (m + 1)) = z.obj 1 := Fin.lastCases_last
  have hoi : ∀ i : Fin m, o i.castSucc.succ = y.obj i.succ := fun i => ho₀ i.succ
  have hoz : o (Fin.last m).castSucc = z.obj 0 := (ho₀ _).trans h
  let L : Fin (m + 1) → Fin (b + 1) → ℕ :=
    Fin.lastCases (fun r => z.len r 0 1 (Fin.zero_le _))
      fun i r => y.len r i.castSucc i.succ (Fin.castSucc_le_succ i)
  let st : Fin (m + 1) → Fin b → MonadModulesCell 1 1 :=
    Fin.lastCases (fun r => stepOf z 0 r) fun i r => stepOf y i r
  obtain ⟨x, hxo, hxl, hxs⟩ := exists_grid_of_data o
    (fun k => by
      induction k using Fin.lastCases with
      | last => rw [ho₁]; exact hz 1
      | cast k => rw [ho₀]; exact hy k)
    (fun i => by
      induction i using Fin.lastCases with
      | last => rw [hoz, Fin.succ_last, ho₁]; exact z.obj_monotone (Fin.zero_le _)
      | cast i => rw [ho₀, hoi]; exact y.obj_monotone (Fin.castSucc_le_succ i))
    L
    (fun i r => by
      induction i using Fin.lastCases with
      | last =>
        rw [hoz, Fin.succ_last, ho₁]
        simp only [L, Fin.lastCases_last]
        exact (z.len_pos_and_idle r 0).1
      | cast i =>
        rw [ho₀, hoi]
        simp only [L, Fin.lastCases_castSucc]
        exact (y.len_pos_and_idle r i).1)
    (fun i r => by
      induction i using Fin.lastCases with
      | last =>
        rw [hoz]
        simp only [L, Fin.lastCases_last]
        exact (z.len_pos_and_idle r 0).2
      | cast i =>
        rw [ho₀]
        simp only [L, Fin.lastCases_castSucc]
        exact (y.len_pos_and_idle r i).2)
    st
    (fun i r => by
      induction i using Fin.lastCases with
      | last => rw [hoz]; simp only [st, Fin.lastCases_last]; rfl
      | cast i => rw [ho₀]; simp only [st, Fin.lastCases_castSucc]; rfl)
    (fun i r => by
      induction i using Fin.lastCases with
      | last => rw [Fin.succ_last, ho₁]; simp only [st, Fin.lastCases_last]; rfl
      | cast i => rw [hoi]; simp only [st, Fin.lastCases_castSucc]; rfl)
    (fun i r => by
      induction i using Fin.lastCases with
      | last => simp only [st, L, Fin.lastCases_last]; rfl
      | cast i => simp only [st, L, Fin.lastCases_castSucc]; rfl)
    (fun i r => by
      induction i using Fin.lastCases with
      | last => simp only [st, L, Fin.lastCases_last]; rfl
      | cast i => simp only [st, L, Fin.lastCases_castSucc]; rfl)
  refine ⟨x, ⟨?_, ?_⟩, fun x' hx' => ?_⟩
  · refine grid_eq_of_successive (funext fun k => ?_) (fun r i => ?_) fun i r => ?_
    · exact (hfront x k).trans ((congrFun hxo _).trans (ho₀ k))
    · exact (x.len_restrict _ _ (mkOfSucc_subinterval_zero i) rfl).trans
        ((hxl r i.castSucc).trans (by simp only [L, Fin.lastCases_castSucc]))
    · exact (stepOf_restrict x _ _ (mkOfSucc_subinterval_zero i) (Category.comp_id _)).trans
        ((hxs i.castSucc r).trans (by simp only [st, Fin.lastCases_castSucc]))
  · refine grid_eq_of_successive (funext fun k => ?_) (fun r i => ?_) fun i r => ?_
    · fin_cases k
      · exact (hlast x).1.trans ((congrFun hxo _).trans hoz)
      · exact (hlast x).2.trans ((congrFun hxo _).trans (by rw [Fin.succ_last, ho₁]; rfl))
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (x.len_restrict _ _ mkOfSucc_subinterval_last rfl).trans
        ((hxl r (Fin.last m)).trans (by simp only [L, Fin.lastCases_last]; rfl))
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (stepOf_restrict x _ _ mkOfSucc_subinterval_last (Category.comp_id _)).trans
        ((hxs (Fin.last m) r).trans (by simp only [st, Fin.lastCases_last]))
  · obtain ⟨rfl, rfl⟩ := hx'
    refine grid_eq_of_successive (funext fun k => ?_) (fun r i => ?_) fun i r => ?_
    · induction k using Fin.lastCases with
      | last => rw [hxo, ho₁, (hlast x').2, Fin.succ_last]
      | cast k => rw [hxo, ho₀, hfront]
    · induction i using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ (hxl r (Fin.last m)).symm
        simp only [L, Fin.lastCases_last]
        exact (x'.len_restrict _ (𝟙 _) (i := 0) mkOfSucc_subinterval_last (r := r) rfl).symm
      | cast i =>
        refine Eq.trans ?_ (hxl r i.castSucc).symm
        simp only [L, Fin.lastCases_castSucc]
        exact (x'.len_restrict _ (𝟙 _) (mkOfSucc_subinterval_zero i) (r := r) rfl).symm
    · induction i using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ (hxs (Fin.last m) r).symm
        simp only [st, Fin.lastCases_last]
        exact (stepOf_restrict x' _ _ mkOfSucc_subinterval_last (Category.comp_id _)).symm
      | cast i =>
        refine Eq.trans ?_ (hxs i.castSucc r).symm
        simp only [st, Fin.lastCases_castSucc]
        exact (stepOf_restrict x' _ _ (mkOfSucc_subinterval_zero i) (Category.comp_id _)).symm

/-- **Two grids that share a row glue in one way.** -/
theorem existsUnique_grid_stack {a m : ℕ} (y : MonadModulesCell a m) (z : MonadModulesCell a 1)
    (hy : ∀ i, y.obj i ≠ 0) (ho : y.obj = z.obj)
    (h : ∀ i : Fin a, y.len (Fin.last m) i.castSucc i.succ (Fin.castSucc_le_succ i) =
      z.len 0 i.castSucc i.succ (Fin.castSucc_le_succ i)) :
    ∃! x : MonadModulesCell a (m + 1), frontRows x = y ∧ lastRows x = z := by
  have hrow₀ : ∀ r : Fin (m + 1),
      (subinterval (n := m + 1) 0 m (by omega)).toOrderHom r = r.castSucc := fun r => Fin.ext rfl
  have hrow₁ : (subinterval (n := m + 1) m 1 le_rfl).toOrderHom (1 : Fin 2) =
      Fin.last (m + 1) := Fin.ext (Nat.add_comm 1 m)
  have hrow₂ : (subinterval (n := m + 1) m 1 le_rfl).toOrderHom (0 : Fin 2) =
      (Fin.last m).castSucc := Fin.ext (Nat.zero_add m)
  let L : Fin a → Fin (m + 2) → ℕ := fun i =>
    Fin.lastCases (z.len 1 i.castSucc i.succ (Fin.castSucc_le_succ i))
      fun r => y.len r i.castSucc i.succ (Fin.castSucc_le_succ i)
  let st : Fin a → Fin (m + 1) → MonadModulesCell 1 1 := fun i =>
    Fin.lastCases (stepOf z i 0) fun r => stepOf y i r
  have hL : ∀ i (r : Fin (m + 1)), L i r.castSucc =
      y.len r i.castSucc i.succ (Fin.castSucc_le_succ i) := fun i r => by
    simp only [L, Fin.lastCases_castSucc]
  have hL₁ : ∀ i, L i (Fin.last (m + 1)) = z.len 1 i.castSucc i.succ (Fin.castSucc_le_succ i) :=
    fun i => by simp only [L, Fin.lastCases_last]
  obtain ⟨x, hxo, hxl, hxs⟩ := exists_grid_of_data y.obj hy
    (fun i => y.obj_monotone (Fin.castSucc_le_succ i)) L
    (fun i r => by
      induction r using Fin.lastCases with
      | last => rw [hL₁, ho]; exact (z.len_pos_and_idle 1 i).1
      | cast r => rw [hL]; exact (y.len_pos_and_idle r i).1)
    (fun i r => by
      induction r using Fin.lastCases with
      | last => rw [hL₁, ho]; exact (z.len_pos_and_idle 1 i).2
      | cast r => rw [hL]; exact (y.len_pos_and_idle r i).2)
    st
    (fun i r => by
      induction r using Fin.lastCases with
      | last => simp only [st, Fin.lastCases_last, ho]; rfl
      | cast r => simp only [st, Fin.lastCases_castSucc]; rfl)
    (fun i r => by
      induction r using Fin.lastCases with
      | last => simp only [st, Fin.lastCases_last, ho]; rfl
      | cast r => simp only [st, Fin.lastCases_castSucc]; rfl)
    (fun i r => by
      induction r using Fin.lastCases with
      | last => rw [hL, h]; simp only [st, Fin.lastCases_last]; rfl
      | cast r => rw [hL]; simp only [st, Fin.lastCases_castSucc]; rfl)
    (fun i r => by
      induction r using Fin.lastCases with
      | last => rw [Fin.succ_last, hL₁]; simp only [st, Fin.lastCases_last]; rfl
      | cast r =>
        rw [show r.castSucc.succ = r.succ.castSucc from rfl, hL]
        simp only [st, Fin.lastCases_castSucc]
        rfl)
  refine ⟨x, ⟨?_, ?_⟩, fun x' hx' => ?_⟩
  · refine grid_eq_of_successive hxo (fun r i => ?_) fun i r => ?_
    · exact (x.len_restrict _ _ (Category.comp_id _) (hrow₀ r)).trans
        ((hxl _ i).trans (hL i r))
    · exact (stepOf_restrict x _ _ (Category.comp_id _) (mkOfSucc_subinterval_zero r)).trans
        ((hxs i r.castSucc).trans (by simp only [st, Fin.lastCases_castSucc]))
  · refine grid_eq_of_successive (hxo.trans ho) (fun r i => ?_) fun i r => ?_
    · fin_cases r
      · exact (x.len_restrict _ _ (Category.comp_id _) hrow₂).trans
          ((hxl _ i).trans ((hL i _).trans (h i)))
      · exact (x.len_restrict _ _ (Category.comp_id _) hrow₁).trans
          ((hxl _ i).trans (hL₁ i))
    · obtain rfl : r = 0 := Subsingleton.elim _ _
      exact (stepOf_restrict x _ _ (Category.comp_id _) mkOfSucc_subinterval_last).trans
        ((hxs i (Fin.last m)).trans (by simp only [st, Fin.lastCases_last]))
  · obtain ⟨rfl, rfl⟩ := hx'
    refine grid_eq_of_successive ?_ (fun r i => ?_) fun i r => ?_
    · rw [hxo]
      rfl
    · induction r using Fin.lastCases with
      | last =>
        rw [hxl, hL₁]
        exact (x'.len_restrict _ _ (Category.comp_id _) hrow₁).symm
      | cast r =>
        rw [hxl, hL]
        exact (x'.len_restrict _ _ (Category.comp_id _) (hrow₀ r)).symm
    · induction r using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ (hxs i (Fin.last m)).symm
        simp only [st, Fin.lastCases_last]
        exact (stepOf_restrict x' _ _ (Category.comp_id _) mkOfSucc_subinterval_last).symm
      | cast r =>
        refine Eq.trans ?_ (hxs i r.castSucc).symm
        simp only [st, Fin.lastCases_castSucc]
        exact (stepOf_restrict x' _ _ (Category.comp_id _) (mkOfSucc_subinterval_zero r)).symm

/-- A cell with a single vertex in the first index is its object. -/
theorem hasConstantColumns_moduleCells₂ (S : Set (Fin 3)) :
    HasConstantColumns (moduleCells₂ S) := fun k hk w w' h => by
  have hsub : Subsingleton (Fin ((k.unop 0).len + 1)) := by
    rw [hk]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have ho : ∀ i, w.1.obj i = w'.1.obj i := fun i => by
    have e := congrArg (fun v : (moduleCells₂ S).obj (op ((rowIndex 1).obj k.unop)) => v.1.obj 0)
      (congrFun h 0)
    rw [Subsingleton.elim i ((rowVertex 1 k.unop 0 0).toOrderHom 0)]
    exact e
  refine Subtype.ext (MonadModulesCell.ext_of_val (funext ho) ?_ fun r s hrs i j hij x y _ => ?_)
  · funext r i j hij
    obtain rfl : i = j := Subsingleton.elim _ _
    rw [MonadModulesCell.len_self, MonadModulesCell.len_self]
  · obtain rfl : i = j := Subsingleton.elim _ _
    exact absurd (x.isLt.trans_eq (w.1.len_self r i)) (Nat.not_lt_zero _)

variable {S : Set (Fin 3)} (hS : (0 : Fin 3) ∉ S)

include hS

/-- The lines in the first direction of the cells are strict Segal. -/
theorem isStrictSegal_moduleCells₂_lineFst (b : ℕ) :
    SSet.IsStrictSegal ((lineFst b).op ⋙ moduleCells₂ S) := by
  refine isStrictSegal_of_existsUnique_glue fun m y z h => ?_
  have hne : ∀ {k : ℕ} (w : ((lineFst b).op ⋙ moduleCells₂ S).obj (op ⦋k⦌))
      (i : Fin (k + 1)), w.1.obj i ≠ 0 := fun w i e => hS (by rw [← e]; exact w.2 i)
  have ho : y.1.obj (Fin.last m) = z.1.obj (0 : Fin 2) :=
    congrArg (fun v : ((lineFst b).op ⋙ moduleCells₂ S).obj (op ⦋0⦌) => v.1.obj 0) h
  obtain ⟨x, ⟨hx₀, hx₁⟩, hu⟩ :=
    existsUnique_grid_append (m := m) (b := b) y.1 z.1 (hne y) (hne z) ho
  have hobj : ∀ i, x.obj i ∈ S := fun i => by
    induction i using Fin.lastCases with
    | last =>
      have e : x.obj (Fin.last (m + 1)) = z.1.obj (1 : Fin 2) := by
        rw [← hx₁]
        exact congrArg x.obj (Fin.ext (Nat.add_comm 1 m).symm)
      rw [e]
      exact z.2 (1 : Fin 2)
    | cast i =>
      have e : x.obj i.castSucc = y.1.obj i := by
        rw [← hx₀]
        exact congrArg x.obj (Fin.ext rfl)
      rw [e]
      exact y.2 i
  exact ⟨⟨x, hobj⟩, ⟨Subtype.ext hx₀, Subtype.ext hx₁⟩, fun x' hx' => Subtype.ext (hu x'.1
    ⟨congrArg Subtype.val hx'.1, congrArg Subtype.val hx'.2⟩)⟩

/-- The lines in the second direction of the cells are strict Segal. -/
theorem isStrictSegal_moduleCells₂_lineSnd (a : ℕ) :
    SSet.IsStrictSegal ((lineSnd a).op ⋙ moduleCells₂ S) := by
  refine isStrictSegal_of_existsUnique_glue fun m y z h => ?_
  have hne : ∀ i : Fin (a + 1), y.1.obj i ≠ 0 := fun i e => hS (by rw [← e]; exact y.2 i)
  have ho : y.1.obj = z.1.obj :=
    congrArg (fun v : ((lineSnd a).op ⋙ moduleCells₂ S).obj (op ⦋0⦌) => v.1.obj) h
  have hl : ∀ i : Fin a, y.1.len (Fin.last m) i.castSucc i.succ (Fin.castSucc_le_succ i) =
      z.1.len (0 : Fin 2) i.castSucc i.succ (Fin.castSucc_le_succ i) := fun i =>
    congrArg (fun v : ((lineSnd a).op ⋙ moduleCells₂ S).obj (op ⦋0⦌) =>
      v.1.len 0 i.castSucc i.succ (Fin.castSucc_le_succ i)) h
  obtain ⟨x, ⟨hx₀, hx₁⟩, hu⟩ := existsUnique_grid_stack (a := a) (m := m) y.1 z.1 hne ho hl
  have hobj : ∀ i, x.obj i ∈ S := fun i => by
    have e : x.obj i = y.1.obj i := by
      rw [← hx₀]
      rfl
    rw [e]
    exact y.2 i
  exact ⟨⟨x, hobj⟩, ⟨Subtype.ext hx₀, Subtype.ext hx₁⟩, fun x' hx' => Subtype.ext (hu x'.1
    ⟨congrArg Subtype.val hx'.1, congrArg Subtype.val hx'.2⟩)⟩

/-- **The cells form a Segal space in both indices.** -/
theorem isNUpleSegal_moduleCells₂ :
    IsNUpleSegal (n := 2) (moduleCells₂ S ⋙ discrete) := by
  refine (isNUpleSegal_comp_discrete_iff _).2 fun i k => ?_
  fin_cases i
  · have e : sliceFunctor 0 k = lineFst (k 1).len := Functor.pi_ext _ _ fun c => by
      fin_cases c <;> exact CategoryTheory.Functor.ext (fun _ => rfl)
    change SSet.IsStrictSegal ((sliceFunctor 0 k).op ⋙ _)
    rw [e]
    exact isStrictSegal_moduleCells₂_lineFst hS _
  · have e : sliceFunctor 1 k = lineSnd (k 0).len := Functor.pi_ext _ _ fun c => by
      fin_cases c <;> exact CategoryTheory.Functor.ext (fun _ => rfl)
    change SSet.IsStrictSegal ((sliceFunctor 1 k).op ⋙ _)
    rw [e]
    exact isStrictSegal_moduleCells₂_lineSnd hS _

end HigherFusion
