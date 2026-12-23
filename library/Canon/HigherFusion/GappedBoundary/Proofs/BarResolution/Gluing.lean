import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceExtension
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.CrossingWords
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.CutExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Gluing a left and a right module

Into an injectively fibrant Segal space with three indices, a natural family of values at the
cells of the walking monad with two modules that miss `0` or miss `2` extends to all cells. The
crossing cells are taken by the dimension of the root of their chain of words; the cells over one
nondegenerate chain are the faces of one cut simplex, and those of them already given are its
proper faces. The induction is stated for families of simplices of any dimension subject to a
natural condition, so that it also gives homotopies between two extensions.

## Main results

* `HigherFusion.BarResolution.exists_natural_values`: families extend when cut simplices fill.
* `HigherFusion.BarResolution.exists_glue`: the extension.
-/

open CategoryTheory Simplicial Opposite Limits
open HigherFusion.Condensation HigherCat

noncomputable section

namespace HigherFusion.BarResolution

open BarIndex

variable {B : Canon.MultiSimplicialSpace.{0} 3} {K K' : Fin 3 → SimplexCategory}

/-- A cell of the monad with two modules which misses `0` or misses `2`. -/
def InEnds (w : (moduleCells Set.univ).obj (op K)) : Prop :=
  (∀ i, w.1.obj i ≠ 0) ∨ ∀ i, w.1.obj i ≠ 2

theorem InEnds.map {w : (moduleCells Set.univ).obj (op K)} (hw : InEnds w) (f : K' ⟶ K) :
    InEnds ((moduleCells Set.univ).map f.op w) :=
  hw.imp (fun h i => h ((f 0).toOrderHom i)) fun h i => h ((f 0).toOrderHom i)

theorem inEnds_of_not_crossing {w : (moduleCells Set.univ).obj (op K)}
    (h : ¬ (w.1.obj 0 = 0 ∧ w.1.obj (Fin.last _) = 2)) : InEnds w := by
  by_cases h₀ : w.1.obj 0 = 0
  · refine .inr fun i hi => h ⟨h₀, le_antisymm (Fin.le_last _)
      (hi.symm.le.trans (w.1.obj_monotone (Fin.le_last i)))⟩
  · exact .inl fun i hi => h₀ (le_antisymm
      ((w.1.obj_monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _))

/-- A chain is a degeneracy of one of dimension below `k`. -/
def Below (k : ℕ) {b : ℕ} (σ : ComposableArrows BarIndex b) : Prop :=
  ∃ (m : ℕ) (_ : m < k) (e : ⦋b⦌ ⟶ ⦋m⦌) (y : (nerve BarIndex) _⦋m⦌),
    σ = (nerve BarIndex).map e.op y

theorem nerve_map_map {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (y : (nerve BarIndex).obj (op c)) :
    (nerve BarIndex).map f.op ((nerve BarIndex).map g.op y) =
      (nerve BarIndex).map (f ≫ g).op y := by
  rw [op_comp, Functor.map_comp]
  rfl

theorem Below.map {k b b' : ℕ} {σ : ComposableArrows BarIndex b} (h : Below k σ)
    (φ : ⦋b'⦌ ⟶ ⦋b⦌) : Below k ((nerve BarIndex).map φ.op σ) := by
  obtain ⟨m, hm, e, y, rfl⟩ := h
  exact ⟨m, hm, φ ≫ e, y, nerve_map_map φ e y⟩

theorem below_of_not_surjective {k b : ℕ} (y : (nerve BarIndex) _⦋k⦌) (g : ⦋b⦌ ⟶ ⦋k⦌)
    (hg : ¬ Function.Surjective g.toOrderHom) : Below k ((nerve BarIndex).map g.op y) := by
  refine ⟨(image g).len, ?_, factorThruImage g, (nerve BarIndex).map (image.ι g).op y, ?_⟩
  · refine lt_of_le_of_ne (SimplexCategory.len_le_of_mono (image.ι g)) fun e => hg ?_
    have : IsIso (image.ι g) := (SimplexCategory.isIso_iff_of_mono _).2 e
    rw [← SimplexCategory.epi_iff_surjective, ← image.fac g]
    infer_instance
  · conv_lhs => rw [← image.fac g]
    exact (nerve_map_map (factorThruImage g) (image.ι g) y).symm

/-- A surjective degeneracy of a nondegenerate chain is not below its dimension. -/
theorem not_below_of_surjective {k b : ℕ} (y : (nerve BarIndex).nonDegenerate k)
    (g : ⦋b⦌ ⟶ ⦋k⦌) (hg : Function.Surjective g.toOrderHom) :
    ¬ Below k ((nerve BarIndex).map g.op y.1) := fun ⟨m, hm, e, z, hz⟩ => by
  have : Epi g := SimplexCategory.epi_iff_surjective.2 hg
  obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi g
  refine y.2 ⟨m, hm, s.section_ ≫ e, z, ?_⟩
  rw [← nerve_map_map, ← hz, nerve_map_map, s.id, op_id]
  exact ConcreteCategory.congr_hom ((nerve BarIndex).map_id _) _

/-- The cells reached at stage `k`: the crossing ones among them have chains below `k`. -/
def Reached (k : ℕ) (w : (moduleCells Set.univ).obj (op K)) : Prop :=
  ∀ h₀ h₂, Below k (w.1.crossingChain h₀ h₂)

theorem InEnds.reached {k : ℕ} {w : (moduleCells Set.univ).obj (op K)} (hw : InEnds w) :
    Reached k w := fun h₀ h₂ => (hw.elim (fun h => h 0 h₀) fun h => h _ h₂).elim

theorem inEnds_of_reached_zero {w : (moduleCells Set.univ).obj (op K)} (hw : Reached 0 w) :
    InEnds w :=
  inEnds_of_not_crossing fun h => by
    obtain ⟨m, hm, -⟩ := hw h.1 h.2
    exact Nat.not_lt_zero m hm

theorem Reached.map {k : ℕ} {w : (moduleCells Set.univ).obj (op K)} (hw : Reached k w)
    (f : K' ⟶ K) : Reached k ((moduleCells Set.univ).map f.op w) := fun h₀ h₂ => by
  have h₀' : w.1.obj 0 = 0 := le_antisymm
    ((w.1.obj_monotone (Fin.zero_le _)).trans_eq h₀) (Fin.zero_le _)
  have h₂' : w.1.obj (Fin.last _) = 2 := le_antisymm (Fin.le_last _)
    (h₂.symm.le.trans (w.1.obj_monotone (Fin.le_last _)))
  exact (MonadModulesCell.crossingChain_restrict w.1 h₀' h₂' (f 0) (f 1) h₀ h₂).symm ▸
    (hw h₀' h₂').map (f 1)

/-- The cell of a chain with a vertex at every position, in three indices. -/
def cutCellAt {k : ℕ} (σ : ComposableArrows BarIndex k) :
    (moduleCells Set.univ).obj (op (cutIndex (lastLength σ) k)) :=
  ⟨cutCell σ, fun _ => trivial⟩

theorem cutCell_obj_zero {k : ℕ} (σ : ComposableArrows BarIndex k) : (cutCell σ).obj 0 = 0 :=
  (cutObj_eq_zero σ (i := 0)).2 rfl

theorem cutCell_obj_last {k : ℕ} (σ : ComposableArrows BarIndex k) :
    (cutCell σ).obj (Fin.last _) = 2 :=
  (cutObj_eq_two σ (i := Fin.last _)).2 rfl

theorem crossingChain_cutCell {k : ℕ} (σ : ComposableArrows BarIndex k) (h₀ h₂) :
    (cutCell σ).crossingChain h₀ h₂ = σ := by
  refine chain_ext (fun r => ?_) fun r s h x y e => ?_
  · change pulledCut σ r (Fin.last (lastLength σ)).val - pulledCut σ r 0 - 2 = _
    rw [Fin.val_last, pulledCut_lastLength, pulledCut_zero]
    rfl
  · refine (MonadModulesCell.crossingChain_rowMap _ h₀ h₂ h x (Fin.cast
      (MonadModulesCell.crossingChain_n _ h₀ h₂ r) x) rfl).trans ?_
    refine (cutMap_val σ h _).trans ?_
    refine (congrArg₂ (· - ·) (congrArg (fun z => (rowMap σ r s h z : ℕ)) (Fin.ext ?_))
      (pulledCut_zero σ s)).trans (Nat.sub_zero _)
    change pulledCut σ r 0 + (x : ℕ) = y
    rw [pulledCut_zero, zero_add, e]

/-- The chain of a crossing face of the cell of a chain. -/
theorem crossingChain_map_cutCellAt {k : ℕ} (σ : ComposableArrows BarIndex k)
    (g : K ⟶ cutIndex (lastLength σ) k) (h₀ h₂) :
    (((moduleCells Set.univ).map g.op (cutCellAt σ)).1.crossingChain h₀ h₂ :
      ComposableArrows BarIndex _) = (nerve BarIndex).map (g 1).op σ :=
  (MonadModulesCell.crossingChain_restrict (cutCell σ) (cutCell_obj_zero σ) (cutCell_obj_last σ)
    (g 0) (g 1) h₀ h₂).trans
    (congrArg ((nerve BarIndex).map (g 1).op) (crossingChain_cutCell σ _ _))

theorem pulledCut_last_sub {k : ℕ} (σ : ComposableArrows BarIndex k) {t : Fin (k + 1)}
    (ht : t = Fin.last k) {c c₀ : ℕ} (hc : c ≤ lastLength σ) (h₀ : c₀ = 0) :
    pulledCut σ t c - pulledCut σ t c₀ = c := by
  subst ht h₀
  rw [pulledCut_zero, pulledCut_last σ hc, Nat.sub_zero]

/-- A face of the cell of a chain is proper when it is in the ends or loses dimension. -/
theorem reached_map_of_isProperCut {k : ℕ} (σ : ComposableArrows BarIndex k)
    (g : K ⟶ cutIndex (lastLength σ) k) (hg : IsProperCut g) :
    Reached k ((moduleCells Set.univ).map g.op (cutCellAt σ)) := by
  rcases hg with (hg | hg) | hg
  · exact InEnds.reached (.inl fun i hi => hg i (Fin.ext ((cutObj_eq_zero σ).1 hi)))
  · exact InEnds.reached (.inr fun i hi => hg i (Fin.ext ((cutObj_eq_two σ).1 hi)))
  · intro h₀ h₂
    exact (crossingChain_map_cutCellAt σ g h₀ h₂).symm ▸ below_of_not_surjective σ (g 1) hg

/-- Maps into the index of a chain are equal when their first two entries are. -/
theorem cutIndex_hom_ext {L k : ℕ} {g g' : K ⟶ cutIndex L k} (h₀ : g 0 = g' 0) (h₁ : g 1 = g' 1) :
    g = g' := by
  funext j
  induction j using Fin.cases with
  | zero => exact h₀
  | succ j =>
    induction j using Fin.cases with
    | zero => exact h₁
    | succ j => exact Subsingleton.elim (α := K j.succ.succ ⟶ ⦋0⦌) _ _

/-- A cell not yet reached is a face of the cell of a unique nondegenerate chain. -/
theorem eq_of_map_cutCellAt_eq {k : ℕ} {σ σ' : (nerve BarIndex).nonDegenerate k}
    (g : K ⟶ cutIndex (lastLength σ.1) k) (g' : K ⟶ cutIndex (lastLength σ'.1) k)
    (e : (moduleCells Set.univ).map g.op (cutCellAt σ.1) =
      (moduleCells Set.univ).map g'.op (cutCellAt σ'.1))
    (hw : ¬ Reached k ((moduleCells Set.univ).map g.op (cutCellAt σ.1))) :
    ∃ h : σ = σ', g' = h ▸ g := by
  have hg : ∀ (τ : (nerve BarIndex).nonDegenerate k) (f : K ⟶ cutIndex (lastLength τ.1) k),
      ¬ Reached k ((moduleCells Set.univ).map f.op (cutCellAt τ.1)) →
      Function.Surjective (f 1).toOrderHom := fun τ f hf => by
    by_contra h
    exact hf (reached_map_of_isProperCut τ.1 f (.inr h))
  have hg₁ := hg σ g hw
  have hg₂ := hg σ' g' (e ▸ hw)
  obtain ⟨h₀, h₂⟩ : (((moduleCells Set.univ).map g.op (cutCellAt σ.1)).1.obj 0 = 0) ∧
      ((moduleCells Set.univ).map g.op (cutCellAt σ.1)).1.obj (Fin.last _) = 2 := by
    by_contra h
    exact hw (inEnds_of_not_crossing h).reached
  have key : ∀ w', w' = (moduleCells Set.univ).map g.op (cutCellAt σ.1) → ∀ p₀ p₂,
      w'.1.crossingChain p₀ p₂ = (nerve BarIndex).map (g 1).op σ.1 := by
    rintro _ rfl p₀ p₂
    exact crossingChain_map_cutCellAt σ.1 g p₀ p₂
  have h₀' := (congrArg (fun v => v.1.obj 0) e).symm.trans h₀
  have h₂' := (congrArg (fun v => v.1.obj (Fin.last _)) e).symm.trans h₂
  have hc : (nerve BarIndex).map (g 1).op σ.1 = (nerve BarIndex).map (g' 1).op σ'.1 :=
    (key _ e.symm h₀' h₂').symm.trans (crossingChain_map_cutCellAt σ'.1 g' h₀' h₂')
  have : Epi (X := ⦋(K 1).len⦌) (Y := ⦋k⦌) (g 1) := SimplexCategory.epi_iff_surjective.2 hg₁
  obtain rfl : σ = σ' :=
    SSet.unique_nonDegenerate_simplex _ _ (g 1) σ rfl (g' 1) σ' hc
  have h₁ : g 1 = g' 1 := SSet.unique_nonDegenerate_map _ _ (g 1) σ rfl (g' 1) σ hc
  refine ⟨rfl, (cutIndex_hom_ext ?_ h₁).symm⟩
  have hlast : (g 1).toOrderHom (Fin.last _) = Fin.last k := by
    obtain ⟨r, hr⟩ := hg₁ (Fin.last k)
    exact le_antisymm (Fin.le_last _) (hr.symm.le.trans ((g 1).toOrderHom.monotone (Fin.le_last r)))
  have hpos : ∀ (f : K ⟶ cutIndex (lastLength σ.1) k), (f 1).toOrderHom (Fin.last _) = Fin.last k →
      ((moduleCells Set.univ).map f.op (cutCellAt σ.1)).1.obj 0 = 0 → ∀ i,
      ((moduleCells Set.univ).map f.op (cutCellAt σ.1)).1.len (Fin.last _) 0 i (Fin.zero_le _) =
        ((f 0).toOrderHom i : Fin (lastLength σ.1 + 1)).val := fun f hf p₀ i => by
    change pulledCut σ.1 ((f 1).toOrderHom (Fin.last (K 1).len))
        ((f 0).toOrderHom i : Fin (lastLength σ.1 + 1)).val -
      pulledCut σ.1 ((f 1).toOrderHom (Fin.last (K 1).len))
        ((f 0).toOrderHom 0 : Fin (lastLength σ.1 + 1)).val = _
    exact pulledCut_last_sub σ.1 hf (Nat.lt_succ_iff.1 (Fin.isLt _)) ((cutObj_eq_zero σ.1).1 p₀)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
  have hl : ∀ w', w' = (moduleCells Set.univ).map g.op (cutCellAt σ.1) →
      w'.1.len (Fin.last _) 0 i (Fin.zero_le _) =
        ((g 0).toOrderHom i : Fin (lastLength σ.1 + 1)).val := by
    rintro _ rfl
    exact hpos g hlast h₀ i
  exact (hl _ e.symm).symm.trans (hpos g' (h₁ ▸ hlast) h₀' i)

/-- A cell reached at the next stage and not at this one is a face of the cell of a nondegenerate
chain. -/
theorem exists_map_cutCellAt {k : ℕ} {w : (moduleCells Set.univ).obj (op K)}
    (hw : Reached (k + 1) w) (hw' : ¬ Reached k w) :
    ∃ (σ : (nerve BarIndex).nonDegenerate k) (g : K ⟶ cutIndex (lastLength σ.1) k),
      w = (moduleCells Set.univ).map g.op (cutCellAt σ.1) := by
  obtain ⟨h₀, h₂, hn⟩ : ∃ h₀ h₂, ¬ Below k (w.1.crossingChain h₀ h₂) := by
    simpa [Reached] using hw'
  obtain ⟨m, hm, e, y, hy⟩ := hw h₀ h₂
  obtain ⟨m', f, hf, z, rfl⟩ := SSet.exists_nonDegenerate (nerve BarIndex) y
  rw [nerve_map_map] at hy
  have hm' : m' ≤ m := SimplexCategory.len_le_of_epi f
  obtain rfl : m' = k := by
    refine le_antisymm (hm'.trans (Nat.lt_succ_iff.1 hm)) (not_lt.1 fun h => hn ?_)
    exact ⟨m', h, e ≫ f, z.1, hy⟩
  have hs : Function.Surjective (e ≫ f).toOrderHom := by
    by_contra h
    exact hn (hy ▸ below_of_not_surjective z.1 (e ≫ f) h)
  have hlast : (e ≫ f).toOrderHom (Fin.last _) = Fin.last m' := by
    obtain ⟨r, hr⟩ := hs (Fin.last m')
    exact le_antisymm (Fin.le_last _)
      (hr.symm.le.trans ((e ≫ f).toOrderHom.monotone (Fin.le_last r)))
  have hL : w.1.len (Fin.last (K 1).len) 0 (Fin.last (K 0).len) (Fin.zero_le _) =
      lastLength z.1 := by
    rw [← w.1.crossingChain_n h₀ h₂, hy]
    change (z.1.obj ((e ≫ f).toOrderHom (Fin.last _))).n + 2 = _
    rw [hlast]
  have hle : ∀ i, w.1.len (Fin.last (K 1).len) 0 i (Fin.zero_le _) < lastLength z.1 + 1 :=
      fun i => by
    have := w.1.len_add (Fin.last (K 1).len) 0 i (Fin.last (K 0).len) (Fin.zero_le _)
      (Fin.le_last _)
    omega
  let θ : K 0 ⟶ ⦋lastLength z.1⦌ := SimplexCategory.Hom.mk
    ⟨fun i => ⟨w.1.len (Fin.last (K 1).len) 0 i (Fin.zero_le _), hle i⟩, fun i j hij => by
      have := w.1.len_add (Fin.last (K 1).len) 0 i j (Fin.zero_le _) hij
      refine Fin.le_def.2 ?_
      simp only
      omega⟩
  refine ⟨z, Fin.cases θ (Fin.cases (e ≫ f) fun _ => SimplexCategory.const _ _ 0),
    Subtype.ext ?_⟩
  exact w.1.eq_cutCell_restrict h₀ h₂ z.1 (e ≫ f) hlast hy θ fun i => rfl

variable {m : SimplexCategoryᵒᵖ}

/-- A condition on simplices at the cells that restriction preserves. -/
structure CellCondition (B : Canon.MultiSimplicialSpace.{0} 3) (m : SimplexCategoryᵒᵖ) where
  /-- The condition. -/
  Holds : ∀ ⦃K : Fin 3 → SimplexCategory⦄, (moduleCells Set.univ).obj (op K) →
    (B.obj (op K)).obj m → Prop
  /-- It restricts. -/
  map : ∀ ⦃K K' : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
    (x : (B.obj (op K)).obj m) (f : K' ⟶ K), Holds w x →
      Holds ((moduleCells Set.univ).map f.op w) (act B f x)

/-- At every chain, natural values at the proper faces of its cut simplex that satisfy the
condition are the faces of a value that satisfies it. -/
def CellCondition.Fills (P : CellCondition B m) : Prop :=
  ∀ {k : ℕ} (σ : ComposableArrows BarIndex k)
    (e : ∀ ⦃K : Fin 3 → SimplexCategory⦄ (g : K ⟶ cutIndex (lastLength σ) k),
      IsProperCut g → (B.obj (op K)).obj m),
    (∀ ⦃K K' : Fin 3 → SimplexCategory⦄ (g : K ⟶ cutIndex (lastLength σ) k) (hg : IsProperCut g)
      (h : K' ⟶ K), act B h (e g hg) = e (h ≫ g) (hg.comp h)) →
    (∀ ⦃K : Fin 3 → SimplexCategory⦄ (g : K ⟶ cutIndex (lastLength σ) k) (hg : IsProperCut g),
      P.Holds ((moduleCells Set.univ).map g.op (cutCellAt σ)) (e g hg)) →
    ∃ x, P.Holds (cutCellAt σ) x ∧ ∀ ⦃K : Fin 3 → SimplexCategory⦄
      (g : K ⟶ cutIndex (lastLength σ) k) (hg : IsProperCut g), act B g x = e g hg

variable (P : CellCondition B m)
  (g₀ : ∀ ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K)),
    InEnds w → (B.obj (op K)).obj m)

/-- Compatible values at the cells reached at stage `k`. -/
structure PartialGlue (k : ℕ) where
  /-- The values. -/
  value : ∀ ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K)),
    Reached k w → (B.obj (op K)).obj m
  /-- They are natural. -/
  natural : ∀ ⦃K K' : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
    (hw : Reached k w) (f : K' ⟶ K),
    act B f (value w hw) = value ((moduleCells Set.univ).map f.op w) (hw.map f)
  /-- They satisfy the condition. -/
  holds : ∀ ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
    (hw : Reached k w), P.Holds w (value w hw)
  /-- They extend the given ones. -/
  extends_ends : ∀ ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
    (hw : Reached k w) (he : InEnds w), value w hw = g₀ w he

variable {P g₀}

theorem PartialGlue.value_congr {k : ℕ} (F : PartialGlue P g₀ k)
    {w w' : (moduleCells Set.univ).obj (op K)} (e : w = w') (h : Reached k w)
    (h' : Reached k w') : F.value w h = F.value w' h' := by
  subst e
  rfl

/-- One more stage. -/
theorem PartialGlue.exists_succ (hP : P.Fills) {k : ℕ} (F : PartialGlue P g₀ k) :
    ∃ F' : PartialGlue P g₀ (k + 1), ∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K))
      (hw : Reached k w) (hw' : Reached (k + 1) w), F'.value w hw' = F.value w hw := by
  classical
  have hfill : ∀ σ : (nerve BarIndex).nonDegenerate k,
      ∃ x, P.Holds (cutCellAt σ.1) x ∧ ∀ ⦃K⦄
        (g : K ⟶ cutIndex (lastLength σ.1) k) (hg : IsProperCut g),
        act B g x = F.value _ (reached_map_of_isProperCut σ.1 g hg) := fun σ =>
    hP σ.1 (fun K g hg => F.value _ (reached_map_of_isProperCut σ.1 g hg))
      (fun K K' g hg h => (F.natural _ _ h).trans (F.value_congr (by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl) _ _)) fun K g hg => F.holds _ _
  choose x hxP hx using hfill
  let val : ∀ ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K)),
      Reached (k + 1) w → (B.obj (op K)).obj m := fun K w hw =>
    if h : Reached k w then F.value w h
    else act B (exists_map_cutCellAt hw h).choose_spec.choose
      (x (exists_map_cutCellAt hw h).choose)
  have key : ∀ ⦃K⦄ (σ : (nerve BarIndex).nonDegenerate k)
      (g : K ⟶ cutIndex (lastLength σ.1) k) (w : (moduleCells Set.univ).obj (op K))
      (hw : Reached (k + 1) w), w = (moduleCells Set.univ).map g.op (cutCellAt σ.1) →
      val w hw = act B g (x σ) := by
    rintro K σ g w hw rfl
    by_cases h : Reached k ((moduleCells Set.univ).map g.op (cutCellAt σ.1))
    · refine (dif_pos h).trans ?_
      by_cases hg : IsProperCut g
      · exact (hx σ g hg).symm
      · exfalso
        have hs : Function.Surjective (g 1).toOrderHom := by_contra fun hs => hg (.inr hs)
        have h₀ : ∃ i, (g 0).toOrderHom i = (0 : Fin (lastLength σ.1 + 1)) :=
          not_forall_not.1 fun h => hg (.inl (.inl h))
        have h₂ : ∃ i, (g 0).toOrderHom i = Fin.last (lastLength σ.1) :=
          not_forall_not.1 fun h => hg (.inl (.inr h))
        obtain ⟨i, hi⟩ := h₀
        obtain ⟨j, hj⟩ := h₂
        have p₀ : ((moduleCells Set.univ).map g.op (cutCellAt σ.1)).1.obj 0 = 0 :=
          (cutObj_eq_zero σ.1).2 (Nat.le_zero.1 ((Fin.le_def.1
            ((g 0).toOrderHom.monotone (Fin.zero_le i))).trans_eq (congrArg Fin.val hi)))
        have p₂ : ((moduleCells Set.univ).map g.op (cutCellAt σ.1)).1.obj (Fin.last _) = 2 :=
          (cutObj_eq_two σ.1).2 (le_antisymm (Nat.lt_succ_iff.1 (Fin.isLt _))
            ((congrArg Fin.val hj).symm.le.trans
              (Fin.le_def.1 ((g 0).toOrderHom.monotone (Fin.le_last j)))))
        refine not_below_of_surjective σ (g 1) hs ?_
        exact crossingChain_map_cutCellAt σ.1 g p₀ p₂ ▸ h p₀ p₂
    · refine (dif_neg h).trans ?_
      generalize_proofs _ h₁
      obtain ⟨hσ, hg⟩ := eq_of_map_cutCellAt_eq g h₁.choose
        (exists_map_cutCellAt hw h).choose_spec.choose_spec h
      revert hg
      generalize h₁.choose = g'
      intro hg
      subst hg
      have : ∀ τ (hτ : σ = τ), act B (hτ ▸ g : K ⟶ cutIndex (lastLength τ.1) k) (x τ) =
          act B g (x σ) := by
        rintro _ rfl
        rfl
      exact this _ hσ
  refine ⟨⟨val, fun K K' w hw f => ?_, fun K w hw => ?_, fun K w hw he => ?_⟩,
    fun K w hw hw' => dif_pos hw⟩
  · by_cases h : Reached k w
    · exact (congrArg (act B f) (dif_pos h)).trans
        ((F.natural w h f).trans (dif_pos (h.map f)).symm)
    · obtain ⟨σ, g, rfl⟩ := exists_map_cutCellAt hw h
      rw [key σ g _ hw rfl, key σ (f ≫ g) _ (hw.map f) (by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl), act_comp]
  · by_cases h : Reached k w
    · rw [show val w hw = F.value w h from dif_pos h]
      exact F.holds w h
    · obtain ⟨σ, g, rfl⟩ := exists_map_cutCellAt hw h
      rw [key σ g _ hw rfl]
      exact P.map _ _ g (hxP σ)
  · exact (dif_pos he.reached).trans (F.extends_ends w he.reached he)

/-- Natural values at the ends that satisfy a condition which fills extend to all cells. -/
theorem exists_natural_values (hP : P.Fills)
    (hg₀ : ∀ ⦃K K' : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
      (hw : InEnds w) (f : K' ⟶ K),
      act B f (g₀ w hw) = g₀ ((moduleCells Set.univ).map f.op w) (hw.map f))
    (hP₀ : ∀ ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
      (hw : InEnds w), P.Holds w (g₀ w hw)) :
    ∃ val : ∀ ⦃K : Fin 3 → SimplexCategory⦄, (moduleCells Set.univ).obj (op K) →
        (B.obj (op K)).obj m,
      (∀ ⦃K K' : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
        (f : K' ⟶ K), act B f (val w) = val ((moduleCells Set.univ).map f.op w)) ∧
      (∀ ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K)),
        P.Holds w (val w)) ∧
      ∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K)) (hw : InEnds w), val w = g₀ w hw := by
  classical
  let F₀ : PartialGlue P g₀ 0 :=
    ⟨fun K w hw => g₀ w (inEnds_of_reached_zero hw), fun K K' w hw f => hg₀ w _ f,
      fun K w hw => hP₀ w _, fun K w hw he => rfl⟩
  choose next hnext using fun k (F : PartialGlue P g₀ k) => F.exists_succ hP
  let F : ∀ k, PartialGlue P g₀ k := fun k => Nat.rec F₀ (fun k F => next k F) k
  have hmono : ∀ {k l : ℕ}, k ≤ l → ∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K))
      (hk : Reached k w) (hl : Reached l w), (F l).value w hl = (F k).value w hk := by
    intro k l hkl
    induction hkl with
    | refl => exact fun K w hk hl => rfl
    | @step l hkl ih =>
      intro K w hk hl
      have : Reached l w := fun h₀ h₂ => by
        obtain ⟨m, hm, r⟩ := hk h₀ h₂
        exact ⟨m, hm.trans_le hkl, r⟩
      exact (hnext l (F l) w this hl).trans (ih w hk this)
  have hmem : ∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K)), Reached ((K 1).len + 1) w :=
    fun K w h₀ h₂ => ⟨(K 1).len, Nat.lt_succ_self _, 𝟙 _, w.1.crossingChain h₀ h₂, by
      rw [op_id]
      exact (ConcreteCategory.congr_hom ((nerve BarIndex).map_id _) _).symm⟩
  refine ⟨fun K w => (F _).value w (hmem w), fun K K' w f => ?_,
    fun K w => (F _).holds w (hmem w), fun K w hw => (F _).extends_ends w (hmem w) hw⟩
  refine ((F _).natural w (hmem w) f).trans ?_
  rcases le_total ((K 1).len + 1) ((K' 1).len + 1) with h | h
  · exact (hmono h _ _ _).symm
  · exact hmono h _ _ _

/-- **Gluing.** Natural values at the cells that miss `0` or `2` extend to all cells. -/
theorem exists_glue {g₀ : ∀ ⦃K : Fin 3 → SimplexCategory⦄
      (w : (moduleCells Set.univ).obj (op K)), InEnds w → (B.obj (op K)) _⦋0⦌}
    (hB : Canon.IsInjectivelyFibrant B) (hS : IsNUpleSegal (n := 3) B)
    (hg₀ : ∀ ⦃K K' : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
      (hw : InEnds w) (f : K' ⟶ K),
      act B f (g₀ w hw) = g₀ ((moduleCells Set.univ).map f.op w) (hw.map f)) :
    ∃ G : moduleShape ⟶ B, ∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K)) (hw : InEnds w),
      (G.app (op K)).app (op ⦋0⦌) w = g₀ w hw := by
  obtain ⟨val, hval, -, hval₀⟩ := exists_natural_values
    (P := ⟨fun _ _ _ => True, fun _ _ _ _ _ h => h⟩) (g₀ := g₀)
    (fun σ e he _ => (exists_cut_filler e he hB hS (Nat.le_add_left 2 _)).imp
      fun _ hx => ⟨trivial, hx⟩) hg₀ fun _ _ _ => trivial
  let G : moduleShape ⟶ B :=
    { app := fun K =>
        { app := fun m => ↾fun (w : (moduleCells Set.univ).obj K) =>
            (B.obj K).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (val (K := K.unop) w)
          naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _
            fun (w : (moduleCells Set.univ).obj K) =>
            congrArg (fun a => a (val (K := K.unop) w))
              ((B.obj K).map_comp (SimplexCategory.const m.unop ⦋0⦌ 0).op ψ) }
      naturality := fun K K' f => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
        fun (w : (moduleCells Set.univ).obj K) =>
          ((congrArg ((B.obj K').map _) (hval (K := K.unop) w f.unop)).symm.trans
            (NatTrans.naturality_apply (B.map f) _ _).symm) }
  refine ⟨G, fun K w hw => ?_⟩
  change (B.obj (op K)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (val w) = g₀ w hw
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
  exact (ConcreteCategory.congr_hom ((B.obj (op K)).map_id _) _).trans (hval₀ w hw)

end HigherFusion.BarResolution
