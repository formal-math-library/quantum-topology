import Canon.CobordismProgram.DeloopingSpectrum
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Coordinates on the simplicial spheres

The non-base elements of `S^n` in degree `k` are tuples of simplices of the interval. A point of
the topological `k`-simplex makes of each a point of the cube, the tuple of their times; up to
collapsing the boundary of the cube this is natural in `k`, and the inclusion of a slice adds the
time of the slice as a last coordinate.

## Main definitions

* `CobordismProgram.Assembly.sphereWeight`: the point of the cube of an element at a time.
* `CobordismProgram.Assembly.IsTrivialWeight`: it is the base point of the sphere.

## Main results

* `CobordismProgram.Assembly.sphereWeight_map`: naturality up to collapse.
* `CobordismProgram.Assembly.sphereWeight_sliceMap`: the slices.
-/

open CategoryTheory Simplicial Opposite HigherCat InfinityCat
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram.Assembly

/-- The two components of an element of a smash product of finite pointed sets. -/
def indexPair {m j : ℕ} : Fin (m * j + 1) → Fin (m + 1) × Fin (j + 1) :=
  Fin.cases (0, 0) fun i => ((finProdFinEquiv.symm i).1.succ, (finProdFinEquiv.symm i).2.succ)

/-- A component of a non-base element is not the base point. -/
theorem indexPair_eq_zero_iff {m j : ℕ} (a : Fin (m * j + 1)) :
    (a = 0 ↔ (indexPair a).1 = 0) ∧ (a = 0 ↔ (indexPair a).2 = 0) := by
  induction a using Fin.cases with
  | zero => simp [indexPair]
  | succ i => simp [indexPair, Fin.succ_ne_zero]

/-- The pair of the components determines an element. -/
theorem indexPair_injective {m j : ℕ} : Function.Injective (indexPair (m := m) (j := j)) := by
  intro a b h
  induction a using Fin.cases with
  | zero => exact ((indexPair_eq_zero_iff b).1.2 (congrArg Prod.fst h).symm).symm
  | succ i =>
    induction b using Fin.cases with
    | zero => exact (indexPair_eq_zero_iff i.succ).1.2 (congrArg Prod.fst h)
    | succ i' =>
      simp only [indexPair, Fin.cases_succ, Prod.mk.injEq, Fin.succ_inj] at h
      exact congrArg Fin.succ (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2))

/-- Smash products of pointed maps act componentwise, up to the base point. -/
theorem indexPair_smash_map {m j m' j' : SegalGamma} (f : m ⟶ m') (g : j ⟶ j')
    (a : Fin ((show ℕ from m) * (show ℕ from j) + 1)) :
    indexPair (m := (show ℕ from m')) (j := (show ℕ from j'))
        ((SegalGamma.smash.map ((f, g) : (m, j) ⟶ (m', j'))).hom.toFun a) =
      if f.hom.toFun (indexPair a).1 = 0 ∨ g.hom.toFun (indexPair a).2 = 0 then (0, 0)
      else (f.hom.toFun (indexPair a).1, g.hom.toFun (indexPair a).2) := by
  induction a using Fin.cases with
  | zero =>
    exact (congrArg _ (SegalGamma.smash.map ((f, g) : (m, j) ⟶ (m', j'))).hom.map_point).trans
      (if_pos (Or.inl f.hom.map_point)).symm
  | succ i =>
    change indexPair (m := (show ℕ from m')) (j := (show ℕ from j')) ((((if h :
      f.hom.toFun (Fin.succ (finProdFinEquiv.symm i).1) = 0 then none
      else some ((f.hom.toFun (Fin.succ (finProdFinEquiv.symm i).1)).pred h)).bind fun x =>
      (if h : g.hom.toFun (Fin.succ (finProdFinEquiv.symm i).2) = 0 then none
      else some ((g.hom.toFun (Fin.succ (finProdFinEquiv.symm i).2)).pred h)).map fun y =>
        finProdFinEquiv (x, y)).elim 0 Fin.succ)) = _
    by_cases hf : f.hom.toFun (Fin.succ (finProdFinEquiv.symm i).1) = 0
    · rw [dif_pos hf, if_pos (Or.inl (by exact hf))]
      rfl
    by_cases hg : g.hom.toFun (Fin.succ (finProdFinEquiv.symm i).2) = 0
    · rw [dif_neg hf, dif_pos hg, if_pos (Or.inr (by exact hg))]
      rfl
    rw [dif_neg hf, dif_neg hg, if_neg (not_or.2 ⟨by exact hf, by exact hg⟩)]
    simp only [indexPair, Option.bind_some, Option.map_some, Option.elim_some, Fin.cases_succ,
      Equiv.symm_apply_apply, Fin.succ_pred]

/-- The simplex of the interval of an element of `⟨k⟩`: the step up at the element, and the
constant `1` for the base point. -/
def indexSimplex {k : ℕ} (a : Fin (k + 1)) : (Δ[1] : SSet.{0}).obj (op ⦋k⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun i => if a ≤ i then 1 else 0
      monotone' := fun i i' h => by
        dsimp only
        split_ifs with h₁ h₂
        exacts [le_rfl, absurd (h₁.trans h) h₂, Fin.zero_le _, le_rfl] })

/-- A time of the interval is an end. -/
def IsEnd (t : I) : Prop :=
  t = 0 ∨ t = 1

/-- Pulling back a step gives a step, or both are ends. -/
theorem map_indexSimplex {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (a : Fin (k.unop.len + 1)) :
    (Δ[1] : SSet.{0}).map θ (indexSimplex a) =
        indexSimplex (HigherCat.cutIndex θ.unop.toOrderHom a) ∨
      (∀ i, SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{0}).map θ (indexSimplex a)) i = 0) ∧
        HigherCat.cutIndex θ.unop.toOrderHom a = 0 := by
  let c := (Finset.univ.filter fun i => θ.unop.toOrderHom i < a).card
  have hc : c ≤ l.unop.len + 1 := by
    simpa [c] using Finset.card_filter_le Finset.univ fun i => θ.unop.toOrderHom i < a
  rcases Nat.lt_or_ge c (l.unop.len + 1) with h | h
  · left
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_)))
    change (if a ≤ θ.unop.toOrderHom i then (1 : Fin 2) else 0) =
      if HigherCat.cutIndex θ.unop.toOrderHom a ≤ i then 1 else 0
    refine if_congr ?_ rfl rfl
    rw [← not_lt, HigherCat.lt_iff_val_lt_card, not_lt, Fin.le_def]
    simp [HigherCat.cutIndex, c, Nat.mod_eq_of_lt h]
  · right
    refine ⟨fun i => if_neg (not_le.2 ((HigherCat.lt_iff_val_lt_card _ _ _).2 ?_)), ?_⟩
    · exact lt_of_lt_of_le i.isLt h
    · simp [HigherCat.cutIndex, c, le_antisymm hc h]

/-- The time of an element of `⟨k⟩` at a point of the simplex. -/
def indexTime {k : ℕ} (a : Fin (k + 1)) : C(_root_.stdSimplex ℝ (Fin (k + 1)), I) :=
  intervalWeight (indexSimplex a)

/-- The base point has time `1`. -/
theorem indexTime_zero {k : ℕ} (z : _root_.stdSimplex ℝ (Fin (k + 1))) :
    indexTime (0 : Fin (k + 1)) z = 1 := by
  apply Subtype.ext
  change _root_.stdSimplex.map (fun i => if (0 : Fin (k + 1)) ≤ i then (1 : Fin 2) else 0) z 1 = 1
  rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [_root_.stdSimplex.sum_eq_one]

/-- Times are natural, up to the ends. -/
theorem indexTime_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (a : Fin (k.unop.len + 1))
    (z : _root_.stdSimplex ℝ (Fin (l.unop.len + 1))) :
    indexTime (HigherCat.cutIndex θ.unop.toOrderHom a) z =
        indexTime a (_root_.stdSimplex.map θ.unop z) ∨
      IsEnd (indexTime (HigherCat.cutIndex θ.unop.toOrderHom a) z) ∧
        IsEnd (indexTime a (_root_.stdSimplex.map θ.unop z)) := by
  have e : indexTime a (_root_.stdSimplex.map θ.unop z) =
      intervalWeight ((Δ[1] : SSet.{0}).map θ (indexSimplex a)) z :=
    (intervalWeight_map θ (indexSimplex a) z).symm
  rcases map_indexSimplex θ a with h | ⟨h, h'⟩
  · exact Or.inl (by rw [e, h]; rfl)
  · refine Or.inr ⟨Or.inr (by rw [h', indexTime_zero]), ?_⟩
    rw [e]
    exact intervalWeight_boundary _ (fun hs => absurd (hs 1) (by
      rintro ⟨i, hi⟩
      exact absurd ((h i).symm.trans hi) (by decide))) z

/-- A simplex of the interval is the step at the image of `1`, or it is an end. -/
theorem indexSimplex_cutIndex {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k)
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    indexTime (HigherCat.cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1) z =
        intervalWeight e z ∨
      IsEnd (indexTime (HigherCat.cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1) z) ∧
        IsEnd (intervalWeight e z) := by
  have hid : indexSimplex (1 : Fin 2) = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_)))
    change (if (1 : Fin 2) ≤ i then (1 : Fin 2) else 0) = i
    fin_cases i <;> rfl
  have he : intervalWeight e z =
      indexTime (1 : Fin 2) (_root_.stdSimplex.map (SSet.stdSimplex.objEquiv e) z) := by
    refine Eq.trans ?_ (intervalWeight_map (SSet.stdSimplex.objEquiv e).op
      (indexSimplex (1 : Fin 2)) z)
    rw [hid]
    congr 2
    refine SSet.stdSimplex.objEquiv.injective ?_
    simp [SSet.stdSimplex.map_apply]
  rw [he]
  exact indexTime_map (SSet.stdSimplex.objEquiv e).op (1 : Fin 2) z

/-- The point of the cube of an element of the simplicial sphere at a point of the simplex. -/
def sphereWeight (n : ℕ) {k : SimplexCategoryᵒᵖ} :
    Fin ((show ℕ from (sphereIndex n).obj k) + 1) →
      C(_root_.stdSimplex ℝ (Fin (k.unop.len + 1)), Fin n → I) :=
  match n with
  | 0 => fun _ => ContinuousMap.const _ Fin.elim0
  | n + 1 => fun a =>
    ⟨fun z => Fin.snoc
        (sphereWeight n (indexPair (m := (show ℕ from (sphereIndex n).obj k)) a).1 z)
        (indexTime (k := k.unop.len)
          (indexPair (m := (show ℕ from (sphereIndex n).obj k)) a).2 z),
      Continuous.finSnoc (ContinuousMap.continuous _) (ContinuousMap.continuous _)⟩

/-- The element is at the base point of the sphere at that time. -/
def IsTrivialWeight (n : ℕ) {k : SimplexCategoryᵒᵖ}
    (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1))
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) : Prop :=
  a = 0 ∨ sphereWeight n a z ∈ Cube.boundary (Fin n)

/-- A point with a coordinate added is on the boundary when it was or the new time is an end. -/
theorem snoc_mem_boundary {n : ℕ} (c : Fin n → I) (t : I) :
    Fin.snoc (α := fun _ => I) c t ∈ Cube.boundary (Fin (n + 1)) ↔
      c ∈ Cube.boundary (Fin n) ∨ IsEnd t := by
  change (∃ i, _) ↔ (∃ i, _) ∨ _
  rw [Fin.exists_fin_succ']
  simp [IsEnd]

/-- Triviality on the next sphere. -/
theorem isTrivialWeight_succ (n : ℕ) {k : SimplexCategoryᵒᵖ}
    (a : Fin ((show ℕ from (sphereIndex n).obj k) * k.unop.len + 1))
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    IsTrivialWeight (n + 1) a z ↔
      IsTrivialWeight n (indexPair a).1 z ∨ IsEnd (indexTime (indexPair a).2 z) := by
  refine Iff.trans (or_congr (Iff.rfl : a = 0 ↔ _) (snoc_mem_boundary _ _)) ?_
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inl ((indexPair_eq_zero_iff a).1.1 h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((h | h) | h)
    · exact Or.inl ((indexPair_eq_zero_iff a).1.2 h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The coordinates are natural in the simplex, up to collapse. -/
theorem sphereWeight_map : ∀ (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1))
    (z : _root_.stdSimplex ℝ (Fin (l.unop.len + 1))),
    (IsTrivialWeight n (((sphereIndex n).map θ).hom.toFun a) z ↔
      IsTrivialWeight n a (_root_.stdSimplex.map θ.unop z)) ∧
    (¬ IsTrivialWeight n a (_root_.stdSimplex.map θ.unop z) →
      sphereWeight n (((sphereIndex n).map θ).hom.toFun a) z =
        sphereWeight n a (_root_.stdSimplex.map θ.unop z)) := by
  intro n
  induction n with
  | zero => exact fun θ a z => ⟨Iff.rfl, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    intro k l θ a z
    obtain ⟨h₁, h₁'⟩ := ih θ (indexPair (m := (show ℕ from (sphereIndex n).obj k)) a).1 z
    have h₂ := indexTime_map θ (indexPair (m := (show ℕ from (sphereIndex n).obj k)) a).2 z
    have hp := indexPair_smash_map ((sphereIndex n).map θ) (SegalGamma.ofSimplex.map θ) a
    let b : Fin ((show ℕ from (sphereIndex n).obj l) * l.unop.len + 1) :=
      ((sphereIndex (n + 1)).map θ).hom.toFun a
    change (IsTrivialWeight (n + 1) b z ↔ _) ∧ _
    replace hp : indexPair b = _ := hp
    suffices H : (IsTrivialWeight n (indexPair b).1 z ∨ IsEnd (indexTime (indexPair b).2 z) ↔
        IsTrivialWeight n (indexPair (m := (show ℕ from (sphereIndex n).obj k)) a).1
            (_root_.stdSimplex.map θ.unop z) ∨
          IsEnd (indexTime (indexPair (m := (show ℕ from (sphereIndex n).obj k)) a).2
            (_root_.stdSimplex.map θ.unop z))) ∧
        (¬ (IsTrivialWeight n (indexPair (m := (show ℕ from (sphereIndex n).obj k)) a).1
            (_root_.stdSimplex.map θ.unop z) ∨
          IsEnd (indexTime (indexPair (m := (show ℕ from (sphereIndex n).obj k)) a).2
            (_root_.stdSimplex.map θ.unop z))) →
          sphereWeight (n + 1) (((sphereIndex (n + 1)).map θ).hom.toFun a) z =
            sphereWeight (n + 1) a (_root_.stdSimplex.map θ.unop z)) from
      ⟨(isTrivialWeight_succ n b z).trans (H.1.trans (isTrivialWeight_succ n a _).symm),
        fun h => H.2 fun h' => h ((isTrivialWeight_succ n a _).2 h')⟩
    have hend : IsEnd (indexTime (HigherCat.cutIndex θ.unop.toOrderHom (indexPair
        (m := (show ℕ from (sphereIndex n).obj k)) a).2) z) ↔
        IsEnd (indexTime (indexPair (m := (show ℕ from (sphereIndex n).obj k)) a).2
          (_root_.stdSimplex.map θ.unop z)) := by
      rcases h₂ with h | ⟨h, h'⟩
      · exact Iff.of_eq (congrArg IsEnd h)
      · exact iff_of_true h h'
    by_cases hz : ((sphereIndex n).map θ).hom.toFun (indexPair a).1 = 0 ∨
        HigherCat.cutIndex θ.unop.toOrderHom (indexPair a).2 = 0
    · rw [hp, if_pos (by exact hz)]
      have : IsTrivialWeight n (indexPair a).1 (_root_.stdSimplex.map θ.unop z) ∨
          IsEnd (indexTime (indexPair a).2 (_root_.stdSimplex.map θ.unop z)) := by
        rcases hz with h | h
        · exact Or.inl (h₁.1 (Or.inl h))
        · exact Or.inr (hend.1
            (Or.inr ((congrArg (fun c => indexTime c z) h).trans (indexTime_zero z))))
      exact ⟨iff_of_true (Or.inl (Or.inl rfl)) this, fun h => absurd this h⟩
    · rw [hp, if_neg (by exact hz)]
      refine ⟨or_congr h₁ hend, fun h => ?_⟩
      rw [not_or] at h
      change Fin.snoc (sphereWeight n (indexPair b).1 z) (indexTime (indexPair b).2 z) =
        Fin.snoc (α := fun _ => I) _ _
      rw [hp, if_neg (by exact hz)]
      rcases h₂ with h' | ⟨_, h'⟩
      · exact congrArg₂ (Fin.snoc (α := fun _ => I)) (h₁' h.1) h'
      · exact absurd h' h.2

/-- The slice at a simplex of the interval pairs an element with the step of the simplex. -/
theorem indexPair_sliceMap (n : ℕ) {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k)
    (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1)) :
    indexPair (m := (show ℕ from (sphereIndex n).obj k)) (j := k.unop.len)
        ((sliceMap n e).hom.toFun a) =
      if a = 0 ∨ HigherCat.cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1 = 0
      then (0, 0) else (a, HigherCat.cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1) := by
  let m : ℕ := (sphereIndex n).obj k
  let a' : Fin (m * 1 + 1) := (SegalGamma.smashRightOneIso.inv.app _).hom.toFun a
  have ha : indexPair a' = if a = 0 then (0, 0) else (a, 1) := by
    induction a using Fin.cases with
    | zero =>
      exact (congrArg indexPair (SegalGamma.smashRightOneIso.inv.app _).hom.map_point).trans
        (if_pos rfl).symm
    | succ i =>
      rw [if_neg (Fin.succ_ne_zero i)]
      have : a' = (finProdFinEquiv (i, (0 : Fin 1))).succ := by
        simp only [a', SegalGamma.smashRightOneIso, Iso.trans_inv, NatTrans.comp_app, eqToIso.inv,
          eqToHom_app]
        rfl
      rw [this]
      simp only [indexPair, Fin.cases_succ, Equiv.symm_apply_apply]
      rfl
  let g := SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op
  let b : Fin (m * k.unop.len + 1) := (sliceMap n e).hom.toFun a
  change indexPair b = _
  have h := indexPair_smash_map (𝟙 ((sphereIndex n).obj k)) g a'
  replace h : indexPair b = _ := h
  refine h.trans ?_
  refine (congrArg (fun q : Fin (m + 1) × Fin (1 + 1) =>
    if q.1 = 0 ∨ g.hom.toFun q.2 = 0 then ((0, 0) : Fin (m + 1) × Fin (k.unop.len + 1))
    else (q.1, g.hom.toFun q.2)) ha).trans ?_
  by_cases ha0 : a = 0
  · rw [if_pos ha0, if_pos (Or.inl ha0)]
    exact if_pos (Or.inl rfl)
  · rw [if_neg ha0]
    rfl

/-- The inclusion of a slice adds its time as the last coordinate, up to collapse. -/
theorem sphereWeight_sliceMap (n : ℕ) {k : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj k)
    (a : Fin ((show ℕ from (sphereIndex n).obj k) + 1))
    (z : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    (IsTrivialWeight (n + 1) ((sliceMap n e).hom.toFun a) z ↔
      IsTrivialWeight n a z ∨ IsEnd (intervalWeight e z)) ∧
    (¬ (IsTrivialWeight n a z ∨ IsEnd (intervalWeight e z)) →
      sphereWeight (n + 1) ((sliceMap n e).hom.toFun a) z =
        Fin.snoc (sphereWeight n a z) (intervalWeight e z)) := by
  let m : ℕ := (sphereIndex n).obj k
  let b : Fin (m * k.unop.len + 1) := (sliceMap n e).hom.toFun a
  have hb : indexPair b =
      if a = 0 ∨ HigherCat.cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1 = 0
      then (0, 0) else (a, HigherCat.cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1) :=
    indexPair_sliceMap n e a
  change (IsTrivialWeight (n + 1) b z ↔ _) ∧
    (_ → Fin.snoc (α := fun _ => I) (sphereWeight n (indexPair b).1 z)
      (indexTime (indexPair b).2 z) = _)
  rw [isTrivialWeight_succ]
  have h₂ := indexSimplex_cutIndex e z
  have hend : IsEnd (indexTime (HigherCat.cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1) z) ↔
      IsEnd (intervalWeight e z) := by
    rcases h₂ with h | ⟨h, h'⟩
    · exact Iff.of_eq (congrArg IsEnd h)
    · exact iff_of_true h h'
  by_cases hz : a = 0 ∨ HigherCat.cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1 = 0
  · have : IsTrivialWeight n a z ∨ IsEnd (intervalWeight e z) := by
      exact hz.imp Or.inl fun h =>
        hend.1 (Or.inr ((congrArg (fun c => indexTime c z) h).trans (indexTime_zero z)))
    rw [hb, if_pos hz]
    exact ⟨iff_of_true (Or.inl (Or.inl rfl)) this, fun h => absurd this h⟩
  · rw [hb, if_neg hz]
    refine ⟨or_congr Iff.rfl hend, fun h => ?_⟩
    rcases h₂ with h' | ⟨_, h'⟩
    · exact congrArg (Fin.snoc _) h'
    · exact absurd (Or.inr h') h

end CobordismProgram.Assembly
