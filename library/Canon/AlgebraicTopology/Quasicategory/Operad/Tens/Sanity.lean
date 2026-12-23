import Canon.AlgebraicTopology.Quasicategory.Operad.Tens
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

noncomputable section

namespace CategoryTheory.FinPointed

/-- `(swap, id) : (⟨2⟩, 1) → (⟨2⟩, 1)` in `N(Fin∗) × Δ^{1}`. -/
def swapHom : ((of 2, (0 : Fin 1)) : FinPointed × Fin 1) ⟶ (of 2, 0) := (swap, 𝟙 _)

/-- `(fold, id) : (⟨2⟩, 1) → (⟨1⟩, 1)`. -/
def foldHom : ((of 2, (0 : Fin 1)) : FinPointed × Fin 1) ⟶ (of 1, 0) := (fold 2, 𝟙 _)

/-- `(⟨2⟩ → ⟨1⟩ keeping 1, 1 ≤ 2) : (⟨2⟩, 1) → (⟨1⟩, 2)` in `N(Fin∗) × Δ^{1,2}`. -/
def collapseHom : ((of 2, (0 : Fin 2)) : FinPointed × Fin 2) ⟶ (of 1, 1) :=
  (collapseLeft 1 1, homOfLE (by decide))

/-- The swap of `⟨2⟩` (inert, over a degenerate edge) is not strongly inert: `α₀⁻¹` reverses
order. -/
theorem not_prodStronglyInert_swapHom : ¬ prodStronglyInert 1 swapHom := by
  rintro ⟨-, -, h⟩
  exact absurd (h 1 0 0 1 rfl rfl (by decide)) (by decide)

/-- The fold map `⟨2⟩ → ⟨1⟩` is active. -/
theorem prodActive_foldHom : prodActive 1 foldHom := by
  intro i hi
  cases i with
  | none => rfl
  | some i => exact absurd hi (Option.some_ne_none _)

/-- The fold map is not strongly inert: it is not even inert (two points over `1`). -/
theorem not_prodStronglyInert_foldHom : ¬ prodStronglyInert 1 foldHom := by
  rintro ⟨hinert, -⟩
  obtain ⟨i, -, huniq⟩ := hinert 0
  exact absurd ((huniq (some 0) rfl).trans (huniq (some 1) rfl).symm) (by decide)

/-- An inert non-active map over the non-degenerate edge `1 ≤ 2` is neutral. -/
theorem prodNeutral_collapseHom : prodNeutral 2 collapseHom :=
  ⟨fun h => absurd (h (some 1) rfl) (by decide), fun ⟨_, h, _⟩ => absurd h (by decide)⟩

/-- Degenerate case: an identity is active and strongly inert, hence not neutral. -/
theorem prodActive_prodStronglyInert_id {n : ℕ} (X : FinPointed × Fin n) :
    prodActive n (𝟙 X) ∧ prodStronglyInert n (𝟙 X) ∧ ¬ prodNeutral n (𝟙 X) := by
  have ha : prodActive n (𝟙 X) := fun i hi => hi
  have hs : prodStronglyInert n (𝟙 X) :=
    ⟨fun j => ⟨some j, rfl, fun i hi => hi⟩, rfl, fun i i' j j' hi hi' h => by
      cases hi; cases hi'; exact h⟩
  exact ⟨ha, hs, fun h => h.1 ha⟩

/-- `(⟨2⟩ → ⟨1⟩ keeping 1, id) : (⟨2⟩, 1) → (⟨1⟩, 1)` in `N(Fin∗) × Δ^{1}`. -/
def keepFirstHom : ((of 2, (0 : Fin 1)) : FinPointed × Fin 1) ⟶ (of 1, 0) :=
  (collapseLeft 1 1, 𝟙 _)

/-- `⟨2⟩ → ⟨1⟩` keeping `1` and sending `2` to `∗`, over a degenerate edge, is strongly inert
(and, not being active, it is not an identity). -/
theorem prodStronglyInert_keepFirstHom :
    prodStronglyInert 1 keepFirstHom ∧ ¬ prodActive 1 keepFirstHom := by
  refine ⟨⟨fun j => ⟨some 0, ?_, fun i hi => ?_⟩, rfl, fun _ _ j j' _ _ h => ?_⟩, fun h => ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  · revert hi
    obtain rfl : j = 0 := Subsingleton.elim _ _
    revert i
    decide
  · exact absurd h (Subsingleton.elim j j').not_lt
  · exact absurd (h (some 1) rfl) (by decide)

/-- The 1-simplex `(⟨2⟩, 1) → (⟨1⟩, 2)` over the fold map. -/
def foldEdge : ComposableArrows (FinPointed × Fin 2) 1 :=
  ComposableArrows.mk₁ (((fold 2, homOfLE (by decide)) :
    ((of 2, (0 : Fin 2)) : FinPointed × Fin 2) ⟶ (of 1, 1)))

/-- The edge `(⟨2⟩, 1) → (⟨1⟩, 2)` is closed (it ends at `⟨1⟩`, although it starts at `⟨2⟩`). -/
theorem isClosedSimplex_foldEdge : IsClosedSimplex foldEdge := by exact rfl

/-- The vertex `(⟨2⟩, 1)` is open. -/
theorem isOpenSimplex_vertex :
    IsOpenSimplex (ComposableArrows.mk₀ ((of 2, (0 : Fin 2)) : FinPointed × Fin 2)) :=
  fun h => absurd (show (2 : ℕ) = 1 from h) (by decide)

/-- The edge over `1 ≤ 2` is new in `N(Fin∗) × Δ^{1,2}`. -/
theorem isNewSimplex_foldEdge : IsNewSimplex foldEdge := fun e => by
  fin_cases e
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- A vertex of `N(Fin∗) × Δ^{1,2}` is not new. -/
theorem not_isNewSimplex_vertex :
    ¬ IsNewSimplex (ComposableArrows.mk₀ ((of 1, (0 : Fin 2)) : FinPointed × Fin 2)) := fun h => by
  obtain ⟨_, ht⟩ := h 1
  exact absurd (show (0 : Fin 2) = 1 from ht) (by decide)

end CategoryTheory.FinPointed

namespace CategoryTheory.Tens

/-- `a_i ≠ m_{i',i'+1}`: the algebra and bimodule objects of `Tens[k]` differ. -/
theorem algObj_ne_bimodObj (k : ℕ) (i : Fin (k + 1)) (i' : Fin k) : algObj k i ≠ bimodObj k i' := by
  intro h
  have key : ∀ x : Tens, x = bimodObj k i' → (∀ j, (x.lo j : ℕ) = x.hi j) → False := by
    rintro x rfl hx
    have := hx ⟨0, Nat.one_pos⟩
    simp [bimodObj] at this
  exact key _ h fun _ => rfl

/-- Every object of `Tens[k]` over `⟨1⟩` is some `a_i` or some `m_{i,i+1}`. -/
theorem eq_algObj_or_bimodObj (k : ℕ) (lo hi : Fin 1 → Fin (k + 1)) (h₁ : ∀ i, lo i ≤ hi i)
    (h₂ : ∀ i, (hi i : ℕ) ≤ lo i + 1) :
    (⟨1, k, lo, hi, h₁, h₂⟩ : Tens) = algObj k (lo 0) ∨
      ∃ i : Fin k, (⟨1, k, lo, hi, h₁, h₂⟩ : Tens) = bimodObj k i := by
  have hle := Fin.le_iff_val_le_val.1 (h₁ 0)
  have hs := h₂ 0
  have hlt := (hi 0).isLt
  rcases Nat.lt_or_ge (lo 0 : ℕ) (hi 0) with h | h
  · refine Or.inr ⟨⟨lo 0, by omega⟩, ?_⟩
    unfold bimodObj
    rw [Tens.mk.injEq]
    refine ⟨rfl, rfl, heq_of_eq (funext fun j => ?_), heq_of_eq (funext fun j => ?_)⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Fin.ext rfl
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Fin.ext (by show (hi 0 : ℕ) = (lo 0 : ℕ) + 1; omega)
  · refine Or.inl ?_
    unfold algObj
    rw [Tens.mk.injEq]
    refine ⟨rfl, rfl, heq_of_eq (funext fun j => ?_), heq_of_eq (funext fun j => ?_)⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Fin.le_antisymm (Fin.le_iff_val_le_val.2 h) (h₁ 0)

end CategoryTheory.Tens

namespace SimplexCategory

/-- `([n], i, i)` lies in `Po⁰`. -/
theorem Po.isPoint_pure (n : ℕ) (i : Fin (n + 1)) : Po.IsPoint ⟨n, NonemptyInterval.pure i⟩ := by
  exact rfl

/-- `([1], 0, 1)` does not lie in `Po⁰`. -/
theorem Po.not_isPoint_full : ¬ Po.IsPoint ⟨1, ⟨(0, 1), by decide⟩⟩ :=
  fun h => absurd (show (0 : Fin 2) = 1 from h) (by decide)

/-- There is a map `([0], 0, 0) → ([1], 0, 1)` in `Po` (`α` need only land in `[i', j']`). -/
theorem Po.nonempty_hom_pure_full :
    Nonempty ((⟨0, NonemptyInterval.pure 0⟩ : Po) ⟶ ⟨1, ⟨(0, 1), by decide⟩⟩) :=
  ⟨⟨mkHom ⟨fun _ => 0, monotone_const⟩, by simp, by simp⟩⟩

/-- The interval condition is used: every map `([1], 0, 1) → ([1], 1, 1)` of `Po` is constant
at `1` (`α` must send `{0, 1}` into `{1}`). -/
theorem Po.hom_full_pure_one_eq (f : (⟨1, ⟨(0, 1), by decide⟩⟩ : Po) ⟶
    ⟨1, NonemptyInterval.pure 1⟩) (k : Fin 2) : f.1.toOrderHom k = 1 :=
  le_antisymm ((f.1.toOrderHom.monotone (Fin.le_last k)).trans f.2.2)
    (f.2.1.trans (f.1.toOrderHom.monotone (Fin.zero_le k)))

/-- `Φ([3], 1, 3) = [2]`. -/
theorem Po.intervalFunctor_obj_len : (Po.intervalFunctor.obj ⟨3, ⟨(1, 3), by decide⟩⟩).len = 2 := by
  exact rfl

/-- `α = δ⁰ : ([2], 1, 2) → ([3], 1, 3)`, `a ↦ a + 1`. -/
def Po.succHom : (⟨2, ⟨(1, 2), by decide⟩⟩ : Po) ⟶ ⟨3, ⟨(1, 3), by decide⟩⟩ :=
  ⟨mkHom ⟨Fin.succ, Fin.strictMono_succ.monotone⟩, by decide, by decide⟩

/-- `Φ(δ⁰) : [1] → [2]` sends `0` to `α(1 + 0) - 1 = 1`. -/
theorem Po.intervalFunctor_map_succHom : (Po.intervalFunctor.map Po.succHom).toOrderHom 0 = 1 := by
  decide

/-- `{1, 2} ⊆ {0, 1, 2}` in `Po_[2]`. -/
theorem Po.le_12_02 : (⟨(1, 2), by decide⟩ : Po.Fibre 2) ≤ ⟨(0, 2), by decide⟩ :=
  NonemptyInterval.le_def.2 ⟨by decide, by decide⟩

/-- `Φ_[2]` of `{1, 2} ⊆ {0, 1, 2}` is `[1] → [2]`, `0 ↦ 1` (the identification `k ↦ i + k`). -/
theorem Po.fibreIntervalFunctor_map :
    ((Po.fibreIntervalFunctor 2).map (homOfLE Po.le_12_02)).toOrderHom 0 = 1 := by
  decide

/-- Degenerate case: `Po_[0]` has only the interval `{0}`. -/
theorem Po.fibre_zero (I : Po.Fibre 0) : (I.fst : ℕ) = 0 ∧ (I.snd : ℕ) = 0 :=
  ⟨Nat.lt_one_iff.1 I.fst.isLt, Nat.lt_one_iff.1 I.snd.isLt⟩

/-- `Po_[0]` has a single interval. -/
theorem Po.fibre_zero_eq (I J : Po.Fibre 0) : I = J :=
  have h : ∀ a b : Fin (0 + 1), a = b := fun a b =>
    Fin.ext ((Nat.lt_one_iff.1 a.isLt).trans (Nat.lt_one_iff.1 b.isLt).symm)
  NonemptyInterval.ext (Prod.ext (h _ _) (h _ _))

/-- `Φ_[n]` carries an inclusion `[i', j'] ⊆ [i, j]` to the inert `k ↦ k + (i' - i)`. -/
theorem Po.isInert_fibreIntervalFunctor_map {n : ℕ} {I J : Po.Fibre n} (h : J ≤ I) :
    IsInert ((Po.fibreIntervalFunctor n).map (homOfLE h)) := by
  have h₁ := Fin.le_iff_val_le_val.1 (NonemptyInterval.le_def.1 h).1
  have h₂ := Fin.le_iff_val_le_val.1 (NonemptyInterval.le_def.1 h).2
  have h₃ := Fin.le_iff_val_le_val.1 J.fst_le_snd
  refine ⟨(J.fst : ℕ) - I.fst, ?_, Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => Fin.ext ?_))⟩
  · show (J.fst : ℕ) - I.fst + ((J.snd : ℕ) - J.fst) ≤ (I.snd : ℕ) - I.fst
    omega
  · change ((J.fst : ℕ) + k) - I.fst = k + ((J.fst : ℕ) - I.fst)
    omega

/-- `[n] ↦ [0] ⋆ [n] = [n + 1]` on `Δ`, `f ↦ id_[0] ⋆ f`; it does not preserve inert
maps (`δ⁰ : [0] → [1]` goes to `0 ↦ 0, 1 ↦ 2`). -/
def coneShift : SimplexCategory ⥤ SimplexCategory where
  obj x := ⦋x.len + 1⦌
  map f := mkHom ⟨Fin.cases 0 fun i => (f.toOrderHom i).succ, fun a b hab => by
    induction a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a => induction b using Fin.cases with
      | zero => exact absurd hab (by simp only [nonpos_iff_eq_zero, Fin.succ_ne_zero,
          not_false_eq_true])
      | succ b =>
        exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab))⟩
  map_id _ := Hom.ext _ _ <| OrderHom.ext _ _ <| funext fun i => by
    induction i using Fin.cases <;> rfl
  map_comp _ _ := Hom.ext _ _ <| OrderHom.ext _ _ <| funext fun i => by
    induction i using Fin.cases <;> rfl

/-- The inert `f : [1] → [2]`, `a ↦ a + 1`. -/
def Po.succMap : ⦋1⦌ ⟶ ⦋2⦌ := mkHom ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

/-- `Po_f(0, 1) = (1, 2)` for `f = δ⁰ : [1] → [2]`. -/
theorem Po.fibreMap_succMap :
    (Po.fibreMap Po.succMap ⟨(0, 1), by decide⟩).toProd = (1, 2) := by
  decide

/-- `Φ_[2] ∘ Po_f = Φ_[1]` at `(0, 1)` for the inert `f = δ⁰`: both give `[1]`. -/
theorem Po.fibreIntervalFunctor_fibreMap :
    ((Po.fibreIntervalFunctor 2).obj (Po.fibreMap Po.succMap ⟨(0, 1), by decide⟩)).len =
      ((Po.fibreIntervalFunctor 1).obj ⟨(0, 1), by decide⟩).len := by
  exact rfl

/-- `Φ_[n] ∘ Po_f = Φ_[m]` for an inert `f : [m] → [n]` (`f(i + k) = f(i) + k`; HA Remark
4.7.1.11). -/
theorem Po.fibreMap_comp_fibreIntervalFunctor {m n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} (hf : IsInert f) :
    (Po.fibreMap f).monotone.functor ⋙ Po.fibreIntervalFunctor n = Po.fibreIntervalFunctor m := by
  obtain ⟨j, hj, rfl⟩ := hf
  refine CategoryTheory.Functor.ext (fun I => ?_) (fun I J h => ?_)
  · show ⦋(((I.snd : ℕ) + j : ℕ)) - ((I.fst : ℕ) + j)⦌ = ⦋(I.snd : ℕ) - I.fst⦌
    rw [Nat.add_sub_add_right]
  · refine Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => Fin.ext ?_))
    rw [comp_toOrderHom, comp_toOrderHom, OrderHom.comp_coe, OrderHom.comp_coe,
      Function.comp_apply, Function.comp_apply, eqToHom_toOrderHom, eqToHom_toOrderHom]
    change ((I.fst : ℕ) + j + k) - ((J.fst : ℕ) + j) = ((I.fst : ℕ) + k) - J.fst
    omega

/-- The object `([3], 1, 3)` of `Po`: the interval `{1, 2, 3} ⊆ [3]` (HA Notation 4.7.1.14,
pdf p. 664). -/
def Po.obj313 : Po := ⟨3, ⟨(1, 3), by decide⟩⟩

end SimplexCategory

namespace NegInftySimplexCategory

open AugmentedSimplexCategory

/-- Degenerate case: `ρ(∅) = [0] ⋆ ∅ = [0]`. -/
theorem leftCone_star : leftCone.obj WithInitial.star = WithInitial.of ⦋0⦌ := by exact rfl

/-- `β : jρ[0] → j[0]` sends the new point `0` of `[0] ⋆ [0]` to `-∞`. -/
theorem collapse_app_zero : (collapse.app (WithInitial.of ⦋0⦌)).1 1 = 0 := by
  decide

/-- `β ∘ j(α) = id_j`. -/
theorem whiskerRight_toLeftCone_comp_collapse :
    Functor.whiskerRight toLeftCone incl ≫ collapse = 𝟙 incl := by
  refine NatTrans.ext (funext fun X => Subtype.ext (OrderHom.ext _ _ ?_))
  cases X with
  | of x =>
    refine funext fun (i : Fin (x.len + 2)) => ?_
    change Fin.predAbove (0 : Fin (x.len + 2)) (Fin.cases 0 (fun i => (Fin.succ i).succ) i) = i
    induction i using Fin.cases with
    | zero => simp only [Fin.predAbove_zero]; simp
    | succ y => simp only [Fin.cases_succ, Fin.predAbove_zero_succ]
  | star =>
    refine funext fun (i : Fin 1) => ?_
    change Fin.predAbove (0 : Fin 1) 0 = i
    exact Fin.ext ((Nat.lt_one_iff.1 (Fin.isLt _)).trans (Nat.lt_one_iff.1 i.isLt).symm)

/-- The object `{-∞ < 0 < 1}` of `Δ_{-∞}` (`= j[1]`; HA p. 679, prose). -/
def obj2 : NegInftySimplexCategory := ⟨2⟩

open SimplexCategory in
/-- `ρ(X) ≅ [0] ⋆ X`, the identity of `[n + 1] = [0 + n + 1]` (and of `[0]` at `∅`). -/
def leftConeIsoApp (X : AugmentedSimplexCategory) :
    leftCone.obj X ≅ (tensorLeft (WithInitial.of ⦋0⦌)).obj X :=
  match X with
  | .of x =>
    { hom := (mkHom (Fin.castOrderIso (by omega)).toOrderEmbedding.toOrderHom :
        ⦋x.len + 1⦌ ⟶ ⦋0 + x.len + 1⦌)
      inv := (mkHom (Fin.castOrderIso (by omega)).toOrderEmbedding.toOrderHom :
        ⦋0 + x.len + 1⦌ ⟶ ⦋x.len + 1⦌)
      hom_inv_id := Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.ext rfl))
      inv_hom_id := Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.ext rfl)) }
  | .star => Iso.refl _

open SimplexCategory in
/-- `ρ ≅ [0] ⋆ -`: the helper `leftCone` is Mathlib's join `tensorLeft (WithInitial.of ⦋0⦌)` on
`AugmentedSimplexCategory` (HA p. 679, `[n] ↦ [0] ⋆ [n]`). -/
def leftConeIsoTensorLeft : leftCone ≅ tensorLeft (WithInitial.of ⦋0⦌) :=
  NatIso.ofComponents leftConeIsoApp fun {X Y} f => by
    match X, Y, f with
    | .of x, .of y, f =>
      change (_ : ⦋x.len + 1⦌ ⟶ ⦋0 + y.len + 1⦌) =
        WithInitial.down (leftConeIsoApp (.of x)).hom ≫ tensorHomOf (𝟙 ⦋0⦌) (WithInitial.down f)
      ext i : 3
      dsimp only [tensorHomOf, comp_toOrderHom]
      simp only [SimplexCategory.eqToHom_toOrderHom]
      apply Fin.ext
      change ((Fin.cases 0 (fun i => ((Hom.toOrderHom (WithInitial.down f)) i).succ) i :
          Fin (y.len + 2)) : ℕ) =
        ((Fin.addCases (m := 1) (n := x.len + 1)
          (motive := fun _ => Fin (1 + (y.len + 1)))
          (fun j => Fin.castAdd (y.len + 1) (OrderHom.id j))
          (fun j => Fin.natAdd 1 ((Hom.toOrderHom (WithInitial.down f)) j))
          (Fin.cast (n := x.len + 2) (m := 1 + (x.len + 1)) (by omega) i)) : ℕ)
      induction i using Fin.cases with
      | zero => rfl
      | succ k =>
        have hk : Fin.cast (n := x.len + 2) (m := 1 + (x.len + 1)) (by omega) k.succ =
            Fin.natAdd 1 k := Fin.ext (Nat.add_comm _ _)
        rw [Fin.cases_succ]
        erw [hk, Fin.addCases_right]
        exact Nat.add_comm _ _
    | .star, .of y, f =>
      obtain rfl : f = WithInitial.starInitial.to _ := WithInitial.starInitial.hom_ext _ _
      change (_ : ⦋0⦌ ⟶ ⦋0 + y.len + 1⦌) = inl' ⦋0⦌ y
      ext i : 3
      refine Eq.trans ?_ (inl'_eval ⦋0⦌ y i).symm
      exact Fin.ext (Nat.lt_one_iff.1 i.isLt).symm
    | .star, .star, f => rfl

open SimplexCategory in
/-- `α` is Mathlib's `inr`: under `ρ ≅ [0] ⋆ -`, the inclusion `S → [0] ⋆ S` is
`AugmentedSimplexCategory.inr (WithInitial.of ⦋0⦌) S`. -/
theorem toLeftCone_comp_leftConeIsoTensorLeft (X : AugmentedSimplexCategory) :
    toLeftCone.app X ≫ leftConeIsoTensorLeft.hom.app X = inr (WithInitial.of ⦋0⦌) X := by
  match X with
  | .of x =>
    change (_ : ⦋x.len⦌ ⟶ ⦋0 + x.len + 1⦌) = inr' ⦋0⦌ x
    ext i : 3
    refine Eq.trans ?_ (inr'_eval ⦋0⦌ x i).symm
    exact Fin.ext (Nat.add_comm _ _)
  | .star => exact WithInitial.starInitial.hom_ext _ _

end NegInftySimplexCategory

namespace SSet

open SimplexCategory

/-- The base of an enriched string lies over `0 ∈ Δ¹` (strings live in `M = M_{0}`, not `C`). -/
theorem enrichedStringBase_fst (n : ℕ) :
    enrichedStringBase.{u} n ≫ fst _ _ = SSet.const (stdSimplex.const 1 0 (op ⦋0⦌)) :=
  lift_fst _ _

/-- `{0, 1}`, `{1}`, `{0}` in `Po_[1]`. -/
def iv01 : Po.Fibre 1 := ⟨(0, 1), by decide⟩
/-- `{1}`. -/
def iv11 : Po.Fibre 1 := ⟨(1, 1), by decide⟩
/-- `{0}`. -/
def iv00 : Po.Fibre 1 := ⟨(0, 0), by decide⟩

/-- `{1} ⊆ {0, 1}`. -/
theorem iv11_le : iv11 ≤ iv01 := NonemptyInterval.le_def.2 ⟨by decide, by decide⟩
/-- `{0} ⊆ {0, 1}`. -/
theorem iv00_le : iv00 ≤ iv01 := NonemptyInterval.le_def.2 ⟨by decide, by decide⟩

/-- An identity map is coCartesian for every edge. -/
private theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) :
    IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

/-- The vertex `I` of `N(Po_[n])ᵒᵖ`. -/
def poOpVertex {n : ℕ} (I : Po.Fibre n) :
    (uliftFunctor.obj (nerve (Po.Fibre n)ᵒᵖ) : SSet.{u}) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (op I))

/-- Every edge `poOpEdge h` of `N(Po_[0])ᵒᵖ` is the degenerate edge at its source. -/
theorem poOpEdge_zero {I J : Po.Fibre 0} (h : J ≤ I) :
    poOpEdge.{u} h = (uliftFunctor.obj (nerve (Po.Fibre 0)ᵒᵖ) : SSet.{u}).map
      (SimplexCategory.σ 0).op (poOpVertex I) := by
  obtain rfl := Po.fibre_zero_eq J I
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Test (`n = 0`, HA Example 4.7.1.10): when degenerate edges are inert in `M` and in `C` (as
weak enrichment supplies), a map `N(Po_[0])ᵒᵖ → M` is an enriched 0-string iff it lies over the
base, i.e. it is a vertex of `M` over `(0, [0])`. -/
theorem isEnrichedString_zero_iff {M C : SSet.{u}} (p : M ⟶ Δ[1] ⊗ deltaOpNerve.{u})
    (qC : C ⟶ deltaOpNerve.{u}) (L : M ⟶ C)
    (hM : ∀ x : M _⦋0⦌, IsEnrichedInertEdge p (M.map (SimplexCategory.σ 0).op x))
    (hC : ∀ x : C _⦋0⦌, IsPlanarInertEdge qC (C.map (SimplexCategory.σ 0).op x))
    (σ : (uliftFunctor.obj (nerve (Po.Fibre 0)ᵒᵖ) : SSet.{u}) ⟶ M) :
    IsEnrichedString p qC L σ ↔ σ ≫ p = enrichedStringBase 0 := by
  refine ⟨And.left, fun h => ⟨h, fun I J hJI _ => ?_, fun I J hJI => ?_⟩⟩
  · rw [poOpEdge_zero, NatTrans.naturality_apply]
    exact hM _
  · rw [poOpEdge_zero, NatTrans.naturality_apply]
    exact hC _

/-- Nonvacuity: over `p = 𝟙 : Δ¹ × N(Δ)ᵒᵖ → Δ¹ × N(Δ)ᵒᵖ`, with `C = N(Δ)ᵒᵖ`, `q_C = 𝟙` and
`L = snd`, the base `N(Po_[n])ᵒᵖ → Δ¹ × N(Δ)ᵒᵖ` itself is an enriched `n`-string. -/
theorem isEnrichedString_enrichedStringBase (n : ℕ) :
    IsEnrichedString (𝟙 (Δ[1] ⊗ deltaOpNerve.{u})) (𝟙 deltaOpNerve.{u}) (snd _ _)
      (enrichedStringBase.{u} n) :=
  ⟨Category.comp_id _,
    fun _ _ h _ => ⟨isCocartesianEdge_id _, Po.isInert_fibreIntervalFunctor_map h⟩,
    fun _ _ h => ⟨Po.isInert_fibreIntervalFunctor_map h, isCocartesianEdge_id _⟩⟩

/-- Exclusion: a map over the base that is not an enriched string. With `q_C` the nerve of
`[n] ↦ [0] ⋆ [n]`, the image `Lσ({0, 1}) → Lσ({1})` is not inert in `C`, so condition (3) fails. -/
theorem not_isEnrichedString_coneShift :
    enrichedStringBase.{u} 1 ≫ 𝟙 _ = enrichedStringBase.{u} 1 ∧
      ¬ IsEnrichedString (𝟙 (Δ[1] ⊗ deltaOpNerve.{u}))
        (uliftFunctor.map (nerveMap coneShift.op)) (snd _ _) (enrichedStringBase.{u} 1) := by
  refine ⟨Category.comp_id _, fun h => ?_⟩
  obtain ⟨j, hj, he⟩ := (h.2.2 iv01 iv11 iv11_le).1
  have h0 := congrArg (fun g : _ ⟶ _ => ((Hom.toOrderHom g) 0 : ℕ)) he
  have h1 := congrArg (fun g : _ ⟶ _ => ((Hom.toOrderHom g) 1 : ℕ)) he
  change 0 = 0 + j at h0
  change 2 = 1 + j at h1
  omega

/-- `N(Po_f)ᵒᵖ` lies over `Δ¹ × N(Δ)ᵒᵖ` for an inert `f`: it carries the base of `m`-strings to
the base of `n`-strings. -/
theorem restrict_enrichedStringBase {m n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} (hf : IsInert f) :
    uliftFunctor.map (nerveMap (Po.fibreMap f).monotone.functor.op) ≫
      enrichedStringBase.{u} n = enrichedStringBase.{u} m := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, enrichedStringBase, enrichedStringBase, lift_fst, lift_fst, comp_const]
  · rw [Category.assoc, enrichedStringBase, enrichedStringBase, lift_snd, lift_snd,
      ← Functor.map_comp, ← Po.fibreMap_comp_fibreIntervalFunctor hf]
    rfl

/-- Restriction along `g` precomposes the functor with `g` (as in `Bimodule.Sanity`). -/
private theorem toHom_precomp {C A A' S : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
    (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have e : (pullback.fst _ _ : relativeFunctorSpace f' q ⟶ _).app _
      ((relativeFunctorSpace.precomp g h q).app _ v) =
        ((pre g).app C).app _ ((pullback.fst _ _ : relativeFunctorSpace f q ⟶ _).app _ v) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, relativeFunctorSpace.precomp,
      pullback.lift_fst, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex, e,
    ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
    ← uncurry_eq, ← Category.assoc, lift_whiskerRight, ← Category.assoc, comp_lift,
    Category.id_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (g ≫ stdSimplex.isTerminalObj₀.from A)]

/-- The simplicial restriction `Fun_{Δ¹ × N(Δ)ᵒᵖ}(N(Po_[n])ᵒᵖ, M) → Fun_{Δ¹ × N(Δ)ᵒᵖ}(N(Po_[m])ᵒᵖ,
M)` along an inert `f` acts on vertices as `restrictEnrichedString f`. -/
theorem toHom_enrichedStringRestriction {M : SSet.{u}} (p : M ⟶ Δ[1] ⊗ deltaOpNerve.{u})
    {m n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} (hf : IsInert f)
    (v : (relativeFunctorSpace (enrichedStringBase.{u} n) p) _⦋0⦌) :
    relativeFunctorSpace.toHom ((enrichedStringRestriction p hf).app _ v) =
      restrictEnrichedString f (relativeFunctorSpace.toHom v) :=
  toHom_precomp _ _ p v

variable {M C : SSet.{u}} {p : M ⟶ Δ[1] ⊗ deltaOpNerve.{u}} {qC : C ⟶ deltaOpNerve.{u}}
  {L : M ⟶ C} {σ : (uliftFunctor.obj (nerve (Po.Fibre 1)ᵒᵖ) : SSet.{u}) ⟶ M}

/-- In an enriched 1-string, `σ(0, 1) → σ(1, 1)` (same right end) is inert in `M`. -/
theorem IsEnrichedString.inert_right (h : IsEnrichedString p qC L σ) :
    IsEnrichedInertEdge p (σ.app _ (poOpEdge iv11_le)) :=
  h.2.1 _ _ _ rfl

/-- In an enriched 1-string, `Lσ(0, 1) → Lσ(0, 0)` (same left end) is inert in `C`. -/
theorem IsEnrichedString.inert_left (h : IsEnrichedString p qC L σ) :
    IsPlanarInertEdge qC ((σ ≫ L).app _ (poOpEdge iv00_le)) :=
  h.2.2 _ _ _

/-- Degenerate case: over `Δ^{1}` every simplex is new, so `F(0) = ∅` when `G` is empty. -/
theorem finPointedFiltration_zero : finPointedFiltration.{u} 1 (fun _ _ => False) 0 = ⊥ := by
  refine le_bot_iff.1 (iSup_le fun k => iSup_le fun x => iSup_le fun hx => ?_)
  exfalso
  rcases hx with h | h | ⟨-, h⟩ | ⟨-, h⟩
  · exact h fun e => ⟨0, Fin.ext ((Nat.lt_one_iff.1 (Fin.isLt _)).trans
      (Nat.lt_one_iff.1 e.isLt).symm)⟩
  · exact Nat.not_lt_zero _ h
  · exact h
  · exact h

/-- A nondegenerate vertex in the class `G` lies in `F(0)`. -/
theorem mem_finPointedFiltration_zero (n : ℕ) (G : ∀ k, (finPointedProdNerve.{u} n) _⦋k⦌ → Prop)
    (x : (finPointedProdNerve.{u} n) _⦋0⦌) (hx : x ∈ (finPointedProdNerve.{u} n).nonDegenerate 0)
    (hG : G 0 x) : x ∈ (finPointedFiltration n G 0).obj (op ⦋0⦌) :=
  (le_iSup_of_le 0 (le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le (Or.inr (Or.inr (Or.inl ⟨rfl, hG⟩)))
    le_rfl)) : Subcomplex.ofSimplex x ≤ finPointedFiltration n G 0) _
    (Subcomplex.mem_ofSimplex_obj x)

/-- The trace of `F` along the identity is `F` (`F̄ = F` when `Y = X`). -/
theorem Subcomplex.ofTrace_id {X : SSet.{u}} (F : X.Subcomplex) :
    Subcomplex.ofTrace (𝟙 X) F = F := by
  refine le_antisymm (fun d σ hσ => hσ d.unop.len σ (𝟙 _) (by simp)) (fun d σ hσ => ?_)
  intro l τ g hg
  have h : X.map g.op σ ∈ F.obj _ := F.map g.op hσ
  rwa [show X.map g.op σ = τ from hg] at h

/-- `N(J)_m ⊆ N(J)_{m+1}`: the stages increase. -/
theorem filtrationStage_mono (X : SSet.{u}) (N : ∀ k, X _⦋k⦌ → Prop) (len : ∀ k, X _⦋k⦌ → ℕ)
    (A B : ∀ k, X _⦋k⦌ → Prop) (m : ℕ) :
    filtrationStage X N len A (fun _ _ => False) m ≤ filtrationStage X N len A B (m + 1) :=
  iSup_le fun k => iSup_le fun x => iSup_le fun hx => le_iSup_of_le k (le_iSup_of_le x
    (le_iSup_of_le (by
      rcases hx with h | h | ⟨h, -⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl (by omega))
      · exact h.elim) le_rfl))

end SSet
