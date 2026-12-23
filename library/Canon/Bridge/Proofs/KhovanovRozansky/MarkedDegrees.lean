import Canon.Bridge.Proofs.KhovanovRozansky.MarkedChains
import Canon.Lemmas.KhovanovRozansky.FactorCoordinates

/-!
# The three degrees of chains of a marked diagram and of its translation

The parity, the cohomological degree and the internal degree of a choice of basis elements are
those of its resolution and set of rows in the translated marked cube.

## Main results

* `Canon.Bridge.KhovanovRozansky.mem_part_chainEquiv_iff`: a chain has the degrees when its
  translation has.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking factorGenDeg)
open _root_.KhovanovRozansky.LinkMarking (genParity genHeight genDeg)
open Canon.LinkHomology.KhovanovRozansky (resolutionHeight resolutionShift)

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

theorem crossingSigns (c : X.1.Crossing) :
    (X.1.toLinkDiagram X.2).isPositive c =
      !_root_.KhovanovRozansky.complex.isPositive _
        (_root_.KhovanovRozansky.linkOrientation X.1 X.2) c := by
  rw [isPositive_eq]
  exact (Bool.not_not _).symm

theorem sum_states {A : Type*} [AddCommMonoid A] (γ : m.Index n)
    (F : Fin (toLinkMarking X.2 m).numRows → A) :
    ∑ r ∈ (chainState m n γ).2, F r =
      (∑ c, ((if (0 : Fin 2) ∈ crossingGen (crossingState m n γ c).2 then F (markedRow m c 0)
          else 0) +
        if (1 : Fin 2) ∈ crossingGen (crossingState m n γ c).2 then F (markedRow m c 1) else 0)) +
      ∑ a, if arcState m n γ a = 1 then F (markedArcRow m a) else 0 := by
  rw [← Finset.univ_inter (chainState m n γ).2, ← Finset.sum_ite_mem]
  refine (Fin.sum_univ_add _).trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => (Fin.sum_univ_two _).trans ?_
    exact congrArg₂ (· + ·) (if_congr (markedRow_mem_chainState m n) rfl rfl)
      (if_congr (markedRow_mem_chainState m n) rfl rfl)
  · rw [← (arcEquiv m).sum_comp]
    exact Finset.sum_congr rfl fun a _ =>
      if_congr (markedArcRow_mem_chainState m n) rfl rfl

theorem rowDegree_markedRow (γ : m.Index n) (c : X.1.Crossing) (t : Fin 2) :
    (toLinkMarking X.2 m).rowDegree n (chainState m n γ).1 (markedRow m c t) =
      crossingDeg n (crossingState m n γ c).1 t := by
  refine (Fin.append_left _ _ _).trans ?_
  erw [Equiv.symm_apply_apply]
  by_cases hb : (crossingState m n γ c).1 = true ∧ t = 1
  · rw [crossingDeg, if_pos hb]
    exact if_pos ⟨(mem_chainState_fst m n).2 hb.1, hb.2⟩
  · rw [crossingDeg, if_neg hb]
    exact if_neg fun e => hb ⟨(mem_chainState_fst m n).1 e.1, e.2⟩

theorem rowDegree_markedArcRow (γ : m.Index n) (a : Fin m.linkArcs.length) :
    (toLinkMarking X.2 m).rowDegree n (chainState m n γ).1 (markedArcRow m a) = 1 - (n : ℤ) :=
  Fin.append_right _ _ _

theorem factorGenDeg_eq (s : Bool) (g : Bool × (Fin 2 ⊕ Fin 2)) :
    factorGenDeg n s g =
      (if (0 : Fin 2) ∈ crossingGen g.2 then crossingDeg n g.1 0 else 0) +
          (if (1 : Fin 2) ∈ crossingGen g.2 then crossingDeg n g.1 1 else 0) -
        (if g.1 = true then 1 else 0) +
        (if (!s) = true then (if g.1 = true then (n : ℤ) else n - 1)
          else if g.1 = true then -(n : ℤ) else 1 - n) := by
  obtain ⟨b, z⟩ := g
  rcases z with z | z <;> fin_cases z <;> cases b <;> cases s <;>
    simp [factorGenDeg, crossingGen, crossingDeg] <;> ring

/-- The parity of a choice is that of its number of rows. -/
theorem card_chainState (hm : AllLoopsMarked m) (γ : m.Index n) :
    ((chainState m n γ).2.card : ZMod 2) = ∑ r, genParity n (m.kind r) (γ r) := by
  have hl := isEmpty_marklessLoops hm
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_states]
  simp only [Nat.cast_one, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
  · exact ((show ∀ g : Fin 2 ⊕ Fin 2,
      Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g =
        (if (0 : Fin 2) ∈ crossingGen g then 1 else 0) +
          (if (1 : Fin 2) ∈ crossingGen g then 1 else 0) by decide) _).symm
  · exact ((show ∀ g : Fin 2, ((g : ℕ) : ZMod 2) = if g = 1 then 1 else 0 by decide)
      (arcState m n γ a)).symm

/-- The cohomological degree of a choice is the height of its resolution. -/
theorem resolutionHeight_chainState (hm : AllLoopsMarked m) (γ : m.Index n) :
    resolutionHeight (X.1.toLinkDiagram X.2) (chainState m n γ).1 =
      ∑ r, genHeight n (m.kind r) (γ r) := by
  have hl := isEmpty_marklessLoops hm
  rw [show resolutionHeight (X.1.toLinkDiagram X.2) (chainState m n γ).1 =
      ∑ c, if (crossingState m n γ c).1 = true then
        (if (X.1.toLinkDiagram X.2).isPositive c then (-1 : ℤ) else 1) else 0 from
    Finset.sum_filter _ _]
  simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m.linkArcs.length)))
    (f := fun a => genHeight n (m.kind (.inr (.inl a))) (γ (.inr (.inl a)))) fun _ _ => rfl, add_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  erw [crossingSigns c]
  show _ = _root_.KhovanovRozansky.crossingHeight _ (crossingState m n γ c).1
  generalize _root_.KhovanovRozansky.complex.isPositive _
    (_root_.KhovanovRozansky.linkOrientation X.1 X.2) c = s
  cases (crossingState m n γ c).1 <;> cases s <;> rfl

/-- The internal degree of a choice is that of its resolution and rows. -/
theorem degree_chainState (hm : AllLoopsMarked m) (γ : m.Index n) :
    (∑ r ∈ (chainState m n γ).2, (toLinkMarking X.2 m).rowDegree n (chainState m n γ).1 r) -
        ((chainState m n γ).1.card : ℤ) +
        resolutionShift n (X.1.toLinkDiagram X.2) (chainState m n γ).1 =
      ∑ r, genDeg n (m.kind r) (γ r) := by
  have hl := isEmpty_marklessLoops hm
  rw [sum_states, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [rowDegree_markedRow, rowDegree_markedArcRow, Nat.cast_one, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [show ∑ _x ∈ (chainState m n γ).1, (1 : ℤ) =
      ∑ c, if (crossingState m n γ c).1 = true then 1 else 0 from Finset.sum_filter _ _]
  rw [show resolutionShift n (X.1.toLinkDiagram X.2) (chainState m n γ).1 =
      ∑ c, if (!_root_.KhovanovRozansky.complex.isPositive _
          (_root_.KhovanovRozansky.linkOrientation X.1 X.2) c) = true
        then (if (crossingState m n γ c).1 = true then (n : ℤ) else n - 1)
        else if (crossingState m n γ c).1 = true then -(n : ℤ) else 1 - n from
    Finset.sum_congr rfl fun c _ => by
      erw [crossingSigns c]
      by_cases hb : (crossingState m n γ c).1 = true
      · rw [if_pos hb, if_pos hb]
        exact congrArg₂ (fun x y => if (!_root_.KhovanovRozansky.complex.isPositive _
          (_root_.KhovanovRozansky.linkOrientation X.1 X.2) c) = true then x else y)
          (if_pos ((mem_chainState_fst m n).2 hb)) (if_pos ((mem_chainState_fst m n).2 hb))
      · rw [if_neg hb, if_neg hb]
        exact congrArg₂ (fun x y => if (!_root_.KhovanovRozansky.complex.isPositive _
          (_root_.KhovanovRozansky.linkOrientation X.1 X.2) c) = true then x else y)
          (if_neg fun e => hb ((mem_chainState_fst m n).1 e))
          (if_neg fun e => hb ((mem_chainState_fst m n).1 e))]
  have hc : ∀ c, genDeg n (m.kind (.inl c)) (γ (.inl c)) = _ := fun c =>
    factorGenDeg_eq n _ (crossingState m n γ c)
  have ha : ∀ a, genDeg n (m.kind (.inr (.inl a))) (γ (.inr (.inl a))) =
      if arcState m n γ a = 1 then 1 - (n : ℤ) else 0 := fun a => by
    show (if arcState m n γ a = 0 then (0 : ℤ) else n + 1 - 2 * n) = _
    rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) (arcState m n γ a) with e | e <;>
      rw [e] <;> simp
    ring
  rw [Finset.sum_congr rfl fun c _ => hc c, Finset.sum_congr rfl fun a _ => ha a]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem coeff_ringEquiv (p : MvPolynomial m.MarkVar ℚ)
    (a : (toLinkMarking X.2 m).InternalMark →₀ ℕ) :
    ((ringEquiv m p).coeff a).coeff 0 = p.coeff (a.mapDomain (internalMarkEquiv X.2 m)) := by
  have h : a = (a.mapDomain (internalMarkEquiv X.2 m)).mapDomain (internalMarkEquiv X.2 m).symm := by
    rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
  rw [ringEquiv, AlgEquiv.trans_apply, MvPolynomial.mapAlgEquiv_apply, MvPolynomial.coeff_map,
    MvPolynomial.renameEquiv_apply]
  conv_lhs => rw [h, MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]
  simp

/-- A chain has the three degrees exactly when its translation has. -/
theorem mem_part_chainEquiv_iff (hm : AllLoopsMarked m) (v : m.Chain n) (ε : ZMod 2) (i j : ℤ) :
    chainEquiv m n hm v ∈ (toLinkMarking X.2 m).part n ε i j ↔ m.HasTridegree n ε i j v := by
  have hc : ∀ (γ : m.Index n) (a : (toLinkMarking X.2 m).InternalMark →₀ ℕ)
      (b : Fin 0 →₀ ℕ),
      (((chainEquiv m n hm v (chainState m n γ).1 (chainState m n γ).2).coeff a).coeff b ≠ 0 ↔
        (v γ).coeff (a.mapDomain (internalMarkEquiv X.2 m)) ≠ 0) := by
    intro γ a b
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rw [chainEquiv_apply, ← coeff_ringEquiv m (v γ) a]
    rcases (show orderSign m n γ = 1 ∨ orderSign m n γ = -1 by
      unfold orderSign MatrixFactorization.paritySign; split <;> simp) with e | e <;> simp [e]
  have hd : ∀ (a : (toLinkMarking X.2 m).InternalMark →₀ ℕ),
      (a.mapDomain (internalMarkEquiv X.2 m)).degree = a.degree := fun a =>
    Finsupp.degree_mapDomain _ _
  constructor
  · intro h γ a ha
    obtain ⟨a, rfl⟩ : ∃ b : (toLinkMarking X.2 m).InternalMark →₀ ℕ,
        b.mapDomain (internalMarkEquiv X.2 m) = a :=
      ⟨a.mapDomain (internalMarkEquiv X.2 m).symm, by
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]⟩
    obtain ⟨h₁, h₂, h₃⟩ := h _ _ a 0 ((hc γ a 0).2 (MvPolynomial.mem_support_iff.1 ha))
    obtain ⟨d₁, d₂, d₃⟩ := m.degrees_indexEquiv n γ
    refine ⟨(d₁.trans (card_chainState m n hm γ).symm).trans h₁,
      (d₂.trans (resolutionHeight_chainState m n hm γ).symm).trans h₂, ?_⟩
    refine (congrArg (· + 2 * _) d₃).trans ?_
    rw [← degree_chainState m n hm γ, hd]
    have key : ∀ d S K R k : ℤ, 2 * d + S - K + R = k → S - K + R + 2 * d = k :=
      fun _ _ _ _ _ e => by linarith
    exact key _ _ _ _ _ h₃
  · intro h s S a b hne
    obtain ⟨γ, hγ⟩ := (chainIndexEquiv m n hm).surjective (s, S)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hγ
    obtain ⟨h₁, h₂, h₃⟩ := h γ _ (MvPolynomial.mem_support_iff.2 ((hc γ a b).1 hne))
    obtain ⟨d₁, d₂, d₃⟩ := m.degrees_indexEquiv n γ
    refine ⟨(card_chainState m n hm γ).trans (d₁.symm.trans h₁),
      (resolutionHeight_chainState m n hm γ).trans (d₂.symm.trans h₂), ?_⟩
    have h₄ := (congrArg (· + 2 * _) d₃).symm.trans h₃
    rw [← degree_chainState m n hm γ, hd] at h₄
    have key : ∀ d S K R k : ℤ, S - K + R + 2 * d = k → 2 * d + S - K + R = k :=
      fun _ _ _ _ _ e => by linarith
    exact key _ _ _ _ _ h₄

end Canon.Bridge.KhovanovRozansky
