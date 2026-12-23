/-
The short subintervals of an interval form a weakly contractible ordered set.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# The intervals with a property that holds for short intervals

Let a property of closed intervals pass to subintervals and hold for the short intervals around
each point of `[a, b]`.  The subintervals of `[a, b]` with the property, a larger interval coming
first, form a weakly contractible category: cutting at the points `min (a + k * δ) b` of a fine
subdivision gives a chain of natural transformations from the identity to a constant functor.

## Main definitions

* `FactorizationHomology.Bridge.ParamInterval`

## Main results

* `Canon.isWeakEquivalence_terminalFrom_nerve_of_chain`
* `FactorizationHomology.Bridge.ParamInterval.isWeakEquivalence_terminalFrom_nerve`
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace Canon

variable {D : Type} [Category.{0} D]

/-- A category whose identity is joined to a constant functor by a chain of natural
transformations has a weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_chain (A E : ℕ → D ⥤ D) (N : ℕ) (d : D)
    (α : ∀ k, E k ⟶ A k) (β : ∀ k, E k ⟶ A (k + 1)) (h₀ : A 0 = (Functor.const D).obj d)
    (hN : A N = 𝟭 D) : IsWeakEquivalence (terminal.from (nerve D)) := by
  let f : nerve D ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let g : Δ[0] ⟶ nerve D := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d)
  have hfg : f ≫ g = nerveMap ((Functor.const D).obj d) := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have key : IsWeakEquivalence f := by
    intro Z _
    refine Function.bijective_iff_has_inverse.2
      ⟨SSet.mapπ₀ ((MonoidalClosed.pre g).app Z), ?_, ?_⟩
    · refine π₀_ihom_induction fun u ↦ ?_
      rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (g ≫ f) (𝟙 _), Category.id_comp]
    · refine π₀_ihom_induction fun u ↦ ?_
      rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, ← Category.assoc, hfg, ← h₀]
      have step : ∀ {R R' : D ⥤ D} (η : R ⟶ R'),
          SSet.π₀.mk (ihomVertex (nerveMap R ≫ u)) =
            SSet.π₀.mk (ihomVertex (nerveMap R' ≫ u)) := fun η ↦ by
        let H := SSet.NerveFunctor.nerveHomotopy η
        exact π₀_ihomVertex_eq (H.h ≫ u) (by rw [← Category.assoc, H.h₀])
          (by rw [← Category.assoc, H.h₁])
      have chain : ∀ k, SSet.π₀.mk (ihomVertex (nerveMap (A 0) ≫ u)) =
          SSet.π₀.mk (ihomVertex (nerveMap (A k) ≫ u)) := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => exact ih.trans ((step (α k)).symm.trans (step (β k)))
      refine (chain N).trans ?_
      rw [hN]
      rfl
  have := key.comp (IsWeakEquivalence.of_isIso
    (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom)
  rwa [Subsingleton.elim (f ≫ _) (terminal.from (nerve D))] at this

end Canon

namespace FactorizationHomology.Bridge

/-- A closed interval of parameters inside `[0, 1]`. -/
structure ParamInterval where
  /-- The left end. -/
  lo : ℝ
  /-- The right end. -/
  hi : ℝ
  nonneg : 0 ≤ lo
  le : lo ≤ hi
  le_one : hi ≤ 1

namespace ParamInterval

/-- A larger interval comes first. -/
instance : Preorder ParamInterval where
  le J J' := J.lo ≤ J'.lo ∧ J'.hi ≤ J.hi
  le_refl J := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- The interval of one parameter. -/
def point (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) : ParamInterval :=
  ⟨s, s, h₀, le_rfl, h₁⟩

theorem ext {J J' : ParamInterval} (h : J.lo = J'.lo) (h' : J.hi = J'.hi) : J = J' := by
  cases J
  cases J'
  cases h
  cases h'
  rfl

variable (P : ParamInterval → Prop) (K : ParamInterval)

/-- The subintervals of `K` with the property `P`. -/
abbrev Sub : Type :=
  {J : ParamInterval // K ≤ J ∧ P J}

variable {P K}

/-- The interval cut off above at two levels. -/
def cut (J : ParamInterval) (t t' : ℝ) (h₀ : 0 ≤ t) (htt : t ≤ t') : ParamInterval :=
  ⟨min J.lo t, min J.hi t', le_min J.nonneg h₀, min_le_min J.le htt,
    (min_le_left _ _).trans J.le_one⟩

/-- The subintervals of an interval which have a property inherited by subintervals and true
for short intervals around each point have a weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve (hP : ∀ J J', J ≤ J' → P J → P J')
    (hloc : ∀ s, K.lo ≤ s → s ≤ K.hi →
      ∃ ε > 0, ∀ J : ParamInterval, s - ε < J.lo → J.hi < s + ε → P J) :
    Canon.IsWeakEquivalence (terminal.from (nerve (Sub P K))) := by
  choose! ε hε hεP using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := K.lo) (b := K.hi))
    (c := fun s : Set.Icc K.lo K.hi => Metric.ball (s : ℝ) (ε s)) (fun _ => Metric.isOpen_ball)
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hε x hx.1 hx.2)⟩
  have hshort : ∀ J : ParamInterval, K ≤ J → J.hi ≤ J.lo + δ / 2 → P J := fun J hJ hlen => by
    obtain ⟨s, hs⟩ := hball J.lo ⟨hJ.1, J.le.trans hJ.2⟩
    have h₁ := hs (Metric.mem_ball_self hδ)
    have h₂ := hs (show J.hi ∈ Metric.ball J.lo δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [J.le])
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h₁ h₂
    exact hεP s s.2.1 s.2.2 J (by linarith [h₁.1]) (by linarith [h₂.2])
  let t : ℕ → ℝ := fun k => min (K.lo + k * (δ / 2)) K.hi
  have ht₀ : ∀ k, K.lo ≤ t k := fun k => le_min (by nlinarith [k.cast_nonneg (α := ℝ)]) K.le
  have ht : ∀ k, t k ≤ t (k + 1) := fun k =>
    min_le_min (by push_cast; linarith) le_rfl
  have ht' : ∀ k, t (k + 1) ≤ t k + δ / 2 := fun k => by
    refine le_trans (le_min ?_ ?_) (min_add_add_right _ _ _).le
    · exact (min_le_left _ _).trans (by push_cast; linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hle : ∀ (J : Sub P K) {u u'} (h₀ : 0 ≤ u) (hu : u ≤ u'), K.lo ≤ u →
      K ≤ cut J.1 u u' h₀ hu := fun J u u' _ _ hKu =>
    ⟨le_min J.2.1.1 hKu, (min_le_left _ _).trans J.2.1.2⟩
  let cutOne : ℕ → Sub P K → Sub P K := fun k J =>
    ⟨cut J.1 (t k) (t k) (K.nonneg.trans (ht₀ k)) le_rfl, hle J _ _ (ht₀ k), by
      rcases le_total J.1.lo (t k) with h | h
      · exact hP J.1 _ ⟨(min_eq_left h).symm.le, min_le_left _ _⟩ J.2.2
      · refine hshort _ (hle J _ _ (ht₀ k)) ?_
        show min J.1.hi (t k) ≤ min J.1.lo (t k) + δ / 2
        rw [min_eq_right h]
        linarith [min_le_right J.1.hi (t k)]⟩
  let cutTwo : ℕ → Sub P K → Sub P K := fun k J =>
    ⟨cut J.1 (t k) (t (k + 1)) (K.nonneg.trans (ht₀ k)) (ht k), hle J _ _ (ht₀ k), by
      rcases le_total J.1.lo (t k) with h | h
      · exact hP J.1 _ ⟨(min_eq_left h).symm.le, min_le_left _ _⟩ J.2.2
      · refine hshort _ (hle J _ _ (ht₀ k)) ?_
        show min J.1.hi (t (k + 1)) ≤ min J.1.lo (t k) + δ / 2
        rw [min_eq_right h]
        linarith [min_le_right J.1.hi (t (k + 1)), ht' k]⟩
  have hmono : ∀ k, Monotone (cutOne k) ∧ Monotone (cutTwo k) := fun k =>
    ⟨fun J J' h => ⟨min_le_min_right _ h.1, min_le_min_right _ h.2⟩,
      fun J J' h => ⟨min_le_min_right _ h.1, min_le_min_right _ h.2⟩⟩
  let A : ℕ → Sub P K ⥤ Sub P K := fun k => (hmono k).1.functor
  let E : ℕ → Sub P K ⥤ Sub P K := fun k => (hmono k).2.functor
  obtain ⟨N, hN⟩ := exists_nat_ge ((K.hi - K.lo) / (δ / 2))
  have htN : t N = K.hi := min_eq_right (by rw [div_le_iff₀ (half_pos hδ)] at hN; linarith)
  have hd : P (point K.lo K.nonneg (K.le.trans K.le_one)) :=
    hεP K.lo le_rfl K.le _ (by show K.lo - _ < K.lo; linarith [hε K.lo le_rfl K.le])
      (by show K.lo < K.lo + _; linarith [hε K.lo le_rfl K.le])
  refine Canon.isWeakEquivalence_terminalFrom_nerve_of_chain A E N
    ⟨point K.lo K.nonneg (K.le.trans K.le_one), ⟨le_rfl, K.le⟩, hd⟩
    (fun k => { app := fun J => homOfLE ⟨le_rfl, min_le_min le_rfl (ht k)⟩ })
    (fun k => { app := fun J => homOfLE ⟨min_le_min le_rfl (ht k), le_rfl⟩ }) ?_ ?_
  · refine CategoryTheory.Functor.ext (fun J => Subtype.ext (ParamInterval.ext ?_ ?_))
      fun _ _ _ => Subsingleton.elim _ _
    · show min J.1.lo (t 0) = K.lo
      simp [t, min_eq_left K.le, J.2.1.1]
    · show min J.1.hi (t 0) = K.lo
      simp [t, min_eq_left K.le, J.2.1.1.trans J.1.le]
  · refine CategoryTheory.Functor.ext (fun J => Subtype.ext (ParamInterval.ext ?_ ?_))
      fun _ _ _ => Subsingleton.elim _ _
    · show min J.1.lo (t N) = J.1.lo
      rw [htN, min_eq_left (J.1.le.trans J.2.1.2)]
    · show min J.1.hi (t N) = J.1.hi
      rw [htN, min_eq_left J.2.1.2]

end ParamInterval

end FactorizationHomology.Bridge
