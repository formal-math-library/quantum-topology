import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs

noncomputable section
open Set Topology Complex
open ComplexConjugate
open ExtendedSurface ModularFunctor ModularFunctor.LabelSet
open scoped Real
open scoped unitInterval Classical

namespace StandardSurfaceConstruction

namespace Separation

variable {A : Type} [ModularFunctor.LabelSet A]
variable {S : ∀ m, StandardSurface (m + 1)} {r : ℕ}

/-- A standard surface `Q_m` has exactly `m` boundary circles. -/
lemma card_std {m : ℕ} (D : StandardSurface m) :
    Nat.card D.boundaryIndex = m :=
  Eq.trans (Nat.card_congr D.numbering.symm) (by simp)

local instance finite_std {m : ℕ}
    (D : StandardSurface m) :
    Finite D.boundaryIndex :=
  Finite.of_equiv _ D.numbering

/-- Two boundary circles with a common point are the same circle. -/
lemma idx_eq (X : ExtendedSurface)
    {i i' : X.boundaryIndex} {t t' : stdPLCircle}
    (e : X.param i t = X.param i' t') : i = i' := by
  by_contra hne
  exact Set.disjoint_left.1 (X.param_disjoint hne) ⟨t, rfl⟩ ⟨t', e.symm⟩

/-- A point of the PL circle, fixed once and for all. -/
def pt (D : StandardSurface 1) :
    stdPLCircle :=
  D.circle.symm 1

lemma last_ne_cap (K : CapData A S r) :
    K.last ≠ K.cap := by
  intro e
  have w := K.disjointUnion_last (pt (S 0))
  rw [e, K.disjointUnion_cap] at w
  exact Sum.inr_ne_inl w

lemma card_surface (K : CapData A S r) :
    Nat.card K.surface.boundaryIndex = r + 3 := by
  have hK := K.isDisjointUnionVia
  dsimp only [LabeledExtendedSurface.IsDisjointUnionVia, StandardSurface.labeled] at hK
  obtain ⟨⟨_, _, _, _, _, _, hall, hinl, hinr⟩, _, _⟩ := hK
  choose gl hgl using hinl
  choose gr hgr using hinr
  have p : stdPLCircle := pt (S 0)
  -- every circle of a piece is carried to a circle of the union
  let g : (S (r + 1)).boundaryIndex ⊕ (S 0).boundaryIndex →
      K.surface.boundaryIndex := Sum.elim gl gr
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) hab
      · have e : gl a = gl b := hab
        have w := hgl a p
        rw [e, hgl b p] at w
        exact congrArg Sum.inl (idx_eq _ (Sum.inl_injective w.symm))
      · have e : gl a = gr b := hab
        have w := hgl a p
        rw [e, hgr b p] at w
        exact (Sum.inr_ne_inl w).elim
      · have e : gr a = gl b := hab
        have w := hgr a p
        rw [e, hgl b p] at w
        exact (Sum.inl_ne_inr w).elim
      · have e : gr a = gr b := hab
        have w := hgr a p
        rw [e, hgr b p] at w
        exact congrArg Sum.inr (idx_eq _ (Sum.inr_injective w.symm))
    · intro c
      rcases hall c with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine ⟨.inl a, idx_eq _ (t := p) (t' := p) (K.disjointUnion.injective ?_)⟩
        exact Eq.trans (hgl a p) (Eq.symm (ha p))
      · refine ⟨.inr a, idx_eq _ (t := p) (t' := p) (K.disjointUnion.injective ?_)⟩
        exact Eq.trans (hgr a p) (Eq.symm (ha p))
  calc Nat.card K.surface.boundaryIndex
      = Nat.card ((S (r + 1)).boundaryIndex ⊕ (S 0).boundaryIndex) :=
        (Nat.card_congr (Equiv.ofBijective g hg)).symm
    _ = r + 3 := by rw [Nat.card_sum, card_std, card_std]

/-- Points related by the gluing that exchanges two circles lie on those circles. -/
lemma gluingRel_mem {X : ExtendedSurface}
    {i j : X.boundaryIndex} {p q : X.carrier}
    (hpq : X.GluingRel (Equiv.swap i j) p q) :
    (p ∈ range (X.param i) ∪ range (X.param j)) ∧
      q ∈ range (X.param i) ∪ range (X.param j) := by
  obtain ⟨m, hm, u, v, _, rfl, rfl⟩ := hpq
  by_cases hi : m = i
  · subst hi
    rw [Equiv.swap_apply_left]
    exact ⟨Or.inl ⟨u, rfl⟩, Or.inr ⟨v, rfl⟩⟩
  · by_cases hj : m = j
    · subst hj
      rw [Equiv.swap_apply_right]
      exact ⟨Or.inr ⟨u, rfl⟩, Or.inl ⟨v, rfl⟩⟩
    · exact (hm.1 (Equiv.swap_apply_of_ne_of_ne hi hj)).elim

/-- Lying on one of the two glued circles is invariant under the equivalence relation that the
gluing generates. -/
lemma eqvGen_mem {X : ExtendedSurface}
    {i j : X.boundaryIndex} {p q : X.carrier}
    (hpq : Relation.EqvGen (X.GluingRel (Equiv.swap i j)) p q) :
    (p ∈ range (X.param i) ∪ range (X.param j) ↔
      q ∈ range (X.param i) ∪ range (X.param j)) := by
  induction hpq with
  | rel _ _ huv => exact iff_of_true (gluingRel_mem huv).1 (gluingRel_mem huv).2
  | refl => exact Iff.rfl
  | symm _ _ _ hrec => exact hrec.symm
  | trans _ _ _ _ _ hrec₁ hrec₂ => exact hrec₁.trans hrec₂

end Separation

theorem capSep : CapSep := by
  intro A _ S r K
  have hne := Separation.last_ne_cap K
  refine ⟨hne, Separation.card_std _, Separation.card_std _, Separation.card_surface K,
    fun t => ⟨fun e => hne (Separation.idx_eq _ e), ?_⟩, ?_⟩
  · change Quot.mk _ _ = Quot.mk _ _
    refine Quot.sound ⟨K.last, ⟨?_, Equiv.swap_apply_self _ _ _⟩,
      t, stdPLCircle.reflect t,
      stdPLCircle.reflectLinear_apply _, rfl, ?_⟩
    · rw [Equiv.swap_apply_left]
      exact hne.symm
    · rw [Equiv.swap_apply_left]
  · intro i u v huv
    obtain ⟨m, hm, hpar⟩ := K.isGluingVia.2.2.2.2 i
    rw [hpar] at huv
    -- the circle `m` is left over by the gluing, so it is not one of the glued circles
    have hml : m ≠ K.last := fun e => by
      rw [e, Equiv.swap_apply_left] at hm
      exact hne hm.symm
    have hmc : m ≠ K.cap := fun e => by
      rw [e, Equiv.swap_apply_right] at hm
      exact hne hm
    have hiff := Separation.eqvGen_mem (Quot.eqvGen_exact huv)
    rcases hiff.2 (Or.inl ⟨v, rfl⟩) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact hml (Separation.idx_eq _ hw).symm
    · exact hmc (Separation.idx_eq _ hw).symm

namespace Annulus

/-- The rotation angle of `modelTwist 2 0` at a given radius. -/
def th (ρ : ℝ) : ℝ :=
  2 * π * clamp ((ρ - 3 / 4) * 4)

theorem th_cont : Continuous th := by
  unfold th clamp
  fun_prop

theorem th_one : th 1 = 2 * π := by
  unfold th clamp
  norm_num

theorem th_q : th (1 / 4) = 0 := by
  unfold th clamp
  norm_num

theorem mt_eq (w : ℂ) :
    modelTwist 2 0 w =
      w * (Circle.exp (th ‖w‖) : ℂ) := by
  have hr : modelRadius 2 = 1 / 4 := by norm_num [modelRadius]
  unfold modelTwist th clamp
  simp only [Fin.val_zero, if_true, hr, sub_zero, zero_add, mem_Icc]
  split_ifs with hw
  · rw [min_eq_right (by linarith)]
    rw [max_eq_right (by linarith)]
    congr 3
    ring
  · rcases not_and_or.mp hw with hw | hw
    · rw [max_eq_left (by linarith [min_le_right 1 ((‖w‖ - 3 / 4) * 4)])]
      simp
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      simp

theorem mc21 : modelCentre 2 1 = 0 := by
  simp [modelCentre]

theorem mem_of_norm (w : ℂ)
    (hle : ‖w‖ ≤ 1) (hge : 1 / 4 ≤ ‖w‖) :
    w ∈ modelSurface 2 := by
  refine ⟨hle, fun k hk => ?_⟩
  have hk1 : k = 1 := by fin_cases k <;> simp_all
  subst hk1
  rw [mc21, sub_zero]
  norm_num [modelRadius]
  linarith

end Annulus

end StandardSurfaceConstruction

end
