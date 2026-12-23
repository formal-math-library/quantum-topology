/-
The loci of the crossings of two placed patterns and their colours.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Intervals
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface

/-!
# Loci

A set of crossings is closed when with a crossing it contains its mates; a locus is a least
non-empty closed set, one curve in which the two surfaces meet. As mates lie in pairs on the
curves of either pattern and both are acyclic, the points of either can be coloured mod 2 so that
the colour changes exactly at a given closed set. Along a curve a colour takes, on the side of a
second colour, the same value at mates.

## Main definitions

* `SmithConjecture.Exchange.IsMateClosed`, `SmithConjecture.Exchange.IsLocus`: loci.
* `SmithConjecture.Exchange.IsColour`, `SmithConjecture.Exchange.jumpOf`: colours.

## Main results

* `SmithConjecture.Exchange.Setting.exists_colour`: colours exist.
* `SmithConjecture.Exchange.Setting.side_at_mate`: values at mates.
* `SmithConjecture.Exchange.IsLocus.exists_edges`: sets of mates with given ends.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {T F : Finset V} {C : Finset (Finset V × ℤ)} {x : Finset V × ℤ}
  {c d : ArcPair V} {S γ : Finset (ArcPair V)}

/-- Crossings that contain the mates of each. -/
structure IsMateClosed (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern)
    (s : Finset V × ℤ → ℝ) (S : Finset (ArcPair V)) : Prop where
  subset : S ⊆ crossings P t Q s
  mate_mem : ∀ c ∈ S, ∀ T ∈ K.tets, c.1 ⊆ T → mate P t Q s T c ∈ S

/-- A least non-empty closed set of crossings. -/
structure IsLocus (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern)
    (s : Finset V × ℤ → ℝ) (γ : Finset (ArcPair V)) : Prop where
  isMateClosed : IsMateClosed P t Q s γ
  nonempty : γ.Nonempty
  subset_of_meets : ∀ S, IsMateClosed P t Q s S → (∃ c ∈ γ, c ∈ S) → γ ⊆ S

/-- The values that tell a set of crossings. -/
def jumpOf (S : Finset (ArcPair V)) (c : ArcPair V) : ZMod 2 := if c ∈ S then 1 else 0

/-- Values at the points that change along each arc by the jumps on it. -/
def IsColour (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (f : Finset V × ℤ → ZMod 2) (J : ArcPair V → ZMod 2) : Prop :=
  ∀ F x, (F, x) ∈ P.arcs → f (P.partner F x) = f x + ∑ c ∈ onChord P t Q s F x, J c

/-- A colour is a step function on every curve. -/
theorem IsColour.isStep {f : Finset V × ℤ → ZMod 2} {J : ArcPair V → ZMod 2}
    (hf : IsColour P t Q s f J) : IsStep P t Q s T C f J :=
  fun F _ _ x hx => hf F x (mem_arcEnds.1 hx).2

/-- Invariant values cut a closed set out of a closed set. -/
theorem IsMateClosed.filter (hS : IsMateClosed P t Q s S) (p : ArcPair V → Prop) [DecidablePred p]
    (hp : ∀ c ∈ S, ∀ T ∈ K.tets, c.1 ⊆ T → p c → p (mate P t Q s T c)) :
    IsMateClosed P t Q s {c ∈ S | p c} :=
  ⟨(Finset.filter_subset _ _).trans hS.subset, fun c hc T hT hcT =>
    Finset.mem_filter.2 ⟨hS.mate_mem c (Finset.mem_filter.1 hc).1 T hT hcT,
      hp c (Finset.mem_filter.1 hc).1 T hT hcT (Finset.mem_filter.1 hc).2⟩⟩

/-- All crossings are closed. -/
theorem Setting.isMateClosed_crossings (h : Setting P t Q s) :
    IsMateClosed P t Q s (crossings P t Q s) :=
  ⟨subset_rfl, fun _ hc _ hT hcT => (h.mate_mem hT hc hcT).1⟩

/-- Being outside a closed set is closed. -/
theorem Setting.mate_notMem (h : Setting P t Q s) (hS : IsMateClosed P t Q s S) (hT : T ∈ K.tets)
    (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) (hn : c ∉ S) : mate P t Q s T c ∉ S := fun hm =>
  hn (h.mate_mate hT hc hcT ▸ hS.mate_mem _ hm T hT (h.mate_mem hT hc hcT).2.1)

/-- The jumps at a closed set are alike at mates. -/
theorem Setting.jumpOf_mate (h : Setting P t Q s) (hS : IsMateClosed P t Q s S) (hT : T ∈ K.tets)
    (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) :
    jumpOf S (mate P t Q s T c) = jumpOf S c := by
  by_cases hn : c ∈ S
  · simp [jumpOf, hn, hS.mate_mem c hn T hT hcT]
  · simp [jumpOf, hn, h.mate_notMem hS hT hc hcT hn]

/-- **Every crossing is on a locus.** -/
theorem Setting.exists_isLocus (h : Setting P t Q s) (hc : c ∈ crossings P t Q s) :
    ∃ γ, IsLocus P t Q s γ ∧ c ∈ γ := by
  classical
  let γ := {d ∈ crossings P t Q s | ∀ S, IsMateClosed P t Q s S → c ∈ S → d ∈ S}
  have hγ : IsMateClosed P t Q s γ :=
    h.isMateClosed_crossings.filter _ fun d _ T hT hdT hall S hS hcS =>
      hS.mate_mem d (hall S hS hcS) T hT hdT
  have hmem : c ∈ γ := Finset.mem_filter.2 ⟨hc, fun _ _ hcS => hcS⟩
  refine ⟨γ, ⟨hγ, ⟨c, hmem⟩, fun S hS ⟨d, hd, hdS⟩ e he => ?_⟩, hmem⟩
  refine (Finset.mem_filter.1 he).2 S hS (by_contra fun hcS => ?_)
  exact (Finset.mem_filter.1 ((Finset.mem_filter.1 hd).2 _
    (h.isMateClosed_crossings.filter (· ∉ S) fun e he T hT heT hn =>
      h.mate_notMem hS hT he heT hn) (Finset.mem_filter.2 ⟨hc, hcS⟩))).2 hdS

/-- Values alike at mates are constant on a locus. -/
theorem IsLocus.const {M : Type*} (hγ : IsLocus P t Q s γ) (f : ArcPair V → M)
    (hf : ∀ c ∈ γ, ∀ T ∈ K.tets, c.1 ⊆ T → f (mate P t Q s T c) = f c) (hc : c ∈ γ) (hd : d ∈ γ) :
    f d = f c := by
  classical
  exact (Finset.mem_filter.1 (hγ.subset_of_meets _
    (hγ.isMateClosed.filter (f · = f c) fun e he T hT heT h => (hf e he T hT heT).trans h)
    ⟨c, hc, Finset.mem_filter.2 ⟨hc, rfl⟩⟩ hd)).2

/-- A closed set seen from the second pattern. -/
theorem Setting.isMateClosed_flip (h : Setting P t Q s) (hS : IsMateClosed P t Q s S) :
    IsMateClosed Q s P t (S.image flipPair) := by
  refine ⟨fun d hd => ?_, fun d hd T hT hdT => ?_⟩ <;>
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
  · exact h.flipPair_mem_crossings.2 (hS.subset he)
  · rw [h.mate_flip hT (hS.subset he) hdT]
    exact Finset.mem_image_of_mem _ (hS.mate_mem e he T hT hdT)

/-- A locus seen from the second pattern. -/
theorem Setting.isLocus_flip (h : Setting P t Q s) (hγ : IsLocus P t Q s γ) :
    IsLocus Q s P t (γ.image flipPair) := by
  refine ⟨h.isMateClosed_flip hγ.isMateClosed, hγ.nonempty.image _, fun S hS ⟨d, hd, hdS⟩ e he => ?_⟩
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨a, ha, e⟩ := Finset.mem_image.1
    (hγ.subset_of_meets _ (h.symm.isMateClosed_flip hS)
      ⟨c, hc, Finset.mem_image.2 ⟨_, hdS, rfl⟩⟩ hb)
  rw [← e]
  exact ha

/-- A sum of jumps alike at mates over the crossings of a curve vanishes. -/
theorem Setting.sum_crossingsIn (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (φ : ArcPair V → ZMod 2)
    (hφ : ∀ d ∈ crossingsIn P t Q s T C, φ (mate P t Q s T d) = φ d) :
    ∑ d ∈ crossingsIn P t Q s T C, φ d = 0 := by
  classical
  have key : ∀ d ∈ crossingsIn P t Q s T C, mate P t Q s T d ∈ crossingsIn P t Q s T C := by
    intro d hd
    obtain ⟨hd, hdT, hdC⟩ := Finset.mem_filter.1 hd
    obtain ⟨hm, hmT, -, he⟩ := h.mate_mem hT hd hdT
    refine Finset.mem_filter.2 ⟨hm, hmT, ?_⟩
    rw [show C = _ from (curveAt_eq hT hC hdC).symm.trans he.symm]
    exact (curves_at hT hm hmT).1.2
  refine Finset.sum_involution (fun d _ => mate P t Q s T d) (fun d hd => ?_)
    (fun d hd _ => (h.mate_mem hT (Finset.mem_filter.1 hd).1 (Finset.mem_filter.1 hd).2.1).2.2.1)
    (fun d hd => key d hd)
    fun d hd => h.mate_mate hT (Finset.mem_filter.1 hd).1 (Finset.mem_filter.1 hd).2.1
  rw [hφ d hd]
  exact CharTwo.add_self_eq_zero _

/-- A colour on the two sides of mates, seen from their interval. -/
theorem Setting.side_at_interval (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    {f g : Finset V × ℤ → ZMod 2} {J : ArcPair V → ZMod 2} (hf : IsStep P t Q s T C f J)
    (hJ : ∀ d ∈ crossingsIn P t Q s T C, J (mate P t Q s T d) = J d)
    (hc : c ∈ crossingsIn P t Q s T C)
    (hg : IsStep P t Q s T C g (pairJump c (mate P t Q s T c)))
    (hlam : ∀ d ∈ crossingsIn P t Q s T C, d ≠ c → d ≠ mate P t Q s T c →
      before P t Q s g (pairJump c (mate P t Q s T c)) d =
        before P t Q s g (pairJump c (mate P t Q s T c)) (mate P t Q s T d)) :
    before P t Q s f J c + J c * before P t Q s g (pairJump c (mate P t Q s T c)) c =
      before P t Q s f J (mate P t Q s T c) +
        J c * before P t Q s g (pairJump c (mate P t Q s T c)) (mate P t Q s T c) := by
  classical
  set m := mate P t Q s T c
  set I := pairJump c m
  obtain ⟨hcc, hcT, hcC⟩ := Finset.mem_filter.1 hc
  obtain ⟨hm, hmT, hne, he⟩ := h.mate_mem hT hcc hcT
  have hmC : m ∈ crossingsIn P t Q s T C := Finset.mem_filter.2 ⟨hm, hmT, by
    rw [show C = _ from (curveAt_eq hT hC hcC).symm.trans he.symm]
    exact (curves_at hT hm hmT).1.2⟩
  set φ := fun d => (before P t Q s f J d + J d) * (before P t Q s g I d + I d) +
    before P t Q s f J d * before P t Q s g I d
  have htot : ∑ d ∈ crossingsIn P t Q s T C, φ d = 0 :=
    h.sum_jump_mul hT (isClosedIn_of_mem hT hC) hf hg
  -- away from the two only the products of the jumps and the interval remain, in pairs
  have hrest : ∑ d ∈ crossingsIn P t Q s T C, (if d = c ∨ d = m then 0 else φ d) = 0 := by
    refine h.sum_crossingsIn hT hC _ fun d hd => ?_
    obtain ⟨hdc, hdT, -⟩ := Finset.mem_filter.1 hd
    by_cases hd' : d = c ∨ d = m
    · rw [if_pos hd', if_pos]
      rcases hd' with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (h.mate_mate hT hcc hcT)
    have hd'' : ¬ (mate P t Q s T d = c ∨ mate P t Q s T d = m) := by
      rintro (e | e)
      · exact hd' (Or.inr (by rw [← h.mate_mate hT hdc hdT, e]))
      · exact hd' (Or.inl (by rw [← h.mate_mate hT hdc hdT, e, h.mate_mate hT hcc hcT]))
    rw [if_neg hd', if_neg hd'']
    obtain ⟨n₁, n₂⟩ := not_or.1 hd'
    simp only [φ, I, pairJump, if_neg hd', if_neg hd'', add_zero]
    rw [← hlam d hd n₁ n₂, hJ d hd]
    have solve : ∀ a b j g : ZMod 2, (a + j) * g + a * g = (b + j) * g + b * g := by decide
    exact solve _ _ _ _
  have hpair : ∑ d ∈ crossingsIn P t Q s T C, (if d = c ∨ d = m then φ d else 0) = φ c + φ m := by
    rw [← Finset.sum_filter, show {d ∈ crossingsIn P t Q s T C | d = c ∨ d = m} = {c, m} by
      ext d
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h.elim (· ▸ hc) (· ▸ hmC), h⟩⟩, Finset.sum_pair hne.symm]
  have h0 : φ c + φ m = 0 := by
    have hsplit : ∑ d ∈ crossingsIn P t Q s T C, φ d =
        (∑ d ∈ crossingsIn P t Q s T C, if d = c ∨ d = m then φ d else 0) +
          ∑ d ∈ crossingsIn P t Q s T C, if d = c ∨ d = m then 0 else φ d := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    rwa [htot, hrest, add_zero, hpair, eq_comm] at hsplit
  simp only [φ, I, pairJump, true_or, or_true, if_true, show J m = J c from hJ c hc] at h0
  have solve : ∀ a b j g g' : ZMod 2, (a + j) * (g + 1) + a * g +
      ((b + j) * (g' + 1) + b * g') = 0 → a + j * g = b + j * g' := by decide
  exact solve _ _ _ _ _ h0

/-- **Values at mates**: a colour takes the same value at mates on a given side of another that
jumps there. -/
theorem Setting.side_at_mate (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    {f a : Finset V × ℤ → ZMod 2} {J J' : ArcPair V → ZMod 2} (hf : IsStep P t Q s T C f J)
    (hJ : ∀ d ∈ crossingsIn P t Q s T C, J (mate P t Q s T d) = J d)
    (ha : IsStep P t Q s T C a J')
    (hJ' : ∀ d ∈ crossingsIn P t Q s T C, J' (mate P t Q s T d) = J' d)
    (hc : c ∈ crossingsIn P t Q s T C) (hone : J' c = 1) :
    before P t Q s f J c + J c * before P t Q s a J' c =
      before P t Q s f J (mate P t Q s T c) + J c * before P t Q s a J' (mate P t Q s T c) := by
  obtain ⟨hcc, hcT, hcC⟩ := Finset.mem_filter.1 hc
  obtain ⟨g, hg, hlam⟩ := h.exists_interval hT hcc hcT
  rw [curveAt_eq hT hC hcC] at hg hlam
  have h₁ := h.side_at_interval hT hC hf hJ hc hg hlam
  have h₂ := h.side_at_interval hT hC ha hJ' hc hg hlam
  rw [hone] at h₂
  have solve : ∀ u v j p q g g' : ZMod 2, u + j * g = v + j * g' → p + 1 * g = q + 1 * g' →
      u + j * p = v + j * q := by decide
  exact solve _ _ _ _ _ _ _ h₁ h₂

/-- A step function is alike at mates where it does not jump. -/
theorem Setting.before_at_mate (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    {f : Finset V × ℤ → ZMod 2} {J : ArcPair V → ZMod 2} (hf : IsStep P t Q s T C f J)
    (hJ : ∀ d ∈ crossingsIn P t Q s T C, J (mate P t Q s T d) = J d)
    (hc : c ∈ crossingsIn P t Q s T C) (hzero : J c = 0) :
    before P t Q s f J (mate P t Q s T c) = before P t Q s f J c := by
  obtain ⟨hcc, hcT, hcC⟩ := Finset.mem_filter.1 hc
  obtain ⟨g, hg, hlam⟩ := h.exists_interval hT hcc hcT
  rw [curveAt_eq hT hC hcC] at hg hlam
  simpa [hzero] using (h.side_at_interval hT hC hf hJ hc hg hlam).symm

/-- Jumps alike at mates are those of a step function. -/
theorem Setting.exists_isStep (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (J : ArcPair V → ZMod 2)
    (hJ : ∀ d ∈ crossingsIn P t Q s T C, J (mate P t Q s T d) = J d) :
    ∃ g, IsStep P t Q s T C g J := by
  classical
  induction hn : {d ∈ crossingsIn P t Q s T C | J d = 1}.card using Nat.strong_induction_on
    generalizing J with
  | _ n ih =>
    by_cases hne : ∃ c ∈ crossingsIn P t Q s T C, J c = 1
    · obtain ⟨c, hc, hc1⟩ := hne
      obtain ⟨hcc, hcT, hcC⟩ := Finset.mem_filter.1 hc
      obtain ⟨g, hg, -⟩ := h.exists_interval hT hcc hcT
      rw [curveAt_eq hT hC hcC] at hg
      set m := mate P t Q s T c
      have hsub : {d ∈ crossingsIn P t Q s T C | J d + pairJump c m d = 1} ⊂
          {d ∈ crossingsIn P t Q s T C | J d = 1} := by
        refine (Finset.ssubset_iff_of_subset fun d hd => ?_).2
          ⟨c, Finset.mem_filter.2 ⟨hc, hc1⟩, fun hd => ?_⟩
        · obtain ⟨hd, e⟩ := Finset.mem_filter.1 hd
          refine Finset.mem_filter.2 ⟨hd, ?_⟩
          unfold pairJump at e
          split_ifs at e with hd'
          · rcases hd' with rfl | rfl
            · exact hc1
            · exact (hJ c hc).trans hc1
          · simpa using e
        · simpa [pairJump, hc1, CharTwo.add_self_eq_zero] using (Finset.mem_filter.1 hd).2
      obtain ⟨g', hg'⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) (fun d => J d + pairJump c m d)
        (fun d hd => by
          obtain ⟨hdc, hdT, -⟩ := Finset.mem_filter.1 hd
          simp only [hJ d hd, pairJump]
          refine congrArg (J d + ·) (if_congr ⟨?_, ?_⟩ rfl rfl)
          · rintro (e | e)
            · exact Or.inr (by rw [← h.mate_mate hT hdc hdT, e])
            · exact Or.inl (by rw [← h.mate_mate hT hdc hdT, e, h.mate_mate hT hcc hcT])
          · rintro (rfl | rfl)
            exacts [Or.inr rfl, Or.inl (h.mate_mate hT hcc hcT)]) rfl
      refine ⟨fun x => g x + g' x, fun F hF hFT x hx => ?_⟩
      simp only [hg F hF hFT x hx, hg' F hF hFT x hx, Finset.sum_add_distrib]
      have solve : ∀ a b I j : ZMod 2, a + I + (b + (j + I)) = a + b + j := by decide
      exact solve _ _ _ _
    · refine ⟨fun _ => 0, fun F hF hFT x hx => ?_⟩
      rw [zero_add, Finset.sum_eq_zero fun d hd => ?_]
      obtain ⟨hd, hdF, hdx⟩ := mem_onChord.1 hd
      have hd' : d ∈ crossingsIn P t Q s T C :=
        Finset.mem_filter.2 ⟨hd, hdF.trans_le hFT, hdx ▸ (mem_arcEnds.1 hx).1⟩
      exact ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_right fun e => hne ⟨d, hd', e⟩

/-- **Colours exist**: a closed set of crossings is the set of jumps of a colour. -/
theorem Setting.exists_colour (h : Setting P t Q s) (hS : IsMateClosed P t Q s S) :
    ∃ f, IsColour P t Q s f (jumpOf S) := by
  classical
  let φ : Module.Dual (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2) :=
    { toFun := fun z => ∑ c ∈ S, z c.1 c.2.1
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.mul_sum] }
  have hφ : ∀ T ∈ K.tets, ∀ z ∈ P.cyclesIn T, φ z = 0 := by
    intro T hT z hz
    -- on a curve a cycle of the tetrahedron is constant, and the jumps come in pairs
    show ∑ c ∈ S, z c.1 c.2.1 = 0
    rw [← Finset.sum_filter_add_sum_filter_not S (fun c => c.1 ⊆ T),
      Finset.sum_eq_zero fun c hc => hz.2 _ _ (Finset.mem_filter.1 hc).2, add_zero]
    refine Finset.sum_involution (fun c _ => mate P t Q s T c) (fun c hc => ?_)
      (fun c hc _ => (h.mate_mem hT (hS.subset (Finset.mem_filter.1 hc).1)
        (Finset.mem_filter.1 hc).2).2.2.1)
      (fun c hc => Finset.mem_filter.2 ⟨hS.mate_mem c (Finset.mem_filter.1 hc).1 T hT
        (Finset.mem_filter.1 hc).2, (h.mate_mem hT (hS.subset (Finset.mem_filter.1 hc).1)
          (Finset.mem_filter.1 hc).2).2.1⟩)
      fun c hc => h.mate_mate hT (hS.subset (Finset.mem_filter.1 hc).1) (Finset.mem_filter.1 hc).2
    obtain ⟨hcS, hcT⟩ := Finset.mem_filter.1 hc
    obtain ⟨hm, hmT, -, he⟩ := h.mate_mem hT (hS.subset hcS) hcT
    obtain ⟨⟨hC, hxC⟩, -⟩ := curves_at hT (hS.subset hcS) hcT
    have hyC : (mate P t Q s T c).2.1 ∈ curveAt P T c.2.1 := he ▸ (curves_at hT hm hmT).1.2
    let v : Finset V × ℤ → ZMod 2 := fun y =>
      if hy : ∃ G ∈ K.trianglesAt y.1, G ⊆ T then z hy.choose y else 0
    have hv : ∀ G y, P.IsIncidence G y → G ⊆ T → z G y = v y := fun G y hi hGT => by
      have hy : ∃ H ∈ K.trianglesAt y.1, H ⊆ T := ⟨G, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩, hGT⟩
      simp only [v, dif_pos hy]
      exact Pattern.cyclesIn_const hT hz hi.2.1 (hi.2.2.trans hGT)
        (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hGT hy.choose_spec.1 hy.choose_spec.2
    rw [hv _ _ (mem_crossings.1 (hS.subset hcS)).1 hcT, hv _ _ (mem_crossings.1 hm).1 hmT,
      curve_const hT hC v (fun G y hi hGT _ => by
        rw [← hv G _ hi.partner hGT, ← hv G y hi hGT, hz.1.1.2 G y hi]) hxC hyC]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨f, hf⟩ := h.left_acyclic.exists_potential φ hφ
  refine ⟨f, fun F x hx => ?_⟩
  have hi := isIncidence_of_mem_arcs hx
  have e := hf F x hi
  have hval : φ (P.arcChain F x) = ∑ c ∈ onChord P t Q s F x, jumpOf S c := by
    show ∑ c ∈ S, P.arcChain F x c.1 c.2.1 = _
    simp only [Pattern.arcChain, jumpOf, Finset.sum_boole]
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_one]
    congr 2
    ext c
    simp only [Finset.mem_filter, Finset.mem_inter, mem_onChord]
    constructor
    · rintro ⟨hc, hcF, hcx⟩
      refine ⟨⟨hS.subset hc, hcF, hcx.resolve_right fun e' => ?_⟩, hc⟩
      have ha := (mem_crossings.1 (hS.subset hc)).2.2.1
      rw [hcF, e'] at ha
      exact (Pattern.mem_arcs_partner_iff hi).1 ha hx
    · rintro ⟨⟨-, hcF, hcx⟩, hc⟩
      exact ⟨hc, hcF, Or.inl hcx⟩
  rw [hval] at e
  rw [e, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Colours with the same jumps differ by a constant. -/
theorem IsColour.exists_const {f f' : Finset V × ℤ → ZMod 2} {J : ArcPair V → ZMod 2}
    (hP : P.IsConnected) (hf : IsColour P t Q s f J) (hf' : IsColour P t Q s f' J) :
    ∃ κ, ∀ x ∈ P.pts, f' x = f x + κ := by
  obtain ⟨x₀, hx₀⟩ := hP.1
  refine ⟨f x₀ + f' x₀, fun x hx => ?_⟩
  have := hP.2 (fun y => f y + f' y) (fun F y hi => ?_) x hx x₀ hx₀
  · rw [← this, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have solve : ∀ a b j : ZMod 2, a + j + (b + j) = a + b := by decide
  by_cases ha : (F, y) ∈ P.arcs
  · simp only [hf F y ha, hf' F y ha]
    exact solve _ _ _
  · have ha' : (F, P.partner F y) ∈ P.arcs := (Pattern.mem_arcs_partner_iff hi).2 ha
    have e := hf F _ ha'
    have e' := hf' F _ ha'
    rw [hi.partner_partner] at e e'
    simp only [e, e']
    exact (solve _ _ _).symm

/-- Adding a constant to a colour gives a colour. -/
theorem IsColour.add_const {f : Finset V × ℤ → ZMod 2} {J : ArcPair V → ZMod 2}
    (hf : IsColour P t Q s f J) (κ : ZMod 2) : IsColour P t Q s (fun x => f x + κ) J :=
  fun F x hx => by simp only [hf F x hx]; ring

/-- A colour without jumps in boundary triangles is constant on the rim. -/
theorem IsColour.exists_const_rim {f : Finset V × ℤ → ZMod 2} {J : ArcPair V → ZMod 2}
    (hK : K.IsPseudoManifold) (hP : P.IsConnected) (ha : P.IsAcyclic)
    (hf : IsColour P t Q s f J)
    (hJ : ∀ c ∈ crossings P t Q s, K.IsBoundaryTriangle c.1 → J c = 0) :
    ∃ κ, ∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → f x = κ := by
  classical
  have hconst : ∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F →
      f (P.partner F x) = f x := by
    intro F x hi hb
    have along : ∀ y, (F, y) ∈ P.arcs → f (P.partner F y) = f y := fun y hy => by
      rw [hf F y hy, Finset.sum_eq_zero fun c hc => hJ c (mem_onChord.1 hc).1
        ((mem_onChord.1 hc).2.1.symm ▸ hb), add_zero]
    by_cases hy : (F, x) ∈ P.arcs
    · exact along x hy
    · have := along _ ((Pattern.mem_arcs_partner_iff hi).2 hy)
      rw [hi.partner_partner] at this
      exact this.symm
  let w : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    if P.IsIncidence F x ∧ K.IsBoundaryTriangle F then f x else 0
  have hw : w ∈ P.cycles := by
    refine ⟨⟨fun F x h => if_neg (by tauto), fun F x hi => ?_⟩,
      LinearMap.mem_ker.2 (funext fun x => ?_)⟩
    · by_cases hb : K.IsBoundaryTriangle F
      · simp [w, hi, hi.partner, hb, hconst F x hi hb]
      · simp [w, hb]
    · simp only [Pattern.boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hx : x ∈ P.pts
      · rw [Finset.sum_congr rfl fun F hF => if_congr (and_iff_right
          (Pattern.isIncidence_of_mem_trianglesAt hx hF)) rfl rfl, ← Finset.sum_filter,
          Finset.sum_const, ← Nat.cast_smul_eq_nsmul (ZMod 2),
          hK.even_boundary_trianglesAt (P.card_fst hx), zero_smul]
      · exact Finset.sum_eq_zero fun F _ => if_neg fun h => hx h.1.2.1
  obtain ⟨X, hX, hXw⟩ := Pattern.exists_region ha hw
  obtain ⟨κ, hκ⟩ := Pattern.eq_zero_or_one_of_frontier_eq_zero hK hP hX fun F x _ hb => by
    rw [hXw]; simp [w, hb]
  refine ⟨κ, fun F x hi hb => ?_⟩
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hb.2
  have hu' : u ∈ K.tetsAt F := by simp [hu]
  have := congrFun (congrFun hXw F) x
  rw [Pattern.frontier_apply hi, hu, Finset.sum_singleton, hκ u (Finset.mem_filter.1 hu').1 x
    (Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans (Finset.mem_filter.1 hu').2⟩)] at this
  simp [this, w, hi, hb]

/-- Mates of a locus with given ends. -/
theorem IsLocus.exists_edges (hγ : IsLocus P t Q s γ) (h : Setting P t Q s)
    (ζ : ArcPair V → ZMod 2) (hζ : ∑ c ∈ γ, ζ c = 0) :
    ∃ M : Finset V → ArcPair V → ZMod 2,
      (∀ T ∈ K.tets, ∀ c ∈ crossings P t Q s, c.1 ⊆ T → M T (mate P t Q s T c) = M T c) ∧
      (∀ T c, c ∉ γ → M T c = 0) ∧ ∀ c ∈ γ, ∑ T ∈ K.tetsAt c.1, M T c = ζ c := by
  classical
  let Ends : (ArcPair V → ZMod 2) → Prop := fun ζ => ∃ M : Finset V → ArcPair V → ZMod 2,
      (∀ T ∈ K.tets, ∀ c ∈ crossings P t Q s, c.1 ⊆ T → M T (mate P t Q s T c) = M T c) ∧
      (∀ T c, c ∉ γ → M T c = 0) ∧ ∀ c ∈ γ, ∑ T ∈ K.tetsAt c.1, M T c = ζ c
  change Ends ζ
  have add : ∀ {a b}, Ends a → Ends b → Ends fun c => a c + b c := by
    rintro a b ⟨M, h₁, h₂, h₃⟩ ⟨N, k₁, k₂, k₃⟩
    exact ⟨fun T c => M T c + N T c, fun T hT c hc hcT => by simp [h₁ T hT c hc hcT, k₁ T hT c hc hcT],
      fun T c hc => by simp [h₂ T c hc, k₂ T c hc],
      fun c hc => by simp [Finset.sum_add_distrib, h₃ c hc, k₃ c hc]⟩
  have congr' : ∀ {a b}, Ends a → (∀ c ∈ γ, a c = b c) → Ends b :=
    fun ⟨M, h₁, h₂, h₃⟩ e => ⟨M, h₁, h₂, fun c hc => (h₃ c hc).trans (e c hc)⟩
  have zero : Ends fun _ => 0 :=
    ⟨fun _ _ => 0, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => by simp⟩
  obtain ⟨c₀, hc₀⟩ := hγ.nonempty
  have conn : ∀ d ∈ γ, Ends fun a => jumpOf {c₀} a + jumpOf {d} a := by
    intro d hd
    refine (Finset.mem_filter.1 (hγ.subset_of_meets _
      (hγ.isMateClosed.filter (fun e => Ends fun a => jumpOf {c₀} a + jumpOf {e} a)
        fun e he T hT heT hE => ?_)
      ⟨c₀, hc₀, Finset.mem_filter.2 ⟨hc₀, congr' zero fun a _ =>
        (CharTwo.add_self_eq_zero _).symm⟩⟩ hd)).2
    have hec := hγ.isMateClosed.subset he
    obtain ⟨hm, hmT, hne, -⟩ := h.mate_mem hT hec heT
    set m := mate P t Q s T e
    refine congr' (add hE (b := fun a => pairJump e m a) ⟨fun T' a => if T' = T then pairJump e m a
      else 0, fun T' hT' a ha haT => ?_, fun T' a ha => ?_, fun a ha => ?_⟩) fun a _ => ?_
    · dsimp only
      split_ifs with hTT
      · subst hTT
        refine if_congr ⟨?_, ?_⟩ rfl rfl
        · rintro (e' | e')
          · exact Or.inr (by rw [← h.mate_mate hT' ha haT, e'])
          · exact Or.inl (by rw [← h.mate_mate hT' ha haT, e', h.mate_mate hT' hec heT])
        · rintro (rfl | rfl)
          exacts [Or.inr rfl, Or.inl (h.mate_mate hT' hec heT)]
      · rfl
    · dsimp only
      split_ifs
      · exact if_neg (by
          rintro (rfl | rfl)
          exacts [ha he, ha (hγ.isMateClosed.mate_mem e he T hT heT)])
      · rfl
    · by_cases hp : a = e ∨ a = m
      · have haT : a.1 ⊆ T := by rcases hp with rfl | rfl <;> assumption
        simp [pairJump, hp, Finset.sum_ite_eq', TetraComplex.tetsAt, hT, haT]
      · simp [pairJump, hp]
    · simp only [jumpOf, Finset.mem_singleton, pairJump]
      by_cases h₁ : a = e <;> by_cases h₂ : a = m
      · exact absurd (h₂.symm.trans h₁) hne
      all_goals simp [h₁, h₂, hne, hne.symm, add_assoc, CharTwo.add_self_eq_zero]
  have all : ∀ U ⊆ γ, Ends fun a => ∑ d ∈ U, ζ d * (jumpOf {c₀} a + jumpOf {d} a) := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ => congr' zero fun a _ => by simp
    | insert d U hd ih =>
      intro hU
      rw [Finset.insert_subset_iff] at hU
      refine congr' (add (a := fun a => ζ d * (jumpOf {c₀} a + jumpOf {d} a)) ?_ (ih hU.2))
        fun a _ => by simp [Finset.sum_insert hd]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (ζ d) with e | e
      · exact congr' zero fun a _ => by simp [e]
      · exact congr' (conn d hU.1) fun a _ => by simp [e]
  refine congr' (all γ subset_rfl) fun a ha => ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hζ, zero_mul, zero_add]
  simp [jumpOf, mul_ite, Finset.sum_ite_eq, ha]

/-- Mates of a locus without inner ends are all or none. -/
theorem IsLocus.edges_const (hγ : IsLocus P t Q s γ) (h : Setting P t Q s)
    {M : Finset V → ArcPair V → ZMod 2}
    (hM : ∀ T ∈ K.tets, ∀ c ∈ crossings P t Q s, c.1 ⊆ T → M T (mate P t Q s T c) = M T c)
    (hend : ∀ c ∈ γ, ¬ K.IsBoundaryTriangle c.1 → ∑ T ∈ K.tetsAt c.1, M T c = 0) :
    ∃ κ, ∀ c ∈ γ, ∀ T ∈ K.tetsAt c.1, M T c = κ := by
  classical
  have same : ∀ c ∈ γ, ∀ T ∈ K.tetsAt c.1, ∀ U ∈ K.tetsAt c.1, M T c = M U c := by
    intro c hc T hT U hU
    rcases eq_or_ne T U with rfl | hne
    · rfl
    have hF := (mem_crossings.1 (hγ.isMateClosed.subset hc)).1.1
    have hb : ¬ K.IsBoundaryTriangle c.1 := fun hb => by
      have := Finset.card_le_card (show ({T, U} : Finset (Finset V)) ⊆ K.tetsAt c.1 by
        simp [Finset.insert_subset_iff, hT, hU])
      rw [Finset.card_pair hne, hb.2] at this
      omega
    have e := hend c hc hb
    rw [← Finset.eq_of_subset_of_card_le (show ({T, U} : Finset (Finset V)) ⊆ K.tetsAt c.1 by
        simp [Finset.insert_subset_iff, hT, hU])
      (by rw [h.isPseudoManifold.card_tetsAt_eq hF hb, Finset.card_pair hne]),
      Finset.sum_pair hne] at e
    exact CharTwo.add_eq_zero.1 e
  let μ : ArcPair V → ZMod 2 := fun c =>
    if hT : (K.tetsAt c.1).Nonempty then M hT.choose c else 0
  have hμ : ∀ c ∈ γ, ∀ T ∈ K.tetsAt c.1, μ c = M T c := fun c hc T hT => by
    have hne : (K.tetsAt c.1).Nonempty := ⟨T, hT⟩
    simp only [μ, dif_pos hne]
    exact same c hc _ hne.choose_spec T hT
  obtain ⟨c₀, hc₀⟩ := hγ.nonempty
  refine ⟨μ c₀, fun c hc T hT => ?_⟩
  rw [← hμ c hc T hT]
  refine hγ.const μ (fun d hd U hU hdU => ?_) hc₀ hc
  have hdc := hγ.isMateClosed.subset hd
  rw [hμ d hd U (Finset.mem_filter.2 ⟨hU, hdU⟩), hμ _ (hγ.isMateClosed.mate_mem d hd U hU hdU) U
    (Finset.mem_filter.2 ⟨hU, (h.mate_mem hU hdc hdU).2.1⟩), hM U hU d hdc hdU]

/-- A locus has at most two crossings in boundary triangles. -/
theorem IsLocus.eq_or_eq_of_boundary (hγ : IsLocus P t Q s γ) (h : Setting P t Q s)
    (hc : c ∈ γ) (hcb : K.IsBoundaryTriangle c.1) (hd : d ∈ γ) (hne : d ≠ c) {e : ArcPair V}
    (he : e ∈ γ) (heb : K.IsBoundaryTriangle e.1) (hdb : K.IsBoundaryTriangle d.1) :
    e = c ∨ e = d := by
  classical
  obtain ⟨M, hM, -, hend⟩ := hγ.exists_edges h (pairJump c d) (by
    unfold pairJump
    rw [← Finset.sum_filter, show {a ∈ γ | a = c ∨ a = d} = {c, d} by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h.elim (· ▸ hc) (· ▸ hd), h⟩⟩, Finset.sum_pair hne.symm]
    rfl)
  obtain ⟨κ, hκ⟩ := hγ.edges_const h hM fun a ha hb => by
    rw [hend a ha]
    exact if_neg (by rintro (rfl | rfl) <;> contradiction)
  have val : ∀ {a}, a ∈ γ → K.IsBoundaryTriangle a.1 → pairJump c d a = κ := by
    intro a ha hab
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hab.2
    rw [← hend a ha, hu, Finset.sum_singleton, hκ a ha u (by simp [hu])]
  have h1 := (val he heb).trans (val hc hcb).symm
  simp only [pairJump, true_or, if_true] at h1
  by_contra hne'
  simp [hne'] at h1

end SmithConjecture.Exchange
