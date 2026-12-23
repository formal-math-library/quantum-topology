/-
Arcs of a drawing inside a set, found from coordinates along them.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Window

/-!
# Arcs of a drawing inside a set

A closed part of the points of a drawing in a set, without crossings and with an injective
continuous coordinate that is greatest and least at the two points of the part on the frontier,
is one arc: a stretch of one curve.  Several such parts are two arcs inside the set.

## Main results

* `Diagram.RawPD.ComplexDrawing.exists_arc`: a part with a coordinate is a stretch of a curve.
* `Diagram.RawPD.ComplexDrawing.exists_arcsIn`: arcs inside a set from parts with coordinates.
* `Diagram.RawPD.ComplexDrawing.ArcsIn.rotate`: the ends numbered from another one.
* `Diagram.RawPD.ComplexDrawing.Follows.not_leaves`: of two drawings that follow one another
  outside a set, the second does not leave it where the first runs into it.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}

@[simp] theorem dirSgn_true : dirSgn true = 1 := if_pos rfl

@[simp] theorem dirSgn_false : dirSgn false = -1 := if_neg Bool.false_ne_true

/-- Parameters of one circle less than a turn apart that give one point of it are equal. -/
theorem eq_of_sameParam_of_abs_lt {i j : Fin k} {s t : ℝ} (h : SameParam i j s t)
    (hlt : |s - t| < 2 * Real.pi) : s = t := by
  obtain ⟨-, m, hm⟩ := h
  rw [hm, abs_mul, abs_of_pos Real.two_pi_pos, ← lt_div_iff₀ Real.two_pi_pos,
    div_self Real.two_pi_pos.ne'] at hlt
  have h1 : |m| < 1 := by exact_mod_cast hlt
  rw [Int.abs_lt_one_iff.1 h1, Int.cast_zero, zero_mul] at hm
  linarith

variable (A : P.ComplexDrawing o k)

/-- A closed part `C` of the points of a drawing in a closed set `K`, apart from the rest `C'`,
with a coordinate `u` between its values at the two points of `C` on the frontier, is run through
once by a stretch of a curve, which is outside `K` just before and just after it. -/
theorem exists_arc {K C C' : Set ℂ} (u : ℂ → ℝ) {x₀ x₁ : ℂ} (hK : IsClosed K) (hC : IsClosed C)
    (hC' : IsClosed C') (hdisj : Disjoint C C') (hcover : A.support ∩ K ⊆ C ∪ C')
    (hsub : C ⊆ A.support ∩ K) (hsimple : ∀ i t, A.curve i t ∈ C → A.IsSimple i t)
    (hu : ContinuousOn u C) (hinj : InjOn u C)
    (hrange : ∀ x ∈ C, u x ∈ uIcc (u x₀) (u x₁))
    (hfront : ∀ x ∈ C, x ∈ frontier K ↔ x = x₀ ∨ x = x₁)
    (hne : ∃ x ∈ C, x ∈ interior K) (hleave : ∀ i, ∃ t, A.curve i t ∉ K) :
    ∃ (i : Fin k) (a b : ℝ), a < b ∧ b < a + 2 * Real.pi ∧
      ((A.curve i a = x₀ ∧ A.curve i b = x₁) ∨ (A.curve i a = x₁ ∧ A.curve i b = x₀)) ∧
      (∀ θ ∈ Icc a b, A.curve i θ ∈ C) ∧ (∀ θ ∈ Ioo a b, A.curve i θ ∈ interior K) ∧
      (∀ j t, A.curve j t ∈ C → ∃ θ ∈ Icc a b, SameParam j i t θ) ∧
      (∀ᶠ θ in 𝓝[<] a, A.curve i θ ∉ K) ∧ ∀ᶠ θ in 𝓝[>] b, A.curve i θ ∉ K := by
  obtain ⟨x, hxC, hxK⟩ := hne
  obtain ⟨i, t, rfl⟩ := (hsub hxC).1
  set f : ℝ → ℂ := A.curve i
  have hf : Continuous f := A.continuous_curve i
  have hper : Function.Periodic f (2 * Real.pi) := A.periodic i
  obtain ⟨s₀, hs₀⟩ := hleave i
  have hT : ∀ c, ∃ s ∈ Ico c (c + 2 * Real.pi), f s ∉ K := fun c => by
    obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico Real.two_pi_pos s₀ c
    exact ⟨s, hs, he ▸ hs₀⟩
  -- the last parameter outside before `t` and the first one after it
  set U := {s | f s ∉ K}
  set a := sSup (U ∩ Iic t)
  set b := sInf (U ∩ Ici t)
  have hane : (U ∩ Iic t).Nonempty := by
    obtain ⟨s, hs, hsK⟩ := hT (t - 2 * Real.pi)
    exact ⟨s, hsK, show s ≤ t by linarith [hs.2]⟩
  have hbne : (U ∩ Ici t).Nonempty := by
    obtain ⟨s, hs, hsK⟩ := hT t
    exact ⟨s, hsK, hs.1⟩
  have haA : BddAbove (U ∩ Iic t) := bddAbove_Iic.mono inter_subset_right
  have hbB : BddBelow (U ∩ Ici t) := bddBelow_Ici.mono inter_subset_right
  have hout : ∀ {s}, s ∈ closure U → f s ∉ interior K := fun {s} hs hint => by
    obtain ⟨z, hz, hzU⟩ :=
      mem_closure_iff.1 hs _ (isOpen_interior.preimage hf) hint
    exact hzU (interior_subset hz)
  have ha : a ≤ t := csSup_le hane fun s hs => hs.2
  have hb : t ≤ b := le_csInf hbne fun s hs => hs.2
  have hfa : f a ∉ interior K :=
    hout (closure_mono inter_subset_left (csSup_mem_closure hane haA))
  have hfb : f b ∉ interior K :=
    hout (closure_mono inter_subset_left (csInf_mem_closure hbne hbB))
  have hat : a < t := lt_of_le_of_ne ha fun h => hfa (h ▸ hxK)
  have htb : t < b := lt_of_le_of_ne hb fun h => hfb (h ▸ hxK)
  have hin₀ : ∀ s ∈ Ioo a b, f s ∈ K := fun s hs => by
    by_contra hsK
    rcases le_total s t with h | h
    · exact absurd (le_csSup haA ⟨hsK, h⟩) (not_le.2 hs.1)
    · exact absurd (csInf_le hbB ⟨hsK, h⟩) (not_le.2 hs.2)
  have hab : a < b := hat.trans htb
  have hin : ∀ s ∈ Icc a b, f s ∈ K := fun s hs => by
    refine hK.closure_subset_iff.2 (fun y hy => ?_)
      (image_closure_subset_closure_image hf ⟨s, by rwa [closure_Ioo hab.ne], rfl⟩)
    obtain ⟨z, hz, rfl⟩ := hy
    exact hin₀ z hz
  have hinC : ∀ s ∈ Icc a b, f s ∈ C := fun s hs => by
    have hsub' : f '' Icc a b ⊆ C ∪ C' := by
      rintro _ ⟨z, hz, rfl⟩
      exact hcover ⟨A.curve_mem_support i z, hin z hz⟩
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Icc.image f hf.continuousOn) C C' hC hC' hsub' ?_).resolve_right
      fun h => hdisj.le_bot ⟨hxC, h ⟨t, ⟨hat.le, htb.le⟩, rfl⟩⟩) ⟨s, hs, rfl⟩
    rw [hdisj.inter_eq, inter_empty]
  have hb2 : b < a + 2 * Real.pi := by
    obtain ⟨s, hs, hsK⟩ := hT a
    by_contra hle
    exact hsK (hin s ⟨hs.1, by linarith [hs.2]⟩)
  have hA : f a = x₀ ∨ f a = x₁ := (hfront _ (hinC a ⟨le_rfl, hab.le⟩)).1
    ⟨subset_closure (hin a ⟨le_rfl, hab.le⟩), hfa⟩
  have hB : f b = x₀ ∨ f b = x₁ := (hfront _ (hinC b ⟨hab.le, le_rfl⟩)).1
    ⟨subset_closure (hin b ⟨hab.le, le_rfl⟩), hfb⟩
  have hfinj : InjOn f (Icc a b) := fun p hp q hq he => by
    refine eq_of_sameParam_of_abs_lt (hsimple i q (hinC q hq) i p he) (abs_lt.2 ⟨?_, ?_⟩) <;>
      linarith [hp.1, hp.2, hq.1, hq.2]
  have hends : (f a = x₀ ∧ f b = x₁) ∨ (f a = x₁ ∧ f b = x₀) := by
    have hne' : f a ≠ f b := fun h =>
      hab.ne (hfinj ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h)
    rcases hA with h1 | h1 <;> rcases hB with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne'
  have hcov : ∀ j s, A.curve j s ∈ C → ∃ θ ∈ Icc a b, SameParam j i s θ := fun j s hs => by
    have hiv := intermediate_value_uIcc (a := a) (b := b) (f := u ∘ f)
      (hu.comp hf.continuousOn fun z hz => hinC z (by rwa [uIcc_of_le hab.le] at hz))
    have hmem : u (A.curve j s) ∈ uIcc (u (f a)) (u (f b)) := by
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hrange _ hs
      · rw [uIcc_comm]; exact hrange _ hs
    obtain ⟨θ, hθ, he⟩ := hiv hmem
    rw [uIcc_of_le hab.le] at hθ
    exact ⟨θ, hθ, hsimple i θ (hinC θ hθ) j s (hinj hs (hinC θ hθ) he.symm)⟩
  refine ⟨i, a, b, hab, hb2, hends, hinC, fun s hs => ?_, hcov, ?_, ?_⟩
  · by_contra hint
    have hS : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
    rcases (hfront _ (hinC s hS)).1 ⟨subset_closure (hin s hS), hint⟩ with h | h <;>
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
      | exact hs.1.ne' (hfinj hS ⟨le_rfl, hab.le⟩ (h.trans h1.symm))
      | exact hs.2.ne (hfinj hS ⟨hab.le, le_rfl⟩ (h.trans h2.symm))
  all_goals
    have hfar : ∀ {c}, f c ∈ C → ∀ᶠ θ in 𝓝 c, f θ ∉ C' := fun {c} hc =>
      hf.continuousAt.eventually_mem
        (hC'.isOpen_compl.mem_nhds fun h => hdisj.le_bot ⟨hc, h⟩)
  · filter_upwards [Ioo_mem_nhdsLT (show b - 2 * Real.pi < a by linarith),
      nhdsWithin_le_nhds (hfar (hinC a ⟨le_rfl, hab.le⟩))] with θ hθ hθC hθK
    rcases hcover ⟨A.curve_mem_support i θ, hθK⟩ with h | h
    · obtain ⟨s, hs, hsame⟩ := hcov i θ h
      have := eq_of_sameParam_of_abs_lt hsame
        (abs_lt.2 ⟨by linarith [hs.2, hθ.1], by linarith [hs.1, hθ.2]⟩)
      linarith [hs.1, hθ.2]
    · exact hθC h
  · filter_upwards [Ioo_mem_nhdsGT (show b < a + 2 * Real.pi by linarith),
      nhdsWithin_le_nhds (hfar (hinC b ⟨hab.le, le_rfl⟩))] with θ hθ hθC hθK
    rcases hcover ⟨A.curve_mem_support i θ, hθK⟩ with h | h
    · obtain ⟨s, hs, hsame⟩ := hcov i θ h
      have := eq_of_sameParam_of_abs_lt hsame
        (abs_lt.2 ⟨by linarith [hs.2, hθ.1], by linarith [hs.1, hθ.2]⟩)
      linarith [hs.2, hθ.1]
    · exact hθC h

/-- The curves at the ends of the arcs are outside the set just beyond their ends. -/
def ArcsIn.LeavesAtEnds {A : P.ComplexDrawing o k} {K : Set ℂ} {p w : Fin 4 → ℂ}
    {out : Fin 4 → Bool} {τ : Fin 4 → Fin 4} (h : A.ArcsIn K p w out τ) : Prop :=
  ∀ q, ∀ᶠ θ in 𝓝[>] (0 : ℝ), A.curve (h.comp q) (h.par q + dirSgn (out q) * θ) ∉ K

/-- Parts with coordinates that pair four points of the frontier are arcs inside the set.  The
right of each is joined to its point `w` where a linear function grows along it. -/
theorem exists_arcsIn {K : Set ℂ} {p w : Fin 4 → ℂ} {τ : Fin 4 → Fin 4} (C : Fin 4 → Set ℂ)
    (u : Fin 4 → ℂ → ℝ) (hτ : ∀ q, τ (τ q) = q) (hτne : ∀ q, τ q ≠ q)
    (hCτ : ∀ q, C (τ q) = C q) (hdisj : ∀ q q', C q' = C q ∨ Disjoint (C q) (C q'))
    (hK : IsClosed K) (hC : ∀ q, IsClosed (C q)) (hcover : A.support ∩ K ⊆ ⋃ q, C q)
    (hsub : ∀ q, C q ⊆ A.support ∩ K) (hsimple : ∀ i t, A.curve i t ∈ K → A.IsSimple i t)
    (hu : ∀ q, ContinuousOn (u q) (C q)) (hinj : ∀ q, InjOn (u q) (C q))
    (hrange : ∀ q, ∀ x ∈ C q, u q x ∈ uIcc (u q (p q)) (u q (p (τ q))))
    (hp : ∀ q, p q ∈ C q) (hpinj : Function.Injective p)
    (hfront : ∀ q, ∀ x ∈ C q, x ∈ frontier K ↔ x = p q ∨ x = p (τ q))
    (hne : ∀ q, ∃ x ∈ C q, x ∈ interior K) (hleave : ∀ i, ∃ t, A.curve i t ∉ K)
    (hright : ∀ q, ∃ (g : ℂ →L[ℝ] ℝ) (v : ℂ), ∃ x ∈ C q, g (p q) < g x ∧
      (∀ z : ℂ, 0 < g z → cross z v < 0) ∧
      ∀ y ∈ C q, y ∈ interior K → (u q y ∈ uIcc (u q (p q)) (u q x)) → y ≠ x →
        ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S : Set ℂ,
          IsPreconnected S ∧ S ⊆ A.supportᶜ ∧ y + ε * v ∈ S ∧ w q ∈ S)
    (hmiddle : ∀ q q', τ q ≠ q + 1 → τ q' ≠ q' + 1 →
      ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ A.supportᶜ ∧ w q ∈ S ∧ w q' ∈ S) :
    ∃ (out : Fin 4 → Bool) (h : A.ArcsIn K p w out τ), h.LeavesAtEnds := by
  classical
  have hC' : ∀ q, IsClosed (⋃ q', ⋃ _ : C q' ≠ C q, C q') := fun q =>
    isClosed_iUnion_of_finite fun q' => isClosed_iUnion_of_finite fun _ => hC q'
  have harc : ∀ q, ∃ (i : Fin k) (a b : ℝ), a < b ∧ b < a + 2 * Real.pi ∧
      ((A.curve i a = p q ∧ A.curve i b = p (τ q)) ∨
        (A.curve i a = p (τ q) ∧ A.curve i b = p q)) ∧
      (∀ θ ∈ Icc a b, A.curve i θ ∈ C q) ∧ (∀ θ ∈ Ioo a b, A.curve i θ ∈ interior K) ∧
      (∀ j t, A.curve j t ∈ C q → ∃ θ ∈ Icc a b, SameParam j i t θ) ∧
      (∀ᶠ θ in 𝓝[<] a, A.curve i θ ∉ K) ∧ ∀ᶠ θ in 𝓝[>] b, A.curve i θ ∉ K := fun q => by
    refine A.exists_arc (u q) hK (hC q) (hC' q) ?_ ?_ (hsub q)
      (fun i t h => hsimple i t (hsub q h).2) (hu q) (hinj q) (hrange q) (hfront q)
      (hne q) hleave
    · exact disjoint_iUnion_right.2 fun q' => disjoint_iUnion_right.2 fun h =>
        (hdisj q q').resolve_left h
    · intro x hx
      obtain ⟨q', hq'⟩ := mem_iUnion.1 (hcover hx)
      by_cases h : C q' = C q
      · exact .inl (h ▸ hq')
      · exact .inr (mem_iUnion₂.2 ⟨q', h, hq'⟩)
  choose i a b hab hb2 hends hinC hint hcov hbefore hafter using harc
  let out : Fin 4 → Bool := fun q => decide (A.curve (i q) (b q) = p q)
  let par : Fin 4 → ℝ := fun q => if out q = true then b q else a q
  have hends' : ∀ q, (out q = true ∧ A.curve (i q) (a q) = p (τ q) ∧
      A.curve (i q) (b q) = p q ∧ par q = b q) ∨
      (out q = false ∧ A.curve (i q) (a q) = p q ∧
      A.curve (i q) (b q) = p (τ q) ∧ par q = a q) := fun q => by
    rcases hends q with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : out q = false := decide_eq_false fun h => hτne q (hpinj (h2.symm.trans h))
      exact .inr ⟨this, h1, h2, by simp [par, this]⟩
    · have : out q = true := decide_eq_true h2
      exact .inl ⟨this, h1, h2, by simp [par, this]⟩
  -- the stretch of the other end is the same one
  have hsame : ∀ q, SameParam (i (τ q)) (i q) (a (τ q)) (a q) ∧
      SameParam (i (τ q)) (i q) (b (τ q)) (b q) := fun q => by
    obtain ⟨θ, hθ, hθs⟩ := hcov q (i (τ q)) (a (τ q))
      (hCτ q ▸ hinC _ _ ⟨le_rfl, (hab _).le⟩)
    obtain ⟨φ, hφ, hφs⟩ := hcov q (i (τ q)) (b (τ q))
      (hCτ q ▸ hinC _ _ ⟨(hab _).le, le_rfl⟩)
    have hshift : ∀ s, SameParam (i (τ q)) (i q) s (θ + (s - a (τ q))) := fun s => by
      obtain ⟨he, m, hm⟩ := hθs
      exact ⟨he, m, by linarith⟩
    have hfr : ∀ {c}, c ∈ Icc (a q) (b q) → A.curve (i q) c ∉ interior K → c = a q ∨ c = b q :=
      fun {c} hc h => by
        by_contra hcon
        push Not at hcon
        exact h (hint q c ⟨lt_of_le_of_ne hc.1 hcon.1.symm, lt_of_le_of_ne hc.2 hcon.2⟩)
    have hnot : ∀ c, c = a (τ q) ∨ c = b (τ q) → A.curve (i (τ q)) c ∉ interior K :=
        fun c hc h => by
      have : A.curve (i (τ q)) c = p (τ q) ∨ A.curve (i (τ q)) c = p (τ (τ q)) := by
        rcases hends (τ q) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc with rfl | rfl <;>
          first | exact .inl h1 | exact .inl h2 | exact .inr h1 | exact .inr h2
      rcases this with e | e <;> rw [e] at h
      · exact ((hfront (τ q) _ (hp _)).2 (.inl rfl)).2 h
      · exact ((hfront (τ q) _ (by rw [hτ]; exact hCτ q ▸ hp q)).2 (.inr rfl)).2 h
    have hθ' := hfr hθ (A.curve_eq_of_sameParam hθs ▸ hnot _ (.inl rfl))
    have hφ' := hfr hφ (A.curve_eq_of_sameParam hφs ▸ hnot _ (.inr rfl))
    have hne' : ¬ SameParam (i (τ q)) (i (τ q)) (a (τ q)) (b (τ q)) := fun h =>
      (hab (τ q)).ne (eq_of_sameParam_of_abs_lt h
        (abs_lt.2 ⟨by linarith [hb2 (τ q)], by linarith [hab (τ q), Real.pi_pos]⟩))
    -- a point just inside is on the stretch of `q` just inside
    rcases hθ' with rfl | rfl
    · exact ⟨hθs, (hφ'.resolve_left fun h => hne' ((h ▸ hθs).trans hφs.symm)) ▸ hφs⟩
    · exfalso
      obtain ⟨s, hs, hs'⟩ := ((hafter q).and
        (Ioo_mem_nhdsGT (show b q < b q + (b (τ q) - a (τ q)) by linarith [hab (τ q)]))).exists
      have hmem : a (τ q) + (s - b q) ∈ Icc (a (τ q)) (b (τ q)) :=
        ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      have he := A.curve_eq_of_sameParam (hshift (a (τ q) + (s - b q)))
      rw [show b q + (a (τ q) + (s - b q) - a (τ q)) = s by ring] at he
      exact hs (he ▸ (hsub _ (hinC _ _ hmem)).2)
  have hpair : ∀ q, out (τ q) = !out q := fun q => by
    have e₁ := A.curve_eq_of_sameParam (hsame q).2
    rcases hends' q with ⟨h0, h1, h2, -⟩ | ⟨h0, h1, h2, -⟩ <;> rw [h0]
    · exact decide_eq_false fun h => hτne q (hpinj (h.symm.trans (e₁.trans h2)))
    · exact decide_eq_true (e₁.trans h2)
  have hpt : ∀ q, ∀ θ, par q - dirSgn (out q) * θ = if out q = true then b q - θ else a q + θ :=
    fun q θ => by
      rcases hends' q with ⟨h0, -, -, h3⟩ | ⟨h0, -, -, h3⟩ <;> simp [h0, h3]
  refine ⟨out, ?_, ?_⟩
  · exact
    { comp := i
      par := par
      len := fun q => b q - a q
      point := fun q => by
        rcases hends' q with ⟨-, -, h2, h3⟩ | ⟨-, h1, -, h3⟩ <;> rw [h3] <;> assumption
      len_pos := fun q => sub_pos.2 (hab q)
      out_pair := hpair
      sameParam_pair := fun q => by
        rw [hpt]
        rcases hends' q with ⟨h0, -, -, -⟩ | ⟨h0, -, -, -⟩ <;>
          rcases hends' (τ q) with ⟨g0, -, -, g3⟩ | ⟨g0, -, -, g3⟩ <;>
          have hp' := hpair q <;> simp [h0, g0] at hp' <;> simp [h0, g3]
        exacts [(hsame q).1, (hsame q).2]
      isSimple := fun q θ hθ => hsimple _ _ (hsub q (hinC q _ (by
        rw [hpt]; split_ifs <;> constructor <;> linarith [hθ.1, hθ.2]))).2
      mem_interior := fun q θ hθ => hint q _ (by
        rw [hpt]; split_ifs <;> constructor <;> linarith [hθ.1, hθ.2])
      covers := fun j t ht => by
        obtain ⟨q, hq⟩ := mem_iUnion.1 (hcover ⟨A.curve_mem_support j t, ht⟩)
        obtain ⟨θ, hθ, hs⟩ := hcov q j t hq
        refine ⟨q, if out q = true then b q - θ else θ - a q, ?_, ?_⟩
        · split_ifs <;> constructor <;> linarith [hθ.1, hθ.2]
        · rw [hpt]
          split_ifs <;> convert hs using 1 <;> ring
      right := fun q => by
        obtain ⟨g, v, x, hx, hgx, hcross, hS⟩ := hright q
        obtain ⟨j, s, rfl⟩ := (hsub q hx).1
        obtain ⟨θ₀, hθ₀, hs⟩ := hcov q j s hx
        obtain ⟨T, hT, hTs⟩ : ∃ T ∈ Icc 0 (b q - a q),
            A.curve (i q) (par q - dirSgn (out q) * T) = A.curve j s := by
          refine ⟨if out q = true then b q - θ₀ else θ₀ - a q, ?_, ?_⟩
          · split_ifs <;> constructor <;> linarith [hθ₀.1, hθ₀.2]
          · rw [hpt, A.curve_eq_of_sameParam hs]
            split_ifs <;> congr 1 <;> ring
        set c : ℝ → ℂ := fun θ => A.curve (i q) (par q - dirSgn (out q) * θ) with hc
        have hc0 : c 0 = p q := by
          simp only [hc, mul_zero, sub_zero]
          rcases hends' q with ⟨-, -, h2, h3⟩ | ⟨-, h1, -, h3⟩ <;> rw [h3] <;> assumption
        have hcd : ∀ θ, HasDerivAt c
            ((-dirSgn (out q) : ℝ) * A.velocity (i q) (par q - dirSgn (out q) * θ)) θ := fun θ => by
          have h1 : HasDerivAt (fun θ : ℝ => par q - dirSgn (out q) * θ) (-dirSgn (out q)) θ := by
            simpa using ((hasDerivAt_id θ).const_mul (dirSgn (out q))).const_sub (par q)
          simpa [hc, Function.comp_def, Complex.real_smul] using
            (A.hasDerivAt (i q) _).scomp θ h1
        have hcC : ∀ θ ∈ Icc 0 (b q - a q), c θ ∈ C q := fun θ hθ => hinC q _ (by
          rw [hpt]; split_ifs <;> constructor <;> linarith [hθ.1, hθ.2])
        have hcinj : InjOn c (Icc 0 (b q - a q)) := fun θ hθ φ hφ he => by
          have := eq_of_sameParam_of_abs_lt
            (hsimple _ _ (hsub q (hcC φ hφ)).2 (i q) _ he) (by
              rw [show par q - dirSgn (out q) * θ - (par q - dirSgn (out q) * φ) =
                dirSgn (out q) * (φ - θ) by ring]
              have := hb2 q
              rcases hends' q with ⟨h0, -⟩ | ⟨h0, -⟩ <;>
                simp only [h0, dirSgn_true, dirSgn_false] <;>
                exact abs_lt.2 ⟨by linarith [hθ.1, hθ.2, hφ.1, hφ.2],
                  by linarith [hθ.1, hθ.2, hφ.1, hφ.2]⟩)
          rcases hends' q with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp [h0] at this <;> linarith
        have hT0 : 0 < T := lt_of_le_of_ne hT.1 fun h =>
          hgx.ne (by rw [← hTs, ← h]; exact (congrArg g hc0).symm)
        obtain ⟨θ, hθ, hder⟩ := exists_hasDerivAt_eq_slope (fun θ => g (c θ))
          (fun θ => g ((-dirSgn (out q) : ℝ) * A.velocity (i q) (par q - dirSgn (out q) * θ))) hT0
          (g.continuous.comp (continuous_iff_continuousAt.2 fun θ =>
            (hcd θ).continuousAt)).continuousOn fun θ _ => g.hasFDerivAt.comp_hasDerivAt θ (hcd θ)
        have hθI : θ ∈ Ioo 0 (b q - a q) := ⟨hθ.1, hθ.2.trans_le hT.2⟩
        refine ⟨θ, hθI, v, ?_, ?_⟩
        · refine hcross _ ?_
          rw [← Complex.ofReal_neg, hder]
          simp only [hc0]
          rw [show c T = A.curve j s from hTs, sub_zero]
          exact div_pos (sub_pos.2 hgx) hT0
        · refine hS _ (hcC θ (Ioo_subset_Icc_self hθI)) ?_ ?_ fun h => hθ.2.ne
            (hcinj (Ioo_subset_Icc_self hθI) hT (h.trans hTs.symm))
          · refine hint q _ ?_
            rw [hpt]
            split_ifs <;> constructor <;> linarith [hθI.1, hθI.2]
          · have huc : ContinuousOn (fun θ => u q (c θ)) (Icc 0 T) :=
              (hu q).comp (fun θ _ => (hcd θ).continuousAt.continuousWithinAt) fun θ h =>
                hcC θ ⟨h.1, h.2.trans hT.2⟩
            rcases huc.strictMonoOn_of_injOn_Icc' hT0.le
              ((hinj q).comp (hcinj.mono (Icc_subset_Icc_right hT.2)) fun θ h =>
                hcC θ ⟨h.1, h.2.trans hT.2⟩) with h | h
            · have h₁ := (h ⟨le_rfl, hT0.le⟩ (Ioo_subset_Icc_self hθ) hθ.1).le
              have h₂ := (h (Ioo_subset_Icc_self hθ) ⟨hT0.le, le_rfl⟩ hθ.2).le
              exact Icc_subset_uIcc ⟨by rw [← hc0]; exact h₁, by rw [← hTs]; exact h₂⟩
            · have h₁ := (h ⟨le_rfl, hT0.le⟩ (Ioo_subset_Icc_self hθ) hθ.1).le
              have h₂ := (h (Ioo_subset_Icc_self hθ) ⟨hT0.le, le_rfl⟩ hθ.2).le
              exact Icc_subset_uIcc' ⟨by rw [← hTs]; exact h₂, by rw [← hc0]; exact h₁⟩
      middle := hmiddle }
  · intro q
    rcases hends' q with ⟨h0, -, -, h3⟩ | ⟨h0, -, -, h3⟩
    · have ht : Tendsto (fun θ : ℝ => b q + θ) (𝓝[>] 0) (𝓝[>] b q) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 (b q)
          (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun θ hθ =>
            show b q < b q + θ from lt_add_of_pos_right _ hθ⟩
      simpa [h0, h3] using ht.eventually (hafter q)
    · have ht : Tendsto (fun θ : ℝ => a q - θ) (𝓝[>] 0) (𝓝[<] a q) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 0 (a q)
          (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun θ hθ =>
            show a q - θ < a q from sub_lt_self _ hθ⟩
      simpa [h0, h3, sub_eq_add_neg] using ht.eventually (hbefore q)

namespace ArcsIn

variable {A} {K : Set ℂ} {p w : Fin 4 → ℂ} {out : Fin 4 → Bool} {τ : Fin 4 → Fin 4}

/-- The ends numbered from the one after the first. -/
def rotate (h : A.ArcsIn K p w out τ) :
    A.ArcsIn K (fun q => p (q + 1)) (fun q => w (q + 1)) (fun q => out (q + 1))
      (fun q => τ (q + 1) - 1) where
  comp q := h.comp (q + 1)
  par q := h.par (q + 1)
  len q := h.len (q + 1)
  point q := h.point _
  len_pos q := h.len_pos _
  out_pair q := by simp only [sub_add_cancel]; exact h.out_pair _
  sameParam_pair q := by simp only [sub_add_cancel]; exact h.sameParam_pair _
  isSimple q := h.isSimple _
  mem_interior q := h.mem_interior _
  covers i t ht := by
    obtain ⟨q, θ, hθ, hs⟩ := h.covers i t ht
    exact ⟨q - 1, θ, by simpa using hθ, by simpa using hs⟩
  right q := h.right _
  middle q q' hq hq' := h.middle (q + 1) (q' + 1) (fun e => hq (by rw [e]; abel))
    (fun e => hq' (by rw [e]; abel))

theorem leavesAtEnds_rotate {h : A.ArcsIn K p w out τ} (hh : h.LeavesAtEnds) :
    h.rotate.LeavesAtEnds := fun q => hh (q + 1)

end ArcsIn

variable {A} {B : P'.ComplexDrawing o' k'}

/-- The second of two drawings does not leave a set where the first runs into it, when the
stretches of the first outside the set are stretches of the second. -/
theorem Follows.not_leaves {K : Set ℂ} {p w : Fin 4 → ℂ} {out out' : Fin 4 → Bool}
    {τ τ' : Fin 4 → Fin 4} (hF : A.Follows B K) (h : A.ArcsIn K p w out τ) (hh : h.LeavesAtEnds)
    (h' : B.ArcsIn K p w out' τ') (hpK : ∀ q, p q ∉ interior K) (q : Fin 4)
    (hq : out q = false) : out' q = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hh q)
  set a := h.par q
  have hδ' : (0 : ℝ) < δ := hδ
  have hstay : ∀ t ∈ Icc (a - δ / 2) a, A.curve (h.comp q) t ∉ interior K := fun t ht hint => by
    rcases ht.2.lt_or_eq with hlt | rfl
    · refine hsub (show a - t ∈ Ioo 0 δ from ⟨by linarith, by linarith [ht.1]⟩) ?_
      rw [hq]
      simpa [a] using interior_subset hint
    · exact hpK q (h.point q ▸ hint)
  obtain ⟨j, ψ, hψc, hψm, hψ⟩ := hF (h.comp q) (a - δ / 2) a (by linarith) hstay
  have haI : a ∈ Icc (a - δ / 2) a := ⟨by linarith, le_rfl⟩
  obtain ⟨he, m, hm⟩ : SameParam j (h'.comp q) (ψ a) (h'.par q) := by
    have := h'.isSimple q 0 ⟨le_rfl, (h'.len_pos q).le⟩
    rw [mul_zero, sub_zero] at this
    exact this j (ψ a) (((hψ a haI).1.trans (h.point q)).trans (h'.point q).symm)
  -- just before `a` the second drawing is on its arc, inside the set
  have hev : ∀ᶠ t in 𝓝[<] a, t ∈ Icc (a - δ / 2) a ∧ ψ t < ψ a ∧ ψ a - h'.len q < ψ t := by
    have h1 : ∀ᶠ t in 𝓝[<] a, t ∈ Ioo (a - δ / 2) a := Ioo_mem_nhdsLT (by linarith)
    have h2 : Tendsto ψ (𝓝[<] a) (𝓝 (ψ a)) :=
      (hψc a haI).mono_left (nhdsWithin_le_iff.2 (mem_of_superset h1 Ioo_subset_Icc_self))
    filter_upwards [h1, h2.eventually (lt_mem_nhds (sub_lt_self _ (h'.len_pos q)))] with t ht ht'
    exact ⟨Ioo_subset_Icc_self ht, hψm (Ioo_subset_Icc_self ht) haI ht.2, ht'⟩
  obtain ⟨t, htI, ht1, ht2⟩ := hev.exists
  have hmem := h'.mem_interior q (ψ a - ψ t) ⟨by linarith, by linarith⟩
  have hsame : SameParam (h'.comp q) j (h'.par q - dirSgn (out' q) * (ψ a - ψ t)) (ψ t) := by
    refine ⟨he.symm, -m, ?_⟩
    rw [hc, dirSgn_true]
    push_cast
    linarith
  rw [B.curve_eq_of_sameParam hsame, (hψ t htI).1] at hmem
  exact hstay t htI hmem

/-- Two drawings that follow one another outside a set with four ends run in the same direction
at them. -/
theorem Follows.out_eq {K : Set ℂ} {p w : Fin 4 → ℂ} {out out' : Fin 4 → Bool}
    {τ τ' : Fin 4 → Fin 4} (hF : A.Follows B K) (hF' : B.Follows A K)
    (h : A.ArcsIn K p w out τ) (hh : h.LeavesAtEnds) (h' : B.ArcsIn K p w out' τ')
    (hh' : h'.LeavesAtEnds) (hpK : ∀ q, p q ∉ interior K) : out' = out := by
  funext q
  cases ho : out q
  · exact hF.not_leaves h hh h' hpK q ho
  · cases ho' : out' q
    · exact absurd (hF'.not_leaves h' hh' h hpK q ho') (by simp [ho])
    · rfl

end Diagram.RawPD.ComplexDrawing

end
