/-
A band of lines with one turn.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.CrossingGerm
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# A band of lines with one turn

Where all ribbons of a band of heights are lines in an order across and one path that goes right
from an edge and back to it with one nondegenerate turn, the band is a birth or a death and has no
double point.

## Main results

* `FurtherProofs.Orbifold.height_turn`: the turn of a shown path on its ribbon.
* `FurtherProofs.Orbifold.exists_turnBandStep`: the step.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The height along a shown path. -/
theorem ShowsPath.hasDerivAt_height {F : Figure C} {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (h : ShowsPath F X d γ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t => (γ t).2.1) (deriv γ t).2.1 t ∧
      HasDerivAt (fun t => (γ t).2.2) (deriv γ t).2.2 t := by
  have hd := ((h t ht).1.differentiableAt (by simp)).hasDerivAt
  exact ⟨(hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t hd) :),
    (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t hd) :)⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The height along a shown path is monotone where its velocity has a sign. -/
theorem ShowsPath.strictMonoOn_height {F : Figure C} {X : C} {d : Bool} {γ : ℝ → ℝ × ℝ × ℝ}
    {t₀ t₁ : ℝ} (h : ShowsPath F X d γ (Icc t₀ t₁)) {e : Bool}
    (he : ∀ t ∈ Ioo t₀ t₁, 0 < outward e * (deriv γ t).2.2) :
    StrictMonoOn (fun t => outward e * (γ t).2.2) (Icc t₀ t₁) := by
  have hd : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun t => (γ t).2.2) (deriv γ t).2.2 t := fun t ht =>
    (h.hasDerivAt_height ht).2
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [((hd t (Ioo_subset_Icc_self ht)).const_mul _).deriv]
  exact he t ht

/-- **The turn of a shown path on its ribbon**: the height of the ribbon rests there and its
second derivative does not vanish. -/
theorem height_turn {γ : ℝ → ℝ × ℝ × ℝ} {t₀ : ℝ} {e : Bool} (ht : t₀ ∈ Ioo (0 : ℝ) 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ t)
    (hup : ∀ t ∈ Ico 0 t₀, 0 < outward e * (deriv γ t).2.2)
    (hdown : ∀ t ∈ Ioc t₀ 1, outward e * (deriv γ t).2.2 < 0)
    (hsec : iteratedDeriv 2 (fun t => (γ t).2.2) t₀ ≠ 0) {R : Fin D.graph.ribbons} {τ : ℝ → ℝ}
    (hτ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ τ t ∧ D.strand R (τ t) = γ t ∧
      deriv γ t = deriv τ t • deriv (D.strand R) (τ t) ∧ deriv τ t ≠ 0) :
    (deriv γ t₀).2.2 = 0 ∧ (deriv (D.strand R) (τ t₀)).2.2 = 0 ∧
      iteratedDeriv 2 (fun s => (D.strand R s).2.2) (τ t₀) ≠ 0 := by
  have hI : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hc : ContinuousAt (fun t => outward e * (deriv γ t).2.2) t₀ :=
    continuousAt_const.mul
      (((hd t₀ hI).derivWithin (m := 1) (by norm_cast)).continuousAt.snd.snd)
  have h0 : (deriv γ t₀).2.2 = 0 := by
    have h₁ : 0 ≤ outward e * (deriv γ t₀).2.2 :=
      ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₀))) (by
        filter_upwards [Ioo_mem_nhdsLT ht.1] with t h using (hup t ⟨h.1.le, h.2⟩).le)
    have h₂ : outward e * (deriv γ t₀).2.2 ≤ 0 :=
      le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₀))) (by
        filter_upwards [Ioo_mem_nhdsGT ht.2] with t h using (hdown t ⟨h.1, h.2.le⟩).le)
    exact (mul_eq_zero.1 (le_antisymm h₂ h₁)).resolve_left (by cases e <;> simp [outward])
  obtain ⟨hτc, -, hv, hne⟩ := hτ t₀ hI
  have h0' : (deriv (D.strand R) (τ t₀)).2.2 = 0 := by
    rw [hv, Prod.smul_snd, Prod.smul_snd, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hne
  refine ⟨h0, h0', fun h2 => hsec ?_⟩
  set f := fun s => (D.strand R s).2.2
  have hev : (fun t => (γ t).2.2) =ᶠ[𝓝 t₀] f ∘ τ :=
    eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun t h => by
      simp only [Function.comp_apply, f, (hτ t h).2.1]
  rw [hev.iteratedDeriv_eq 2, iteratedDeriv_comp_two
    ((D.strand_contDiff R).snd.snd.contDiffAt.of_le (by norm_cast)) (hτc.of_le (by norm_cast)), h2]
  simp [(D.hasDerivAt_strand_height R (τ t₀)).deriv, h0']

/-- **A band of lines with one turn** is a death for `h = true` and a birth otherwise, and has no
double point. -/
theorem exists_turnBandStep (hA : A.IsCentred) (hB : B.IsCentred) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ 1) (h : Bool) (hnear : (bif h then p else q) ∈ Ioo (0 : ℝ) 1)
    {l r : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ))}
    (hlr : IsRowLines D.figure (Icc p q ∩ Ioo 0 1) (l ++ r)) {X : C} {a : ℝ → ℝ × ℝ × ℝ}
    (ha : ShowsPath D.figure X h a (Icc 0 1)) {t₀ : ℝ} (ht : t₀ ∈ Ioo (0 : ℝ) 1)
    (hup : ∀ t ∈ Ico 0 t₀, 0 < outward h * (deriv a t).2.2)
    (hdown : ∀ t ∈ Ioc t₀ 1, outward h * (deriv a t).2.2 < 0)
    (hsec : iteratedDeriv 2 (fun t => (a t).2.2) t₀ ≠ 0)
    (hacross : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv a t).2.1)
    (hstart : (a 0).2.2 = bif h then p else q) (hend : (a 1).2.2 = bif h then p else q)
    (hin : (a t₀).2.2 ∈ Ioo p q)
    (hl : ∀ c ∈ l, ∀ t ∈ Icc (0 : ℝ) 1, (c.2 (a t).2.2).2.1 < (a t).2.1)
    (hr : ∀ c ∈ r, ∀ t ∈ Icc (0 : ℝ) 1, (a t).2.1 < (c.2 (a t).2.2).2.1)
    (hedge : ∀ z, z = p ∨ z = q → z ∈ Ioo (0 : ℝ) 1 → IsSteepLevel D z)
    (hann : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Icc p q → D.graph.annular i = false)
    (hopen : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Ioo p q →
      (∃ c ∈ l ++ r, D.strand i s = c.2 (D.strand i s).2.2) ∨ D.strand i s ∈ a '' Icc 0 1)
    (hcoupon : ∀ k, ∀ x ∈ unitSquare, (D.plaque k x).2.2 ∉ Icc p q) :
    (∀ W : Finset (ℝ × ℝ), (∀ x ∈ Icc p q, ∀ w ∈ W, x ∉ Icc w.1 w.2) →
      if h then IsDeathStep D W p q X (l.map Prod.fst) (r.map Prod.fst)
      else IsBirthStep D W p q X (l.map Prod.fst) (r.map Prod.fst)) ∧
    ∀ i i', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand i s).2 = (D.strand i' s').2 →
      (D.strand i s).2.2 ∈ Icc p q → (i, s) = (i', s') := by
  set near := bif h then p else q with hneardef
  have hnpq : near ∈ Icc p q := by cases h <;> simp [hneardef, hpq.le]
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ht' : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  -- the two halves
  have hm₁ : StrictMonoOn (fun t => outward h * (a t).2.2) (Icc 0 t₀) :=
    (ha.mono (Icc_subset_Icc le_rfl ht.2.le)).strictMonoOn_height
      fun t h' => hup t ⟨h'.1.le, h'.2⟩
  have hm₂ : StrictMonoOn (fun t => outward (!h) * (a t).2.2) (Icc t₀ 1) :=
    (ha.mono (Icc_subset_Icc ht.1.le le_rfl)).strictMonoOn_height fun t h' => by
      have := hdown t ⟨h'.1, h'.2.le⟩
      cases h <;> simp [outward] at this ⊢ <;> linarith
  have hheight : ∀ t ∈ Icc (0 : ℝ) 1, (a t).2.2 ∈ Icc p q ∧ (a t).2.2 ∈ Ioo (0 : ℝ) 1 := by
    intro t hti
    have hb : outward h * near ≤ outward h * (a t).2.2 ∧
        outward h * (a t).2.2 ≤ outward h * (a t₀).2.2 := by
      rcases le_total t t₀ with hle | hle
      · exact ⟨hstart ▸ hm₁.monotoneOn ⟨le_rfl, ht.1.le⟩ ⟨hti.1, hle⟩ hti.1,
          hm₁.monotoneOn ⟨hti.1, hle⟩ ⟨ht.1.le, le_rfl⟩ hle⟩
      · have k₁ := hm₂.monotoneOn ⟨le_rfl, ht.2.le⟩ ⟨hle, hti.2⟩ hle
        have k₂ := hm₂.monotoneOn ⟨hle, hti.2⟩ ⟨ht.2.le, le_rfl⟩ hti.2
        rw [hend] at k₂
        cases h <;> simp [outward] at k₁ k₂ ⊢ <;> constructor <;> linarith
    cases h <;> simp [hneardef, outward] at hb hnear ⊢ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hin.1, hin.2, hnear.1, hnear.2, hb.1, hb.2]
  have hy : StrictMonoOn (fun t => (a t).2.1) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t h' => (ha.hasDerivAt_height h').1.continuousAt.continuousWithinAt) fun t h' => by
        rw [interior_Icc] at h'
        rw [(ha.hasDerivAt_height (Ioo_subset_Icc_self h')).1.deriv]
        exact hacross t (Ioo_subset_Icc_self h')
  obtain ⟨R, -, hR⟩ := exists_pathRibbon zero_le_one ha
  have hRann : D.graph.annular R = false := by
    obtain ⟨s, hs, e⟩ := hR t₀ ht'
    exact hann R s hs (e ▸ Ioo_subset_Icc_self hin)
  obtain ⟨τ, hτ⟩ := exists_pathTimes zero_lt_one ha hRann hR
  have hτne : ∀ t ∈ Icc (0 : ℝ) 1, deriv τ t ≠ 0 := fun t h' h0 => by
    have := (hτ t h').2.2.2.2.2.1
    simp [h0] at this
  obtain ⟨h0, hrest, hnd⟩ := height_turn ht (fun t h' => (ha t h').1) hup hdown hsec
    fun t h' => ⟨(hτ t h').1, (hτ t h').2.2.1, (hτ t h').2.2.2.2.1, hτne t h'⟩
  obtain ⟨-, hc01, hct, hX, -, -, -⟩ := hτ t₀ ht'
  obtain ⟨β₁, hR₁, hl₁, hs₁, he₁, hb₁, ht₁⟩ := exists_pathBranch ht.1
    (ha.mono (Icc_subset_Icc le_rfl ht.2.le)) hRann
    (fun t h' => hR t ⟨h'.1, h'.2.trans ht.2.le⟩) (u := h) fun t h' => hup t ⟨h'.1.le, h'.2⟩
  obtain ⟨β₂, hR₂, hl₂, hs₂, he₂, hb₂, ht₂⟩ := exists_pathBranch ht.2
    (ha.mono (Icc_subset_Icc ht.1.le le_rfl)) hRann
    (fun t h' => hR t ⟨ht.1.le.trans h'.1, h'.2⟩) (u := !h) fun t h' => by
      have := hdown t ⟨h'.1, h'.2.le⟩
      cases h <;> simp [outward] at this ⊢ <;> linarith
  -- the germ
  set line : Fin l.length ⊕ Fin r.length → (C × Bool) × (ℝ → ℝ × ℝ × ℝ) :=
    Sum.elim (fun n => l[n]) fun n => r[n] with hline
  have hline' : ∀ k, line k ∈ l ++ r := by
    rintro (n | n)
    exacts [List.mem_append_left _ (List.getElem_mem n.2),
      List.mem_append_right _ (List.getElem_mem n.2)]
  choose β hβ using fun k => exists_lineBranch hpq hp hq (hlr.1 _ (hline' k)) hann
  set br : Fin l.length ⊕ Bool ⊕ Fin r.length → Branch D :=
    Sum.elim (fun n => β (Sum.inl n))
      (Sum.elim (fun t => bif t then β₂ else β₁) fun n => β (Sum.inr n)) with hbr
  have hhalf : ∀ t : Bool, (br (Sum.inr (Sum.inl t))).ribbon = R ∧
      ∀ s ∈ Icc (br (Sum.inr (Sum.inl t))).start (br (Sum.inr (Sum.inl t))).stop,
        ∃ t' ∈ (if t then Icc t₀ 1 else Icc 0 t₀), D.strand R s = a t' := by
    intro t
    cases t
    exacts [⟨hR₁, hs₁⟩, ⟨hR₂, hs₂⟩]
  have hIcc : ∀ {t : Bool} {u : ℝ}, u ∈ (if t then Icc t₀ 1 else Icc 0 t₀) → u ∈ Icc (0 : ℝ) 1 :=
    fun {t u} hu => by
      cases t <;> simp at hu <;> constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
  have hopen' : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Ioo p q →
      ∃ k, D.strand i s ∈ D.strand (br k).ribbon '' Icc (br k).start (br k).stop := by
    intro i s hs hz
    rcases hopen i s hs hz with ⟨c, hc, e⟩ | ⟨u, hu, e⟩
    · obtain ⟨k, rfl⟩ : ∃ k, line k = c := by
        rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
        exacts [⟨Sum.inl ⟨n, hn⟩, rfl⟩, ⟨Sum.inr ⟨n, hn⟩, rfl⟩]
      obtain ⟨s', hs', e'⟩ := (hβ k).exists_time _ (Ioo_subset_openUnit hp hq hz)
      rcases k with n | n
      exacts [⟨Sum.inl n, s', hs', e'.trans e.symm⟩,
        ⟨Sum.inr (Sum.inr n), s', hs', e'.trans e.symm⟩]
    · rcases le_total u t₀ with hle | hle
      · obtain ⟨s', hs', e'⟩ := he₁ u ⟨hu.1, hle⟩
        exact ⟨Sum.inr (Sum.inl false), s', hs',
          (show D.strand β₁.ribbon s' = _ by rw [hR₁]; exact e'.trans e)⟩
      · obtain ⟨s', hs', e'⟩ := he₂ u ⟨hle, hu.2⟩
        exact ⟨Sum.inr (Sum.inl true), s', hs',
          (show D.strand β₂.ribbon s' = _ by rw [hR₂]; exact e'.trans e)⟩
  have hcov := isCoveredBy_of_open br hpq hp hq hedge hann hopen'
  let G : Germ D p q (Fin l.length ⊕ Bool ⊕ Fin r.length) :=
    { branch := br
      left := []
      right := []
      covered := fun i s hs hz => by
        obtain ⟨k, hk, hk'⟩ := hcov i s hs hz
        exact ⟨br k, Or.inr ⟨k, rfl⟩, hk, hk'⟩
      through := by simp
      ordered := by simp
      left_lt := by simp
      lt_right := by simp }
  set l' : List (Fin l.length ⊕ Bool ⊕ Fin r.length) :=
    (List.finRange l.length).map Sum.inl with hl'def
  set r' : List (Fin l.length ⊕ Bool ⊕ Fin r.length) :=
    (List.finRange r.length).map fun n => Sum.inr (Sum.inr n) with hr'def
  -- lines are in their order, and the halves between them
  set pos : Fin l.length ⊕ Fin r.length → ℕ :=
    Sum.elim (fun n => n.1) (fun n => l.length + n.1) with hpos
  have hord : ∀ k k', pos k < pos k' → (β k).LeftOn (Icc p q) (β k') := fun k k' hlt => by
    refine (hβ k).leftOn hA hB (hβ k') hpq hp hq fun z hz => ?_
    have hget : ∀ k, ∃ hk : pos k < (l ++ r).length, (l ++ r)[pos k] = line k := by
      rintro (n | n)
      · exact ⟨by simp [hpos]; omega, by simp [hpos, hline]⟩
      · exact ⟨by simp [hpos], by simp [hpos, hline]⟩
    obtain ⟨hk, ek⟩ := hget k
    obtain ⟨hk', ek'⟩ := hget k'
    have := List.pairwise_iff_getElem.1 (hlr.2 z hz) _ _ hk hk' hlt
    rwa [ek, ek'] at this
  have hposinj : Function.Injective pos := by
    rintro (n | n) (n' | n') e <;> simp [hpos, Fin.ext_iff] at e ⊢ <;> omega
  have hbeside : ∀ (k : Fin l.length ⊕ Fin r.length) (t : Bool),
      ∀ s ∈ Icc (β k).start (β k).stop,
      ∀ s' ∈ Icc (br (Sum.inr (Sum.inl t))).start (br (Sum.inr (Sum.inl t))).stop,
      (D.strand (β k).ribbon s).2.2 = (D.strand R s').2.2 →
        if k.isLeft then (D.strand (β k).ribbon s).2.1 < (D.strand R s').2.1
        else (D.strand R s').2.1 < (D.strand (β k).ribbon s).2.1 := by
    intro k t s hs s' hs' e
    obtain ⟨u, hu, eu⟩ := (hhalf t).2 s' hs'
    have hu' := hIcc hu
    rw [eu] at e ⊢
    have e' : (β k).height s = (a u).2.2 := e
    rw [(hβ k).strand_eq s hs (e' ▸ (hheight u hu').2), e']
    rcases k with n | n
    exacts [hl _ (List.getElem_mem n.2) u hu', hr _ (List.getElem_mem n.2) u hu']
  refine ⟨?_, ?_⟩
  · intro W hW
    have hpn : near ∈ Ioo (0 : ℝ) 1 := hnear
    -- rows
    have hcross : ∀ t : Bool, (br (Sum.inr (Sum.inl t))).Crosses near := by
      intro t
      have hu : (if t then (1 : ℝ) else 0) ∈ (if t then Icc t₀ 1 else Icc 0 t₀) := by
        cases t <;> simp [ht.1.le, ht.2.le]
      have hb : ∃ s ∈ Icc (br (Sum.inr (Sum.inl t))).start (br (Sum.inr (Sum.inl t))).stop,
          D.strand (br (Sum.inr (Sum.inl t))).ribbon s = a (if t then 1 else 0) := by
        cases t
        · obtain ⟨s, hs, e⟩ := he₁ 0 ⟨le_rfl, ht.1.le⟩
          exact ⟨s, hs, show D.strand β₁.ribbon s = _ by rw [hR₁]; exact e⟩
        · obtain ⟨s, hs, e⟩ := he₂ 1 ⟨ht.2.le, le_rfl⟩
          exact ⟨s, hs, show D.strand β₂.ribbon s = _ by rw [hR₂]; exact e⟩
      obtain ⟨s₁, hs₁', e₁⟩ := hb
      have hh : (br (Sum.inr (Sum.inl t))).height s₁ = near := by
        show (D.strand _ s₁).2.2 = _
        rw [e₁]
        cases t <;> assumption
      refine ⟨⟨s₁, hs₁', hh⟩, fun s hs hs' => ?_⟩
      obtain rfl := (br _).injOn hs hs₁' (hs'.trans hh.symm)
      refine (br _).outward_mul_deriv_pos hs fun h00 => ?_
      have hu' := hIcc hu
      obtain ⟨hτc, hτ01, hτe, -, hτv, -, -⟩ := hτ _ hu'
      rw [(hhalf t).1] at e₁ h00
      obtain ⟨-, rfl⟩ := strand_eq_of_not_annular hRann ((br _).subset hs) hτ01
        (e₁.trans hτe.symm)
      have hv : (deriv a (if t then 1 else 0)).2.2 = 0 := by
        rw [hτv, Prod.smul_snd, Prod.smul_snd, h00, smul_zero]
      cases t
      · have := hup 0 ⟨le_rfl, ht.1⟩
        simp only [Bool.false_eq_true, if_false] at hv
        simp [hv] at this
      · have := hdown 1 ⟨ht.2, le_rfl⟩
        simp only [if_true] at hv
        simp [hv] at this
    have hordered : ∀ z ∈ Icc p q, (l' ++ r').Pairwise fun k k' =>
        (G.branch k).LeftOn {z} (G.branch k') := by
      intro z hz
      refine List.pairwise_iff_getElem.2 fun m n hm hn hmn => ?_
      have key : ∀ (m : ℕ) (hm : m < (l' ++ r').length), ∃ k : Fin l.length ⊕ Fin r.length,
          (G.branch ((l' ++ r')[m])) = β k ∧
            pos k = m := fun m hm => by
        simp only [List.length_append, hl'def, hr'def, List.length_map, List.length_finRange] at hm
        rcases lt_or_ge m l.length with h' | h'
        · exact ⟨Sum.inl ⟨m, h'⟩, by simp [G, hbr, hl'def, h'], by simp [hpos]⟩
        · exact ⟨Sum.inr ⟨m - l.length, by omega⟩,
            by simp [G, hbr, hl'def, hr'def, List.getElem_append, h'.not_gt], by simp [hpos]; omega⟩
      obtain ⟨k, hk, ek⟩ := key m hm
      obtain ⟨k', hk', ek'⟩ := key n hn
      rw [hk, hk']
      exact (hord k k' (by omega)).mono (singleton_subset_iff.2 hz)
    have hlmem : ∀ x ∈ l', ∃ n, x = Sum.inl n := by simp [hl'def]
    have hrmem : ∀ x ∈ r', ∃ n, x = Sum.inr (Sum.inr n) := by simp [hr'def]
    have hrowFar : G.IsRow (bif h then q else p) (l' ++ r') := by
      have hfar : (bif h then q else p) ∈ Icc p q := by cases h <;> simp [hpq.le]
      refine ⟨hfar, fun k hk => ?_, fun k hk hm => ?_, hordered _ hfar⟩
      · rcases List.mem_append.1 hk with hk | hk
        · obtain ⟨n, rfl⟩ := hlmem k hk
          exact (hβ (Sum.inl n)).crosses hfar
        · obtain ⟨n, rfl⟩ := hrmem k hk
          exact (hβ (Sum.inr n)).crosses hfar
      · rcases k with n | t | n
        · exact hk (List.mem_append_left _ (by simp [hl'def]))
        · cases h <;> cases t <;> simp at hb₁ hb₂ ht₁ ht₂ hstart hend hneardef hm <;>
            simp [G, hbr] at hm <;>
            rw [hneardef] at hstart hend <;>
            linarith [hm.1, hm.2, hin.1, hin.2, hb₁, hb₂, ht₁, ht₂, hstart, hend, hpq]
        · exact hk (List.mem_append_right _ (by simp [hr'def]))
    have hrowNear : G.IsRow near
        (l' ++ ([Sum.inr (Sum.inl false), Sum.inr (Sum.inl true)] ++ r')) := by
      refine ⟨hnpq, fun k hk => ?_, fun k hk => absurd ?_ hk, ?_⟩
      · rcases k with n | t | n
        exacts [(hβ (Sum.inl n)).crosses hnpq, hcross t, (hβ (Sum.inr n)).crosses hnpq]
      · rcases k with n | t | n
        · simp [hl'def]
        · cases t <;> simp
        · simp [hr'def]
      have hside : ∀ (k : Fin l.length ⊕ Fin r.length) (t : Bool),
          if k.isLeft then (β k).LeftOn {near} (br (Sum.inr (Sum.inl t)))
          else (br (Sum.inr (Sum.inl t))).LeftOn {near} (β k) := fun k t => by
        rcases k with n | n
        · intro s hs s' hs' hz e
          have := hbeside (Sum.inl n) t s hs s' hs' (by rw [← (hhalf t).1]; exact e.symm)
          rw [(hhalf t).1]
          exact this
        · intro s' hs' s hs hz e
          have := hbeside (Sum.inr n) t s hs s' hs' (by rw [← (hhalf t).1]; exact e)
          rw [(hhalf t).1]
          exact this
      have hhalves : (br (Sum.inr (Sum.inl false))).LeftOn {near}
          (br (Sum.inr (Sum.inl true))) := by
        intro s hs s' hs' hz e
        obtain ⟨u, hu, eu⟩ := (hhalf false).2 s hs
        obtain ⟨u', hu', eu'⟩ := (hhalf true).2 s' hs'
        rw [mem_singleton_iff] at hz
        simp only [Branch.height, (hhalf false).1, (hhalf true).1] at hz e ⊢
        rw [eu] at hz e ⊢
        rw [eu'] at e ⊢
        obtain rfl : u = 0 := hm₁.injOn hu ⟨le_rfl, ht.1.le⟩
          (show outward h * (a u).2.2 = outward h * (a 0).2.2 by rw [hz, hstart])
        obtain rfl : u' = 1 := hm₂.injOn hu' ⟨ht.2.le, le_rfl⟩
          (show outward (!h) * (a u').2.2 = outward (!h) * (a 1).2.2 by rw [e, hend, hstart])
        exact hy h0m h1m zero_lt_one
      have hbase := hordered near hnpq
      rw [List.pairwise_append] at hbase ⊢
      refine ⟨hbase.1, ?_, fun x hx y hy' => ?_⟩
      · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons]
        refine ⟨fun y hy' => ?_, fun y hy' => ?_, hbase.2.1⟩
        · rcases hy' with rfl | hy'
          · exact hhalves
          · obtain ⟨n, rfl⟩ := hrmem y hy'
            exact hside (Sum.inr n) false
        · obtain ⟨n, rfl⟩ := hrmem y hy'
          exact hside (Sum.inr n) true
      · simp only [List.cons_append, List.nil_append, List.mem_cons] at hy'
        obtain ⟨n, rfl⟩ := hlmem x hx
        rcases hy' with rfl | rfl | hy'
        exacts [hside (Sum.inl n) false, hside (Sum.inl n) true, hbase.2.2 _ hx y hy']
    have hcm : ∀ t : Bool,
        τ t₀ ∈ Icc (br (Sum.inr (Sum.inl t))).start (br (Sum.inr (Sum.inl t))).stop := fun t => by
      cases t
      · obtain ⟨s, hs, e⟩ := he₁ t₀ ⟨ht.1.le, le_rfl⟩
        rwa [← (strand_eq_of_not_annular hRann (β₁.subset hs) hc01 (e.trans hct.symm)).2]
      · obtain ⟨s, hs, e⟩ := he₂ t₀ ⟨le_rfl, ht.2.le⟩
        rwa [← (strand_eq_of_not_annular hRann (β₂.subset hs) hc01 (e.trans hct.symm)).2]
    have hJ : ∀ z z', Icc z z' ⊆ Icc p q → (a t₀).2.2 ∈ Ioo z z' →
        G.Joins z z' (Sum.inr (Sum.inl false)) (Sum.inr (Sum.inl true)) (τ t₀) := fun z z' hz hz' =>
      ⟨(hhalf false).1.trans (hhalf true).1.symm, hcm false, hcm true,
        by show (D.strand _ _).2.2 ∈ _; rw [(hhalf false).1, hct]; exact hz',
        by show iteratedDeriv 2 (fun s => (D.strand _ s).2.2) _ ≠ 0
           rw [(hhalf false).1]; exact hnd,
        fun k s hs _ hz0 => by
          have hsm : s ∈ Icc (br k).start (br k).stop := by
            rcases hs with rfl | rfl
            exacts [left_mem_Icc.2 (br k).start_lt_stop.le, right_mem_Icc.2 (br k).start_lt_stop.le]
          rcases k with n | t | n
          · exact absurd hz0 ((hβ (Sum.inl n)).steep s hsm)
          · obtain ⟨u, hu, eu⟩ := (hhalf t).2 s hsm
            have hu' := hIcc hu
            refine ⟨(hhalf t).1.trans (hhalf false).1.symm, ?_⟩
            obtain ⟨-, hu01, hue, -, huv, -, -⟩ := hτ u hu'
            obtain rfl := (strand_eq_of_not_annular hRann ((br _).subset hsm) hu01
              (eu.trans hue.symm)).2
            have hv : (deriv a u).2.2 = 0 := by
              rw [huv, Prod.smul_snd, Prod.smul_snd]
              rw [show (G.branch _).ribbon = R from (hhalf t).1] at hz0
              rw [hz0, smul_zero]
            rcases lt_trichotomy u t₀ with hlt | rfl | hlt
            · have := hup u ⟨hu'.1, hlt⟩
              simp [hv] at this
            · rfl
            · have := hdown u ⟨hlt, hu'.2⟩
              simp [hv] at this
          · exact absurd hz0 ((hβ (Sum.inr n)).steep s hsm)⟩
    have hspan : ∀ k, (G.branch k).bottom < q ∧ p < (G.branch k).top := by
      rintro (n | t | n)
      · exact (hβ (Sum.inl n)).bottom.symm ▸ (hβ (Sum.inl n)).top.symm ▸ ⟨hpq, hpq⟩
      · cases h <;> cases t <;> simp [G, hbr, hneardef] at hstart hend hb₁ hb₂ ht₁ ht₂ ⊢ <;>
          constructor <;> linarith [hin.1, hin.2, hb₁, ht₁, hb₂, ht₂]
      · exact (hβ (Sum.inr n)).bottom.symm ▸ (hβ (Sum.inr n)).top.symm ▸ ⟨hpq, hpq⟩
    have hlw : G.leftWord ++ l'.map G.letter = l.map Prod.fst := by
      simp [Germ.leftWord, G, hl'def, Germ.letter, hbr, Function.comp_def,
        fun n => (hβ (Sum.inl n)).letter, hline]
      exact map_finRange_getElem l Prod.fst
    have hrw : r'.map G.letter ++ G.rightWord = r.map Prod.fst := by
      simp [Germ.rightWord, G, hr'def, Germ.letter, hbr, Function.comp_def,
        fun n => (hβ (Sum.inr n)).letter, hline]
      exact map_finRange_getElem r Prod.fst
    have hi : G.letter (Sum.inr (Sum.inl false)) = (X, true) := by
      show β₁.letter = _
      rw [hl₁]
      cases h <;> rfl
    have hj : G.letter (Sum.inr (Sum.inl true)) = (X, false) := by
      show β₂.letter = _
      rw [hl₂]
      cases h <;> rfl
    have hrest' :
        (deriv (D.strand (G.branch (Sum.inr (Sum.inl false))).ribbon) (τ t₀)).2.2 = 0 := by
      rw [show (G.branch (Sum.inr (Sum.inl false))).ribbon = R from (hhalf false).1]
      exact hrest
    cases h
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨_, G, l', r', _, _, τ t₀, hrowFar, hrowNear, hJ p q subset_rfl hin, hrest', hspan,
        hW, hcoupon, hlw, hrw, hi, hj⟩
    · simp only [if_true]
      exact ⟨_, G, l', r', _, _, τ t₀, hrowNear, hrowFar, hJ p q subset_rfl hin, hrest', hspan,
        hW, hcoupon, hlw, hrw, hi, hj⟩
  · intro i i' s hs s' hs' e hz
    obtain ⟨k, hk, hks⟩ := hcov i s hs hz
    obtain ⟨k', hk', hks'⟩ := hcov i' s' hs' (by rwa [← e])
    subst hk hk'
    by_cases hkk : k = k'
    · subst hkk
      rw [(br k).injOn hks hks' (congrArg Prod.snd e)]
    by_contra hne
    have hline2 : ∀ k k' : Fin l.length ⊕ Fin r.length, k ≠ k' →
        ∀ u ∈ Icc (β k).start (β k).stop, ∀ u' ∈ Icc (β k').start (β k').stop,
          (β k).height u ∈ Icc p q →
          (D.strand (β k).ribbon u).2 = (D.strand (β k').ribbon u').2 → False := by
      intro k k' hne' u hu u' hu' hzu e'
      rcases (hposinj.ne hne').lt_or_gt.imp (hord k k') (hord k' k) with hl | hl
      · exact (hl u hu u' hu' hzu (congrArg Prod.snd e').symm).ne (congrArg Prod.fst e')
      · have h2 : (β k').height u' = (β k).height u := (congrArg Prod.snd e').symm
        exact (hl u' hu' u hu (h2 ▸ hzu) h2.symm).ne (congrArg Prod.fst e').symm
    have hside2 : ∀ (k : Fin l.length ⊕ Fin r.length) (t : Bool),
        ∀ u ∈ Icc (β k).start (β k).stop,
        ∀ u' ∈ Icc (br (Sum.inr (Sum.inl t))).start (br (Sum.inr (Sum.inl t))).stop,
          (D.strand (β k).ribbon u).2 = (D.strand (br (Sum.inr (Sum.inl t))).ribbon u').2 →
            False := by
      intro k t u hu u' hu' e'
      rw [(hhalf t).1] at e'
      have := hbeside k t u hu u' hu' (congrArg Prod.snd e')
      rcases k with n | n
      · exact ne_of_lt this (congrArg Prod.fst e')
      · exact ne_of_gt this (congrArg Prod.fst e')
    rcases k with n | t | n <;> rcases k' with n' | t' | n'
    · exact hline2 (Sum.inl n) (Sum.inl n') (by simpa using hkk) s hks s' hks' hz e
    · exact hside2 (Sum.inl n) t' s hks s' hks' e
    · exact hline2 (Sum.inl n) (Sum.inr n') (by simp) s hks s' hks' hz e
    · exact hside2 (Sum.inl n') t s' hks' s hks e.symm
    · obtain ⟨u, hu, eu⟩ := (hhalf t).2 s hks
      obtain ⟨u', hu', eu'⟩ := (hhalf t').2 s' hks'
      rw [(hhalf t).1, (hhalf t').1, eu, eu'] at e
      obtain rfl := hy.injOn (hIcc hu) (hIcc hu') (congrArg Prod.fst e)
      obtain ⟨h₁, h₂⟩ := strand_eq_of_not_annular hRann ((br _).subset hks') ((br _).subset hks)
        (eu'.trans eu.symm)
      exact hne (Prod.ext ((hhalf t).1.trans (hhalf t').1.symm) h₂.symm)
    · exact hside2 (Sum.inr n') t s' hks' s hks e.symm
    · exact hline2 (Sum.inr n) (Sum.inl n') (by simp) s hks s' hks' hz e
    · exact hside2 (Sum.inr n) t' s hks s' hks' e
    · exact hline2 (Sum.inr n) (Sum.inr n') (by simpa using hkk) s hks s' hks' hz e

end FurtherProofs.Orbifold

end
