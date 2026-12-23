/-
Every string link in a thickened surface can be carried into vertical position.
-/
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.CurveBack
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.Heights
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.VerticalPosition

/-!
# Straightening string links

An ambient isotopy of the thickened surface `S × [0, 1]` that preserves the levels `S × {z}` is a
family of diffeomorphisms `A (s, z, ·)` of `S` that depends on the time `s` and the level `z`.  Near
its lower end, the `i`-th arc of a string link passes the level `z` at a point `σ i z` of `S`.  The
diffeomorphisms carry this point back to `x i` for small `z`, and the arc becomes vertical there.
The same is done near the upper ends.

## Main results

* `ComparisonTheorems.StringLinkMonoid.exists_isLevelIsotopy_finset`: finitely many curves `σ i` are made
  constant near finitely many levels.
* `ComparisonTheorems.StringLinkMonoid.exists_equivalent_toStringLink`: every string link over interior
  points is equivalent to the link of a string link in vertical position.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.StringLinkMonoid

open Clasper

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-! ### Isotopies at every level -/

variable (I) in
/-- The maps `A (s, z, ·)` are diffeomorphisms of `S`, with the inverses `A' (s, z, ·)`, that depend
smoothly on a time `s` and a level `z`, and they are the identity at the time `0`. -/
structure IsLevelIsotopy (A A' : ℝ × ℝ × S → S) : Prop where
  /-- The diffeomorphisms depend smoothly on the time and the level. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I ∞ A
  /-- So do their inverses. -/
  contMDiff_inverse : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I ∞ A'
  /-- The maps `A' (s, z, ·)` are left inverses. -/
  left_inv : ∀ s z y, A' (s, z, A (s, z, y)) = y
  /-- The maps `A' (s, z, ·)` are right inverses. -/
  right_inv : ∀ s z y, A (s, z, A' (s, z, y)) = y
  /-- At the time `0` nothing is moved. -/
  zero : ∀ z y, A (0, z, y) = y

namespace IsLevelIsotopy

variable {A A' B B' : ℝ × ℝ × S → S}

/-- Two isotopies at every level can be composed. -/
theorem comp (hA : IsLevelIsotopy I A A') (hB : IsLevelIsotopy I B B') :
    IsLevelIsotopy I (fun p => B (p.1, p.2.1, A p)) fun p => A' (p.1, p.2.1, B' p) where
  contMDiff := hB.contMDiff.comp
    (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk hA.contMDiff))
  contMDiff_inverse := hA.contMDiff_inverse.comp
    (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk hB.contMDiff_inverse))
  left_inv s z y := by simp only [hB.left_inv, hA.left_inv]
  right_inv s z y := by simp only [hB.right_inv, hA.right_inv]
  zero z y := by simp only [hB.zero, hA.zero]

/-- The levels of an isotopy can be renamed. -/
theorem comp_level (hA : IsLevelIsotopy I A A') {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsLevelIsotopy I (fun p => A (p.1, g p.2.1, p.2.2)) fun p => A' (p.1, g p.2.1, p.2.2) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) ∞
      fun p : ℝ × ℝ × S => (p.1, g p.2.1, p.2.2) :=
    contMDiff_fst.prodMk ((hg.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  exact ⟨hA.contMDiff.comp h, hA.contMDiff_inverse.comp h, fun _ _ _ => hA.left_inv _ _ _,
    fun _ _ _ => hA.right_inv _ _ _, fun _ _ => hA.zero _ _⟩

/-- An isotopy at every level is an isotopy of the thickened manifold that preserves the levels. -/
theorem exists_diffeomorph (hA : IsLevelIsotopy I A A') :
    ∃ ψ : ℝ → (S × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), I.prod (𝓡∂ 1)⟯ (S × unitInterval),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) (I.prod (𝓡∂ 1)) ∞
        (fun p : ℝ × S × unitInterval => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl _ _ _ ∧ ∀ s q, ψ s q = (A (s, q.2, q.1), q.2) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) ∞
      fun p : ℝ × S × unitInterval => (p.1, (p.2.2 : ℝ), p.2.1) :=
    contMDiff_fst.prodMk ((contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)).prodMk
      (contMDiff_fst.comp contMDiff_snd))
  have h1 := (hA.contMDiff.comp h).prodMk (contMDiff_snd.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ))
    (J := I.prod (𝓡∂ 1)) (M := ℝ) (N := S × unitInterval)))
  have h2 := (hA.contMDiff_inverse.comp h).prodMk (contMDiff_snd.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ))
    (J := I.prod (𝓡∂ 1)) (M := ℝ) (N := S × unitInterval)))
  exact ⟨fun s =>
    { toFun q := (A (s, q.2, q.1), q.2)
      invFun q := (A' (s, q.2, q.1), q.2)
      left_inv q := by simp only [hA.left_inv]
      right_inv q := by simp only [hA.right_inv]
      contMDiff_toFun := h1.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := h2.comp (contMDiff_const.prodMk contMDiff_id) },
    h1, Diffeomorph.ext fun q => congrArg (·, q.2) (hA.zero _ _), fun _ _ => rfl⟩

end IsLevelIsotopy

/-- Let finitely many curves be at different interior points of `S` at the level `l`.  An isotopy
that moves nothing at the level `l` and at the levels far from it makes these curves constant near
the level `l`. -/
theorem exists_isLevelIsotopy [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    {σ : Fin n → ℝ → S} {a b l : ℝ} (hab : a < b) (hl : l ∈ Icc a b)
    (hσ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (σ i) (Icc a b)) (hint : ∀ i, σ i l ∈ I.interior S)
    (hinj : Function.Injective fun i => σ i l) {r : ℝ} (hr : 0 < r) :
    ∃ A A' : ℝ × ℝ × S → S, IsLevelIsotopy I A A' ∧
      (∀ s z y, z = l ∨ r ≤ |z - l| → A (s, z, y) = y) ∧
      ∀ᶠ z in 𝓝[Icc a b] l, ∀ i, A (1, z, σ i z) = σ i l := by
  have hT : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => l + t :=
    (contDiff_const.add contDiff_id).contMDiff
  obtain ⟨F, F', hF, hF', hinv, hF0, hFσ⟩ := exists_back (σ := fun i t => σ i (l + t))
    (sub_lt_sub_right hab l) ⟨sub_nonpos.2 hl.1, sub_nonneg.2 hl.2⟩
    (fun i => (hσ i).comp hT.contMDiffOn fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (by simpa using hint) (by simpa using hinj)
  let β : ContDiffBump l := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let c : ℝ × ℝ × S → ℝ := fun p => Real.smoothTransition p.1 * (β p.2.1 * (p.2.1 - l))
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞ c :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
      ((β.contDiff.mul (contDiff_id.sub contDiff_const)).contMDiff.comp
        (contMDiff_fst.comp contMDiff_snd))
  refine ⟨fun p => F (c p, p.2.2), fun p => F' (c p, p.2.2),
    ⟨hF.comp (hc.prodMk (contMDiff_snd.comp contMDiff_snd)),
      hF'.comp (hc.prodMk (contMDiff_snd.comp contMDiff_snd)), fun _ _ _ => (hinv _ _).1,
      fun _ _ _ => (hinv _ _).2, fun z y => by simp [c, hF0]⟩, fun s z y h => ?_, ?_⟩
  · have h0 : β z * (z - l) = 0 := by
      rcases h with rfl | h
      · rw [sub_self, mul_zero]
      · rw [β.zero_of_le_dist h, zero_mul]
    simp only [c, h0, mul_zero, hF0]
  · have h1 : Tendsto (fun z => z - l) (𝓝[Icc a b] l) (𝓝[Icc (a - l) (b - l)] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto' l 0
        (sub_self l)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact ⟨sub_le_sub_right hz.1 l, sub_le_sub_right hz.2 l⟩⟩
    filter_upwards [h1.eventually hFσ, mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds l (half_pos hr))] with z hz hz' i
    have h2 := hz i
    rw [add_sub_cancel, add_zero] at h2
    simp only [c, Real.smoothTransition.one, β.one_of_mem_closedBall hz', one_mul, h2]

/-- Let finitely many curves be at different interior points of `S` at each of finitely many levels.
An isotopy that moves nothing at these levels makes the curves constant near all of them. -/
theorem exists_isLevelIsotopy_finset [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    {σ : Fin n → ℝ → S} {a b : ℝ} (hab : a < b)
    (hσ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (σ i) (Icc a b)) {L : Finset ℝ} (hL : ↑L ⊆ Icc a b)
    (hint : ∀ l ∈ L, ∀ i, σ i l ∈ I.interior S)
    (hinj : ∀ l ∈ L, Function.Injective fun i => σ i l) :
    ∃ A A' : ℝ × ℝ × S → S, IsLevelIsotopy I A A' ∧ (∀ l ∈ L, ∀ s y, A (s, l, y) = y) ∧
      ∀ l ∈ L, ∀ᶠ z in 𝓝[Icc a b] l, ∀ i, A (1, z, σ i z) = σ i l := by
  classical
  obtain ⟨r, hrL, hr⟩ : ∃ r : ℝ, (∀ p ∈ L.offDiag, r < |p.1 - p.2|) ∧ 0 < r :=
    ((L.offDiag.eventually_all.2 fun p hp => nhdsWithin_le_nhds (Iio_mem_nhds
      (abs_pos.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2)))).and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
  have key : ∀ M ⊆ L, ∃ A A' : ℝ × ℝ × S → S, IsLevelIsotopy I A A' ∧
      (∀ l ∈ L, ∀ s y, A (s, l, y) = y) ∧
      (∀ l ∈ L, l ∉ M → ∀ᶠ z in 𝓝 l, ∀ s y, A (s, z, y) = y) ∧
      ∀ l ∈ M, ∀ᶠ z in 𝓝[Icc a b] l, ∀ i, A (1, z, σ i z) = σ i l := by
    intro M
    induction M using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨fun p => p.2.2, fun p => p.2.2, ⟨contMDiff_snd.comp contMDiff_snd,
        contMDiff_snd.comp contMDiff_snd, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩,
        fun _ _ _ _ => rfl, fun _ _ _ => .of_forall fun _ _ _ => rfl,
        fun l hl => absurd hl (Finset.notMem_empty l)⟩
    | insert l₀ M hl₀ ih =>
      intro hM
      obtain ⟨hl₀L, hML⟩ := Finset.insert_subset_iff.1 hM
      obtain ⟨A, A', hA, hAL, hAM, hAσ⟩ := ih hML
      obtain ⟨B, B', hB, hBf, hBσ⟩ :=
        exists_isLevelIsotopy hab (hL hl₀L) hσ (hint l₀ hl₀L) (hinj l₀ hl₀L) hr
      have hBn : ∀ l ∈ L, l ≠ l₀ → ∀ᶠ z in 𝓝 l, ∀ s y, B (s, z, y) = y := fun l hl hne => by
        filter_upwards [(continuous_id.sub continuous_const).abs.continuousAt.eventually
          (lt_mem_nhds (hrL (l, l₀) (Finset.mem_offDiag.2 ⟨hl, hl₀L, hne⟩)))] with z hz s y
        exact hBf s z y (.inr (le_of_lt hz))
      refine ⟨_, _, hA.comp hB, fun l hl s y => ?_, fun l hl hlM => ?_, fun l hl => ?_⟩
      · rcases eq_or_ne l l₀ with rfl | hne
        · simp only [hAL l hl, hBf s l _ (.inl rfl)]
        · simp only [hAL l hl, (hBn l hl hne).self_of_nhds]
      · rw [Finset.mem_insert, not_or] at hlM
        filter_upwards [hAM l hl hlM.2, hBn l hl hlM.1] with z hz hz' s y
        simp only [hz, hz']
      · rcases Finset.mem_insert.1 hl with rfl | hl
        · filter_upwards [(hAM l hl₀L hl₀).filter_mono nhdsWithin_le_nhds, hBσ] with z hz hz' i
          simp only [hz, hz']
        · filter_upwards [hAσ l hl, (hBn l (hML hl) fun h => hl₀ (h ▸ hl)).filter_mono
            nhdsWithin_le_nhds] with z hz hz' i
          simp only [hz, hz']
  obtain ⟨A, A', hA, hAL, -, hAσ⟩ := key L subset_rfl
  exact ⟨A, A', hA, hAL, hAσ⟩

/-! ### Straightening -/

variable {x : Fin n ↪ I.interior S} [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]

/-- An isotopy that preserves the levels, fixes the end points of a string link and makes its arcs
vertical near both ends carries it onto the link of a string link in vertical position. -/
theorem exists_toStringLink_arc_eq (γ : StringLink I fun i => (x i : S)) {A A' : ℝ × ℝ × S → S}
    (hA : IsLevelIsotopy I A A') (hfix : ∀ s i, A (s, 0, x i) = x i ∧ A (s, 1, x i) = x i)
    {φ : Fin n → unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval} (hφ : ∀ i, φ i 0 = 0)
    (hv : ∀ i e, e = 0 ∨ e = 1 → ∀ᶠ t in 𝓝 e,
      (γ.arc i (φ i t)).2 = t ∧ A (1, t, (γ.arc i (φ i t)).1) = x i) :
    ∃ v : VerticalStringLink I x, γ.Equivalent v.toStringLink ∧ ∀ i t,
      v.toStringLink.arc i t =
        (A (1, (γ.arc i (φ i t)).2, (γ.arc i (φ i t)).1), (γ.arc i (φ i t)).2) := by
  obtain ⟨ψ, hψ, hψ0, hψA⟩ := hA.exists_diffeomorph
  have hfix' : ∀ s (e : Fin n × Bool), ψ s ((x e.1 : S), if e.2 then 1 else 0) =
      ((x e.1 : S), if e.2 then 1 else 0) := by
    rintro s ⟨i, b⟩
    cases b
    · simp [hψA, (hfix s i).1]
    · simp [hψA, (hfix s i).2]
  choose g hg hgφ using fun i => Published3.ProperLink.IsParamChange.exists_eq_of_diffeomorph (hφ i)
  let γ' : StringLink I fun i => (x i : S) :=
    Published3.ProperLink.moved γ (ψ 1) (hfix' 1) hg γ.toLink fun j => j.elim0
  have hγ' : ∀ i t, γ'.arc i t = ψ 1 (γ.arc i (φ i t)) := fun i t =>
    congrArg (fun s => ψ 1 (γ.arc i s)) (Subtype.ext (hgφ i t))
  have hend : ∀ e, e = 0 ∨ e = 1 → ∀ᶠ t in 𝓝 e, ∀ i, γ'.arc i t = ((x i : S), t) := by
    intro e he
    filter_upwards [eventually_all.2 fun i => hv i e he] with t ht i
    rw [hγ', hψA, (ht i).1, (ht i).2]
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.eventually_nhds_iff.1 (hend 0 (.inl rfl))
  obtain ⟨ε₁, hε₁, ht⟩ := Metric.eventually_nhds_iff.1 (hend 1 (.inr rfl))
  obtain ⟨v, hv, -⟩ := existsUnique_toStringLink_eq γ' (half_pos (lt_min hε₀ hε₁)) fun i t h => by
    rcases h with h | h
    · refine hb ?_ i
      rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
      linarith [min_le_left ε₀ ε₁]
    · refine ht ?_ i
      rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_one, abs_sub_comm,
        abs_of_nonneg (by linarith [t.2.2])]
      linarith [min_le_right ε₀ ε₁]
  rw [← hv] at hγ'
  exact ⟨v, ⟨ψ, hψ, hψ0, hfix', fun i => ⟨φ i, hφ i, hγ' i⟩, fun j => j.elim0⟩, fun i t =>
    (hγ' i t).trans (hψA _ _)⟩

/-- **Straightening.**  Every string link is equivalent to the link of one in vertical position. -/
theorem exists_equivalent_toStringLink (γ : StringLink I fun i => (x i : S)) :
    ∃ v : VerticalStringLink I x, γ.Equivalent v.toStringLink := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_diffeomorph_height γ
  let σ : Fin n → ℝ → S := fun i z => (γ.arc i (φ i (projIcc 0 1 zero_le_one z))).1
  have hσs : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (σ i) (Icc 0 1) := fun i =>
    (contMDiff_fst.comp ((γ.arc_contMDiff i).comp (φ i).contMDiff)).comp_contMDiffOn
      contMDiffOn_projIcc
  have hσ : ∀ i (t : unitInterval), σ i t = (γ.arc i (φ i t)).1 := fun i t =>
    congrArg (fun t => (γ.arc i (φ i t)).1) (projIcc_val zero_le_one t)
  have hσx : ∀ l ∈ ({0, 1} : Finset ℝ), ∀ i, σ i l = x i := by
    intro l hl i
    rcases Finset.mem_insert.1 hl with rfl | hl
    · rw [← Icc.coe_zero, hσ, hφ0, γ.arc_zero]
    · obtain rfl := Finset.mem_singleton.1 hl
      rw [← Icc.coe_one, hσ, diffeomorph_Icc_apply_one (hφ0 i), γ.arc_one]
  have hx : Function.Injective fun i => (x i : S) := Subtype.val_injective.comp x.injective
  obtain ⟨A, A', hA, hAL, hAσ⟩ := exists_isLevelIsotopy_finset zero_lt_one hσs (L := {0, 1})
    (by simp [Set.insert_subset_iff]) (fun l hl i => by rw [hσx l hl]; exact (x i).2)
    fun l hl => by simpa only [hσx l hl] using hx
  obtain ⟨v, hv, -⟩ := exists_toStringLink_arc_eq γ hA
    (fun s i => ⟨hAL 0 (by simp) s _, hAL 1 (by simp) s _⟩) hφ0 fun i e he => by
      have h1 : (e : ℝ) ∈ ({0, 1} : Finset ℝ) := by
        rcases he with rfl | rfl <;> simp
      have h2 : Tendsto Subtype.val (𝓝 e) (𝓝[Icc (0 : ℝ) 1] e) := tendsto_nhdsWithin_iff.2
        ⟨continuous_subtype_val.continuousAt, .of_forall Subtype.property⟩
      filter_upwards [hφ i e he, h2.eventually (hAσ e h1)] with t ht ht'
      exact ⟨ht, by rw [← hσ, ht', hσx e h1]⟩
  exact ⟨v, hv⟩

end ComparisonTheorems.StringLinkMonoid
