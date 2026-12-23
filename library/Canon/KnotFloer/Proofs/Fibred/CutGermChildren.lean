/-
The germ of the rounded cuts from the germs of the children.
-/
import Canon.KnotFloer.Proofs.Fibred.CutLevelFlows
import Canon.KnotFloer.Proofs.Fibred.SlabSlide
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children

/-!
# The germ of the rounded cuts

The open children of one width and the piece less the sheet have the same paths, as the levels
below the width are regular.  So if the germ of `R₋` of each child is an equivalence into the open
child, the germ of the rounded cuts is one into the piece less the sheet, and with it the bottom
of each slab.

## Main results

* `FarFloer.FibredDetection.isGroupoidEquiv_levelSup`
* `FarFloer.FibredDetection.exists_isGroupoidEquiv_levelGerm`
* `FarFloer.FibredDetection.exists_isGroupoidEquiv_cutGerm`
* `FarFloer.FibredDetection.eventually_isGroupoidEquiv_slabBottom`
-/

noncomputable section

open Set Filter Topology Function unitInterval Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- The open subsets of a finite family may be enlarged one by one. -/
theorem IsGroupoidEquiv.union_family {X : Type*} [TopologicalSpace X] {A : Set X} {m : ℕ}
    {B : Fin m → Set X} (hA : IsOpen A) (hB : ∀ i, IsOpen (B i))
    (hd : Pairwise (Disjoint on B)) (h : ∀ i, IsGroupoidEquiv (A ∩ B i) (B i)) :
    IsGroupoidEquiv A (A ∪ ⋃ i, B i) := by
  let Y : ℕ → Set X := fun k => A ∪ ⋃ (i : Fin m) (_ : i.1 < k), B i
  have hopen : ∀ k, IsOpen (Y k) := fun k => hA.union (isOpen_iUnion fun i => isOpen_iUnion
    fun _ => hB i)
  have hY : Monotone Y := fun k l hkl => union_subset_union_right _
    (iUnion_mono fun i => iUnion_subset fun hi =>
      subset_iUnion (fun _ : i.1 < l => B i) (hi.trans_le hkl))
  have heq : (⋃ k, Y k) = A ∪ ⋃ i, B i := by
    refine subset_antisymm (iUnion_subset fun k => union_subset_union_right _
      (iUnion_mono fun i => iUnion_subset fun _ => subset_rfl)) ?_
    refine union_subset (fun x hx => mem_iUnion.2 ⟨0, Or.inl hx⟩) (iUnion_subset fun i x hx => ?_)
    exact mem_iUnion.2 ⟨m, Or.inr (mem_iUnion₂.2 ⟨i, i.2, hx⟩)⟩
  rw [← heq]
  refine IsGroupoidEquiv.iUnion hY hopen ?_ fun k => ?_
  · rw [show Y 0 = A by simp [Y]]
    exact .refl A
  by_cases hk : k < m
  swap
  · rw [show Y (k + 1) = Y k from congrArg (A ∪ ·) (iUnion_congr fun i =>
      Set.ext fun x => by simp [show i.1 < k + 1 ↔ i.1 < k by omega])]
    exact .refl _
  have hsucc : Y (k + 1) = Y k ∪ B ⟨k, hk⟩ := by
    ext x
    simp only [Y, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro (hx | ⟨i, hi, hx⟩)
      · exact Or.inl (Or.inl hx)
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with h' | h'
      · obtain rfl : i = ⟨k, hk⟩ := Fin.ext h'
        exact Or.inr hx
      · exact Or.inl (Or.inr ⟨i, h', hx⟩)
    · rintro ((hx | ⟨i, hi, hx⟩) | hx)
      · exact Or.inl hx
      · exact Or.inr ⟨i, hi.trans (Nat.lt_succ_self k), hx⟩
      · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hx⟩
  rw [hsucc]
  refine IsGroupoidEquiv.union (hopen k) (hB _) ?_
  have hcap : Y k ∩ B ⟨k, hk⟩ = A ∩ B ⟨k, hk⟩ := by
    refine subset_antisymm (fun x hx => ⟨hx.1.elim id fun h' => ?_, hx.2⟩)
      (inter_subset_inter_left _ subset_union_left)
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h'
    exact absurd hx.2 (disjoint_left.1 (hd (show i ≠ ⟨k, hk⟩ from fun he =>
      absurd hi (by simp [he]))) hxi)
  rw [hcap]
  exact h _

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- The open cut of an admissible width is an equivalence into the piece less the sheet. -/
theorem isGroupoidEquiv_levelSup (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε) :
    IsGroupoidEquiv {x | ε < cutGauge φ x * P.height x} (cutInterior P φ) := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  have hG : Continuous G := (contMDiff_cutGauge_mul_height hφ).continuous
  set Y : ℕ → Set N := fun k => {x | ε / (k + 1) < G x}
  have hle : ∀ k l : ℕ, k ≤ l → ε / (l + 1 : ℝ) ≤ ε / (k + 1) := fun k l hkl =>
    div_le_div_of_nonneg_left hε.1.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkl)
  have heq : (⋃ k, Y k) = cutInterior P φ := by
    rw [cutInterior_eq]
    refine subset_antisymm (iUnion_subset fun k x (hx : _ < G x) =>
      (div_pos hε.1 (by positivity)).trans hx) fun x (hx : 0 < G x) => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (ε / G x)
    refine mem_iUnion.2 ⟨k, show ε / (k + 1) < G x from ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hx] at hk
    nlinarith
  rw [← heq]
  refine IsGroupoidEquiv.iUnion (fun k l hkl x hx => (hle k l hkl).trans_lt hx)
    (fun k => isOpen_lt continuous_const hG) ?_ fun k => ?_
  · rw [show Y 0 = {x | ε < G x} by simp [Y]]
    exact .refl _
  set a : ℝ := ε / ((k + 1 : ℕ) + 1)
  set b : ℝ := ε / (k + 1)
  have ha : 0 < a := div_pos hε.1 (by positivity)
  have hbε : b ≤ ε := by simpa using hle 0 k (Nat.zero_le k)
  obtain ⟨η₀, hη₀, Φ, hc, h0, hflow⟩ := exists_levelFlow hφ hε ha
  set c := ε + η₀
  -- the levels above the lower one are pushed above the upper one
  have key : ∀ x, a < G x → ∀ u : I,
      G x ≤ G (Φ (u * max 0 (c - G x)) x) ∧ (u = 1 → b < G (Φ (u * max 0 (c - G x)) x)) := by
    intro x hx u
    rcases le_or_gt c (G x) with h | h
    · rw [max_eq_left (sub_nonpos.2 h), mul_zero, h0]
      exact ⟨le_rfl, fun _ => by linarith⟩
    rw [max_eq_right (sub_nonneg.2 h.le)]
    have h1 : (u : ℝ) * (c - G x) ≤ c - G x :=
      mul_le_of_le_one_left (sub_nonneg.2 h.le) u.2.2
    have h2 : 0 ≤ (u : ℝ) * (c - G x) := mul_nonneg u.2.1 (sub_nonneg.2 h.le)
    obtain ⟨e, -⟩ := hflow x (u * (c - G x)) ⟨hx.le, h.le⟩ ⟨by linarith, by linarith⟩
    refine ⟨by linarith, fun hu => ?_⟩
    simp only [hu, Set.Icc.coe_one, one_mul] at e ⊢
    linarith
  refine IsGroupoidEquiv.of_push (fun x hx => (hle k (k + 1) (Nat.le_succ k)).trans_lt hx)
    (fun p => Φ (p.1 * max 0 (c - G p.2)) p.2)
    ((hc.comp (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.max (continuous_const.sub (hG.comp continuous_snd)))).prodMk
        continuous_snd)).continuousOn)
    (fun x _ => by simp [h0]) (fun u x hx => hx.trans_le (key x hx u).1)
    (fun u x hx => hx.trans_le (key x ((hle k (k + 1) (Nat.le_succ k)).trans_lt hx) u).1)
    fun x hx => (key x hx 1).2 rfl

/-- If the germs of `R₋` of all children of one width are equivalences into the open children,
the negative germ just inside the cut is one into the open cut, for arbitrarily small widths. -/
theorem exists_isGroupoidEquiv_levelGerm (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x}) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsGroupoidEquiv
      {x | cutGauge φ x * P.height x ∈ Ioo ε (ε + η) ∧ P.cutSign φ x < 0}
      {x | ε < cutGauge φ x * P.height x} := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  have hG : Continuous G := (contMDiff_cutGauge_mul_height hφ).continuous
  have hS := (contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  obtain ⟨m, Q₀, hQ₀, hd₀, hU₀⟩ := hφ.exists_children hε
  have hex : ∀ i, ∃ P' : Piece N, P.IsChildOfWidth φ ε P' ∧ P'.side = (Q₀ i).side ∧
      ∃ C > (0 : ℝ), P'.sign = fun y => C * P.cutSign φ y := fun i => by
    obtain ⟨z, hz⟩ := (Q₀ i).isConnected.nonempty
    obtain ⟨P', hP', hside, hsign⟩ :=
      hφ.exists_isChildOfWidth_scaled hε ((hQ₀ i).cutHeight_nonneg hz)
    obtain ⟨-, ⟨x₀, -, hx₀⟩, -⟩ := hQ₀ i
    refine ⟨P', hP', ?_, hsign⟩
    rw [hside, hx₀, connectedComponentIn_eq (hx₀.le hz)]
  choose Q hQ hQs C hC hsign using hex
  set B : Fin m → Set N := fun i => {x | 0 < (Q i).height x}
  have hBside : ∀ i x, x ∈ B i ↔ x ∈ (Q₀ i).side ∧ ε < G x := fun i x => by
    refine ⟨fun (h : 0 < (Q i).height x) => ?_, fun h => ?_⟩
    · have hs : x ∈ (Q i).side := h.le
      rw [(hQ i).height_eq hs] at h
      exact ⟨hQs i ▸ hs, sub_pos.1 h⟩
    · have hs : x ∈ (Q i).side := (hQs i).symm ▸ h.1
      show 0 < (Q i).height x
      rw [(hQ i).height_eq hs]
      exact sub_pos.2 h.2
  have hBU : (⋃ i, B i) = {x | ε < G x} := Set.ext fun x => by
    refine ⟨fun hx => ?_, fun (hx : ε < G x) => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ((hBside i x).1 hi).2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU₀.ge (sub_nonneg.2 hx.le))
      exact mem_iUnion.2 ⟨i, (hBside i x).2 ⟨hi, hx⟩⟩
  obtain ⟨Φ, hc, h0, e, he, hflow⟩ := exists_cutSignFlow hφ hε
  filter_upwards [eventually_all.2 fun i => H (Q i) (hQ i),
    eventually_all.2 fun i =>
      (eventually_le_nhds (mul_pos he (hC i))).filter_mono nhdsWithin_le_nhds,
    (eventually_le_nhds he).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with η hη hηC hηe hη0
  set Γ : Set N := {x | G x ∈ Ioo ε (ε + η) ∧ P.cutSign φ x < 0}
  have hΓopen : IsOpen Γ := (isOpen_Ioo.preimage hG).inter (isOpen_lt hS continuous_const)
  have hcover : Γ ∪ ⋃ i, B i = {x | ε < G x} := by
    rw [hBU]
    exact union_eq_right.2 fun x hx => hx.1.1
  rw [← hcover]
  refine IsGroupoidEquiv.union_family hΓopen
    (fun i => isOpen_lt continuous_const (Q i).continuous_height)
    (fun i j hij => (hd₀ hij).mono (fun x hx => ((hBside i x).1 hx).1)
      fun x hx => ((hBside j x).1 hx).1) fun i => ?_
  refine IsGroupoidEquiv.trans ?_ (hη i)
  have hmem : ∀ x, x ∈ sideGerm (Q i).height (Q i).sign η ↔
      x ∈ B i ∧ G x < ε + η ∧ C i * P.cutSign φ x < η := fun x => by
    refine and_congr_right fun hx => ?_
    rw [(hQ i).height_eq (show x ∈ (Q i).side from le_of_lt hx), hsign i]
    exact and_congr_left' sub_lt_iff_lt_add'
  set r : N → ℝ := fun x => max 0 (P.cutSign φ x + e / 2)
  -- the suture function of the cuts is lowered in its band
  have key : ∀ x ∈ sideGerm (Q i).height (Q i).sign η, ∀ u : I,
      Φ (u * r x) x ∈ B i ∧ G (Φ (u * r x) x) = G x ∧
        P.cutSign φ (Φ (u * r x) x) ≤ P.cutSign φ x ∧
        (u = 1 → P.cutSign φ (Φ (u * r x) x) < 0) := by
    intro x hx u
    obtain ⟨hxB, hxG, hxS⟩ := (hmem x).1 hx
    rcases le_or_gt (P.cutSign φ x + e / 2) 0 with h | h
    · rw [show r x = 0 from max_eq_left h, mul_zero, h0]
      exact ⟨hxB, rfl, le_rfl, fun _ => by linarith⟩
    have hxe : |P.cutSign φ x| ≤ e := abs_le.2 ⟨by linarith, by
      by_contra hlt
      linarith [mul_lt_mul_of_pos_left (not_le.1 hlt) (hC i), hηC i, mul_comm e (C i)]⟩
    have hrx : r x = P.cutSign φ x + e / 2 := max_eq_right h.le
    have hxband : G x ∈ Icc ε (ε + e) := ⟨((hBside i x).1 hxB).2.le, by linarith⟩
    have hcall : ∀ v : I, G (Φ (v * r x) x) = G x ∧
        P.cutSign φ (Φ (v * r x) x) = P.cutSign φ x - v * r x := fun v => by
      refine hflow x hxband hxe _ ⟨mul_nonneg v.2.1 (le_max_left _ _), ?_⟩
      rw [hrx]
      nlinarith [v.2.1, v.2.2]
    obtain ⟨e1, e2⟩ := hcall u
    refine ⟨(hBside i _).2 ⟨?_, e1.symm ▸ ((hBside i x).1 hxB).2⟩, e1, ?_, fun hu => ?_⟩
    · -- the orbit stays in the component
      obtain ⟨-, ⟨x₀, -, hx₀⟩, -⟩ := hQ₀ i
      have hxs := ((hBside i x).1 hxB).1
      rw [hx₀] at hxs ⊢
      rw [connectedComponentIn_eq hxs]
      refine (isPreconnected_range ((hc.comp ((continuous_subtype_val.mul
        continuous_const).prodMk continuous_const) : Continuous fun v : I => Φ (v * r x) x)))
        |>.subset_connectedComponentIn ⟨0, by simp [h0]⟩ ?_ (mem_range_self u)
      rintro _ ⟨v, rfl⟩
      exact sub_nonneg.2 (((hBside i x).1 hxB).2.le.trans (hcall v).1.ge)
    · rw [e2]
      linarith [mul_nonneg u.2.1 (le_max_left 0 (P.cutSign φ x + e / 2))]
    · rw [e2, hu, hrx]
      simp only [Set.Icc.coe_one, one_mul]
      linarith
  have hsub : Γ ∩ B i ⊆ sideGerm (Q i).height (Q i).sign η := fun x hx =>
    (hmem x).2 ⟨hx.2, hx.1.1.2, (mul_neg_of_pos_of_neg (hC i) hx.1.2).trans hη0⟩
  refine IsGroupoidEquiv.of_push hsub (fun p => Φ (p.1 * r p.2) p.2)
    ((hc.comp (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.max ((hS.comp continuous_snd).add continuous_const))).prodMk
        continuous_snd)).continuousOn)
    (fun x _ => by simp [h0]) (fun u x hx => ?_) (fun u x hx => ?_) fun x hx => ?_
  · obtain ⟨k1, k2, k3, -⟩ := key x hx u
    obtain ⟨-, hxG, hxS⟩ := (hmem x).1 hx
    exact (hmem _).2 ⟨k1, k2.symm ▸ hxG,
      (mul_le_mul_of_nonneg_left k3 (hC i).le).trans_lt hxS⟩
  · obtain ⟨k1, k2, k3, -⟩ := key x (hsub hx) u
    exact ⟨⟨k2.symm ▸ hx.1.1, k3.trans_lt hx.1.2⟩, k1⟩
  · obtain ⟨k1, k2, -, k4⟩ := key x hx 1
    obtain ⟨hxB, hxG, -⟩ := (hmem x).1 hx
    exact ⟨⟨k2.symm ▸ ⟨((hBside i x).1 hxB).2, hxG⟩, k4 rfl⟩, k1⟩

/-- Then the germs of the rounded cuts are equivalences into the piece less the sheet, for
arbitrarily small widths. -/
theorem exists_isGroupoidEquiv_cutGerm (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x}) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) :
    ∃ δ ∈ Ioc 0 δ₀, IsGroupoidEquiv (cutGerm P φ δ) (cutInterior P φ) := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  have hG : Continuous G := (contMDiff_cutGauge_mul_height hφ).continuous
  have hS := (contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  set δ := min δ₀ ε
  have hδ : 0 < δ := lt_min hδ₀ hε.1
  obtain ⟨η₁, hη₁, Φ₁, hc₁, h01, hflow₁⟩ := exists_levelFlow hφ hε (half_pos hδ)
  obtain ⟨η, hη, hηη₁, hη0⟩ := ((exists_isGroupoidEquiv_levelGerm hφ hε H).and
    (((eventually_le_nhds hη₁).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  refine ⟨δ, ⟨hδ, min_le_left _ _⟩, ?_⟩
  have hδε : δ ≤ ε := min_le_right _ _
  -- the germ below the level of the top of the negative germ of the children
  have hW : IsGroupoidEquiv (cutGerm P φ (ε + η)) (cutInterior P φ) := by
    refine (hη.trans (isGroupoidEquiv_levelSup hφ hε)).of_slide
      (fun x hx => ⟨⟨hε.1.trans hx.1.1, hx.1.2⟩, hx.2⟩)
      (fun x hx => by rw [cutInterior_eq]; exact hx.1.1) fun K hK hKW => ?_
    obtain ⟨a, ha, haK⟩ := exists_pos_le hK hG.continuousOn fun x hx => (hKW hx).1.1
    obtain ⟨η₂, hη₂, Φ₂, hc₂, h02, hflow₂⟩ := exists_levelFlow hφ hε ha
    set c := ε + min η₂ η / 2
    have hc : c ∈ Ioo ε (ε + η) ∧ c ≤ ε + η₂ := by
      have h1 : 0 < min η₂ η := lt_min hη₂ hη0
      have h2 : min η₂ η ≤ η₂ := min_le_left _ _
      have h3 : min η₂ η ≤ η := min_le_right _ _
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [c] <;> linarith
    refine ⟨fun p => Φ₂ (p.1 * max 0 (c - G p.2)) p.2,
      (hc₂.comp ((continuous_fst.mul (continuous_const.max
        (continuous_const.sub (hG.comp continuous_snd)))).prodMk continuous_snd)).continuousOn,
      fun x _ => by simp [h02], fun u hu x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨hx0, hxη⟩, hxS⟩ := hKW hx
      rcases le_or_gt c (G x) with h | h
      · simp only [max_eq_left (sub_nonpos.2 h), mul_zero, h02]
        exact hKW hx
      simp only [max_eq_right (sub_nonneg.2 h.le)]
      have h1 : u * (c - G x) ≤ c - G x := mul_le_of_le_one_left (sub_nonneg.2 h.le) hu.2
      have h2 : 0 ≤ u * (c - G x) := mul_nonneg hu.1 (sub_nonneg.2 h.le)
      obtain ⟨e1, e2⟩ := hflow₂ x (u * (c - G x)) ⟨haK x hx, h.le.trans hc.2⟩
        ⟨by linarith [haK x hx], by linarith [hc.2]⟩
      exact ⟨e1.symm ▸ ⟨by linarith, by linarith [hc.1.2]⟩, e2.2 hxS⟩
    · obtain ⟨⟨hx0, hxη⟩, hxS⟩ := hKW hx
      simp only [one_mul]
      rcases le_or_gt c (G x) with h | h
      · rw [max_eq_left (sub_nonpos.2 h), h02]
        exact ⟨⟨hc.1.1.trans_le h, hxη⟩, hxS⟩
      rw [max_eq_right (sub_nonneg.2 h.le)]
      obtain ⟨e1, e2⟩ := hflow₂ x (c - G x) ⟨haK x hx, h.le.trans hc.2⟩
        ⟨by linarith [haK x hx], by linarith [hc.2]⟩
      exact ⟨e1.symm ▸ ⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩, e2.2 hxS⟩
  -- pushed down below the given level
  refine IsGroupoidEquiv.trans ?_ hW
  set c := 3 / 4 * δ
  have key : ∀ x ∈ cutGerm P φ (ε + η), ∀ u : I,
      Φ₁ (-(u * max 0 (G x - c))) x ∈ cutGerm P φ (ε + η) ∧
        G (Φ₁ (-(u * max 0 (G x - c))) x) ≤ G x ∧
        (u = 1 → G (Φ₁ (-(u * max 0 (G x - c))) x) < δ) := by
    intro x hx u
    obtain ⟨⟨hx0, hxη⟩, hxS⟩ := hx
    rcases le_or_gt (G x) c with h | h
    · rw [max_eq_left (sub_nonpos.2 h), mul_zero, neg_zero, h01]
      exact ⟨⟨⟨hx0, hxη⟩, hxS⟩, le_rfl, fun _ => by simp only [c] at h; linarith⟩
    rw [max_eq_right (sub_nonneg.2 h.le)]
    have h1 : (u : ℝ) * (G x - c) ≤ G x - c := mul_le_of_le_one_left (sub_nonneg.2 h.le) u.2.2
    have h2 : 0 ≤ (u : ℝ) * (G x - c) := mul_nonneg u.2.1 (sub_nonneg.2 h.le)
    have hc : δ / 2 ≤ c ∧ c < δ := by constructor <;> simp only [c] <;> linarith
    obtain ⟨e1, e2⟩ := hflow₁ x (-(u * (G x - c))) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    refine ⟨⟨e1.symm ▸ ⟨by linarith, by linarith⟩, e2.2 hxS⟩, by linarith, fun hu => ?_⟩
    simp only [hu, Set.Icc.coe_one, one_mul] at e1 ⊢
    linarith
  refine IsGroupoidEquiv.of_push (fun x hx => ⟨⟨hx.1.1, hx.1.2.trans_le (by linarith)⟩, hx.2⟩)
    (fun p => Φ₁ (-(p.1 * max 0 (G p.2 - c))) p.2)
    ((hc₁.comp (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.max ((hG.comp continuous_snd).sub continuous_const))).neg.prodMk
        continuous_snd)).continuousOn)
    (fun x _ => by simp [h01]) (fun u x hx => (key x hx u).1) (fun u x hx => ?_)
    fun x hx => ?_
  · obtain ⟨k1, k2, -⟩ := key x ⟨⟨hx.1.1, hx.1.2.trans_le (by linarith)⟩, hx.2⟩ u
    exact ⟨⟨k1.1.1, k2.trans_lt hx.1.2⟩, k1.2⟩
  · obtain ⟨k1, -, k3⟩ := key x hx 1
    exact ⟨⟨k1.1.1, k3 rfl⟩, k1.2⟩

/-- **The slab step.**  If the germs of `R₋` of all children of one width are equivalences into
the open children, the bottom of each slab is one into the piece less the sheet. -/
theorem eventually_isGroupoidEquiv_slabBottom (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x}) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (slabBottom P φ η a) (cutInterior P φ) := by
  obtain ⟨e, he, h⟩ := isGroupoidEquiv_slabBottom hφ
  filter_upwards [Ioc_mem_nhdsGT he] with η hη
  filter_upwards [Ioc_mem_nhdsGT he] with a ha
  exact h η hη a ha fun δ₀ hδ₀ => exists_isGroupoidEquiv_cutGerm hφ hε H hδ₀


end FarFloer.FibredDetection
