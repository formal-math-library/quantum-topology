import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Inserted
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Operations
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Ring

/-!
# A labelled tangle is put into a box of another one

Jones surrounds labelled tangles with annular tangles. In other words, he puts a tangle into a box
of another tangle. If both tangles belong to lists of slices, the result belongs to the list in
which the slices of the first tangle stand in the place of the box.

## Main results

* `Checks.BoxTangle.exists_refill`: the tangle in a box is carried onto a small drawing.
* `Checks.BoxTangle.HasWord.insertion`: the list of slices of the new tangle.
* `Checks.BoxTangle.isInsertion_of_isSurrounded`: a surrounded tangle is put into the hole.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (Slice discs)
open Checks.LabelledTangle
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

universe u

variable {ι κ : Type} {L : ℕ → Type u} {j k : ℕ}

/-- The labels of a list of slices that is put into a hole. -/
theorem label_insertSlice {b : ι} {y : List (Slice κ)} {x : List (Slice ι)}
    {f : ι → Sigma (PlanarAlgebraB.Holed L)} {f₁ : {i // i ≠ b} → Sigma L} {f₂ : κ → Sigma L}
    (hb : f b = ⟨j, none⟩) (hf : ∀ i, f i.1 = LabelledBoxTangle.someLabel (f₁ i)) :
    label (Sum.elim f₁ f₂) (x.flatMap (insertSlice b y)) =
      PlanarAlgebraB.fill (label f₂ y) (label f x) := by
  unfold label PlanarAlgebraB.fill
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun g _ => ?_
  cases g with
  | min p => rfl
  | max p => rfl
  | disc p i =>
    have h1 : labelSlice f (.disc p i) = (p, Sum.inr (f i)) := rfl
    by_cases hi : i = b
    · subst hi
      have h2 : insertSlice i y (.disc p i) = y.map fun g => (g.map .inr).shift p := dif_pos rfl
      rw [h1, hb, h2, List.map_map, PlanarAlgebraB.Slice.fill, List.map_map]
      refine List.map_congr_left fun g _ => ?_
      cases g <;> rfl
    · have h2 : insertSlice b y (.disc p i) = [.disc p (.inl ⟨i, hi⟩)] := dif_neg hi
      rw [h1, hf ⟨i, hi⟩, h2]
      rfl

/-- The boxes of an upright drawing lie in the discs about them. -/
theorem add_mul_sub_centre_mem {m : ℕ} {l : ℝ} (hl : 0 < l) {z : ℂ} (hz : z ∈ standardBox m)
    (v : ℂ) : v + l * (z - centre m) ∈ closedBall v (l * (m + 2)) := by
  have h1 : ‖z - centre m‖ ≤ m + 2 := (norm_sub_centre_le hz).trans (half_le_self (by positivity))
  exact (add_mul_mem_closedBall_iff hl).2 (mul_le_mul_of_nonneg_left h1 hl.le)

/-- **The tangle in a box of a drawing is carried onto a small drawing.** Let `Φ` carry the box `c`
to the box `b` of the drawing `S`, and let `M` be a drawing in the standard box whose strings lie on
the rays to the marked points near the edges. In `S'`, a small copy of `M` stands in the place of
the box `b`. Then `Φ` and a homeomorphism `H` of the standard box are put together. -/
theorem exists_refill {m : ι → ℕ} {n : κ → ℕ} {x : List (Slice ι)} {y : List (Slice κ)} {v : ι → ℂ}
    {l : ι → ℝ} {u : κ → ℂ} {a : κ → ℝ} {S S' C M : Set ℂ} (h : IsUprightBoxDrawing m k x v l S)
    {b : ι} (hM : IsSpokedDrawing n (m b) y u a C M) {ε : ℝ} (hε : 0 < ε) (hεl : ε ≤ l b)
    (hin : ∀ z ∈ standardBox (m b), v b + ε * (z - centre (m b)) ∈ S' ↔ z ∈ M)
    (hout : ∀ w, (∀ z ∈ interior (standardBox (m b)), w ≠ v b + ε * (z - centre (m b))) →
      (w ∈ S' ↔ w ∈ S))
    {Φ c H : ℂ ≃ₜ ℂ} (hΦ : IsOrientedDiffeo Φ) (hc : IsOrientedDiffeo c)
    (hb : Φ '' (c '' standardBox (m b)) =
      (fun z => v b + l b * (z - centre (m b))) '' standardBox (m b))
    (hm : ∀ i, Φ (c (standardBoxMark (m b) i)) =
      v b + l b * (standardBoxMark (m b) i - centre (m b)))
    (hH : ∀ z ∈ frontier (standardBox (m b)), H z = z) :
    ∃ θ : ℂ ≃ₜ ℂ, (∀ z, Φ z ∉ closedBall (v b) (l b * (m b + 2)) → θ z = Φ z) ∧
      (∀ z ∈ standardBox (m b), H z ∈ C → θ (c z) = v b + ε * (H z - centre (m b))) ∧
      (∀ z ∉ interior (c '' standardBox (m b)), θ z ∈ S' ↔ Φ z ∈ S) ∧
      ∀ z ∈ standardBox (m b), θ (c z) ∈ S' ↔ H z ∈ M := by
  have hl := h.pos b
  have hm0 : (0 : ℝ) ≤ m b := Nat.cast_nonneg _
  obtain ⟨A, hAo, hA⟩ := exists_box (v b) hl (m b)
  obtain ⟨E, -, hE⟩ := exists_box (v b) hε (m b)
  simp only [← hA, ← hE] at hb hm hin hout ⊢
  -- what the diffeomorphism does on the boundary of the box
  obtain ⟨α, hα⟩ : ∃ α : ℂ ≃ₜ ℂ, α = c.trans (Φ.trans A.symm) := ⟨_, rfl⟩
  have hαA : ∀ z, A (α z) = Φ (c z) := fun z => by
    rw [hα]
    exact A.apply_symm_apply _
  have hαb : α '' standardBox (m b) = standardBox (m b) := by
    apply A.injective.image_injective
    rw [← hb, image_image, image_image]
    exact image_congr fun z _ => hαA z
  obtain ⟨κ, hκb, hκf, hκC, hκs⟩ := exists_ring (hα ▸ isOrientedDiffeo_trans hc
    (isOrientedDiffeo_trans hΦ (isOrientedDiffeo_iff.2 (isOrientedDiffeo_iff.1 hAo).symm)))
    hαb (fun i => A.injective (by rw [hαA, hm])) hM.isCompact hM.subset
  -- the box is made smaller
  obtain ⟨F, -, hF, hFR, hFr⟩ := FurtherNotions.PlanarIsotopy.exists_isOrientedDiffeo_radial (v b)
    (l := ε / l b) (r := l b * ((m b + 2) / 2)) (R := l b * (m b + 2)) (by positivity)
    (by positivity) (by nlinarith) (by
      have h1 : ε / l b ≤ 1 := (div_le_one hl).2 hεl
      have h2 : 0 < l b * (((m b : ℝ) + 2) / 2) := by positivity
      nlinarith)
  have hFA : ∀ z ∈ standardBox (m b), F (A z) = E z := fun z hz => by
    rw [hA, hF, hE, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hl.ne']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    exact mul_le_mul_of_nonneg_left (norm_sub_centre_le hz) hl.le
  have hAR : ∀ z ∈ standardBox (m b), A z ∈ closedBall (v b) (l b * (m b + 2)) := fun z hz =>
    hA z ▸ add_mul_sub_centre_mem hl hz (v b)
  have hHb := image_standardBox hH
  -- the two maps agree on the boundary of the box
  obtain ⟨G, hG⟩ : ∃ G : ℂ ≃ₜ ℂ, ∀ z, G (c z) = E (κ (H z)) :=
    ⟨c.symm.trans (H.trans (κ.trans E)), fun z =>
      congrArg (fun z => E (κ (H z))) (c.symm_apply_apply z)⟩
  have hGF : ∀ z ∈ frontier (standardBox (m b)), G (c z) = F (Φ (c z)) := fun z hz => by
    rw [hG, hH z hz, hκf z hz, ← hαA, hFA]
    rw [← hαb]
    exact mem_image_of_mem α ((isCompact_convex_standardBox (m b)).1.isClosed.frontier_subset hz)
  obtain ⟨f, hf⟩ : ∃ f : ℂ ≃ₜ ℂ, ∀ z, f z = F (Φ z) := ⟨Φ.trans F, fun _ => rfl⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_eq_outside (Q := c '' standardBox (m b)) (φ := G.trans f.symm) (by
      apply f.injective.image_injective
      have h1 : f '' (c '' standardBox (m b)) = E '' standardBox (m b) := by
        rw [← image_congr hFA, ← image_image F A, ← hb, image_image, image_image, image_image]
        exact image_congr fun z _ => hf _
      have h2 : G '' (c '' standardBox (m b)) = E '' (κ '' (H '' standardBox (m b))) := by
        rw [image_image, image_image, image_image]
        exact image_congr fun z _ => hG z
      rw [h1, image_image]
      simp only [Homeomorph.trans_apply, f.apply_symm_apply]
      rw [h2, hHb, hκb]) fun z hz => by
    rw [← c.image_frontier] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    rw [Homeomorph.trans_apply, f.symm_apply_eq, hGF z hz, hf]
  have hin' : ∀ z ∈ standardBox (m b), f (φ (c z)) = E (κ (H z)) := fun z hz => by
    rw [hφ _ (mem_image_of_mem c hz), Homeomorph.trans_apply, f.apply_symm_apply, hG]
  have hout' : ∀ z ∉ interior (c '' standardBox (m b)), f (φ z) = F (Φ z) := fun z hz => by
    rw [hφ' z hz, hf]
  refine ⟨φ.trans f, fun z hz => ?_, fun z hz hzC => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Homeomorph.trans_apply, hout']
    · by_contra h1
      exact hz (hFR _ h1)
    · intro h1
      obtain ⟨w, hw, h2⟩ := hb ▸ mem_image_of_mem Φ (interior_subset h1)
      exact hz (h2 ▸ hAR w hw)
  · rw [Homeomorph.trans_apply, hin' z hz, hκC _ hzC]
  · rw [Homeomorph.trans_apply, hout' z hz, hout]
    · by_cases h1 : F (Φ z) = Φ z
      · rw [h1]
      · obtain ⟨t, ht, h2⟩ := hFr (Φ z - v b)
        rw [add_sub_cancel] at h2
        rw [h.mem_iff b _ (hFR _ h1), h.mem_iff b _ (hFR _ fun h3 => h1 (F.injective h3)), h2,
          add_sub_cancel_left, mul_mem_cross_iff ht]
    · intro w hw h1
      rw [← hFA w (interior_subset hw)] at h1
      refine hz ?_
      rw [← Φ.injective.mem_set_image, Φ.image_interior, hb, ← A.image_interior, F.injective h1]
      exact mem_image_of_mem A hw
  · have h1 : H z ∈ standardBox (m b) := hHb ▸ mem_image_of_mem H hz
    rw [Homeomorph.trans_apply, hin' z hz, hin _ (hκb ▸ mem_image_of_mem κ h1)]
    by_cases h2 : H z ∈ C
    · rw [hκC _ h2]
    · have h3 : κ (H z) ∉ C := fun h3 => h2 (by rwa [κ.injective (hκC _ h3)] at h3)
      rw [hM.outside _ h2, hM.outside _ h3, hκs _ h1]

/-- A tangle that is isotopic to a drawing is carried onto the drawing by a diffeomorphism of the
plane that fixes the boundary of the standard box. -/
theorem IsDrawnAs.exists_image {T T₁ : LabelledBoxTangle L k} {w : List (PlanarAlgebraB.Slice L)}
    (hw : IsDrawnAs T₁ w) (h : T.Isotopic T₁) :
    ∃ (x : List (Slice T.Boxes)) (v : T.Boxes → ℂ) (l : T.Boxes → ℝ) (S : Set ℂ) (φ : ℂ ≃ₜ ℂ),
      label T.boxLabel x = w ∧ (discs x).Nodup ∧ (∀ i, i ∈ discs x) ∧
      IsUprightBoxDrawing (fun i => T.size i.1) k x v l S ∧ IsOrientedDiffeo φ ∧
      (∀ z ∈ frontier (standardBox k), φ z = z) ∧
      (∀ z, z ∈ T.strings ↔ φ z ∈ S ∧ z ∈ standardBox k ∧ ∀ i, z ∉ interior (T.box i)) ∧
      ∀ i, φ '' T.box i =
          (fun z => v i + l i * (z - centre (T.size i.1))) '' standardBox (T.size i.1) ∧
        ∀ j, φ (T.mark i j) = v i + l i * (standardBoxMark _ j - centre (T.size i.1)) := by
  obtain ⟨Φ, hΦ, -, -, hΦk, hΦS, σ, hσ⟩ := h
  obtain ⟨x, v, l, S, hx, hxd, hxm, hS, hA, hi⟩ := hw
  have hf : T₁.boxLabel ∘ σ = T.boxLabel := funext fun i => (hσ i).1.symm
  have hs : ∀ i, T₁.size (σ i).1 = T.size i.1 := fun i => (congrArg Sigma.fst (hσ i).1).symm
  have h1 := hS.relabel σ
  have h2 := discs_map σ.symm x
  refine ⟨x.map (Slice.map σ.symm), v ∘ σ, l ∘ σ, S, Φ 1, ?_, ?_, fun i => ?_, ?_, hΦ 1, hΦk 1,
    fun z => ?_, fun i => ?_⟩
  · rw [← hf]
    exact (label_map σ x).trans hx
  · rw [h2]
    exact hxd.map σ.symm.injective
  · rw [h2]
    exact List.mem_map.2 ⟨σ i, hxm _, σ.symm_apply_apply i⟩
  · rwa [show (fun i => T₁.size i.1) ∘ σ = fun i => T.size i.1 from funext hs] at h1
  · rw [← (Φ 1).injective.mem_set_image, hΦS, hA, mem_ofPred_eq, mem_inter_iff, and_assoc,
      ← σ.forall_congr_right]
    have h3 : Φ 1 z ∈ standardBox k ↔ z ∈ standardBox k := by
      conv_lhs => rw [← image_standardBox (hΦk 1), (Φ 1).injective.mem_set_image]
    rw [h3]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
    rw [← (hσ i).2.1, ← (Φ 1).image_interior, (Φ 1).injective.mem_set_image]
  · obtain ⟨h3, h4⟩ := hi (σ i)
    rw [(hσ i).2.1, h3]
    refine ⟨by rw [hs]; rfl, fun j => ?_⟩
    rw [(hσ i).2.2 j (j.cast (by rw [hs])) rfl, h4]
    simp only [standardBoxMark, hs, Fin.val_cast, Function.comp_apply]

/-- The parts of a tangle with another tangle in one of its boxes. -/
theorem exists_consistsOf_of_isInsertion {G : LabelledBoxTangle (PlanarAlgebraB.Holed L) k}
    {h : G.Boxes} {c : ℂ ≃ₜ ℂ} {T : LabelledBoxTangle L j} {T' : LabelledBoxTangle L k}
    (h' : G.IsInsertion h c T T') :
    ∃ g : ∀ i : {i // i ≠ h}, L (G.size i.1.1), (∀ i, G.boxLabel i.1 = ⟨_, some (g i)⟩) ∧
      ConsistsOf T' (Sum.elim (fun i => ⟨G.size i.1.1, g i⟩) T.boxLabel)
        (Sum.elim (fun i => G.chart i.1.1) fun i => (T.chart i.1).trans c)
        (G.strings ∪ c '' T.strings) := by
  obtain ⟨σ, hσ, hσ'⟩ := h'.boxes
  choose g hg using show ∀ i : {i // i ≠ h}, ∃ g : L (G.size i.1.1),
      T'.boxLabel (σ (.inl i)) = ⟨_, g⟩ from fun i => by
    have h1 : G.size i.1.1 = (T'.boxLabel (σ (.inl i))).1 := congrArg Sigma.fst (hσ i).1
    rw [h1]
    exact ⟨_, rfl⟩
  refine ⟨g, fun i => (hσ i).1.trans (congrArg LabelledBoxTangle.someLabel (hg i)), h'.strings, σ,
    ?_⟩
  rintro (i | i)
  · refine ⟨hg i, (hσ i).2.1.trans (image_id _), (hσ i).2.2⟩
  · refine ⟨(hσ' i).1, (hσ' i).2.1.trans (image_comp c (T.chart i.1) _).symm, (hσ' i).2.2⟩

/-- **A tangle is put into a box of another one.** If both tangles belong to lists of slices, the
new one belongs to the list in which the slices of the first stand in the place of the box. -/
theorem HasWord.insertion [IsEmpty (L 0)] {G : LabelledBoxTangle (PlanarAlgebraB.Holed L) k}
    {h : G.Boxes} {c : ℂ ≃ₜ ℂ} {T : LabelledBoxTangle L j} {T' : LabelledBoxTangle L k}
    {w : List (PlanarAlgebraB.Slice (PlanarAlgebraB.Holed L))} {t : List (PlanarAlgebraB.Slice L)}
    (hG : HasWord G w) (hT : HasWord T t) (hw : PlanarAlgebraB.Valid false k w k)
    (ht : PlanarAlgebraB.Valid false j t j) (hj : PlanarAlgebraB.holes w = [j])
    (h' : G.IsInsertion h c T T') : HasWord T' (PlanarAlgebraB.fill t w) := by
  obtain rfl : G.size h.1 = j := congrArg Sigma.fst h'.boxLabel
  obtain ⟨G₁, hG₁, hGw⟩ := hG
  obtain ⟨T₁, hT₁, hTt⟩ := hT
  obtain ⟨x, v, l, S, Φ, hxw, hxd, hxm, hS, hΦ, hΦk, hΦS, hΦb⟩ := hGw.exists_image hG₁
  obtain ⟨y, u, a, S₂, Ψ, hyt, hyd, hym, hS₂, hΨ, hΨk, hΨS, hΨb⟩ := hTt.exists_image hT₁
  have : Finite T.Boxes := Subtype.finite
  obtain ⟨C, M, H, hM, hHf, hHM, hHb⟩ := hS₂.exists_spoked
  have hεl : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < l h := nhdsWithin_le_nhds (gt_mem_nhds (hS.pos h))
  obtain ⟨ε, ⟨⟨S', hS', hin, hout⟩, hεl⟩, hε⟩ :=
    (((hS.eventually_insert hxm hM).and hεl).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  obtain ⟨g, hg, hT'⟩ := exists_consistsOf_of_isInsertion h'
  set f : {i // i ≠ h} ⊕ T.Boxes → Sigma L := Sum.elim (fun i => ⟨G.size i.1.1, g i⟩) T.boxLabel
  set e : {i // i ≠ h} ⊕ T.Boxes → ℂ ≃ₜ ℂ :=
    Sum.elim (fun i => G.chart i.1.1) fun i => (T.chart i.1).trans c
  -- the new drawing is one of a tangle
  have hlab : label f (x.flatMap (insertSlice h y)) = PlanarAlgebraB.fill t w := by
    rw [← hyt, ← hxw]
    exact label_insertSlice h'.boxLabel hg
  rw [show Sum.elim (fun i : {i // i ≠ h} => G.size i.1.1) (fun i => T.size i.1) = fun i => (f i).1
    from funext fun i => by cases i <;> rfl] at hS'
  have hxm' := mem_discs_insertSlice hxm hym (b := h)
  obtain ⟨T₂, d, hT₂, hd⟩ := hS'.exists_consistsOf
    (hlab ▸ PlanarAlgebraB.Valid.fill ht hw fun n hn => List.mem_singleton.1 (hj ▸ hn)) hxm'
  refine ⟨T₂, IsHomeomorphic.isotopic ?_, hlab ▸ hT₂.isDrawnAs hS' hd
    (nodup_discs_insertSlice hxd hyd) hxm'⟩
  -- the tangle is carried onto the new one
  obtain ⟨θ, hθ1, hθ2, hθ3, hθ4⟩ := exists_refill hS hM hε hεl.le hin hout hΦ h'.diffeo
    (h'.box ▸ (hΦb h).1) (fun i => h'.mark i i rfl ▸ (hΦb h).2 i) (H := Ψ.trans H) fun z hz =>
      (congrArg H (hΨk z hz)).trans (hHf z hz)
  have hθk : ∀ z ∈ frontier (standardBox k), θ z = z := fun z hz => by
    rw [hθ1 z, hΦk z hz]
    rw [hΦk z hz]
    exact fun h1 => hz.2 (hS.subset h h1)
  have hΦG : ∀ i, ∀ z ∈ G.box i, Φ z ∈ closedBall (v i) (l i * (G.size i.1 + 2)) := fun i z hz => by
    obtain ⟨q, hq, h1⟩ := (hΦb i).1 ▸ mem_image_of_mem Φ hz
    rw [← h1]
    exact add_mul_sub_centre_mem (hS.pos i) hq (v i)
  have hθG : ∀ i ≠ h, ∀ z ∈ G.box i, θ z = Φ z := fun i hi z hz =>
    hθ1 z (disjoint_left.1 (hS.disjoint hi) (hΦG i z hz))
  obtain ⟨E, hEo, hE⟩ := exists_box (v h) hε (G.size h.1)
  have hθT : ∀ i, ∀ z ∈ T.box i, θ (c z) = E (Ψ z) := fun i z hz => by
    obtain ⟨q, hq, h1⟩ := (hΨb i).1 ▸ mem_image_of_mem Ψ hz
    have h2 : Ψ z ∈ closedBall (u i) (a i * (T.size i.1 + 2)) := by
      rw [← h1]
      exact add_mul_sub_centre_mem (hS₂.pos i) hq (u i)
    have h3 := hHb i _ h2
    have h4 := hθ2 z (i.2 hz) (h3.symm ▸ hM.ball_subset i h2)
    rw [h4, hE]
    exact congrArg (fun z => v h + ε * (z - centre (G.size h.1))) h3
  have hEd : ∀ i, ∀ z ∈ standardBox (T.size i.1),
      E (u i + a i * (z - centre (T.size i.1))) = d (.inr i) z := fun i z hz => by
    refine (hE _).trans (Eq.trans ?_ (hd (.inr i) z hz).symm)
    change _ = v h + ε * (u i - centre (G.size h.1)) + (ε * a i : ℝ) * (z - centre (T.size i.1))
    push_cast
    ring
  set e' : {i // i ≠ h} ⊕ T.Boxes → ℂ ≃ₜ ℂ :=
    Sum.elim (fun i => (G.chart i.1.1).trans Φ) fun i => (T.chart i.1).trans (Ψ.trans E)
  have hθe : ∀ i, ∀ z ∈ standardBox (f i).1, θ (e i z) = e' i z := by
    rintro (i | i) z hz
    exacts [hθG i.1 i.2 _ (mem_image_of_mem _ hz), hθT i _ (mem_image_of_mem _ hz)]
  have hed : ∀ i, e' i '' standardBox (f i).1 = d i '' standardBox (f i).1 := by
    rintro (i | i)
    · exact (image_comp Φ (G.chart i.1.1) _).trans ((hΦb i.1).1.trans (image_congr fun z hz =>
        (hd (.inl i) z hz).symm))
    · exact (image_comp (Ψ.trans E) (T.chart i.1) _).trans ((image_comp E Ψ _).trans
        ((congrArg (E '' ·) (hΨb i).1).trans ((image_image _ _ _).trans (image_congr (hEd i)))))
  refine hT'.isHomeomorphic (hT₂.congr hed ?_) ?_ ?_ hθk ?_ hθe
  · rintro (i | i) n
    · exact ((hΦb i.1).2 n).trans (hd (.inl i) _ (standardBoxMark_mem n)).symm
    · exact (congrArg E ((hΨb i).2 n)).trans (hEd i _ (standardBoxMark_mem n))
  · rintro (i | i)
    exacts [G.chart_diffeo i.1.1, isOrientedDiffeo_trans (T.chart_diffeo i.1) h'.diffeo]
  · rintro (i | i)
    exacts [isOrientedDiffeo_trans (G.chart_diffeo i.1.1) hΦ,
      isOrientedDiffeo_trans (T.chart_diffeo i.1) (isOrientedDiffeo_trans hΨ hEo)]
  · ext w
    obtain ⟨z, rfl⟩ := θ.surjective w
    have h1 : θ z ∈ standardBox k ↔ z ∈ standardBox k := by
      conv_lhs => rw [← image_standardBox hθk, θ.injective.mem_set_image]
    have h2 : (∀ i, θ z ∉ d i '' interior (standardBox (f i).1)) ↔
        (∀ i : {i // i ≠ h}, z ∉ interior (G.box i.1)) ∧ ∀ i, z ∉ interior (c '' T.box i) := by
      have h3 : ∀ i, θ z ∈ d i '' interior (standardBox (f i).1) ↔
          z ∈ interior (e i '' standardBox (f i).1) := fun i => by
        rw [(d i).image_interior, ← hed, ← image_congr (hθe i), ← image_image θ, ← θ.image_interior,
          θ.injective.mem_set_image]
      rw [Sum.forall]
      refine and_congr (forall_congr' fun i => not_congr (h3 _)) (forall_congr' fun i =>
        not_congr ((h3 _).trans (iff_of_eq (congrArg (z ∈ interior ·)
          (image_comp c (T.chart i.1) _)))))
    rw [θ.injective.mem_set_image, mem_ofPred_eq, mem_inter_iff, h1, h2]
    by_cases hz : z ∈ c '' standardBox (G.size h.1)
    · obtain ⟨q, hq, rfl⟩ := hz
      have h3 : c q ∈ G.box h := h'.box ▸ mem_image_of_mem c hq
      have h4 : ∀ i, c q ∉ interior (c '' T.box i) ↔ q ∉ interior (T.box i) := fun i => by
        rw [← c.image_interior, c.injective.mem_set_image]
      have h5 : θ (c q) ∈ S' ↔ Ψ q ∈ S₂ := (hθ4 q hq).trans (hHM (Ψ q)
        (image_standardBox hΨk ▸ mem_image_of_mem Ψ hq)).symm
      constructor
      · rintro (h6 | ⟨q', h6, h7⟩)
        · obtain ⟨h7, h8, h9⟩ := (hΦS _).1 h6
          have h10 := h9 h
          rw [h'.box] at h10
          exact ⟨⟨(hθ3 _ h10).2 h7, h8⟩, fun i => h9 i.1, fun i h11 => h10 (interior_mono
            (image_mono i.2) h11)⟩
        · obtain rfl := c.injective h7
          obtain ⟨h8, -, h9⟩ := (hΨS _).1 h6
          exact ⟨⟨h5.2 h8, h.2 h3⟩, fun i h10 => disjoint_left.1 (hS.disjoint i.2) (hΦG _ _
            (interior_subset h10)) (hΦG _ _ h3), fun i => (h4 i).2 (h9 i)⟩
      · rintro ⟨⟨h6, -⟩, -, h7⟩
        exact .inr (mem_image_of_mem c ((hΨS q).2 ⟨h5.1 h6, hq, fun i => (h4 i).1 (h7 i)⟩))
    · have h3 := hθ3 z fun h3 => hz (interior_subset h3)
      constructor
      · rintro (h4 | ⟨q, hq, rfl⟩)
        · obtain ⟨h5, h6, h7⟩ := (hΦS z).1 h4
          exact ⟨⟨h3.2 h5, h6⟩, fun i => h7 i.1, fun i h8 =>
            hz (image_mono i.2 (interior_subset h8))⟩
        · exact (hz (mem_image_of_mem c hq.2)).elim
      · rintro ⟨⟨h4, h5⟩, h6, -⟩
        refine .inl ((hΦS z).2 ⟨h3.1 h4, h5, fun i => ?_⟩)
        by_cases hi : i = h
        · rw [hi, h'.box]
          exact fun h7 => hz (interior_subset h7)
        · exact h6 ⟨i, hi⟩

/-- **A surrounded tangle is put into the hole** of the annular tangle. -/
theorem isInsertion_of_isSurrounded {A : LabelledAnnulusTangle L j k}
    {G : LabelledBoxTangle (PlanarAlgebraB.Holed L) k} {h : G.Boxes} (hG : A.IsHoled G h)
    {T : LabelledBoxTangle L j} {T' : LabelledBoxTangle L k} (hT : A.IsSurrounded T T') :
    ∃ c : ℂ ≃ₜ ℂ, ⇑c = LabelledAnnulusTangle.rescale j ∧ G.IsInsertion h c T T' := by
  obtain ⟨c, hc, hcj⟩ := exists_similarity (((j : ℝ) + 2)⁻¹ * ⟨1 / 2, 1 / 2⟩ : ℂ)
    (inv_pos.2 (by positivity : (0 : ℝ) < j + 2))
  have hcj : ⇑c = LabelledAnnulusTangle.rescale j := funext fun z => by
    rw [hcj, LabelledAnnulusTangle.rescale, Complex.real_smul]
    push_cast
    ring
  obtain ⟨σ, hσ⟩ := hG.boxes
  obtain ⟨τ, hτ, hτ'⟩ := hT.boxes
  refine ⟨c, hcj, hc, hG.boxLabel, hcj ▸ hG.box, hcj ▸ hG.mark, ?_,
    (σ.symm.sumCongr (.refl _)).trans τ, fun i => ?_, hcj ▸ hτ'⟩
  · rw [hT.strings, image_union, hG.strings, hcj]
  · obtain ⟨a, rfl⟩ := σ.surjective i
    have h1 : (σ.symm.sumCongr (.refl _)).trans τ (.inl (σ a)) = τ (.inl a) :=
      congrArg (fun a => τ (.inl a)) (σ.symm_apply_apply a)
    rw [h1]
    obtain ⟨h2, h3, h4⟩ := hσ a
    obtain ⟨h5, h6, h7⟩ := hτ a
    have h8 : G.size (σ a).1.1 = A.size a.1 := congrArg Sigma.fst h2
    exact ⟨h2.trans (congrArg _ h5.symm), by rw [h6, h3, image_id], fun m m' hm =>
      (h7 (m.cast (by rw [h8])) m' hm).trans (h4 _ m rfl).symm⟩

end Checks.BoxTangle

end
