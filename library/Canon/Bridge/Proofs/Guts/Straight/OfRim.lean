/-
Bands straight at the rims made straight.
-/
import Canon.Bridge.Proofs.Guts.Straight.SlabProduct
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.BandsExistence

/-!
# Bands straight at the rims made straight

Bands that are straight at the rims are made straight against a disc system by an isotopy that
fixes the boundary and is supported near the middle discs: slab by slab the collar coordinates
are made smooth at the crossings of the rim and the bands are then straightened in the slab.

## Main results

* `SkeinStructure.Guts.exists_keepsSet_isStraight_of_rim`
* `SkeinStructure.Guts.IsBandFamily.exists_keepsSet_isStraight_of_rim`
-/

open Set Filter Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P T : Set X} {m : ℕ} {base : Set ℂ}

/-- A stage that fixes a point keeps it in or out of the moved set. -/
theorem mem_image_iff_of_fixed {e : X ≃ₜ X} {x : X} (hx : e x = x) : x ∈ e '' T ↔ x ∈ T := by
  conv_lhs => rw [← hx]
  exact e.injective.mem_set_image

/-- The crossings of one rim made smooth one after another. -/
theorem exists_keepsSet_crossings [T2Space X] (hPc : IsClosed P)
    (hsub : P ⊆ TopManifold.boundary 3 X) (D : DiscSystem P m) (i : Fin m)
    {c : ↥base × ℝ → X} (hc : IsBandChart P T base c) (hT : D.IsRimStraight T) {d : ℝ}
    (hd : 0 < d) (Q : Finset (closedBall (0 : ℂ) 1))
    (hQ : ∀ z ∈ Q, ‖(z : ℂ)‖ = 1 ∧ D.slab i (z, 0) ∈ T) :
    ∃ (h : I → X ≃ₜ X) (c' : ↥base × ℝ → X), KeepsSet P h ∧
      (∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x) ∧
      (∀ t, ∀ x ∉ D.slab i '' {p | |p.2| < d}, h t x = x) ∧
      IsBandChart P (h 1 '' T) base c' ∧ ∀ z ∈ Q, IsCrossingChart D i z c' := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Homeomorph.refl X, c, ⟨continuous_snd, rfl, fun _ => image_id P⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl,
      by rwa [show ⇑(Homeomorph.refl X) '' T = T from image_id T], by simp⟩
  | @insert z Q hzQ ih =>
    obtain ⟨h, c', hK, hb, hout, hc', hcr⟩ := ih fun w hw => hQ w (Finset.mem_insert_of_mem hw)
    obtain ⟨hz1, hzT⟩ := hQ z (Finset.mem_insert_self z Q)
    have hz0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hz1]; exact one_ne_zero)
    have hedge : ((z : ℂ) ^ D.sides i).im ≠ 0 := fun h0 => hT.notMem_corner i z hz1 h0 hzT
    -- the other crossings are far
    obtain ⟨ε, hε, hwidth⟩ := hT.exists_width
    have hfin : {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1 ∧ D.slab i (w, 0) ∈ T}.Finite := by
      refine Set.Finite.of_finite_image (f := fun w => D.slab i (w, 0)) (hT.finite.subset ?_) ?_
      · rintro _ ⟨w, ⟨hw1, hwT⟩, rfl⟩
        exact ⟨⟨hwT, mem_iUnion.2 ⟨i, (w, 0), rfl, rfl⟩⟩, (D.slab_mem_boundary_iff i _).2 hw1⟩
      · exact fun a _ b _ hab => congrArg Prod.fst ((D.isOpenEmbedding_slab i).injective hab)
    obtain ⟨δ, hδ, hfar⟩ : ∃ δ > (0 : ℝ), ∀ w : closedBall (0 : ℂ) 1,
        ‖(w : ℂ)‖ = 1 → D.slab i (w, 0) ∈ T → dist w z < 2 * δ → w = z := by
      obtain ⟨ρ, hρ, hρ'⟩ := Metric.isOpen_iff.1
        (hfin.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl z (fun h => h.2 rfl)
      refine ⟨ρ / 2, by positivity, fun w hw1 hwT hwd => by_contra fun hne => ?_⟩
      exact hρ' (show w ∈ ball z ρ by rw [mem_ball]; linarith) ⟨⟨hw1, hwT⟩, hne⟩
    set U : Set SlabModel := {q | dist q.1 z < δ ∧ |q.2| < d}
    have hU : IsOpen U := (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
    have hmemT : ∀ x ∈ TopManifold.boundary 3 X, x ∈ h 1 '' T ↔ x ∈ T := fun x hx =>
      mem_image_iff_of_fixed (hb 1 x hx)
    have hax : ∀ᶠ q in 𝓝 ((z, (0 : ℝ)) : SlabModel), ‖(q.1 : ℂ)‖ = 1 →
        (D.slab i q ∈ h 1 '' T ↔ ((q.1 : ℂ) / (z : ℂ)).arg = 0) := by
      have h1 : ∀ᶠ q in 𝓝 ((z, (0 : ℝ)) : SlabModel), dist q.1 z < 2 * δ ∧ |q.2| < ε :=
        ((isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds
          ⟨by simp [hδ], by simpa using hε⟩
      filter_upwards [h1] with q hq hq1
      rw [hmemT _ ((D.slab_mem_boundary_iff i q).2 hq1), ← Prod.mk.eta (p := q),
        hwidth i q.1 q.2 hq1 hq.2.le]
      refine ⟨fun hqT => by rw [hfar q.1 hq1 hqT hq.1, div_self hz0, Complex.arg_one],
        fun harg => ?_⟩
      have : (q.1 : ℂ) / (z : ℂ) = 1 :=
        Complex.ext_norm_arg (by simp [hq1, hz1]) (by rw [harg, Complex.arg_one])
      rwa [show q.1 = z from Subtype.ext ((div_eq_one_iff_eq hz0).1 this)]
    obtain ⟨g, c'', hgK, hgb, hgout, hc'', hcc, hgz⟩ := exists_keepsSet_crossing hPc hsub D i
      (u := (z : ℂ)) (z := z) rfl hz1 hedge hc'
      ((hmemT _ ((D.slab_mem_boundary_iff i _).2 hz1)).2 hzT) hax
      (O := D.slab i '' U) (((D.isOpenEmbedding_slab i).isOpenMap U hU).mem_nhds
        ⟨(z, 0), ⟨by simp [hδ], by simpa using hd⟩, rfl⟩)
    refine ⟨fun t => (h t).trans (g t), c'', hK.trans hgK, fun t x hx => ?_, fun t x hx => ?_,
      ?_, fun w hw => ?_⟩
    · show g t (h t x) = x
      rw [hb t x hx, hgb t x hx]
    · show g t (h t x) = x
      rw [hout t x hx, hgout t x fun ⟨q, hq, hqx⟩ => hx ⟨q, hq.2, hqx⟩]
    · show IsBandChart P ((g 1 ∘ h 1) '' T) base c''
      rwa [image_comp]
    · rcases Finset.mem_insert.1 hw with rfl | hwQ
      · exact hgz
      · obtain ⟨hw1, hwT⟩ := hQ w hw
        have hW : IsOpen {q : SlabModel | δ < dist q.1 z} :=
          isOpen_lt continuous_const (continuous_fst.dist continuous_const)
        refine (hcr w hwQ).congr ((D.isOpenEmbedding_slab i).isOpenMap _ hW) rfl
          ⟨(w, 0), ?_, rfl⟩ fun p hp => hcc p ?_
        · show δ < dist w z
          by_contra hle
          exact hzQ (hfar w hw1 hwT (by linarith) ▸ hwQ)
        · obtain ⟨q, hq, hqp⟩ := hp
          rintro ⟨q', hq', hqp'⟩
          obtain rfl := (D.isOpenEmbedding_slab i).injective (hqp'.trans hqp.symm)
          exact (lt_irrefl δ) (lt_trans (show δ < dist q'.1 z from hq) hq'.1)

/-- **Bands straight at the rims made straight**, fixing the boundary, by a motion near the
middle discs. -/
theorem exists_keepsSet_isStraight_of_rim (hX : IsPared P) (D : DiscSystem P m)
    {c : ↥base × ℝ → X} (hc : IsBandChart P T base c) (hT : D.IsRimStraight T) {d : ℝ}
    (hd : 0 < d) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ (∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x) ∧
      (∀ t x, (∀ i, x ∉ D.slab i '' {p | |p.2| < d}) → h t x = x) ∧
      D.IsStraight (h 1 '' T) := by
  classical
  have := hX.t2Space
  have hsub := hX.subset_boundary
  suffices key : ∀ s : Finset (Fin m), ∃ (h : I → X ≃ₜ X) (c' : ↥base × ℝ → X), KeepsSet P h ∧
      (∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x) ∧
      (∀ t x, (∀ i, x ∉ D.slab i '' {p | |p.2| < d}) → h t x = x) ∧
      IsBandChart P (h 1 '' T) base c' ∧ ∀ i ∈ s,
      (∃ ε > (0 : ℝ), ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), |t| ≤ ε →
        (D.slab i (z, t) ∈ h 1 '' T ↔ D.slab i (z, 0) ∈ h 1 '' T)) ∧
      ∃ (a b : ℕ) (α : Fin a → C(I, closedBall (0 : ℂ) 1))
        (γ : Fin b → C(Circle, closedBall (0 : ℂ) 1)),
        (∀ j, IsEmbedding (α j)) ∧ (∀ j, IsEmbedding (γ j)) ∧
        Pairwise (fun j j' => Disjoint (range (α j)) (range (α j'))) ∧
        Pairwise (fun j j' => Disjoint (range (γ j)) (range (γ j'))) ∧
        (∀ j j', Disjoint (range (α j)) (range (γ j'))) ∧
        (∀ j s, ‖((α j s : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) ∧
        (∀ j u, ‖((γ j u : closedBall (0 : ℂ) 1) : ℂ)‖ < 1) ∧
        {z | D.slab i (z, 0) ∈ h 1 '' T} = (⋃ j, range (α j)) ∪ ⋃ j, range (γ j) by
    obtain ⟨h, c', hK, hb, hout, -, hdone⟩ := key Finset.univ
    refine ⟨h, hK, hb, hout, ⟨fun i z hz h0 hm => hT.notMem_corner i z hz h0 ?_, ?_,
      fun i => (hdone i (Finset.mem_univ i)).2⟩⟩
    · exact (mem_image_iff_of_fixed (hb 1 _ ((D.slab_mem_boundary_iff i _).2 hz))).1 hm
    · choose ε hε hprod using fun i => (hdone i (Finset.mem_univ i)).1
      obtain ⟨e, he⟩ := (((Finset.eventually_all Finset.univ).2 fun i _ =>
        eventually_le_nhds (hε i)).filter_mono nhdsWithin_le_nhds |>.and
          (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
      exact ⟨e, he.2, fun i z t ht => hprod i z t (ht.trans (he.1 i (Finset.mem_univ i)))⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Homeomorph.refl X, c, ⟨continuous_snd, rfl, fun _ => image_id P⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl,
      by rwa [show ⇑(Homeomorph.refl X) '' T = T from image_id T], by simp⟩
  | @insert i s his ih =>
    obtain ⟨h, c₁, hK, hb, hout, hc₁, hdone⟩ := ih
    set T₁ := h 1 '' T
    have hT₁mem : ∀ x ∈ TopManifold.boundary 3 X, x ∈ T₁ ↔ x ∈ T := fun x hx =>
      mem_image_iff_of_fixed (hb 1 x hx)
    have hT₁ : D.IsRimStraight T₁ := by
      obtain ⟨ε, hε, hw⟩ := hT.exists_width
      refine ⟨hT.finite.subset fun x hx => ⟨⟨(hT₁mem x hx.2).1 hx.1.1, hx.1.2⟩, hx.2⟩,
        fun j z hz h0 hm => hT.notMem_corner j z hz h0
          ((hT₁mem _ ((D.slab_mem_boundary_iff j _).2 hz)).1 hm), ε, hε, fun j z t hz ht => ?_⟩
      rw [hT₁mem _ ((D.slab_mem_boundary_iff j (z, t)).2 hz),
        hT₁mem _ ((D.slab_mem_boundary_iff j (z, 0)).2 hz)]
      exact hw j z t hz ht
    have hfin : {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1 ∧ D.slab i (w, 0) ∈ T₁}.Finite := by
      refine Set.Finite.of_finite_image (f := fun w => D.slab i (w, 0)) (hT₁.finite.subset ?_) ?_
      · rintro _ ⟨w, ⟨hw1, hwT⟩, rfl⟩
        exact ⟨⟨hwT, mem_iUnion.2 ⟨i, (w, 0), rfl, rfl⟩⟩, (D.slab_mem_boundary_iff i _).2 hw1⟩
      · exact fun a _ b _ hab => congrArg Prod.fst ((D.isOpenEmbedding_slab i).injective hab)
    obtain ⟨g, c₂, hgK, hgb, hgout, hc₂, hcross⟩ := exists_keepsSet_crossings hX.isClosed hsub D i
      hc₁ hT₁ hd hfin.toFinset fun z hz => hfin.mem_toFinset.1 hz
    have hgmem : ∀ x ∈ TopManifold.boundary 3 X, x ∈ g 1 '' T₁ ↔ x ∈ T₁ := fun x hx =>
      mem_image_iff_of_fixed (hgb 1 x hx)
    obtain ⟨k, hkK, hkb, hkout, hprod, harcs⟩ := exists_straight_slab hX.isClosed hsub D i hc₂
      (hfin.subset fun w hw => ⟨hw.1, (hgmem _ ((D.slab_mem_boundary_iff i _).2 hw.1)).1 hw.2⟩)
      (by
        obtain ⟨ε, hε, hw⟩ := hT₁.exists_width
        exact ⟨ε, hε, fun z t hz ht => by
          rw [hgmem _ ((D.slab_mem_boundary_iff i (z, t)).2 hz),
            hgmem _ ((D.slab_mem_boundary_iff i (z, 0)).2 hz)]
          exact hw i z t hz ht⟩)
      (fun z hz hzT => hcross z (hfin.mem_toFinset.2
        ⟨hz, (hgmem _ ((D.slab_mem_boundary_iff i _).2 hz)).1 hzT⟩)) hd
    have himg : (((h 1).trans (g 1)).trans (k 1)) '' T = k 1 '' (g 1 '' T₁) := by
      show (k 1 ∘ g 1 ∘ h 1) '' T = _
      rw [image_comp, image_comp]
    refine ⟨fun t => ((h t).trans (g t)).trans (k t), k 1 ∘ c₂, (hK.trans hgK).trans hkK,
      fun t x hx => ?_, fun t x hx => ?_, ?_, fun j hj => ?_⟩
    · show k t (g t (h t x)) = x
      rw [hb t x hx, hgb t x hx, hkb t x hx]
    · show k t (g t (h t x)) = x
      rw [hout t x hx, hgout t x (hx i), hkout t x (hx i)]
    · show IsBandChart P ((((h 1).trans (g 1)).trans (k 1)) '' T) base _
      rw [himg]
      exact hc₂.map (k 1) (mem_curves_iff_of_image_eq (k 1) (hkK.2.2 1))
    show (∃ ε > (0 : ℝ), ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), |t| ≤ ε →
      (D.slab j (z, t) ∈ (((h 1).trans (g 1)).trans (k 1)) '' T ↔
        D.slab j (z, 0) ∈ (((h 1).trans (g 1)).trans (k 1)) '' T)) ∧ _
    simp only [himg]
    rcases Finset.mem_insert.1 hj with rfl | hjs
    · exact ⟨hprod, harcs⟩
    · have hji : j ≠ i := fun hji => his (hji ▸ hjs)
      have hsame : ∀ q, D.slab j q ∈ k 1 '' (g 1 '' T₁) ↔ D.slab j q ∈ T₁ := fun q => by
        have hnot : D.slab j q ∉ D.slab i '' {p | |p.2| < d} := fun hmem =>
          DiscSystem.slab_notMem_range hji q (image_subset_range _ _ hmem)
        rw [mem_image_iff_of_fixed (hkout 1 _ hnot), mem_image_iff_of_fixed (hgout 1 _ hnot)]
      obtain ⟨⟨ε, hε, hp⟩, harc⟩ := hdone j hjs
      refine ⟨⟨ε, hε, fun z t ht => by rw [hsame, hsame]; exact hp z t ht⟩, ?_⟩
      simp only [hsame]
      exact harc

/-- **Families straight at the rims made straight.** -/
theorem IsBandFamily.exists_keepsSet_isStraight_of_rim (hX : IsPared P) (D : DiscSystem P m)
    {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q)
    (hT : D.IsRimStraight (bandUnion a q)) {d : ℝ} (hd : 0 < d) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ (∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x) ∧
      (∀ t x, (∀ i, x ∉ D.slab i '' {p | |p.2| < d}) → h t x = x) ∧
      D.IsStraight (h 1 '' bandUnion a q) := by
  have := hX.t2Space
  obtain ⟨base, c, hc⟩ := H.exists_isBandChart
  exact SkeinStructure.Guts.exists_keepsSet_isStraight_of_rim hX D hc hT hd

end SkeinStructure.Guts

end
