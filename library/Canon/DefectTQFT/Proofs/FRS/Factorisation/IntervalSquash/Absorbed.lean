/-
The absorbed filling of a cut sheet, squashed onto the connecting manifold of the sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.DiscSides
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.Main
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Filling
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# Squashed absorptions

Let `Q` map a filling on the connecting manifold of the cut sheet onto its gluing with a gluing
cobordism as an absorption does: with the fibres of the gluing, smooth across the discs in a
signed depth, keeping the collars near the old marks, the new points of the graph being coupons
across the discs.  With matched collars the gluing is then a filling on the connecting manifold of
the sheet: its figure is the squashed one, and the coupons lie straight across the middle disc.

## Main results

* `DefectTQFT.FRS.IntervalCut.IsSquashData.exists_squashed_absorption`: the filling.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR BordismB Manifold
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {r : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f r M N U U' ψ ψ'} {D : Double X} {D' : Double Y.sheet} {c : ℝ}
  {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ} {m : X.carrier → ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {e : U ≅ U'ᘁ} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {j : W.carrier → X.carrier × ℝ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {j' : W'.carrier → Y.sheet.carrier × ℝ}

namespace IntervalCut.IsSquashData

variable (hd : Y.IsSquashData D.height D'.height c S κ κ' m)

include hd

/-- **The squashed absorption.** -/
theorem exists_squashed_absorption (hH : Y.IsFoldedData θ e D D' P glue)
    (hW : D.IsConnectingManifold W j) (hW' : D'.IsConnectingManifold W' j') {ν δ : ℝ}
    (hν : 0 < ν) (hvert : Y.IsCapVertical κ' W' j' ν δ)
    (hmatch : ∀ p ∈ D.surface.marks, ∀ᶠ y in 𝓝 p.pt, ∀ s ∉ P.openCaps, glue s = y →
      ∀ σ ∈ Icc 0 δ, Y.squashRegion S κ κ' m (j' (W'.outCollar (halfLineMk σ, s))) =
        j (W.outCollar (halfLineMk σ, y)))
    {lam δ₁ : ℝ}
    (hdepth : ∀ b : Bool, ∀ x y σ : ℝ, x ^ 2 + y ^ 2 ≤ 1 / 2 → σ ∈ Icc 0 δ₁ →
      (x, y, side b * (chordRadius x y - σ)) ∈ ballPart (capHeights r b) ∧
        Y.squashRegion S κ κ' m
            (lensPoint (Y.cap b ∘ flatCoord) (κ' b) (x, y, side b * (chordRadius x y - σ))) =
          lensPoint (f ∘ flatCoord) κ (x, y, -(side b * (lam * σ))))
    (G' : CobordismGraph (S := DecoratedSurface.empty) (S' := D'.surface) W')
    (G₀ : DecoratedCobordism DecoratedSurface.empty D.surface)
    {Q : W'.carrier → G₀.toBordismB.carrier} (hQc : Continuous Q) (hQs : Surjective Q)
    (hQfib : ∀ z z', Q z = Q z' ↔
      z = z' ∨ ∃ s s', z = W'.outEnd s ∧ z' = W'.outEnd s' ∧ P.Identified s s')
    (hQout : ∀ s ∉ P.openCaps, Q (W'.outEnd s) = G₀.toBordismB.outEnd (glue s))
    (hsurj : ∀ y, ∃ s ∉ P.openCaps, glue s = y)
    (hprod : ∀ p ∈ D.surface.marks, ∃ a > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∃ s, s ∉ P.closedCaps ∧
      glue s = y ∧ ∀ t, 0 ≤ t → t < a →
        Q (W'.outCollar (halfLineMk t, s)) = G₀.toBordismB.outCollar (halfLineMk t, y))
    (hQloc : ∀ z ∈ G'.support, z ∉ (𝓡∂ (2 + 1)).boundary W'.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q z)
    {a s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hsδ : s ≤ δ) (hsδ₁ : ν * s ≤ δ₁)
    (hQsigned : ∀ i, ∀ t ∈ Icc (-s) s, ∀ w ∈ discSegment a,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
          Q (W'.outCollar (halfLineMk |z.1|, P.capCoord i (decide (0 ≤ z.1)) z.2))) (t, w))
    (hsupp : ∀ x ∈ G₀.graph.support, (∃ z ∈ G'.support, Q z = x) ∨
      ∃ i, ∃ t ∈ Icc (-s) s, ∃ w ∈ discSegment a,
        Q (W'.outCollar (halfLineMk |t|, P.capCoord i (decide (0 ≤ t)) w)) = x) :
    ∃ (E : G₀.toBordismB.carrier ≃ₜ W.carrier)
      (G : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) W),
      (∀ z, j (E (Q z)) = Y.squashRegion S κ κ' m (j' z)) ∧
      (∀ i, ∀ t ∈ Icc (-s) s, ∀ w : EuclideanSpace ℝ (Fin 2), w 0 ^ 2 + w 1 ^ 2 ≤ 1 / 2 →
        j (E (Q (W'.outCollar (halfLineMk |t|, P.capCoord i (decide (0 ≤ t)) w)))) =
          lensPoint (f ∘ flatCoord) κ (w 0, w 1, -(lam * ν * t))) ∧
      G₀.IsDiffeomorphic ⟨W, G, G₀.weight⟩ ∧ G.figure = G₀.graph.figure.map E := by
  have hseg : ∀ w ∈ discSegment a, w 0 ^ 2 + w 1 ^ 2 < 1 / 2 := fun w hw => by
    obtain ⟨h1, h0⟩ := mem_discSegment_iff.1 hw
    rw [h1]
    nlinarith [h0.1, h0.2, ha.1, ha.2]
  have hball : ∀ {w : EuclideanSpace ℝ (Fin 2)}, w 0 ^ 2 + w 1 ^ 2 ≤ 1 / 2 →
      w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun {w} hw =>
    mem_ball_of_sq_add_sq_lt_one (lt_of_le_of_lt hw (by norm_num))
  have habs : ∀ t : ℝ, side (decide (0 ≤ t)) * t = |t| ∧
      side (decide (0 ≤ t)) * |t| = t := fun t => by
    rcases le_or_gt 0 t with h | h
    · simp [side, h, abs_of_nonneg h]
    · simp [side, not_le.2 h, abs_of_neg h]
  have hbdy : (𝓡∂ (2 + 1)).boundary W'.carrier = range W'.outEnd :=
    BordismB.boundary_eq_range_outEnd W'
  have hreg : ∀ x ∈ G₀.graph.support, x ∉ (𝓡∂ (2 + 1)).boundary G₀.toBordismB.carrier →
      (∃ z, (𝓡∂ (2 + 1)).IsInteriorPoint z ∧ Q z = x ∧
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q z) ∨
      ∃ (i : Fin P.num) (u : EuclideanSpace ℝ (Fin 2))
        (g : ℝ × EuclideanSpace ℝ (Fin 2) → G₀.toBordismB.carrier),
        u 0 ^ 2 + u 1 ^ 2 < 1 / 2 ∧ g (0, u) = x ∧
          IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ g (0, u) ∧
          ∀ᶠ p in 𝓝 ((0 : ℝ), u), ∀ b, 0 ≤ side b * p.1 →
            g p = Q (W'.outCollar (halfLineMk (side b * p.1), P.capCoord i b p.2)) := by
    have hdisc : ∀ i, ∀ w ∈ discSegment a, ∀ x,
        Q (W'.outEnd (P.capCoord i true w)) = x →
        ∃ (i : Fin P.num) (u : EuclideanSpace ℝ (Fin 2))
          (g : ℝ × EuclideanSpace ℝ (Fin 2) → G₀.toBordismB.carrier),
          u 0 ^ 2 + u 1 ^ 2 < 1 / 2 ∧ g (0, u) = x ∧
            IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ g (0, u) ∧
            ∀ᶠ p in 𝓝 ((0 : ℝ), u), ∀ b, 0 ≤ side b * p.1 →
              g p = Q (W'.outCollar (halfLineMk (side b * p.1), P.capCoord i b p.2)) := by
      intro i w hw x hx
      refine ⟨i, w, fun z => Q (W'.outCollar (halfLineMk |z.1|,
        P.capCoord i (decide (0 ≤ z.1)) z.2)), hseg w hw, ?_, ?_, ?_⟩
      · simp only [abs_zero, le_refl, decide_true]
        exact hx
      · have h := hQsigned i 0 ⟨neg_nonpos.2 hs.le, hs.le⟩ w hw
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
        exact h
      · filter_upwards [((isOpen_lt (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
          p.2 0 ^ 2 + p.2 1 ^ 2) (by fun_prop) continuous_const).mem_nhds
          (show ((0 : ℝ), w) ∈ {p : ℝ × EuclideanSpace ℝ (Fin 2) |
            p.2 0 ^ 2 + p.2 1 ^ 2 < 1 / 2} from hseg w hw))] with p hp b hb
        obtain ⟨h1, -⟩ := habs p.1
        rcases eq_or_ne b (decide (0 ≤ p.1)) with rfl | hne
        · rw [h1]
        · have hp0 : p.1 = 0 := by
            cases b <;> simp [side] at hne hb <;> linarith
          simp only [hp0, abs_zero, mul_zero, le_refl, decide_true] at hne ⊢
          obtain rfl : b = false := by cases b <;> simp_all
          exact (hQfib _ _).2 (Or.inr ⟨_, _, rfl, rfl,
            P.identified_capCoord i (hball (le_of_lt hp))⟩)
    intro x hx hxb
    rcases hsupp x hx with ⟨z, hz, rfl⟩ | ⟨i, t, ht, w, hw, rfl⟩
    · by_cases hzb : z ∈ (𝓡∂ (2 + 1)).boundary W'.carrier
      swap
      · exact Or.inl ⟨z, ((𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint z).resolve_right hzb,
          rfl, hQloc z hz hzb⟩
      obtain ⟨y, rfl⟩ : z ∈ range W'.outEnd := hbdy ▸ hzb
      by_cases hy : y ∈ P.openCaps
      swap
      · exact absurd (outEnd_mem_boundary G₀.toBordismB (glue y)) (hQout y hy ▸ hxb)
      obtain ⟨p, hp, rfl⟩ := (G'.outEnd_mem_support_iff y).1 hz
      have hyc : p.pt ∈ P.closedCaps := by
        simp only [ArcPairs.openCaps, ArcPairs.closedCaps, mem_iUnion] at hy ⊢
        obtain ⟨i, b, q, ⟨hq, -⟩, e⟩ := hy
        exact ⟨i, b, q, hq, e⟩
      obtain ⟨⟨i, b⟩, hib⟩ := ArcPairs.mem_centres_of_mem_closedCaps hp hyc
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ discSegment a :=
        mem_discSegment_iff.2 ⟨rfl, by simp; linarith [ha.1], by simp; linarith [ha.1]⟩
      refine Or.inr (hdisc i 0 h0 _ ((hQfib _ _).2 ?_))
      rw [← hib]
      cases b
      · refine Or.inr ⟨_, _, rfl, rfl, ?_⟩
        have h := P.identified_capCoord i (w := 0) (Metric.mem_ball_self one_pos)
        simp only [ArcPairs.capCoord_zero] at h ⊢
        exact h
      · exact Or.inl (by simp only [ArcPairs.capCoord_zero])
    · rcases eq_or_ne t 0 with rfl | ht0
      · exact Or.inr (hdisc i w hw _ (by simp [BordismB.outEnd]))
      have hw1 := hball (hseg w hw).le
      refine Or.inl ⟨W'.outCollar (halfLineMk |t|, P.capCoord i (decide (0 ≤ t)) w), ?_, rfl, ?_⟩
      · refine ((𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
        obtain ⟨y, hy⟩ : W'.outCollar (halfLineMk |t|, P.capCoord i (decide (0 ≤ t)) w) ∈
            range W'.outEnd := hbdy ▸ hb
        have := congrArg (fun p => halfLineCoord p.1) (W'.injective_outCollar hy)
        simp only [halfLineCoord_mk_of_nonneg le_rfl,
          halfLineCoord_mk_of_nonneg (abs_nonneg t)] at this
        exact ht0 (abs_eq_zero.1 this.symm)
      · have hcoord : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
            (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
              W'.outCollar (halfLineMk |z.1|, P.capCoord i (decide (0 ≤ z.1)) z.2)) (t, w) := by
          have hprodmap : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
              (Prod.map id (P.capCoord i (decide (0 ≤ t)))) (halfLineMk |t|, w) :=
            ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _).prodMap
              (ArcPairs.isLocalDiffeomorphAt_capCoord hw1)
          have hline : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
              (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
                (halfLineMk (side (decide (0 ≤ t)) * p.1), p.2)) (t, w) := by
            rcases lt_or_gt_of_ne ht0 with h | h
            · have := isLocalDiffeomorphAt_prod_halfLineMk_sub (J := 𝓡 2)
                (N := EuclideanSpace ℝ (Fin 2)) (a := 0) (p := (t, w)) h
              simpa [side, not_le.2 h] using this
            · have := isLocalDiffeomorphAt_prod_halfLineMk_add (J := 𝓡 2)
                (N := EuclideanSpace ℝ (Fin 2)) (a := 0) (p := (t, w)) (by simpa using h)
              simpa [side, h.le] using this
          have h := (hline.comp _ _ (by simpa only [(habs t).1] using hprodmap)).comp _ _
            (W'.isLocalDiffeomorph_outCollar _)
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
          refine isLocalDiffeomorphAt_congr_of_eventuallyEq h ?_
          have hsign : ∀ᶠ z in 𝓝 (t, w), decide (0 ≤ z.1) = decide (0 ≤ t) := by
            rcases lt_or_gt_of_ne ht0 with h | h
            · filter_upwards [(continuous_fst.tendsto (t, w)).eventually (Iio_mem_nhds h)]
                with z hz
              simp [not_le.2 (show z.1 < 0 from hz), not_le.2 h]
            · filter_upwards [(continuous_fst.tendsto (t, w)).eventually (Ioi_mem_nhds h)]
                with z hz
              simp [le_of_lt (show 0 < z.1 from hz), h.le]
          filter_upwards [hsign] with z hz
          simp [hz, ← (habs z.1).1]
        exact isLocalDiffeomorphAt_of_eventually_comp_eq
          (j := fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
            W'.outCollar (halfLineMk |z.1|, P.capCoord i (decide (0 ≤ z.1)) z.2))
          hcoord (hQsigned i t ht w hw) (Eventually.of_forall fun _ => rfl)
  obtain ⟨E, G, hEj, hG, hfig⟩ := hd.exists_squashed_filling hH hW hW' hν (hs.trans_le hsδ)
    hvert G₀ hQc hQs hQfib (fun y => by
      obtain ⟨y', hy', rfl⟩ := hsurj y
      exact ⟨y', hy', rfl, hQout y' hy'⟩) hreg fun p hp => by
    obtain ⟨ε, hε, hev⟩ := hprod p hp
    refine ⟨min ε s, lt_min hε hs, ?_⟩
    filter_upwards [hev, hmatch p hp] with y ⟨y', hy', hgy, hQy⟩ hm σ h0 h1
    refine ⟨_, hQy σ h0 (h1.trans_le (min_le_left _ _)),
      hm y' (fun h => hy' ?_) hgy σ ⟨h0, (h1.trans_le (min_le_right _ _)).le.trans hsδ⟩⟩
    simp only [ArcPairs.openCaps, ArcPairs.closedCaps, mem_iUnion] at h ⊢
    obtain ⟨i, b, q, ⟨hq, -⟩, e⟩ := h
    exact ⟨i, b, q, hq, e⟩
  refine ⟨E, G, hEj, fun i t ht w hw => ?_, hG, hfig⟩
  have ht' : |t| ≤ s := abs_le.2 ht
  rw [hEj, hvert _ ⟨abs_nonneg t, ht'.trans hsδ⟩ (decide (0 ≤ t)) (w 0) (w 1) hw _
    (hd.incl_capCoord hH i _ (lt_of_le_of_lt hw (by norm_num))),
    (hdepth _ _ _ _ hw ⟨mul_nonneg hν.le (abs_nonneg t),
      (mul_le_mul_of_nonneg_left ht' hν.le).trans hsδ₁⟩).2]
  refine congrArg _ (Prod.ext rfl (Prod.ext rfl ?_))
  show -(side (decide (0 ≤ t)) * (lam * (ν * |t|))) = -(lam * ν * t)
  linear_combination (-(lam * ν)) * (habs t).2

end IntervalCut.IsSquashData

end DefectTQFT.FRS

end
