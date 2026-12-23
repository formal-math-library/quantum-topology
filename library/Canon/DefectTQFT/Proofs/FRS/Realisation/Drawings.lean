/-
All drawings of one divided net have equal vectors.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.Contents
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Resize
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.InteriorContent
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Ring

/-!
# Drawings of one division

Given that divided nets can be drawn with small discs, any two carried drawings of one divided net
have equal vectors.

## Main definitions

* `DefectTQFT.FRS.CanDraw P`: divided nets are drawn with discs as small as wished, the discs of
  bulk insertions and cuts across them given.

## Main results

* `DefectTQFT.Net.IsStar.exists_cut`: a curve across a star which misses the rays.
* `DefectTQFT.FRS.IsDrawnAlong.haveEqualVectors_of_division`.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology Real

noncomputable section

universe w v u

namespace DefectTQFT

namespace Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {n : ℕ}
  {G : Set X} {W : Disc X} {θ : Fin n → ℝ → ℝ}

/-- In a disc off the boundary a polar point is off the star when its angle is no lift. -/
theorem IsStar.polar_notMem (h : IsStar G W θ) {ρ t : ℝ} (hρ : ρ ∈ Ioc 0 W.radius)
    (hmem : polar W.centre ρ t ∈ closedBall W.centre W.radius ∩ upper)
    (ht : ∀ j, ∀ k : ℤ, t ≠ θ j ρ + k * (2 * π)) :
    W.coord.symm (polar W.centre ρ t) ∉ G := by
  intro hG
  have hx : W.coord.symm (polar W.centre ρ t) ∈ W.carrier := by
    rw [W.carrier_eq_image]
    exact mem_image_of_mem _ hmem
  have hr := (h.mem_iff hx).1 hG
  rw [W.coord.right_inv (W.mem_target hmem.1 hmem.2)] at hr
  obtain ⟨-, j, k, e⟩ := (polar_mem_rays_iff hρ.1).1 hr
  exact ht j k e

/-- **A cut through a star**: a smooth angle which is no lift of a ray's at any radius, avoiding
at one radius a given finite set of angles up to periods. -/
theorem IsStar.exists_cut (h : IsStar G W θ) {r : ℝ} (hr : r ∈ Icc 0 W.radius) {F : Set ℝ}
    (hF : F.Finite) :
    ∃ t : ℝ → ℝ, ContDiffOn ℝ ∞ t (Icc 0 W.radius) ∧
      (∀ ρ ∈ Icc 0 W.radius, ∀ j, ∀ k : ℤ, t ρ ≠ θ j ρ + k * (2 * π)) ∧
      ∀ α ∈ F, ∀ k : ℤ, t r ≠ α + k * (2 * π) := by
  obtain ⟨t₀, ht₀⟩ := ((countable_range fun p : Fin n × ℤ =>
    θ p.1 r + p.2 * (2 * π)).dense_compl ℝ).nonempty
  obtain ⟨a, b, -, -, ⟨ja, ka, rfl⟩, ⟨jb, kb, rfl⟩, -, hab⟩ :=
    exists_gap h.continuous h.separated h.pos hr (t := t₀) fun j k e => ht₀ ⟨(j, k), e.symm⟩
  set a := fun ρ => θ ja ρ + ka * (2 * π)
  set b := fun ρ => θ jb ρ + kb * (2 * π)
  have hlt : a r < b r := (hab r hr).1
  obtain ⟨z, ⟨hz₁, hz₂⟩, hz⟩ :
      ((Ioo (a r) (b r)) ∩ (⋃ α ∈ F, range fun k : ℤ => α + k * (2 * π))ᶜ).Nonempty :=
    ((hF.countable.biUnion fun α _ => countable_range _).dense_compl ℝ).inter_open_nonempty _
      isOpen_Ioo (nonempty_Ioo.2 hlt)
  set s := (z - a r) / (b r - a r) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨fun ρ => a ρ + s * (b ρ - a ρ), ?_, fun ρ hρ j k e => (hab ρ hρ).2 j k ?_,
    fun α hα k e => hz (mem_iUnion₂.2 ⟨α, hα, k, ?_⟩)⟩
  · exact ((h.smooth ja).add contDiffOn_const).add (contDiffOn_const.mul
      (((h.smooth jb).add contDiffOn_const).sub ((h.smooth ja).add contDiffOn_const)))
  · rw [← e]
    have := (hab ρ hρ).1
    exact ⟨by nlinarith, by nlinarith⟩
  · show α + (k : ℝ) * (2 * π) = z
    rw [← e]
    field_simp [hs, show b r - a r ≠ 0 by linarith]
    rw [hs, div_mul_cancel₀ _ (show b r - a r ≠ 0 by linarith)]
    ring

/-- Discs with the same chart, centre and radius are equal. -/
theorem Disc.eq_of_eq {W W' : Disc X} (h₁ : W.chart = W'.chart) (h₂ : W.centre = W'.centre)
    (h₃ : W.radius = W'.radius) : W = W' := by
  cases W; cases W'; subst h₁; subst h₂; subst h₃; rfl

end Net

namespace FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- From a carried drawing in the region every divided net is drawn likewise: with the discs away
from bulk insertions as small as wished, those of the bulk insertions and cuts across them given. -/
def CanDraw (P : Model D) : Prop :=
  ∀ {G₁ V₁ E₁ : Set X.carrier} {disc₁ : X.carrier → Net.Disc X.carrier} {K₁ : Network X},
    IsDrawnAlong P G₁ V₁ E₁ disc₁ K₁ → K₁.IsInRegion D → (∃ M, IsCarried D K₁ M) →
    ∀ {G V E : Set X.carrier}, Net.IsNet G → IsDivision (markSet X) G V E →
    ∀ (O : X.carrier → Set X.carrier), (∀ q ∈ V ∪ E, O q ∈ 𝓝 q) →
    ∀ (W : X.Bulk → Net.Disc X.carrier) (t : X.Bulk → ℝ → ℝ),
    (∀ b, (W b).chart = (P.zone b).chart ∧ (W b).centre = (P.zone b).centre ∧
      (P.zone b).radius < (W b).radius ∧ (W b).carrier ⊆ (𝓡∂ 2).interior X.carrier ∧
      (V ∪ E) ∩ (W b).carrier ⊆ {X.bulkPt b} ∧ (∀ x ∈ (W b).carrier, P.push x = x) ∧
      Net.CutsCleanly ∅ G (W b) ∧ ∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), Net.IsStar G (W b) θ) →
    (∀ b b', b ≠ b' → Disjoint (W b).carrier (W b').carrier) →
    (∀ b, ContDiffOn ℝ ∞ (t b) (Icc 0 (W b).radius) ∧
      (∀ ρ ∈ Ioc 0 (W b).radius,
        (W b).coord.symm (Net.polar (W b).centre ρ (t b ρ)) ∉ G) ∧
      (W b).coord.symm (Net.polar (W b).centre (P.zone b).radius (t b (P.zone b).radius)) ∉
        K₁.trace) →
    ∃ (disc : X.carrier → Net.Disc X.carrier) (K : Network X), IsDrawnAlong P G V E disc K ∧
      K.IsInRegion D ∧ (∃ M, IsCarried D K M) ∧
      (∀ q ∈ V ∪ E, q ∉ range X.bulkPt → (disc q).carrier ⊆ O q) ∧
      (∀ b, disc (X.bulkPt b) = W b) ∧
      ∀ b, ∀ ρ ∈ Icc (P.zone b).radius (W b).radius,
        P.push ((W b).coord.symm (Net.polar (W b).centre ρ (t b ρ))) ∉ K.trace

variable {P : Model D} {G V E : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' : Network X}

namespace IsDrawnAlong

/-- Discs at bulk insertions are off the boundary line of their charts. -/
theorem disc_off (hK : IsDrawnAlong P G V E disc K) (b : X.Bulk) :
    (disc (X.bulkPt b)).radius < (disc (X.bulkPt b)).centre 0 :=
  radius_lt_centre_of_interior (hK.inner _ (hK.bulkPt_mem_union b) (X.bulkPt_interior b)
    ((disc _).openPart_subset_carrier (disc _).centrePt_mem_openPart))

/-- The disc at a bulk insertion is wider than the zone. -/
theorem zone_lt_disc (hK : IsDrawnAlong P G V E disc K) (b : X.Bulk) :
    (P.zone b).radius < (disc (X.bulkPt b)).radius := by
  obtain ⟨hch, hce⟩ := hK.zone_chart b
  have hco : (disc (X.bulkPt b)).coord = (P.zone b).coord := by unfold Net.Disc.coord; rw [hch]
  have hmem := polar_mem_disc (W := P.zone b) (r := 0) (R := (P.zone b).radius)
    (P.radius_lt_centre b) le_rfl le_rfl (right_mem_Icc.2 (P.zone b).radius_pos.le) 0
  have hx : (P.zone b).coord.symm (Net.polar (P.zone b).centre (P.zone b).radius 0) ∈
      (P.zone b).carrier := by
    rw [(P.zone b).carrier_eq_image]
    exact mem_image_of_mem _ hmem
  have hd := mem_ball.1 (hK.zone_subset b hx).2
  rw [hco, (P.zone b).coord.right_inv ((P.zone b).mem_target hmem.1 hmem.2), hce, Net.dist_polar,
    abs_of_pos (P.zone b).radius_pos] at hd
  exact hd

/-- The angle at which a network crosses a zone. -/
theorem exists_exitAngles (hK : IsDrawnAlong P G V E disc K) (b : X.Bulk) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ t, (∀ α ∈ F, ∀ k : ℤ, t ≠ α + k * (2 * π)) →
      (P.zone b).coord.symm (Net.polar (P.zone b).centre (P.zone b).radius t) ∉ K.trace := by
  by_cases hex : ∃ α,
      (P.zone b).coord.symm (Net.polar (P.zone b).centre (P.zone b).radius α) ∈ K.trace
  swap
  · exact ⟨∅, finite_empty, fun t _ h => hex ⟨t, h⟩⟩
  obtain ⟨α, hα⟩ := hex
  refine ⟨{α}, finite_singleton α, fun t ht h => ?_⟩
  have htgt : ∀ s, Net.polar (P.zone b).centre (P.zone b).radius s ∈ (P.zone b).coord.target :=
    fun s => (P.zone b).subset_target (polar_mem_disc (r := 0) (R := (P.zone b).radius)
      (P.radius_lt_centre b) le_rfl le_rfl (right_mem_Icc.2 (P.zone b).radius_pos.le) s)
  have hrim : ∀ s, (P.zone b).coord.symm (Net.polar (P.zone b).centre (P.zone b).radius s) ∈
      (P.zone b).rim := fun s => by
    refine ⟨(P.zone b).coord_source ▸ (P.zone b).coord.map_target (htgt s), ?_⟩
    rw [mem_preimage, (P.zone b).coord.right_inv (htgt s), mem_sphere, Net.dist_polar,
      abs_of_pos (P.zone b).radius_pos]
  have he := congrArg (P.zone b).coord ((hK.zone_exit b).1 ⟨hα, hrim α⟩ ⟨h, hrim t⟩)
  rw [(P.zone b).coord.right_inv (htgt α), (P.zone b).coord.right_inv (htgt t)] at he
  obtain ⟨k, hk⟩ := Net.dir_eq_dir_iff.1 (smul_right_injective Net.Plane
    (P.zone b).radius_pos.ne' (add_left_cancel he))
  exact ht α rfl k hk

/-- **All carried drawings of one divided net have equal vectors.** -/
theorem haveEqualVectors_of_division (hex : CanExchange Z P) (hdraw : CanDraw P)
    (hG : Net.IsNet G) (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D)
    (hKc : ∃ M, IsCarried D K M) (hK' : IsDrawnAlong P G V E disc' K') (hK'r : K'.IsInRegion D)
    (hK'c : ∃ M, IsCarried D K' M) : HaveEqualVectors Z.map Z.unit D K K' := by
  classical
  -- the smaller and the larger of the two discs at each bulk insertion
  set W : X.Bulk → Net.Disc X.carrier := fun b =>
    if (disc (X.bulkPt b)).radius ≤ (disc' (X.bulkPt b)).radius then disc (X.bulkPt b)
    else disc' (X.bulkPt b) with hW
  set W₁ : X.Bulk → Net.Disc X.carrier := fun b =>
    if (disc (X.bulkPt b)).radius ≤ (disc' (X.bulkPt b)).radius then disc' (X.bulkPt b)
    else disc (X.bulkPt b) with hW₁
  have hcases : ∀ b, (W b = disc (X.bulkPt b) ∧ W₁ b = disc' (X.bulkPt b) ∨
      W b = disc' (X.bulkPt b) ∧ W₁ b = disc (X.bulkPt b)) ∧
      (W b).radius ≤ (W₁ b).radius := fun b => by
    by_cases h : (disc (X.bulkPt b)).radius ≤ (disc' (X.bulkPt b)).radius
    · simp only [hW, hW₁, if_pos h, true_and, and_self, true_or]
      exact h
    · simp only [hW, hW₁, if_neg h, true_and, and_self, or_true]
      exact (not_le.1 h).le
  have hstar₁ : ∀ b, ∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), Net.IsStar G (W₁ b) θ := fun b =>
    (hcases b).1.elim (fun h => h.2 ▸ hK'.star _ (hK'.bulkPt_mem_union b))
      fun h => h.2 ▸ hK.star _ (hK.bulkPt_mem_union b)
  choose n ϑ hϑ using hstar₁
  choose F hF hexit using fun b => hK.exists_exitAngles b
  have hzone : ∀ {d : X.carrier → Net.Disc X.carrier} {N : Network X},
      IsDrawnAlong P G V E d N → ∀ b, (P.zone b).radius < (d (X.bulkPt b)).radius ∧
        (d (X.bulkPt b)).radius < (d (X.bulkPt b)).centre 0 :=
    fun hN b => ⟨hN.zone_lt_disc b, hN.disc_off b⟩
  have hWsub : ∀ b, (P.zone b).radius < (W b).radius ∧ (W₁ b).radius < (W₁ b).centre 0 := fun b =>
    (hcases b).1.elim (fun h => ⟨h.1 ▸ (hzone hK b).1, h.2 ▸ (hzone hK' b).2⟩)
      fun h => ⟨h.1 ▸ (hzone hK' b).1, h.2 ▸ (hzone hK b).2⟩
  choose t ht hoffG hexit' using fun b => (hϑ b).exists_cut (r := (P.zone b).radius)
    ⟨(P.zone b).radius_pos.le, ((hWsub b).1.trans_le (hcases b).2).le⟩ (hF b)
  have hchart : ∀ b, (W₁ b).chart = (P.zone b).chart ∧ (W₁ b).centre = (P.zone b).centre ∧
      (W b).chart = (P.zone b).chart ∧ (W b).centre = (P.zone b).centre := fun b => by
    rcases (hcases b).1 with h | h <;> rw [h.1, h.2] <;>
      exact ⟨(IsDrawnAlong.zone_chart (by assumption) b).1,
        (IsDrawnAlong.zone_chart (by assumption) b).2,
        (IsDrawnAlong.zone_chart (by assumption) b).1,
        (IsDrawnAlong.zone_chart (by assumption) b).2⟩
  have hcoW : ∀ b, (W b).coord = (W₁ b).coord ∧ (W₁ b).coord = (P.zone b).coord := fun b => by
    obtain ⟨h1, -, h3, -⟩ := hchart b
    constructor <;> unfold Net.Disc.coord <;> [rw [h1, h3]; rw [h1]]
  obtain ⟨disc₀, K₀, hK₀, hK₀r, hK₀c, hO, hW₀, hcut₀⟩ := hdraw hK hKr hKc hG hK.division
    (fun q => (disc q).openPart ∩ (disc' q).openPart)
    (fun q hq => ((disc q).isOpen_openPart.inter (disc' q).isOpen_openPart).mem_nhds
      ⟨hK.mem_openPart hq, hK'.mem_openPart hq⟩) W t
    (fun b => by
      have key : ∀ {d : X.carrier → Net.Disc X.carrier} {N : Network X},
          IsDrawnAlong P G V E d N → (d (X.bulkPt b)).chart = (P.zone b).chart ∧
          (d (X.bulkPt b)).centre = (P.zone b).centre ∧
          (P.zone b).radius < (d (X.bulkPt b)).radius ∧
          (d (X.bulkPt b)).carrier ⊆ (𝓡∂ 2).interior X.carrier ∧
          (V ∪ E) ∩ (d (X.bulkPt b)).carrier ⊆ {X.bulkPt b} ∧
          (∀ x ∈ (d (X.bulkPt b)).carrier, P.push x = x) ∧
          Net.CutsCleanly ∅ G (d (X.bulkPt b)) ∧
          ∃ (m : ℕ) (θ : Fin m → ℝ → ℝ), Net.IsStar G (d (X.bulkPt b)) θ := fun {d N} hN =>
        ⟨(hN.zone_chart b).1, (hN.zone_chart b).2, (hzone hN b).1,
          hN.inner _ (hN.bulkPt_mem_union b) (X.bulkPt_interior b),
          fun q hq => by
            by_contra hne
            exact disjoint_left.1 (hN.apart q hq.1 _ (hN.bulkPt_mem_union b) hne)
              ((d q).openPart_subset_carrier (hN.mem_openPart hq.1)) hq.2,
          hN.zone_rest b, hN.cuts _ (hN.bulkPt_mem_union b), hN.star _ (hN.bulkPt_mem_union b)⟩
      rcases (hcases b).1 with h | h
      · rw [h.1]; exact key hK
      · rw [h.1]; exact key hK')
    (fun b b' hne => by
      have hne' : X.bulkPt b ≠ X.bulkPt b' := fun e => hne (X.bulkPt_injective e)
      rcases (hcases b).1 with h | h <;> rcases (hcases b').1 with h' | h' <;> rw [h.1, h'.1]
      · exact hK.apart _ (hK.bulkPt_mem_union b) _ (hK.bulkPt_mem_union b') hne'
      · rcases le_total (disc (X.bulkPt b')).radius (disc' (X.bulkPt b')).radius with hle | hle
        · have := Net.Disc.eq_of_eq ((hK'.zone_chart b').1.trans (hK.zone_chart b').1.symm)
            ((hK'.zone_chart b').2.trans (hK.zone_chart b').2.symm)
            (le_antisymm (by have := (hcases b').2; rwa [h'.1, h'.2] at this) hle)
          rw [this]
          exact hK.apart _ (hK.bulkPt_mem_union b) _ (hK.bulkPt_mem_union b') hne'
        · refine (hK.apart _ (hK.bulkPt_mem_union b) _ (hK.bulkPt_mem_union b') hne').mono_right
            fun x hx => ?_
          obtain ⟨e1, e2⟩ := hK'.zone_chart b'
          obtain ⟨f1, f2⟩ := hK.zone_chart b'
          refine ⟨by rw [f1, ← e1]; exact hx.1, ?_⟩
          have hco : (disc (X.bulkPt b')).coord = (disc' (X.bulkPt b')).coord := by
            unfold Net.Disc.coord; rw [f1, e1]
          rw [mem_preimage, hco, f2, ← e2]
          exact closedBall_subset_closedBall hle hx.2
      · rcases le_total (disc' (X.bulkPt b')).radius (disc (X.bulkPt b')).radius with hle | hle
        · have := Net.Disc.eq_of_eq ((hK.zone_chart b').1.trans (hK'.zone_chart b').1.symm)
            ((hK.zone_chart b').2.trans (hK'.zone_chart b').2.symm)
            (le_antisymm (by have := (hcases b').2; rwa [h'.1, h'.2] at this) hle)
          rw [this]
          exact hK'.apart _ (hK'.bulkPt_mem_union b) _ (hK'.bulkPt_mem_union b') hne'
        · refine (hK'.apart _ (hK'.bulkPt_mem_union b) _ (hK'.bulkPt_mem_union b') hne').mono_right
            fun x hx => ?_
          obtain ⟨e1, e2⟩ := hK.zone_chart b'
          obtain ⟨f1, f2⟩ := hK'.zone_chart b'
          refine ⟨by rw [f1, ← e1]; exact hx.1, ?_⟩
          have hco : (disc' (X.bulkPt b')).coord = (disc (X.bulkPt b')).coord := by
            unfold Net.Disc.coord; rw [f1, e1]
          rw [mem_preimage, hco, f2, ← e2]
          exact closedBall_subset_closedBall hle hx.2
      · exact hK'.apart _ (hK'.bulkPt_mem_union b) _ (hK'.bulkPt_mem_union b') hne')
    (fun b => by
      refine ⟨(ht b).mono (Icc_subset_Icc_right (hcases b).2), fun ρ hρ => ?_, ?_⟩
      · rw [(hcoW b).1, (hchart b).2.2.2, ← (hchart b).2.1]
        exact (hϑ b).polar_notMem ⟨hρ.1, hρ.2.trans (hcases b).2⟩ (polar_mem_disc (r := 0)
          (hWsub b).2 le_rfl le_rfl ⟨hρ.1.le, hρ.2.trans (hcases b).2⟩ _)
          (hoffG b ρ ⟨hρ.1.le, hρ.2.trans (hcases b).2⟩)
      · rw [(hcoW b).1, (hcoW b).2, (hchart b).2.2.2]
        exact hexit b _ (hexit' b))
  -- enlarged to the discs of either drawing
  have henlarge : ∀ {d : X.carrier → Net.Disc X.carrier} {N : Network X},
      IsDrawnAlong P G V E d N →
      (∀ q ∈ V ∪ E, q ∉ range X.bulkPt → (disc₀ q).carrier ⊆ (d q).openPart) →
      (∀ b, d (X.bulkPt b) = W b ∨ d (X.bulkPt b) = W₁ b) →
      IsDrawnAlong P G V E d K₀ := by
    intro d N hN hsub hb
    have hbulk : ∀ b, (disc₀ (X.bulkPt b)).carrier ⊆ (d (X.bulkPt b)).openPart ∨
        d (X.bulkPt b) = disc₀ (X.bulkPt b) := fun b => by
      rw [hW₀ b]
      rcases hb b with h | h
      · exact Or.inr h
      rcases (hcases b).2.lt_or_eq with hlt | heq
      · refine Or.inl fun x hx => ?_
        rw [h]
        refine ⟨by rw [(hchart b).1, ← (hchart b).2.2.1]; exact hx.1, ?_⟩
        rw [mem_preimage, ← (hcoW b).1, (hchart b).2.1, ← (hchart b).2.2.2]
        exact mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt hlt)
      · exact Or.inr (h.trans (Net.Disc.eq_of_eq ((hchart b).1.trans (hchart b).2.2.1.symm)
          ((hchart b).2.1.trans (hchart b).2.2.2.symm) heq.symm))
    have hsub' : ∀ q ∈ V ∪ E, (disc₀ q).carrier ⊆ (d q).openPart ∨ d q = disc₀ q := by
      intro q hq
      by_cases hqb : q ∈ range X.bulkPt
      · obtain ⟨b, rfl⟩ := hqb
        exact hbulk b
      · exact Or.inl (hsub q hq hqb)
    refine hK₀.resize d hsub' hN.centre hN.star hN.apart hN.cuts hN.marks_centre hN.inner
      hN.zone_chart hN.zone_rest fun b => ?_
    have hle : (d (X.bulkPt b)).radius ≤ (W₁ b).radius := by
      rcases hb b with h | h
      · exact (le_of_eq (congrArg Net.Disc.radius h)).trans (hcases b).2
      · exact le_of_eq (congrArg Net.Disc.radius h)
    refine ⟨t b, (ht b).mono fun ρ hρ => ⟨(P.zone b).radius_pos.le.trans hρ.1, hρ.2.trans hle⟩,
      fun ρ hρ => ⟨?_, ?_⟩⟩
    swap
    · have hρ₁ : ρ ∈ Ioc 0 (W₁ b).radius :=
        ⟨(P.zone b).radius_pos.trans_le hρ.1, hρ.2.trans hle⟩
      rw [← (hcoW b).2, ← (hchart b).2.1]
      exact (hϑ b).polar_notMem hρ₁ (polar_mem_disc (r := 0) (hWsub b).2 le_rfl le_rfl
        ⟨hρ₁.1.le, hρ₁.2⟩ _) (hoffG b ρ ⟨hρ₁.1.le, hρ₁.2⟩)
    rw [← (hcoW b).2, ← (hcoW b).1, ← (hchart b).2.2.2]
    rcases le_or_gt ρ (W b).radius with hle | hlt
    · exact hcut₀ b ρ ⟨hρ.1, hle⟩
    · have hd : d (X.bulkPt b) = W₁ b := (hb b).resolve_left fun h =>
        hlt.not_ge (hρ.2.trans_eq (congrArg Net.Disc.radius h))
      have hρ₁ : ρ ≤ (W₁ b).radius := hρ.2.trans_eq (congrArg Net.Disc.radius hd)
      have hρ0 : 0 < ρ := (P.zone b).radius_pos.trans_le hρ.1
      set x := (W b).coord.symm (Net.polar (W b).centre ρ (t b ρ)) with hx
      have hxG : x ∉ G := by
        rw [hx, (hcoW b).1, (hchart b).2.2.2, ← (hchart b).2.1]
        exact (hϑ b).polar_notMem ⟨hρ0, hρ₁⟩ (polar_mem_disc (r := 0) (hWsub b).2 le_rfl le_rfl
          ⟨hρ0.le, hρ₁⟩ _) (hoffG b ρ ⟨hρ0.le, hρ₁⟩)
      obtain ⟨hball, hup⟩ := polar_mem_disc (W := W₁ b) (r := 0) (hWsub b).2 le_rfl le_rfl
        (show ρ ∈ Icc 0 (W₁ b).radius from ⟨hρ0.le, hρ₁⟩) (t b ρ)
      have hxeq : x = (W₁ b).coord.symm (Net.polar (W₁ b).centre ρ (t b ρ)) := by
        rw [hx, (hcoW b).1, (hchart b).2.2.2, (hchart b).2.1]
      have hxc : x ∈ (W₁ b).carrier := by
        rw [hxeq, (W₁ b).carrier_eq_image]
        exact mem_image_of_mem _ ⟨hball, hup⟩
      refine fun hT => hxG ((hK₀.trace_eq x fun h => ?_).1 hT)
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 h
      rcases eq_or_ne q (X.bulkPt b) with rfl | hne
      · rw [hW₀ b] at hxq
        have hd' := mem_ball.1 hxq.2
        rw [(hcoW b).1, hxeq, (W₁ b).coord.right_inv ((W₁ b).mem_target hball hup),
          (hchart b).2.2.2, ← (hchart b).2.1, Net.dist_polar, abs_of_pos hρ0] at hd'
        linarith
      · refine disjoint_left.1 (hN.apart q hq _ (hN.bulkPt_mem_union b) hne) ?_ (hd.symm ▸ hxc)
        rcases hsub' q hq with h' | h'
        · exact (d q).openPart_subset_carrier (h' ((disc₀ q).openPart_subset_carrier hxq))
        · exact h'.symm ▸ (disc₀ q).openPart_subset_carrier hxq
  have h1 := henlarge hK (fun q hq hb => (hO q hq hb).trans inter_subset_left) fun b =>
    (hcases b).1.imp (fun h => h.1.symm) fun h => h.2.symm
  have h2 := henlarge hK' (fun q hq hb => (hO q hq hb).trans inter_subset_right) fun b => by
    rcases (hcases b).1 with h | h
    exacts [Or.inr h.2.symm, Or.inl h.1.symm]
  exact (hK.haveEqualVectors hex hG hKr hKc h1 hK₀r hK₀c fun _ _ => rfl).trans
    (h2.haveEqualVectors hex hG hK₀r hK₀c hK' hK'r hK'c fun _ _ => rfl)

end IsDrawnAlong

end FRS

end DefectTQFT

end
