/-
The germs along the edge of a taut piece are injective in its open side.
-/
import Canon.KnotFloer.Proofs.Fibred.GermCollar
import Canon.KnotFloer.Proofs.Fibred.Inclusions
import Canon.Lemmas.FloerApplications.FibredDetection.InjectiveOnto
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.PartsRetreat

/-!
# Germs along the edge of a taut piece

A small germ along `R₋` is pushed across the band and along the fibres onto `R₋`, and `R₋` is
lifted back into it, so that the germ is a retract of `R₋` up to homotopy.  So in a taut piece
with sutures, none filled, whose small germs are onto in the open side, the small germs are
equivalences into the open side on fundamental groupoids.  This is what the slab step needs of
the children of a cut.

## Main results

* `FarFloer.FibredDetection.eventually_exists_maps_sideGerm`
* `FarFloer.FibredDetection.eventually_isGroupoidEquiv_sideGerms`
-/

noncomputable section

open Set Filter Topology Function
open Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A small germ along `R₋` is mapped to `R₋`, homotopically to its inclusion in the piece, and
`R₋` back into the germ, so that the composite is homotopic to the identity. -/
theorem eventually_exists_maps_sideGerm (P : Piece N) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ (ρ : C(↥(sideGerm P.height P.sign η), P.rMinus))
        (L : C(P.rMinus, ↥(sideGerm P.height P.sign η))),
        (L.comp ρ).Homotopic (ContinuousMap.id _) ∧
          ((ContinuousMap.inclusion (show P.rMinus ⊆ P.side from fun _ hx => hx.1.ge)).comp
            ρ).Homotopic (ContinuousMap.inclusion
              (show sideGerm P.height P.sign η ⊆ P.side from fun _ hx => hx.1.le)) := by
  classical
  obtain ⟨ε, r, c, U, hε, hU, hEU, hr, hrE, hrid, hc, hc0, hch, hcr⟩ := exists_collar P
  obtain ⟨F, V, hF0, -, hFs, hV, hBV, hlin⟩ := P.exists_bandFlow
  have hdiff : ContinuousOn (fun x => |P.sign (r x) - P.sign x|) U :=
    ((P.continuous_sign.comp_continuousOn hr).sub P.continuous_sign.continuousOn).abs
  obtain ⟨δ, hδ, hδU⟩ := P.isCompactSide.exists_pos_sub
    ((hdiff.isOpen_inter_preimage hU (isOpen_Iio (a := (1 / 4 : ℝ)))).inter
      (hV.union (isOpen_lt (continuous_const (y := (3 / 4 : ℝ))) P.continuous_sign.abs)))
    fun y hy => ⟨⟨hEU hy, by simp [hrid y hy]⟩, (le_or_gt |P.sign y| (3 / 4)).imp
      (fun h => hBV ⟨hy, h.trans (by norm_num)⟩) fun h => h⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hδ hε) (by norm_num : (0 : ℝ) < 1 / 2))]
    with η hη
  obtain ⟨hη0, hη'⟩ := hη
  rw [lt_min_iff, lt_min_iff] at hη'
  obtain ⟨⟨hηδ, hηε⟩, hη2⟩ := hη'
  have hnear : ∀ {x}, 0 ≤ P.height x → P.height x ≤ η →
      x ∈ U ∧ |P.sign (r x) - P.sign x| < 1 / 4 ∧ (|P.sign x| ≤ 3 / 4 → x ∈ V) :=
    fun {x} h0 hle => by
      obtain ⟨⟨hxU, hxd⟩, hxV⟩ := (hδU η hη0.le hηδ.le).2 ⟨h0, hle⟩
      exact ⟨hxU, hxd, fun h => hxV.resolve_right fun h' => absurd h (not_le.2 h')⟩
  -- lowering the sign in the band
  let S : I × N → N := fun p => F (-(p.1 * max 0 (P.sign p.2 + 1 / 2))) p.2
  have hSc : Continuous S := hFs.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.max ((P.continuous_sign.comp continuous_snd).add continuous_const))).neg
        |>.prodMk continuous_snd)
  have hS : ∀ {x}, 0 ≤ P.height x → P.height x ≤ η → P.sign x ≤ η → ∀ u : I,
      P.height (S (u, x)) = P.height x ∧ P.sign (S (u, x)) ≤ P.sign x ∧
        (u = 1 → P.sign (S (u, x)) ≤ -(1 / 2)) := by
    intro x h0 hle hs u
    rcases le_or_gt (P.sign x + 1 / 2) 0 with h | h
    · simp only [S, max_eq_left h, mul_zero, neg_zero, hF0]
      exact ⟨trivial, le_rfl, fun _ => by linarith⟩
    set m := P.sign x + 1 / 2 with hm
    have hu : (u : ℝ) * m ≤ m := mul_le_of_le_one_left h.le u.2.2
    have hu0 : 0 ≤ (u : ℝ) * m := mul_nonneg u.2.1 h.le
    have hlow := hlin x (-m) 0 ⟨by linarith, le_rfl⟩ (fun t ht ⟨e1, e2⟩ =>
      (hnear (e1 ▸ h0) (e1 ▸ hle)).2.2 (by
        rw [e2, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (-(u * m)) ⟨by linarith, by linarith⟩
    have hmax : max 0 (P.sign x + 1 / 2) = m := max_eq_right h.le
    simp only [S, hmax]
    refine ⟨hlow.1, by linarith [hlow.2], fun hu1 => ?_⟩
    rw [hlow.2, hu1, hm]
    simp
  have hS0 : ∀ x, S (0, x) = x := fun x => by simp [S, hF0]
  set G := sideGerm P.height P.sign η
  have hG : ∀ {x}, x ∈ G → 0 ≤ P.height x ∧ P.height x ≤ η ∧ P.sign x ≤ η :=
    fun hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  have hR : ∀ {y}, y ∈ P.rMinus → 0 ≤ P.height y ∧ P.height y ≤ η ∧ P.sign y ≤ η :=
    fun hy => ⟨hy.1.ge, hy.1.le.trans hη0.le, hy.2.trans hη0.le⟩
  -- the pushed point and its foot
  have hfoot : ∀ {x}, x ∈ G → S (1, x) ∈ U ∧ r (S (1, x)) ∈ P.edge ∧
      P.sign (r (S (1, x))) ≤ -(1 / 4) := fun {x} hx => by
    obtain ⟨h0, hle, hs⟩ := hG hx
    obtain ⟨e1, -, e3⟩ := hS h0 hle hs 1
    obtain ⟨h1, h2, -⟩ := hnear (e1 ▸ h0) (e1 ▸ hle)
    exact ⟨h1, hrE h1, by linarith [(abs_lt.1 h2).2, e3 rfl]⟩
  -- lifts of the lower part of the edge
  have hlift : ∀ {y t}, y ∈ P.edge → t ∈ Icc (0 : ℝ) η → P.sign y ≤ -(1 / 4) →
      P.height (c (y, t)) = t ∧ P.sign (c (y, t)) < 0 := fun {y t} hy ht hs => by
    obtain ⟨e1, e2, -⟩ := hch y hy t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨-, h2, -⟩ := hnear (x := c (y, t)) (by rw [e1]; exact ht.1)
      (by rw [e1]; exact ht.2)
    rw [e2] at h2
    exact ⟨e1, by linarith [(abs_lt.1 h2).1]⟩
  have hliftG : ∀ {y t}, y ∈ P.edge → t ∈ Ioo (0 : ℝ) η → P.sign y ≤ -(1 / 4) →
      c (y, t) ∈ G := fun {y t} hy ht hs => by
    obtain ⟨e1, e2⟩ := hlift hy (Ioo_subset_Icc_self ht) hs
    exact ⟨by rw [e1]; exact ht.1, by rw [e1]; exact ht.2, e2.trans hη0⟩
  have hmid : η / 2 ∈ Ioo (0 : ℝ) η := ⟨half_pos hη0, half_lt_self hη0⟩
  have hρc : Continuous fun x : G => r (S (1, (x : N))) :=
    hr.comp_continuous (hSc.comp (continuous_const.prodMk continuous_subtype_val))
      fun x => (hfoot x.2).1
  let ρ : C(↥G, P.rMinus) := ⟨fun x => ⟨r (S (1, x)), (hfoot x.2).2.1, by
    linarith [(hfoot x.2).2.2]⟩, hρc.subtype_mk _⟩
  have hpush : ∀ (u : I) {y}, y ∈ P.rMinus → S (u, y) ∈ P.edge ∧ P.sign (S (u, y)) ≤ P.sign y :=
    fun u y hy => by
      obtain ⟨e1, e2, -⟩ := hS (hR hy).1 (hR hy).2.1 (hR hy).2.2 u
      exact ⟨e1.trans hy.1, e2⟩
  have hlow : ∀ {y}, y ∈ P.rMinus → P.sign (S (1, y)) ≤ -(1 / 4) := fun {y} hy => by
    linarith [(hS (hR hy).1 (hR hy).2.1 (hR hy).2.2 1).2.2 rfl]
  have hcc : ∀ {Y : Type} [TopologicalSpace Y] {f : Y → N} {g : Y → ℝ}, Continuous f →
      Continuous g → (∀ y, f y ∈ P.edge) → (∀ y, g y ∈ Icc 0 η) →
      Continuous fun y => c (f y, g y) := fun hf hg hfe hgI =>
    hc.comp_continuous (hf.prodMk hg) fun y =>
      ⟨hfe y, by linarith [(hgI y).1], (hgI y).2.trans_lt hηε⟩
  let L : C(P.rMinus, ↥G) := ⟨fun y => ⟨c (S (1, y), η / 2),
      hliftG (hpush 1 y.2).1 hmid (hlow y.2)⟩,
    (hcc (hSc.comp (continuous_const.prodMk continuous_subtype_val)) continuous_const
      (fun y => (hpush 1 y.2).1) fun _ => Ioo_subset_Icc_self hmid).subtype_mk _⟩
  -- homotopies
  have hhgt : ∀ {x}, x ∈ G → P.height (S (1, x)) = P.height x := fun hx =>
    (hS (hG hx).1 (hG hx).2.1 (hG hx).2.2 1).1
  have hback : ∀ {x}, x ∈ G → c (r (S (1, x)), P.height x) = S (1, x) := fun {x} hx => by
    have h := (hcr _ (hfoot hx).1).2
    rwa [hhgt hx] at h
  have hSG : ∀ (u : I) (x : G), S (u, x) ∈ G := fun u x => by
    obtain ⟨e1, e2, -⟩ := hS (hG x.2).1 (hG x.2).2.1 (hG x.2).2.2 u
    exact ⟨e1 ▸ x.2.1, e1 ▸ x.2.2.1, e2.trans_lt x.2.2.2⟩
  -- the identity to the push, within the germ
  let M₁ : C(↥G, ↥G) := ⟨fun x => ⟨S (1, x), hSG 1 x⟩,
    (hSc.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have h₁ : (ContinuousMap.id ↥G).Homotopic M₁ := ⟨
    { toFun := fun p => ⟨S (p.1, p.2), hSG _ _⟩
      continuous_toFun := (hSc.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hS0 _)
      map_one_left := fun x => rfl }⟩
  -- to the middle height along the fibres
  let M₂ : C(↥G, ↥G) := ⟨fun x => ⟨c (r (S (1, x)), η / 2),
      hliftG (hfoot x.2).2.1 hmid (hfoot x.2).2.2⟩,
    (hcc hρc continuous_const (fun x => (hfoot x.2).2.1)
      fun _ => Ioo_subset_Icc_self hmid).subtype_mk _⟩
  let t : I × G → ℝ := fun p => (1 - p.1) * P.height p.2 + p.1 * (η / 2)
  have htc : Continuous t :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (P.continuous_height.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have ht : ∀ p, t p ∈ Ioo 0 η := fun p => by
    have h := (convex_Ioo (0 : ℝ) η) (show P.height p.2 ∈ Ioo 0 η from ⟨p.2.2.1, p.2.2.2.1⟩) hmid
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
    simpa [t] using h
  have h₂ : M₁.Homotopic M₂ := ⟨
    { toFun := fun p => ⟨c (r (S (1, p.2)), t p),
        hliftG (hfoot p.2.2).2.1 (ht p) (hfoot p.2.2).2.2⟩
      continuous_toFun := (hcc (hρc.comp continuous_snd) htc (fun p => (hfoot p.2.2).2.1)
        fun p => Ioo_subset_Icc_self (ht p)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by simpa [t, M₁] using hback x.2)
      map_one_left := fun x => Subtype.ext (by simp [t, M₂]) }⟩
  -- the foot pushed
  have h₃ : M₂.Homotopic (L.comp ρ) := ⟨
    { toFun := fun p => ⟨c (S (p.1, r (S (1, p.2))), η / 2),
        hliftG (hpush p.1 (ρ p.2).2).1 hmid
          ((hpush p.1 (ρ p.2).2).2.trans (hfoot p.2.2).2.2)⟩
      continuous_toFun := (hcc (hSc.comp (continuous_fst.prodMk (hρc.comp continuous_snd)))
        continuous_const (fun p => (hpush p.1 (ρ p.2).2).1)
          fun _ => Ioo_subset_Icc_self hmid).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by simp [M₂, hS0])
      map_one_left := fun x => rfl }⟩
  refine ⟨ρ, L, (h₁.trans (h₂.trans h₃)).symm, ?_⟩
  -- in the piece the push goes down to the foot
  have hside : ∀ p : I × G, (1 - (p.1 : ℝ)) * P.height p.2 ∈ Icc 0 η := fun p =>
    ⟨mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.2.1.le,
      (mul_le_of_le_one_left p.2.2.1.le (sub_le_self (1 : ℝ) p.1.2.1)).trans p.2.2.2.1.le⟩
  have hmem : ∀ p : I × G, c (r (S (1, p.2)), (1 - p.1) * P.height p.2) ∈ P.side := fun p => by
    show 0 ≤ P.height _
    rw [(hlift (hfoot p.2.2).2.1 (hside p) (hfoot p.2.2).2.2).1]
    exact (hside p).1
  have h₄ : ((ContinuousMap.inclusion (show G ⊆ P.side from fun _ hx => hx.1.le)).comp
      M₁).Homotopic ((ContinuousMap.inclusion
        (show P.rMinus ⊆ P.side from fun _ hx => hx.1.ge)).comp ρ) := ⟨
    { toFun := fun p => ⟨c (r (S (1, p.2)), (1 - p.1) * P.height p.2), hmem p⟩
      continuous_toFun := (hcc (hρc.comp continuous_snd)
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (P.continuous_height.comp (continuous_subtype_val.comp continuous_snd)))
        (fun p => (hfoot p.2.2).2.1) hside).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by
        show c _ = S (1, (x : N))
        simpa using hback x.2)
      map_one_left := fun x => Subtype.ext (by
        show c _ = r (S (1, (x : N)))
        simpa using hc0 _ (hfoot x.2).2.1) }⟩
  exact h₄.symm.trans (((ContinuousMap.Homotopic.refl _).comp h₁).symm.trans
    (by rw [ContinuousMap.comp_id]))

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The identity is injective on fundamental groups. -/
private theorem injective_map_id {A : Set N} (x : A) :
    Injective (FundamentalGroup.map (ContinuousMap.id A) x) := by
  refine (fundamentalGroup_map_injective_iff _ _).2 fun q hq => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk p => exact hq

/-- The small germs of a piece are injective on fundamental groups in the open side, if `R₋` is
in the side; and then they are equivalences when they are onto. -/
private theorem eventually_isGroupoidEquiv_sideGerm (P : Piece N)
    (hr : Chartwise.DiscsRetreat P.side P.rMinus)
    (hg : IsGermOnto P.height P.sign) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsGroupoidEquiv (sideGerm P.height P.sign η) {x | 0 < P.height x} := by
  filter_upwards [hg, eventually_exists_maps_sideGerm P] with η hη ⟨ρ, L, hLρ, hρ⟩
  refine hη.1.isGroupoidEquiv_of_injective fun x => ?_
  have hid := injective_map_id x
  have h1 := fundamentalGroup_map_injective_of_homotopic hLρ.symm hid
  have h2 : Injective (FundamentalGroup.map ρ x) := fun a b hab => h1 (by
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply, hab])
  have hRs : P.rMinus ⊆ P.side := fun _ hy => hy.1.ge
  have h3 : Injective (FundamentalGroup.map ((ContinuousMap.inclusion hRs).comp ρ) x) := by
    intro a b hab
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at hab
    exact h2 (injective_map_inclusion_of_discsRetreat hr hRs _ hab)
  have hOs : {y | 0 < P.height y} ⊆ P.side := fun y (hy : 0 < P.height y) => hy.le
  have h4 := fundamentalGroup_map_injective_of_homotopic hρ h3
  intro a b hab
  apply h4
  show FundamentalGroup.map ((ContinuousMap.inclusion hOs).comp
    (ContinuousMap.inclusion hη.1.subset)) x a = FundamentalGroup.map
      ((ContinuousMap.inclusion hOs).comp (ContinuousMap.inclusion hη.1.subset)) x b
  rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply, hab]

/-- **The germs of a taut piece are equivalences.**  In a taut piece with sutures, none filled,
whose small germs are onto in the open side, they are equivalences into it. -/
theorem eventually_isGroupoidEquiv_sideGerms (hN : IsOrientableManifold 3 N) {P : Piece N}
    (hP : P.IsTaut) (hne : P.sutures.Nonempty) (hf : P.filled = ∅)
    (hg : IsGermOnto P.height P.sign) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsGroupoidEquiv (sideGerm P.height P.sign η) {x | 0 < P.height x} ∧
      IsGroupoidEquiv (sideGerm P.height (-P.sign) η) {x | 0 < P.height x} := by
  have hrm := hP.discsRetreat_rMinus_diff_filled hN hne
  have hrp := hP.discsRetreat_rPlus_diff_filled hN hne
  rw [hf, sdiff_empty] at hrm hrp
  have hR : P.neg.rMinus = P.rPlus := by
    ext x
    simp [Piece.rPlus, Piece.rMinus, Piece.neg]
  exact (eventually_isGroupoidEquiv_sideGerm P hrm hg).and
    (eventually_isGroupoidEquiv_sideGerm P.neg (hR.symm ▸ hrp) hg.neg)

end FarFloer.FibredDetection

end
