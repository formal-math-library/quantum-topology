import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarWallsCorners
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedClauses
import Canon.CobordismSingularities.Structured.Proofs.Excision.NestedCollar

/-!
# The collars of the lower strata of the family given by an identification

A point next to a lower stratum is a point of a product with a link which lies in the collar of
a stratum of that link: offsets with a small radial coordinate come from points of links with a
small one, and near the corners the walls move with it.  So the strata there are the products of
the lower stratum with the cones on its links.

## Main results

* `CobordismSingularities.Collar.exists_offset_width`: small offsets come from small points.
* `CobordismSingularities.Collar.collar_castSucc_identifiedFamily`: the collars of lower strata.
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (radialCoord_notMem)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep Walls IsWalls
  IsTranslated IsOver IsLinkData IsLinkFamily forgetCollar mkValue mkValue_eq_iff codim strata
  coneSet productSet)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  (hk : k < n) (hσ : IsClassConfig σ) (hω : IsIdentification σ ω)

include hk hσ hω in
/-- **Small offsets come from small points of links.** Near a time and parameter an offset with
small radial coordinate at a corner comes from a point of the link with small one. -/
theorem exists_offset_width (hL : IsLinkFamily X) (i : Fin k) {δ : ℝ} (hδ : 0 < δ)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ β, ∀ w ∈ identifiedReps σ ω β k,
      timeParam w.1 ∈ O → ∀ j : Fin (k + 1), (j : ℕ) ≤ i → ∀ e pt,
        ((e, 0), (pt, 0)) ∈ w.2.walls j → pt (radialCoord (k + 1) i) < c →
          e (radialCoord k i) < δ := by
  refine exists_width_of_eventually (P := fun w c ↦ ∀ j : Fin (k + 1), (j : ℕ) ≤ i → ∀ e pt,
    ((e, 0), (pt, 0)) ∈ w.2.walls j → pt (radialCoord (k + 1) i) < c →
      e (radialCoord k i) < δ) hk hσ
    (fun w c c' hle h j hj e pt hm hlt ↦ h j hj e pt hm (hlt.trans_le hle))
    (fun β w hw ↦ ?_) hq₀
  obtain ⟨U, hUo, hfU, C, hC, hlink⟩ := hL.compact (Fin.last k) w.2.frame
  have hwalls := hω.walls β k w hw
  -- near the representative and the width zero, for all points of the compact set
  have hev : ∀ᶠ x : (Point n a.len × X.Frame (Fin.last k).succ) × ℝ in
      𝓝 ((w.1, w.2.frame), 0), ∀ j : Fin (k + 1), (j : ℕ) ≤ i → ∀ e ∈ C,
        ∀ w' ∈ identifiedReps σ ω β k, w'.1 = x.1.1 → w'.2.frame = x.1.2 → ∀ pt,
          ((e, 0), (pt, 0)) ∈ w'.2.walls j → pt (radialCoord (k + 1) i) < x.2 →
            e (radialCoord k i) < δ := by
    refine eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 fun hj ↦
      hC.eventually_forall_of_forall_eventually fun e _ ↦ ?_
    rcases lt_or_ge (e (radialCoord k i)) δ with hlt | hge
    · filter_upwards [((continuous_apply (radialCoord k i)).comp
        continuous_snd).continuousAt.eventually_lt continuousAt_const hlt] with z hz
      exact fun _ _ _ _ _ _ _ ↦ hz
    obtain ⟨G, hGc, hGe⟩ := (hω.regular j).1
    by_cases hlk : (w.2.frame, e) ∈
        {x : X.Frame (Fin.last k).succ × (ℕ → ℝ) | ∃ r, (x.2, r) ∈ X.link (Fin.last k) x.1 j}
    · obtain ⟨r, hr⟩ := hlk
      obtain ⟨⟨pt₀, V₀⟩, h₀⟩ := (hwalls.domain j e 0).2 ⟨r, hr, Submodule.zero_mem _⟩
      have hmem : ((((w.1, w.2.frame), (e, 0)), (pt₀, V₀)) : ((Point n a.len ×
          X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ))) ∈
          {q | ∃ β c, ∃ z ∈ identifiedReps σ ω β c,
            z.1 = q.1.1.1 ∧ z.2.frame = q.1.1.2 ∧ (q.1.2, q.2) ∈ z.2.walls j} :=
        ⟨β, k, w, hw, rfl, rfl, h₀⟩
      have hpos : 0 < pt₀ (radialCoord (k + 1) i) := by
        refine lt_of_le_of_ne (hω.nonneg β k w hw j _ h₀ _ (by
          simp only [radialCoord]
          omega)) fun h0 ↦ ?_
        have := (hω.corner β k w hw i j hj _ h₀).2 h0.symm
        exact absurd (this ▸ hge) (not_le.2 hδ)
      have hev := eventually_nhdsWithin_iff.1 ((hGc _ ⟨_, hmem, rfl⟩).eventually
        ((((continuous_apply (radialCoord (k + 1) i)).comp continuous_fst).continuousAt
          (x := G ((w.1, w.2.frame), (e, 0)))).eventually_const_lt (show
            pt₀ (radialCoord (k + 1) i) / 2 < (G ((w.1, w.2.frame), (e, 0))).1
              (radialCoord (k + 1) i) by rw [← hGe _ hmem]; linarith)))
      have hι : Continuous fun z : ((Point n a.len × X.Frame (Fin.last k).succ) × ℝ) ×
          (ℕ → ℝ) ↦ ((z.1.1, (z.2, (0 : Ambient n))) :
            (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) := by fun_prop
      filter_upwards [(hι.continuousAt (x := (((w.1, w.2.frame), 0), e))).eventually hev,
        (continuous_snd.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
          (show (0 : ℝ) < pt₀ (radialCoord (k + 1) i) / 2 by linarith)] with z hz hzw w' hw'
      intro h₁ h₂ pt hm hlt
      have hm' : ((((z.1.1, (z.2, 0)), (pt, 0))) : ((Point n a.len ×
          X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ))) ∈
          {q | ∃ β c, ∃ z ∈ identifiedReps σ ω β c,
            z.1 = q.1.1.1 ∧ z.2.frame = q.1.1.2 ∧ (q.1.2, q.2) ∈ z.2.walls j} :=
        ⟨β, k, w', hw', h₁, h₂, hm⟩
      have h := hz ⟨_, hm', rfl⟩
      rw [← hGe _ hm'] at h
      exact absurd (h.trans hlt) (not_lt.2 hzw.le)
    · filter_upwards [((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd).continuousAt (x := (((w.1, w.2.frame), (0 : ℝ)), e))
        ((hL.isClosed (Fin.last k) j).isOpen_compl.mem_nhds hlk)] with z hz w' hw'
      intro h₁ h₂ pt hm
      obtain ⟨r, hr, -⟩ := ((hω.walls β k w' hw').domain j z.2 0).1 ⟨_, hm⟩
      exact absurd ⟨r, (h₂ ▸ hr : (z.2, r) ∈ X.link (Fin.last k) z.1.1.2 j)⟩ hz
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨Z, hZ, F, hF, hZF⟩ := mem_nhds_prod_iff.1 hA
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
  have hhalf : ε / 2 ∈ B := hεB (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [hZ, IsClassConfigPart.eventually_exists_smul_mem hk hσ hw
    (Structured.Excision.Rep.continuous_frame_vec.fst.continuousAt.preimage_mem_nhds
      (x := w.2) (inter_mem hF (hUo.mem_nhds hfU)))] with q hqZ hq w' hw' h₁ j hj e pt hm hlt
  obtain ⟨g, hgF, hgU⟩ := hq β w' hw' h₁
  have hm' : ((e, 0), (pt, 0)) ∈ (g • w'.2).walls j := by
    rw [Structured.Excision.Rep.mem_smul_walls, map_zero]
    exact hm
  obtain ⟨r, hr, -⟩ := ((hω.walls β k _ (hω.smul_mem hw' g)).domain j e 0).1 ⟨_, hm'⟩
  exact hAB (mk_mem_prod (hZF (mk_mem_prod hqZ hgF)) hhalf) j hj e (hlink _ hgU j _ hr) (w'.1, _)
    (hω.smul_mem hw' g) h₁ rfl pt hm' hlt

/-- **The collars of the lower strata.** Near a time and parameter, where the radial coordinate
of a lower stratum is small, the strata of the family given by an identification are the products
of that stratum with the cones on its links. -/
theorem collar_castSucc_identifiedFamily (hX : IsLinkData X) (hL : IsLinkFamily X) {β : Fin m}
    (i : Fin k) {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : Point n a.len × ConfigValue X,
      timeParam z.1 ∈ O → codim z.2 ≤ (i : ℕ) →
        z.1.1.1 (radialCoord (k + 1) i) < c →
          (z ∈ strata (forgetCollar (identifiedFamily hk hσ hω hX hL)) β ↔
            z ∈ coneSet i.castSucc
              (strata (forgetCollar (identifiedFamily hk hσ hω hX hL)) β)) := by
  -- the widths
  obtain ⟨O₁, hO₁, hq₁, c₁, hc₁, htr⟩ := hω.translated i q₀ hq₀
  obtain ⟨O₂, hO₂, hq₂, c₂, hc₂, hcol⟩ := exists_width_identifiedReps (ω := ω) hk hσ
    (P := fun f c ↦ ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
      ∀ (j : Fin ((i : ℕ) + 1)) e
        (r : StratumRep (X.cutLength (Fin.last k)) (j.castLE (Nat.succ_le_succ i.isLt.le))),
        e (radialCoord k i) < c →
          ((e, r) ∈ X.link (Fin.last k) (g • f) (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
            ∃ e₀, ∃ r₀ : StratumRep (X.cutLength (Fin.last k)) i.succ,
              (e₀, r₀) ∈ X.link (Fin.last k) (g • f) i.succ ∧
              ∃ e' r', (e', r') ∈ (X.cutLength (Fin.last k)).link i r₀.frame j ∧
                ∃ (a : ℝ) (p : ℕ → ℝ),
                0 ≤ a ∧
                IsOver (r₀.addRadial k) e' r' p r ∧ e = p + Pi.single (radialCoord k i) a + e₀))
    (fun f c c' hle ⟨g, h⟩ ↦ ⟨g, fun j e r he ↦ h j e r (he.trans_le hle)⟩)
    (fun g f c ⟨g', h⟩ ↦ ⟨g' * g, by simpa only [mul_smul] using h⟩)
    (fun f₀ ↦ by
      obtain ⟨U, hU, hfU, c, hc, h⟩ := hL.collar (Fin.last k) f₀
      refine ⟨U, hU, hfU, c, hc, fun f hf ↦ ⟨1, ?_⟩⟩
      simp only [one_smul]
      exact h f hf i) hq₀
  obtain ⟨O₃, hO₃, hq₃, c₃, hc₃, hoff⟩ :=
    exists_offset_width hk hσ hω hL i (lt_min hc₁ hc₂) hq₀
  have hrad : radialCoord (k + 1) (i : ℕ) ∉ stratumCoords (k + 1) ((i : ℕ) + 1) :=
    radialCoord_notMem i.castSucc
  have hback : ∀ {w : Point n a.len × StratumRep X (Fin.last k).succ},
      w ∈ identifiedReps σ ω β k → w.1.1.1 (radialCoord (k + 1) (i : ℕ)) = 0 :=
    fun hw ↦ apply_eq_zero_of_mem_identifiedReps hw (radialCoord_notMem_collarCoords i.isLt)
  -- walls over the points of the stratum
  have hwalls : ∀ {w : Point n a.len × StratumRep X (Fin.last k).succ},
      w ∈ identifiedReps σ ω β k → ∀ {e₀ pt₀ : ℕ → ℝ}
        {r₀ : StratumRep (X.cutLength (Fin.last k)) i.succ} {r₁ : StratumRep X i.castSucc.succ},
        (e₀, r₀) ∈ X.link (Fin.last k) w.2.frame i.succ → IsOver w.2 e₀ r₀ pt₀ r₁ →
          IsWalls i.castSucc r₁ ∧ pt₀ (radialCoord (k + 1) (i : ℕ)) = 0 :=
    fun {w} hw {e₀ pt₀ r₀ r₁} hr₀ h₀ ↦
      ⟨IsWalls.of_isOver (I := Fin.last k) (i := i) hX hL (hω.walls β k w hw) hr₀ h₀
        (hω.nested β k w hw i e₀ r₀ hr₀), (hω.support β k w hw _ _ h₀.offset _ hrad).1⟩
  refine ⟨O₁ ∩ O₂ ∩ O₃, (hO₁.inter hO₂).inter hO₃, ⟨⟨hq₁, hq₂⟩, hq₃⟩, min c₃ (min c₁ c₂),
    lt_min hc₃ (lt_min hc₁ hc₂), fun z hzO hzc hzr ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · rw [strata_identifiedFamily] at hz
    rcases mem_identifiedStrata_codim hz with
      ⟨hc', -⟩ | ⟨-, w, hw, j, e, rL, hrL, pt, r', hover, hz₁, hz₂⟩
    · omega
    have hjle : (j : ℕ) ≤ i := by
      rw [hz₂] at hzc
      exact hzc
    obtain ⟨j, rfl⟩ : ∃ j' : Fin ((i : ℕ) + 1), j'.castLE (Nat.succ_le_succ i.isLt.le) = j :=
      ⟨⟨j, Nat.lt_succ_of_le hjle⟩, rfl⟩
    have ht : timeParam w.1 ∈ O₁ ∩ O₂ ∩ O₃ := by
      rw [hz₁] at hzO
      exact hzO
    have hz0 : pt (radialCoord (k + 1) (i : ℕ)) < c₃ := by
      rw [hz₁] at hzr
      change pt _ + w.1.1.1 _ < _ at hzr
      rw [hback hw, add_zero] at hzr
      exact hzr.trans_le (min_le_left _ _)
    have he : e (radialCoord k i) < min c₁ c₂ :=
      hoff β w hw ht.2 _ hjle e pt hover.offset hz0
    obtain ⟨g, hg⟩ := hcol β w hw ht.1.2
    have hw' := hω.smul_mem hw g
    have hrL' := Structured.Excision.rotDirections_mem_link hrL g
    obtain ⟨e₀, r₀, hr₀, e', rI, hrI, a₀, q, ha, hin, he'⟩ :=
      (hg j e _ (he.trans_le (min_le_right _ _))).1 hrL'
    have hW := hω.walls β k _ hw'
    have hr₀w := hL.wall_zero (Fin.last k) _ i e₀ r₀ hr₀
    have hq0 : q (radialCoord k i) = 0 :=
      ((hL.walls (Fin.last k) _ i e₀ r₀ hr₀).support _ _ hin.offset _
        fun ⟨p, hp⟩ ↦ linkCoord_ne_radialCoord i.isLt p hp).1
    have hac : a₀ < c₁ := by
      have h := he.trans_le (min_le_left _ _)
      rw [he'] at h
      simp only [Pi.add_apply, Pi.single_eq_same] at h
      change q (radialCoord k i) + a₀ + e₀ (radialCoord k i) < c₁ at h
      rw [hq0] at h
      have : e₀ (radialCoord k i) = 0 := hr₀w
      linarith
    obtain ⟨pt₀, r₁, h₀⟩ := hW.exists_offset_isOver hr₀
    obtain ⟨hW₁, -⟩ := hwalls hw' hr₀ h₀
    subst he'
    have h := IsOver.nested (I := Fin.last k) (i := i) hX hL hW (htr β k _ hw' ht.1.1) hr₀ h₀ hW₁
      hin ha hac (hover.smul_base g)
    refine ⟨(((Pi.single (radialCoord (k + 1) (i : ℕ)) a₀ + (pt₀ + w.1.1.1), w.1.1.2), w.1.2),
      r₁.addRadial (k + 1)), ⟨(((pt₀ + w.1.1.1, w.1.1.2), w.1.2), mkValue i.castSucc.succ r₁),
        ?_, r₁, rfl, a₀, ha, rfl⟩, j, e', rI, ?_, _, r', h, ?_, hz₂⟩
    · rw [strata_identifiedFamily]
      exact Or.inr ⟨_, hw', i.succ, e₀, r₀, hr₀, pt₀, r₁, h₀, rfl, rfl⟩
    · show (e', rI) ∈ X.link i.castSucc r₁.frame j
      rw [h₀.frame]
      exact hrI
    · rw [hz₁]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      show pt + w.1.1.1 = pt - Pi.single (radialCoord (k + 1) (i : ℕ)) a₀ - pt₀ +
        (Pi.single (radialCoord (k + 1) (i : ℕ)) a₀ + (pt₀ + w.1.1.1))
      abel
  · let _ : MulAction (Matrix.orthogonalGroup (Fin (n - ((i.succ : Fin (k + 1)) : ℕ))) ℝ)
      (X.Frame (i.succ.castLE (Nat.le_succ _))) := X.action (i.succ.castLE (Nat.le_succ _))
    obtain ⟨_, ⟨zS, hS, r₁, hval, a₀, ha, rfl⟩, j, e', rI, hrI, p, r', hover, hz₁, hz₂⟩ := hz
    rw [strata_identifiedFamily] at hS
    rcases mem_identifiedStrata_codim hS with
      ⟨hc', -⟩ | ⟨-, w, hw, j₀, e₀, r₀, hr₀, pt₀, r₁', h₀, hS₁, hS₂⟩
    · rw [hval] at hc'
      change ((i.castSucc.succ : Fin (k + 2)) : ℕ) = k + 1 at hc'
      simp only [Fin.val_succ, Fin.val_castSucc] at hc'
      omega
    obtain rfl : j₀ = i.succ := Fin.ext (by
      have h := congrArg codim (hS₂.symm.trans hval)
      exact h)
    obtain ⟨g, hg⟩ := mkValue_eq_iff.1 (hval.symm.trans hS₂)
    replace h₀ := hg ▸ h₀.smul (j := ((i.succ : Fin (k + 1)) : ℕ)) (hω.walls β k w hw) g
    replace hr₀ := X.smul_mem_link (Fin.last k) w.2.frame i.succ g e₀ r₀ hr₀
    have ht : timeParam w.1 ∈ O₁ ∩ O₂ ∩ O₃ := by
      rw [hz₁, hS₁] at hzO
      exact hzO
    obtain ⟨g', hg'⟩ := hcol β w hw ht.1.2
    have hw' := hω.smul_mem hw g'
    have hW := hω.walls β k _ hw'
    replace h₀ := h₀.smul_base g'
    replace hr₀ := Structured.Excision.rotDirections_mem_link hr₀ g'
    obtain ⟨hW₁, hpt₀⟩ := hwalls hw' hr₀ h₀
    have hz0 : z.1.1.1 (radialCoord (k + 1) (i : ℕ)) = a₀ := by
      rw [hz₁]
      show p _ + ((Pi.single _ a₀ : ℕ → ℝ) _ + zS.1.1.1 _) = a₀
      rw [hS₁]
      show p _ + ((Pi.single _ a₀ : ℕ → ℝ) _ + (pt₀ _ + w.1.1.1 _)) = a₀
      have hp0 : p (radialCoord (k + 1) (i : ℕ)) = 0 := (hW₁.support _ _ hover.offset _
        fun ⟨q, hq⟩ ↦ linkCoord_ne_radialCoord
          (i.isLt.trans (Nat.lt_succ_self k)) q hq).1
      simp only [Fin.val_castSucc]
      rw [hp0, hpt₀, hback hw, Pi.single_eq_same]
      simp
    rw [hz0] at hzr
    have hac : a₀ < min c₁ c₂ := hzr.trans_le (min_le_right _ _)
    have hwr := hL.walls (Fin.last k) _ i e₀ _ hr₀
    change (e', rI) ∈ X.link i.castSucc r₁.frame j at hrI
    rw [h₀.frame] at hrI
    obtain ⟨q, rL, hin⟩ := (hwr.addRadial k).exists_offset_isOver (j := j) hrI
    have hq0 : q (radialCoord k i) = 0 := (hwr.support _ _ hin.offset _
      fun ⟨p, hp⟩ ↦ linkCoord_ne_radialCoord i.isLt p hp).1
    have hrL : (q + Pi.single (radialCoord k i) a₀ + e₀, rL) ∈
        X.link (Fin.last k) (g' • w.2).frame (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
      refine (hg' j _ rL ?_).2 ⟨e₀, _, hr₀, e', rI, hrI, a₀, q, ha, hin, rfl⟩
      have : e₀ (radialCoord k i) = 0 := hL.wall_zero (Fin.last k) _ i e₀ _ hr₀
      simp only [Pi.add_apply, Pi.single_eq_same, hq0, this, zero_add, add_zero]
      exact hac.trans_le (min_le_right _ _)
    obtain ⟨pt, r'', hover'⟩ := hW.exists_offset_isOver hrL
    have h := IsOver.nested (I := Fin.last k) (i := i) hX hL hW (htr β k _ hw' ht.1.1) hr₀ h₀ hW₁
      hin ha (hac.trans_le (min_le_left _ _)) hover'
    have hp : pt - Pi.single (radialCoord (k + 1) (i : ℕ)) a₀ - pt₀ = p :=
      hW₁.point_eq _ _ _ _ _ _ _ _ h.offset hover.offset
    rw [hp] at h
    obtain rfl := (hW₁.addRadial (k + 1)).isOver_unique h hover
    rw [strata_identifiedFamily]
    refine Or.inr ⟨_, hw', _, _, rL, hrL, pt, r'', hover', ?_, hz₂⟩
    rw [hz₁, hS₁]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    show p + (Pi.single (radialCoord (k + 1) (i : ℕ)) a₀ + (pt₀ + w.1.1.1)) = pt + w.1.1.1
    rw [← hp]
    abel

end CobordismSingularities.Collar
