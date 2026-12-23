/-
Systems of tetrahedra made regular relative to a part that is regular already.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.PartRegular.Relative
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.PartRegular.Targets
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicGluing

/-!
# Systems regular on a part

Some tetrahedra of a system are kept: they are smooth inside and across the faces between them
and are products with the collars at their free faces.  Where a kept tetrahedron meets another
one a chart of space extends it into the other tetrahedra.  Straightening the others towards these
charts and towards the collars, and smoothing them relative to the kept part, makes the system
regular without moving the kept part or the boundary.

Route: the straightening of half spaces
(`DefectTQFT.exists_isotopic_straightening`) and the smoothing of families of charts relative to
a closed set (`FieldTheoryResults.Orbifold.exists_regular_relative`).

## Main results

* `FieldTheoryResults.Orbifold.exists_regular_part`: the relative regularisation.
-/

open Set Filter Function Topology Metric DefectTQFT
open DefectTQFT.TetraSystem
open scoped Manifold ContDiff
open BordismB RibbonGraphB

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- The foot of the lower collar is the only part of it on the boundary. -/
theorem inCollar_mem_boundary_iff (q : EuclideanHalfSpace 1 × P.carrier) :
    V.inCollar q ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔ q.1.1 0 = 0 := by
  refine ⟨fun hq => ?_, fun hq => V.boundary_eq ▸ Or.inl ⟨q, hq, rfl⟩⟩
  rcases V.boundary_eq ▸ hq with ⟨r, hr, e⟩ | ⟨r, -, e⟩
  exacts [V.injective_inCollar e ▸ hr, absurd e.symm (V.inCollar_ne_outCollar q r)]

/-- The foot of the upper collar is the only part of it on the boundary. -/
theorem outCollar_mem_boundary_iff (q : EuclideanHalfSpace 1 × Q.carrier) :
    V.outCollar q ∈ (𝓡∂ (2 + 1)).boundary V.carrier ↔ q.1.1 0 = 0 := by
  refine ⟨fun hq => ?_, fun hq => V.boundary_eq ▸ Or.inr ⟨q, hq, rfl⟩⟩
  rcases V.boundary_eq ▸ hq with ⟨r, -, e⟩ | ⟨r, hr, e⟩
  exacts [absurd e (V.inCollar_ne_outCollar r q), V.injective_outCollar e ▸ hr]

/-- The straightening next to the kept part: an isotopy relative to it and the boundary after which
the system is a product at the other free faces and follows the given charts at the joins. -/
theorem exists_straightened_part {kept : Set (Fin T.card)}
    (hfree : ∀ a, T.mate a = none → a.1 ∉ kept →
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z))
    (hjoin : ∀ a b, T.mate a = some b → a.1 ∉ kept → b.1 ∈ kept →
      ∃ G : ℝ × ℝ × ℝ → V.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ G 0 ∧
        ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), (0 ≤ w.2.2 → T.faceMap b w = G w) ∧
          (w.2.2 ≤ 0 → G w ∈ cellPart T keptᶜ)) :
    ∃ f : V.carrier ≃ₜ V.carrier,
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier ∪ cellPart T kept) f ∧
      (∀ a, T.mate a = none → a.1 ∉ kept → ∃ δ > 0,
        (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
            f (T.chart a.1 (inward a.2 u v s)) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
        ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
            f (T.chart a.1 (inward a.2 u v s)) = V.outCollar (Manifold.halfLineMk s, g (u, v))) ∧
      ∀ a b, T.mate a = some b → a.1 ∉ kept → b.1 ∈ kept →
        ∃ G : ℝ × ℝ × ℝ → V.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ G 0 ∧
          ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), f (T.sew a b w) = G w := by
  classical
  let ι := {a : Fin T.card × Fin 4 // a.1 ∉ kept ∧ ∀ b, T.mate a = some b → b.1 ∈ kept}
  have hdata : ∀ i : ι, ∃ (J : ℝ × ℝ × ℝ → cellPart T keptᶜ) (N : Set (ℝ × ℝ × ℝ)),
      IsOpen N ∧ (0 : ℝ × ℝ × ℝ) ∈ N ∧
      IsOpenEmbedding (fun p : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} => J p) ∧
      (∀ p ∈ N, 0 ≤ p.2.2 →
        ((J p : V.carrier) ∈ (𝓡∂ (2 + 1)).boundary V.carrier ∪ cellPart T kept ↔ p.2.2 = 0)) ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), p.2.2 = 0 → T.faceMap i.1 p = J p) ∧
      (T.mate i.1 = none →
        (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ p ∈ N, 0 ≤ p.2.2 → (J p : V.carrier) = collarChart V.inCollar g p) ∨
        ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ p ∈ N, 0 ≤ p.2.2 → (J p : V.carrier) = collarChart V.outCollar g p) ∧
      ∀ b, T.mate i.1 = some b → ∃ G : ℝ × ℝ × ℝ → V.carrier,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ G 0 ∧
          (∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), 0 ≤ w.2.2 → T.faceMap b w = G w) ∧
          ∀ p ∈ N, 0 ≤ p.2.2 → (J p : V.carrier) = G (p.1, p.2.1, -p.2.2) := by
    rintro ⟨a, hka, hkb⟩
    obtain hm | ⟨b, hm⟩ : T.mate a = none ∨ ∃ b, T.mate a = some b := by
      cases T.mate a <;> simp
    · rcases hfree a hm hka with ⟨g, hg, hev⟩ | ⟨g, hg, hev⟩
      · obtain ⟨J, N, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_collar_target V.isOpenEmbedding_inCollar
          inCollar_mem_boundary_iff hg hm hka hev
        exact ⟨J, N, h₁, h₂, h₃, h₄, h₅, fun _ => Or.inl ⟨g, hg, h₆⟩, by simp [hm]⟩
      · obtain ⟨J, N, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_collar_target V.isOpenEmbedding_outCollar
          outCollar_mem_boundary_iff hg hm hka hev
        exact ⟨J, N, h₁, h₂, h₃, h₄, h₅, fun _ => Or.inr ⟨g, hg, h₆⟩, by simp [hm]⟩
    · obtain ⟨G, hG, hev⟩ := hjoin a b hm hka (hkb b hm)
      obtain ⟨J, N, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_join_target hm hka (hkb b hm) hG hev
      refine ⟨J, N, h₁, h₂, h₃, h₄, h₅, fun h => ?_, fun d hd => ?_⟩
      · exact absurd (hm.symm.trans h) (Option.some_ne_none _)
      · obtain rfl := Option.some_injective _ (hm.symm.trans hd)
        exact ⟨G, hG, hev.mono fun w hw => hw.1, h₆⟩
  choose J N hN hN0 hJo hJA hplane hJfree hJjoin using hdata
  let R := cellPart T keptᶜ
  set B := (𝓡∂ (2 + 1)).boundary V.carrier ∪ cellPart T kept
  let e : ι → ℝ × ℝ × ℝ → R := fun i w => ⟨T.faceMap i.1 w, chart_mem_cellPart T i.2.1 _⟩
  obtain ⟨h, hh, hJeq⟩ := exists_straightened_family (A := ((↑) : R → V.carrier) ⁻¹' B) e J N hN
    hN0 hJo hJA
    (fun i => IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 (T.continuousOn_faceMap i.1))
    (fun i p hp q hq hpq => T.injOn_faceMap i.1 hp hq (congrArg Subtype.val hpq))
    (fun i => (hplane i).mono fun p hp h0 => Subtype.ext (hp h0))
    (fun i j hij => by
      rcases T.eq_of_faceMap_eq (mem_ball_self (by norm_num)) le_rfl (mem_ball_self (by norm_num))
        le_rfl (congrArg Subtype.val hij) with ⟨e₁, e₂⟩ | ⟨hm, -⟩
      · have := congrArg (fun p => DualModel.bary p j.1.2) e₂
        rw [bary_faceDiffeo_self] at this
        exact Subtype.ext (Prod.ext e₁ (eq_of_bary_faceDiffeo_eq_zero
          (mem_ball_self (by norm_num)) (this.trans (by simp))).1.symm)
      · exact absurd (i.2.2 j.1 hm) j.2.1)
  have hB : IsClosed B := (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).union
    (isClosed_cellPart T kept)
  have hcover : R ∪ B = univ := eq_univ_of_forall fun x =>
    ((cellPart_union_compl T kept).ge (mem_univ x)).imp id fun hx => Or.inr hx
  obtain ⟨K, -, hK⟩ := id hh |>.exists_homotopy
  have hfix : ∀ x : R, (x : V.carrier) ∈ B → h x = x := fun x hx =>
    (K.apply_one x).symm.trans (hK 1 x hx)
  obtain ⟨f, hfR, hfB⟩ := Canon.exists_homeomorph_paste (isClosed_cellPart T keptᶜ) hB hcover hcover
    h (Homeomorph.refl B) (fun x ha hb => by rw [hfix ⟨x, ha⟩ hb]; rfl) (fun x hx => by
      rwa [h.injective (hfix (h x) hx)] at hx)
  refine ⟨f, Canon.isIsotopicToIdRel_of_eqOn (isClosed_cellPart T keptᶜ) hB hcover
    (fun x hx => hfB ⟨x, hx⟩) h hfR hh, fun a ha hka => ?_, fun a b hab hka hkb => ?_⟩
  · let i : ι := ⟨a, hka, by simp [ha]⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      (inter_mem (hJeq i) (mem_nhdsWithin_of_mem_nhds ((hN i).mem_nhds (hN0 i))))
    have key : ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        ((u, v, s) : ℝ × ℝ × ℝ) ∈ N i ∧
          f (T.chart a.1 (inward a.2 u v s)) = (J i (u, v, s) : V.carrier) :=
      fun u v s hu hv h0 hs => by
        have hw : ((u, v, s) : ℝ × ℝ × ℝ) ∈ ball 0 δ := by
          simp [Prod.norm_def, abs_of_nonneg h0, hu, hv, hs]
        obtain ⟨h₁, h₂⟩ := hsub ⟨hw, h0⟩
        exact ⟨h₂, (hfR (e i (u, v, s))).trans (congrArg Subtype.val h₁)⟩
    refine ⟨δ, hδ, ?_⟩
    rcases hJfree i ha with ⟨g, hg, hgJ⟩ | ⟨g, hg, hgJ⟩
    · refine Or.inl ⟨g, hg, fun u v s hu hv h0 hs => ?_⟩
      obtain ⟨h₁, h₂⟩ := key u v s hu hv h0 hs
      exact h₂.trans (hgJ _ h₁ h0)
    · refine Or.inr ⟨g, hg, fun u v s hu hv h0 hs => ?_⟩
      obtain ⟨h₁, h₂⟩ := key u v s hu hv h0 hs
      exact h₂.trans (hgJ _ h₁ h0)
  · let i : ι := ⟨a, hka, fun d hd => Option.some_injective _ (hab.symm.trans hd) ▸ hkb⟩
    obtain ⟨G, hG, hGb, hGJ⟩ := hJjoin i b hab
    refine ⟨G, hG, ?_⟩
    have hr : Tendsto (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1, -w.2.2)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hr.eventually (eventually_nhdsWithin_iff.1 (hJeq i)),
      hr.eventually ((hN i).mem_nhds (hN0 i)), hGb] with w hJw hNw hGw
    rcases le_or_gt w.2.2 0 with hs | hs
    · have h0 : 0 ≤ -w.2.2 := neg_nonneg.2 hs
      rw [T.sew_of_le a b hs]
      refine (hfR (e i (w.1, w.2.1, -w.2.2))).trans ?_
      rw [hJw h0, hGJ _ hNw h0]
      simp
    · rw [T.sew_of_lt a b hs]
      exact (hfB ⟨_, Or.inr (chart_mem_cellPart T hkb _)⟩).trans (hGw hs.le)

/-- **Systems regular on a part.**  An oriented system whose kept tetrahedra are smooth inside and
across the faces between them and are products with the collars at their free faces, whose other
free faces are smooth in the ends, and whose kept tetrahedra extend as charts of space into the
others at the faces between them, becomes regular by an isotopy that keeps the boundary and the
kept part. -/
theorem exists_regular_part (hT : T.IsOriented V.orientation) (kept : Set (Fin T.card))
    (hopen : ∀ t ∈ kept, ∀ p ∈ DualModel.openTetrahedron,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart t) p)
    (hsew : ∀ a b, T.mate a = some b → a.1 ∈ kept → b.1 ∈ kept →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.sew a b) 0)
    (hprod : ∀ a, T.mate a = none → a.1 ∈ kept → ∃ δ > 0,
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = V.outCollar (Manifold.halfLineMk s, g (u, v)))
    (hfree : ∀ a, T.mate a = none → a.1 ∉ kept →
      (∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
      ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z))
    (hjoin : ∀ a b, T.mate a = some b → a.1 ∉ kept → b.1 ∈ kept →
      ∃ G : ℝ × ℝ × ℝ → V.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ G 0 ∧
        ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), (0 ≤ w.2.2 → T.faceMap b w = G w) ∧
          (w.2.2 ≤ 0 → G w ∈ cellPart T keptᶜ)) :
    ∃ (h : V.carrier ≃ₜ V.carrier)
      (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier ∪ cellPart T kept) h ∧
        (T.map h hB).IsRegular := by
  obtain ⟨f, hf, hfprod, hfjoin⟩ := exists_straightened_part hfree hjoin
  obtain ⟨K, -, hK⟩ := hf.exists_homotopy
  have hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier ∪ cellPart T kept, f x = x := fun x hx =>
    (K.apply_one x).symm.trans (hK 1 x hx)
  have hfB : f '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr fun x hx => hfix x (Or.inl hx)).trans (image_id' _)
  have hback : ∀ x, f x ∈ cellPart T kept → x ∈ cellPart T kept := fun x hx =>
    f.injective (hfix _ (Or.inr hx)) ▸ hx
  set T₁ := T.map f hfB
  have hchart : ∀ t, T₁.chart t = f ∘ T.chart t := fun t => funext (T.chart_map f hfB t)
  have hsew' : ∀ a b, T₁.sew a b = f ∘ T.sew a b := fun a b => funext (T.sew_map f hfB a b)
  have hnear : ∀ a b : Fin T.card × Fin 4, ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), T.mate a = some b →
      T₁.sew a b w ∈ cellPart T kept →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T₁.sew a b) w := fun a b => by
    by_cases hab : T.mate a = some b
    swap
    · exact Eventually.of_forall fun _ h => absurd h hab
    suffices h : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), T₁.sew a b w ∈ cellPart T kept →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T₁.sew a b) w from h.mono fun _ h _ => h
    have hr0 : reflectDiffeo (0 : ℝ × ℝ × ℝ) = 0 := by
      show ((0 : ℝ), (0 : ℝ), -(0 : ℝ)) = 0
      simp
    by_cases ha : a.1 ∈ kept <;> by_cases hb : b.1 ∈ kept
    · have e : T₁.sew a b = T.sew a b := (hsew' a b).trans
        (funext fun w => hfix _ (Or.inr (sew_mem_cellPart T ha hb w)))
      rw [e]
      exact (eventually_isLocalDiffeomorphAt_space (hsew a b hab ha hb)).mono fun _ h _ => h
    · obtain ⟨G, hG, hev⟩ := hfjoin b a (T.mate_symm a b hab) hb ha
      have hr : Tendsto reflectDiffeo (𝓝 (0 : ℝ × ℝ × ℝ)) (𝓝 0) :=
        reflectDiffeo.continuous.tendsto' _ _ hr0
      have hev' : (fun w => f (T.sew a b w)) =ᶠ[𝓝 0] G ∘ reflectDiffeo := by
        filter_upwards [hr.eventually hev, ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 12)]
          with w hw hball
        exact (congrArg f (sew_symm hab hball)).symm.trans hw
      have hG' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (G ∘ reflectDiffeo) 0 :=
        (reflectDiffeo.isLocalDiffeomorph 0).comp _ _
          (by rwa [hr0])
      rw [show T₁.sew a b = f ∘ T.sew a b from hsew' a b]
      exact (eventually_isLocalDiffeomorphAt_space (hG'.congr_of_eventuallyEq hev')).mono
        fun _ h _ => h
    · obtain ⟨G, hG, hev⟩ := hfjoin a b hab ha hb
      rw [show T₁.sew a b = f ∘ T.sew a b from hsew' a b]
      exact (eventually_isLocalDiffeomorphAt_space (hG.congr_of_eventuallyEq hev)).mono fun _ h _ =>
        h
    · have h0 : T.sew a b 0 ∉ cellPart T kept := by
        rw [T.sew_of_le a b (w := 0) le_rfl]
        intro h
        rcases mem_of_faceMap_mem_cellPart T (a := a) (by simpa [Prod.zero_eq_mk] using h) with
          h | ⟨d, hd, h⟩
        exacts [ha h, hb (Option.some_injective _ (hab.symm.trans hd) ▸ h)]
      filter_upwards [((continuousOn_sew hab).continuousAt
        (ball_mem_nhds 0 (by norm_num))).preimage_mem_nhds
          ((isClosed_cellPart T kept).isOpen_compl.mem_nhds h0)] with w hw h
      exact absurd (hback _
        (by rwa [show T₁.sew a b = f ∘ T.sew a b from hsew' a b] at h)) hw
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_all.2 fun a => eventually_all.2 (hnear a))
  obtain ⟨S, hSB, hS, hreg⟩ := exists_regular_relative (T := T₁)
    (hT.map_of_homotopy f hfB K fun t x hx => (hK t x (Or.inl hx)).symm ▸ hx)
    (fun a ha => by
      by_cases hka : a.1 ∈ kept
      · obtain ⟨δ, hδ, he⟩ := hprod a ha hka
        have e : T₁.chart a.1 = T.chart a.1 := (hchart a.1).trans
          (funext fun p => hfix _ (Or.inr (chart_mem_cellPart T hka p)))
        exact ⟨δ, hδ, by rw [e]; exact he⟩
      · obtain ⟨δ, hδ, he⟩ := hfprod a ha hka
        exact ⟨δ, hδ, by rw [hchart]; exact he⟩)
    hρ (isClosed_cellPart T kept)
    (fun t p hp hmem => by
      have ht : t ∈ kept := mem_of_chart_mem_cellPart T hp (hback _ (by rwa [hchart] at hmem))
      have e : T₁.chart t = T.chart t :=
        (hchart t).trans (funext fun q => hfix _ (Or.inr (chart_mem_cellPart T ht q)))
      rw [e]
      exact hopen t ht p hp)
    (fun a b hab p hp hmem => hρsub p hp a b hab hmem)
  refine ⟨f.trans S, ?_, hf.trans hS, hreg⟩
  show (S ∘ f) '' _ = _
  rw [image_comp, hfB, hSB]

end FieldTheoryResults.Orbifold
