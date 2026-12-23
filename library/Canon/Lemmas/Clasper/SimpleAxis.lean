/-
Simple graph claspers in charts: the link is the axis of every disk-leaf.
-/
import Canon.Lemmas.Clasper.DiskLeafCrossing
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.ModelDet

/-!
# The disk-leaves of simple graph claspers

In the pictures of a simple clasper each disk-leaf is a disc with the link as its axis.  This file
proves that a graph clasper has such charts if and only if it is simple.

## Main results

* `Clasper.IsAtlas.comp_plane`: charts of the disk-leaves may be changed by maps of the plane.
* `Clasper.GraphClasper.isSimple_iff_exists_isAtlas`: simple graph claspers in charts.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A diffeomorphism of the plane that fixes the points of norm at least `1 / 2` maps the disc of
radius `1 / 2` to itself. -/
private theorem norm_lt_iff {f : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hf : ∀ z, 1 / 2 ≤ ‖z‖ → f z = z) {z : ℂ} : ‖f z‖ < 1 / 2 ↔ ‖z‖ < 1 / 2 := by
  rw [← not_le, ← not_le, not_iff_not]
  exact ⟨fun h => f.injective (hf _ h) ▸ h, fun h => (hf z h).symm ▸ h⟩

/-- Its inverse fixes them too. -/
private theorem symm_apply_of_fixes {f : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hf : ∀ z, 1 / 2 ≤ ‖z‖ → f z = z) (z : ℂ) (hz : 1 / 2 ≤ ‖z‖) : f.symm z = z :=
  f.injective ((f.apply_symm_apply z).trans (hf z hz).symm)

/-- The standard disc contains the disc of radius `1 / 2`. -/
private theorem mem_stdDisc {p : ℝ × ℂ} (h : p.1 = 0) (hp : ‖p.2‖ < 1 / 2) : p ∈ stdDisc := by
  refine ⟨h, by linarith, fun k => (Complex.re_le_norm _).trans ?_⟩
  rw [norm_mul, Complex.norm_conj, slotDir, Complex.norm_exp_ofReal_mul_I]
  linarith

/-- The product with the line maps the standard disc into itself. -/
private theorem mapsTo_stdDisc {f : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hf : ∀ z, 1 / 2 ≤ ‖z‖ → f z = z) :
    MapsTo (fun p : ℝ × ℂ => (p.1, f p.2)) stdDisc stdDisc := fun p hp => by
  rcases lt_or_ge ‖p.2‖ (1 / 2) with h | h
  · exact mem_stdDisc hp.1 ((norm_lt_iff hf).2 h)
  · simpa only [hf _ h] using hp

/-- The product with the line maps the domain of the chart of a disk-leaf into itself. -/
private theorem mk_mem_diskLeafDomain {f : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hf : ∀ z, 1 / 2 ≤ ‖z‖ → f z = z) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    (p.1, f p.2) ∈ diskLeafDomain := by
  rcases lt_or_ge ‖p.2‖ (1 / 2) with h | h
  · exact .inl ⟨hp.elim And.left And.left, ((norm_lt_iff hf).2 h).trans (by norm_num)⟩
  · rwa [hf _ h]

/-- The rotations to the slots keep the distance from the axis. -/
private theorem norm_slotRot (k : Fin 3) (q : ℝ × ℂ) : ‖(slotRot k q).2‖ = ‖q.2‖ := by
  rw [slotRot, norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]

variable {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **A change of the charts of an atlas**: the charts of the disk-leaves and of the nodes may be
composed with orientation-preserving diffeomorphisms of the plane supported in the disc of radius
`1 / 2`. -/
theorem IsAtlas.comp_plane (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {f : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hl : ∀ l z, f (Sum.inl l) z = z) (hf : ∀ c z, 1 / 2 ≤ ‖z‖ → f c z = z)
    (hfo : ∀ c (o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ), o'.Preserves o' (f c)) :
    IsAtlas o γ leaf diskLeaf node edge ends twist fun c p => χ c (p.1, f c p.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hdom : ∀ c, ∀ p ∈ chartDomain c, (p.1, f c p.2) ∈ chartDomain c := by
    rintro (l | d | v) p hp
    · rwa [hl]
    · exact mk_mem_diskLeafDomain (hf _) hp
    · rcases lt_or_ge ‖p.2‖ (1 / 2) with h | h
      · refine .inl ⟨hp.elim And.left fun hp => ?_, ((norm_lt_iff (hf _)).2 h).trans (by norm_num)⟩
        obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
        exact hq.1
      · rwa [hf _ _ h]
  have hs (c) : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, f c p.2) :=
    contDiff_fst.prodMk ((contMDiff_iff_contDiff.1 (f c).contMDiff).comp contDiff_snd)
  have hdet (c) (p : ℝ × ℂ) : 0 < (fderiv ℝ (fun p : ℝ × ℂ => (p.1, f c p.2)) p).det := by
    have h1 := Manifold.Orientation.det_pos_of_preservesAt_ofModel
      (hfo c (.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation) p.2)
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => (p.1, f c p.2))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (f c) p.2)) p :=
      hasFDerivAt_fst.prodMk ((((contMDiff_iff_contDiff.1 (f c).contMDiff).differentiable
        (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    have h3 := LinearMap.det_prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fderiv ℝ (f c) p.2 : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_id, one_mul] at h3
    rw [h2.fderiv]
    exact h1.trans_eq h3.symm
  have hdisc (c) : (fun p : ℝ × ℂ => (p.1, f c p.2)) '' stdDisc = stdDisc :=
    Subset.antisymm (mapsTo_stdDisc (hf c)).image_subset fun p hp =>
      ⟨_, mapsTo_stdDisc (symm_apply_of_fixes (hf c)) hp, by simp⟩
  have hrot (c) (k) (q r : ℝ × ℂ) (hr : 1 / 2 ≤ ‖r.2‖) :
      (q.1, f c q.2) = slotRot k r ↔ q = slotRot k r := by
    have h := hf c _ ((norm_slotRot k r).symm ▸ hr)
    rw [Prod.ext_iff, Prod.ext_iff]
    exact and_congr_right fun _ => ⟨fun e => (f c).injective (e.trans h.symm), fun e => e ▸ h⟩
  refine ⟨fun c => ?_, fun c p hp => ?_, fun l => ?_, fun d => ?_, fun v => ?_, fun x => ?_,
    fun c c' p p' hp hp' => ?_, fun l p hp => h8 l _ (hdom (Sum.inl l) p hp),
    fun v p hp => h9 v _ (hdom (Sum.inr (Sum.inr v)) p hp), fun d => ?_⟩
  · exact (h1 c).comp (hs c).contMDiff.contMDiffOn (hdom c)
  · refine ⟨(h2 c _ (hdom c p hp)).1, ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (f := fun p : ℝ × ℂ => (p.1, f c p.2)) (g := χ c)
      (h2 c _ (hdom c p hp)).2 (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet c p))
      (((h1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds (hdom c p hp))).mdifferentiableAt
        (by simp)) ((hs c).contMDiff.mdifferentiable (by simp) p)
  · rw [h3]
    exact image_congr fun p _ => by simp only [hl]
  · rw [h4, ← hdisc (Sum.inr (Sum.inl d)), image_image, hdisc]
  · rw [h5, ← hdisc (Sum.inr (Sum.inr v)), image_image, hdisc]
  · rw [h6]
    refine image_congr ?_
    rintro _ ⟨q, hq, rfl⟩
    have h := hf (endConstituent x) (slotRot (endSlot x) q).2 (by
      rw [norm_slotRot]
      linarith [Complex.re_le_norm q.2, hq.2.1])
    simp only [h]
  · rw [h7 c c' _ _ (hdom c p hp) (hdom c' p' hp')]
    refine or_congr ⟨?_, ?_⟩ ?_
    · rintro ⟨rfl, e⟩
      exact ⟨rfl, Prod.ext (Prod.mk.inj e).1 ((f c).injective (Prod.mk.inj e).2)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · refine exists₂_congr fun x y => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => exists_congr fun q =>
          and_congr_right fun hq => and_congr (hrot _ _ _ _ ?_) (hrot _ _ _ _ ?_)
      · linarith [Complex.re_le_norm q.2, hq.2.1]
      · refine le_trans ?_ (Complex.re_le_norm _)
        rw [stdFlip]
        split_ifs <;> simp <;> linarith [hq.2.2.1]
  · obtain ⟨F, hF, hFγ⟩ := h10 d
    refine ⟨F.map (f (Sum.inr (Sum.inl d))).symm.toEquiv.toEmbedding, fun ζ hζ => ?_,
      fun p hp => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hζ
      exact (norm_lt_iff (symm_apply_of_fixes (hf _))).2 (hF z hz)
    · rw [hFγ _ (hdom (Sum.inr (Sum.inl d)) p hp), Finset.mem_map_equiv]
      rfl

namespace GraphClasper

/-- **Simple graph claspers in charts.** A graph clasper for `γ` is simple if and only if it has an
atlas of star charts in which `γ` is the axis of every disk-leaf. -/
theorem isSimple_iff_exists_isAtlas {G : GraphClasper o γ} :
    G.IsSimple ↔ ∃ ends twist χ, IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
      ∀ d, ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 = 0 := by
  have hD : stdDisc ⊆ diskLeafDomain := fun p hp =>
    .inl ⟨by rw [hp.1]; simp, hp.2.1.trans_lt (by norm_num)⟩
  constructor
  · intro h
    obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
    obtain ⟨-, -, -, h4, -, -, -, -, -, h10⟩ := id hχ
    have h1 (d) : ∃ f : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ z, 1 / 2 ≤ ‖z‖ → f z = z) ∧
        (∀ o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ, o'.Preserves o' f) ∧
          ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 = f 0 := by
      obtain ⟨x, hx⟩ := h d
      obtain ⟨F, hF, hFγ⟩ := h10 d
      rw [h4] at hx
      obtain ⟨⟨q, hq, rfl⟩, hqγ⟩ := hx.ge rfl
      have hqF := (hFγ q (hD hq)).1 hqγ
      obtain ⟨f, hf0, hf, hfo, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
        (I := 𝓘(ℝ, ℂ)) (W := Metric.ball 0 (1 / 2)) Metric.isOpen_ball
        (convex_ball _ _).isPreconnected (fun _ _ => BoundarylessManifold.isInteriorPoint)
        (Metric.mem_ball_self (by norm_num)) (mem_ball_zero_iff.2 (hF _ hqF))
      refine ⟨f, fun z hz => hf z fun h => hz.not_gt (mem_ball_zero_iff.1 h), hfo, fun p hp =>
        (hFγ p hp).trans ⟨fun hpF => ?_, fun e => (e.trans hf0).symm ▸ hqF⟩⟩
      have hz : ((0 : ℝ), p.2) ∈ stdDisc := mem_stdDisc rfl (hF _ hpF)
      exact (congrArg Prod.snd (hχ.injOn_diskLeafDomain d (hD hz) (hD hq)
        (hx.le ⟨mem_image_of_mem _ hz, (hFγ _ (hD hz)).2 hpF⟩))).trans hf0.symm
    choose f hf hfo hfγ using h1
    refine ⟨ends, twist, _, hχ.comp_plane (f := Sum.elim (fun _ => .refl _ _ _)
      (Sum.elim f fun _ => .refl _ _ _)) (fun _ _ => rfl) ?_ ?_, fun d p hp =>
        (hfγ d _ (mk_mem_diskLeafDomain (hf d) hp)).trans (f d).injective.eq_iff⟩
    · rintro (l | d | v) z hz
      exacts [rfl, hf d z hz, rfl]
    · rintro (l | d | v) o'
      exacts [.id o', hfo d o', .id o']
  · rintro ⟨ends, twist, χ, ⟨-, -, -, h4, -⟩, h⟩ d
    have h0 : ((0 : ℝ), (0 : ℂ)) ∈ stdDisc := mem_stdDisc rfl (by simp)
    refine ⟨χ (Sum.inr (Sum.inl d)) 0, h4 d ▸ Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨mem_image_of_mem _ h0, (h d _ (hD h0)).2 rfl⟩)⟩
    rintro _ ⟨⟨p, hp, rfl⟩, hpγ⟩
    exact congrArg _ (Prod.ext hp.1 ((h d p (hD hp)).1 hpγ))

end GraphClasper

end Clasper
