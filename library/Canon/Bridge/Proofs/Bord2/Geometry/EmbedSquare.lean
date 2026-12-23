/-
Signed surfaces over the unit square which are normalised 2-bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedNormal

/-!
# Surfaces which are normalised 2-bordisms

Signed submanifolds agreeing on the overlaps of a family of open sets have a union.  A signed
surface in `ℝ × (ℝ × ℓ²)` which near the bottom and the top of the unit square is the cylinder on
two normalised Moore bordisms, before some time later than `1 / 2` the double cylinder on their
source and late the double cylinder on their target, and compact over the square, is the
normalisation of a 2-bordism between them.

## Main results

* `Canon.SignedSubmanifold.exists_glueFamily`.
* `Bridge.Bord2.exists_normaliseSurface_eq`, `Bridge.Bord2.exists_agreeOn_normalise_left`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {ε : Type*} [InvolutiveNeg ε] {d : ℕ}

/-- Signed submanifolds which agree where their open sets overlap have a union. -/
theorem exists_glueFamily {ι : Type*} {U : ι → Set V} (hU : ∀ i, IsOpen (U i))
    {M : ι → SignedSubmanifold ε d V} (h : ∀ i j, AgreeOn (U i ∩ U j) (M i) (M j)) :
    ∃ S : SignedSubmanifold ε d V, (∀ i, AgreeOn (U i) S (M i)) ∧ S.carrier ⊆ ⋃ i, U i := by
  let S : Set V := ⋃ i, (M i).carrier ∩ U i
  let rel : V → (Fin d → V) → ε → Prop := fun q v a => ∃ i, q ∈ U i ∧ (M i).HasSign q v a
  have hmem : ∀ i, ∀ q ∈ U i, (q ∈ S ↔ q ∈ (M i).carrier) ∧
      ∀ v a, rel q v a ↔ (M i).HasSign q v a := by
    intro i q hq
    refine ⟨⟨fun hq' => ?_, fun hq' => mem_iUnion.2 ⟨i, hq', hq⟩⟩,
      fun v a => ⟨fun ⟨j, hj, hv⟩ => ((h i j q ⟨hq, hj⟩).2 v a).2 hv, fun hv => ⟨i, hq, hv⟩⟩⟩
    obtain ⟨j, hj, hqj⟩ := mem_iUnion.1 hq'
    exact (h i j q ⟨hq, hqj⟩).1.2 hj
  refine ⟨ofLocal S rel (fun {q v a} ⟨i, hq, hv⟩ =>
    ((hmem i q hq).1.2 ((M i).isTangentFrame hv).1)) fun q hq => ?_, fun i q hq => hmem i q hq,
    iUnion_mono fun i => inter_subset_right⟩
  obtain ⟨i, -, hqi⟩ := mem_iUnion.1 hq
  exact ⟨M i, mem_of_superset ((hU i).mem_nhds hqi) fun z hz => hmem i z hz⟩

/-- Transport forth and back changes nothing. -/
theorem transport_transport_symm (M : SignedSubmanifold ε d V) (e : V ≃ₜ V') (h : ContDiff ℝ ∞ e)
    (h' : ContDiff ℝ ∞ e.symm) (g : V' ≃ₜ V) (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g.symm)
    (heg : ∀ x, g (e x) = x) : (M.transport e h h').transport g hg hg' = M := by
  rw [transport_transport e h h' g hg hg' (hg.comp h) (h'.comp hg')]
  refine Eq.trans ?_ (M.transport_refl contDiff_id contDiff_id)
  refine eq_of_agreeOn_univ (agreeOn_transport_congr _ _ _ _ _ _ _ isOpen_univ fun q _ => ?_)
  show (e.trans g).symm q = q
  exact (e.trans g).symm_apply_eq.2 (heg q).symm

end Canon.SignedSubmanifold

namespace Bridge.Bord2

open Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

/-- A normalised Moore bordism is the cylinder on its source until after `1 / 2`. -/
theorem exists_agreeOn_normalise_left (M : MooreBordism X Y) :
    ∃ a, 1 / 2 < a ∧ a < 1 ∧ SignedSubmanifold.AgreeOn (Iio a ×ˢ univ)
      (normalise M).toSubmanifold X.toSubmanifold.cylinder := by
  obtain ⟨δ₀, hδ₀, hX, -⟩ := M.exists_collar
  obtain ⟨E, hE⟩ := exists_isNormaliser (M.length + 1)
  have hL := M.length_nonneg
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  refine ⟨Real.sigmoid δ, ?_, Real.sigmoid_lt_one δ, ?_⟩
  · rw [one_div, ← Real.sigmoid_zero]
    exact Real.sigmoid_strictMono hδ
  · rw [normalise_eq M hE le_rfl]
    have h := hX.transport (hE.lineMap BordismAmbient) hE.contDiff_lineMap hE.contDiff_lineMap_symm
    rw [hE.transport_cylinder] at h
    refine h.mono fun q hq => ⟨?_, trivial⟩
    exact ((hE.symm_lt_iff ⟨by linarith, by linarith [min_le_right δ₀ 1]⟩).2
      (mem_Iio.1 hq.1)).trans_le (min_le_left _ _)

/-- A double cylinder is compact over compact parts of the plane. -/
theorem isCompact_sheet_inter (X : BordismPoints ε) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact (X.sheet.carrier ∩ heightTime ⁻¹' K) := by
  have he : X.sheet.carrier ∩ heightTime ⁻¹' K =
      (fun z : (ℝ × ℝ) × BordismAmbient => ((z.1.1, (z.1.2, z.2)) : SurfaceAmbient)) ''
        (K ×ˢ X.toSubmanifold.carrier) := by
    ext q
    refine ⟨fun hq => ⟨((q.1, q.2.1), q.2.2), ⟨hq.2, hq.1.2.2⟩, rfl⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact ⟨⟨trivial, trivial, hz.2⟩, hz.1⟩
  rw [he]
  exact (hK.prod X.isCompact).image (by fun_prop)

/-- A signed surface which is cylindrical around the unit square is a normalised 2-bordism. -/
theorem exists_normaliseSurface_eq {M N : MooreBordism X Y}
    (S : SignedSubmanifold ε 2 SurfaceAmbient) {η a b : ℝ} (hη : 0 < η) (hη' : η < 1)
    (ha : 1 / 2 < a) (hb : b < 1)
    (hM : SignedSubmanifold.AgreeOn {q | q.1 < η} S (normalise M).toSubmanifold.cylinder)
    (hN : SignedSubmanifold.AgreeOn {q | 1 - η < q.1} S (normalise N).toSubmanifold.cylinder)
    (hX : SignedSubmanifold.AgreeOn {q | q.2.1 < a} S X.sheet)
    (hY : SignedSubmanifold.AgreeOn {q | b < q.2.1} S Y.sheet)
    (hS : IsCompact (S.carrier ∩ heightTime ⁻¹' (Icc 0 1 ×ˢ Icc 0 1))) :
    ∃ T : Canon.TwoBordism M N, (normaliseSurface T).toSubmanifold = S := by
  -- compactness over every compact part of the plane
  have hcl : ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (S.carrier ∩ heightTime ⁻¹' K) := by
    intro K hK
    have hsplit : S.carrier ∩ heightTime ⁻¹' K =
        ((normalise M).toSubmanifold.cylinder.carrier ∩ heightTime ⁻¹' (K ∩ Iic 0 ×ˢ univ)) ∪
        ((normalise N).toSubmanifold.cylinder.carrier ∩ heightTime ⁻¹' (K ∩ Ici 1 ×ˢ univ)) ∪
        (X.sheet.carrier ∩ heightTime ⁻¹' (K ∩ univ ×ˢ Iic 0)) ∪
        (Y.sheet.carrier ∩ heightTime ⁻¹' (K ∩ univ ×ˢ Ici 1)) ∪
        ((S.carrier ∩ heightTime ⁻¹' (Icc 0 1 ×ˢ Icc 0 1)) ∩ heightTime ⁻¹' K) := by
      ext q
      constructor
      · rintro ⟨hq, hqK⟩
        rcases le_or_gt q.1 0 with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl
            ⟨(hM q (h.trans_lt hη)).1.1 hq, hqK, h, trivial⟩)))
        rcases le_or_gt 1 q.1 with h' | h'
        · exact Or.inl (Or.inl (Or.inl (Or.inr
            ⟨(hN q (show 1 - η < q.1 by linarith)).1.1 hq, hqK, h', trivial⟩)))
        rcases le_or_gt q.2.1 0 with h'' | h''
        · exact Or.inl (Or.inl (Or.inr
            ⟨(hX q (show q.2.1 < a by linarith)).1.1 hq, hqK, trivial, h''⟩))
        rcases le_or_gt 1 q.2.1 with h3 | h3
        · exact Or.inl (Or.inr ⟨(hY q (show b < q.2.1 by linarith)).1.1 hq, hqK, trivial, h3⟩)
        · exact Or.inr ⟨⟨hq, ⟨h.le, h'.le⟩, h''.le, h3.le⟩, hqK⟩
      · rintro ((((⟨hq, hqK, h, -⟩ | ⟨hq, hqK, h, -⟩) | ⟨hq, hqK, -, h⟩) | ⟨hq, hqK, -, h⟩) |
          ⟨⟨hq, -⟩, hqK⟩)
        · exact ⟨(hM q (show q.1 < η from lt_of_le_of_lt h hη)).1.2 hq, hqK⟩
        · exact ⟨(hN q (show 1 - η < q.1 by linarith [show 1 ≤ q.1 from h])).1.2 hq, hqK⟩
        · exact ⟨(hX q (show q.2.1 < a by linarith [show q.2.1 ≤ 0 from h])).1.2 hq, hqK⟩
        · exact ⟨(hY q (show b < q.2.1 by linarith [show 1 ≤ q.2.1 from h])).1.2 hq, hqK⟩
        · exact ⟨hq, hqK⟩
    rw [hsplit]
    exact (((((normalise M).isCompact_cylinder_inter
      (hK.inter_right (isClosed_Iic.prod isClosed_univ))).union
      ((normalise N).isCompact_cylinder_inter
        (hK.inter_right (isClosed_Ici.prod isClosed_univ)))).union
      (isCompact_sheet_inter X (hK.inter_right (isClosed_univ.prod isClosed_Iic)))).union
      (isCompact_sheet_inter Y (hK.inter_right (isClosed_univ.prod isClosed_Ici)))).union
      (hS.inter_right (hK.isClosed.preimage continuous_heightTime))
  obtain ⟨R, hR, hR₁, hR₂⟩ : ∃ R, max M.length N.length + 1 ≤ R ∧
      max (1 - η) b < Real.sigmoid R ∧ Real.sigmoid (-R) < η :=
    ((eventually_ge_atTop _).and ((Real.tendsto_sigmoid_atTop.eventually
      (eventually_gt_nhds (max_lt (by linarith) hb))).and
      ((Real.tendsto_sigmoid_atBot.comp tendsto_neg_atTop_atBot).eventually
        (eventually_lt_nhds hη)))).exists
  have hR0 : 1 ≤ R := by linarith [M.length_nonneg, le_max_left M.length N.length]
  obtain ⟨E, hE⟩ := exists_isNormaliser (R + 1)
  obtain ⟨δ, hδ1, hδa, hδ⟩ : ∃ δ : ℝ, δ ≤ 1 ∧ Real.sigmoid δ < a ∧ 0 < δ :=
    ((((gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono fun t ht => ht.le).and
      (contDiff_sigmoid_infty.continuous.continuousAt.eventually_lt_const
        (by rw [Real.sigmoid_zero]; linarith))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp fun t ht => ⟨ht.1.1, ht.1.2, ht.2⟩
  set e := (hE.squareMap BordismAmbient).symm
  have hback : ∀ P : MooreBordism X Y, P.length + 1 ≤ R + 1 →
      (normalise P).toSubmanifold.cylinder.transport e hE.contDiff_squareMap_symm
        hE.contDiff_squareMap = P.toSubmanifold.cylinder := fun P hP => by
    rw [normalise_eq P hE hP, ← hE.transport_squareMap_cylinder]
    exact SignedSubmanifold.transport_transport_symm _ _ _ _ _ _ _ fun x =>
      (hE.squareMap BordismAmbient).symm_apply_apply x
  have hsheet : ∀ P : BordismPoints ε, P.sheet.transport e hE.contDiff_squareMap_symm
      hE.contDiff_squareMap = P.sheet := fun P => by
    conv_lhs => rw [← hE.transport_sheet P]
    exact SignedSubmanifold.transport_transport_symm _ _ _ _ _ _ _ fun x =>
      (hE.squareMap BordismAmbient).symm_apply_apply x
  have hEs : ∀ t ∈ Icc (-(R + 1)) (R + 1), E t = Real.sigmoid t := hE.eq_sigmoid
  set T₀ := S.transport e hE.contDiff_squareMap_symm hE.contDiff_squareMap
  have hbot : SignedSubmanifold.AgreeOn (Iio (-R) ×ˢ univ) T₀ M.toSubmanifold.cylinder := by
    have h := hM.transport e hE.contDiff_squareMap_symm hE.contDiff_squareMap
    rw [hback M (by linarith [le_max_left M.length N.length])] at h
    refine h.mono fun q hq => ?_
    show E q.1 < η
    exact (hE.strictMono (mem_Iio.1 hq.1)).trans
      ((hEs _ ⟨by linarith, by linarith⟩).trans_lt hR₂)
  have htop : SignedSubmanifold.AgreeOn (Ioi R ×ˢ univ) T₀ N.toSubmanifold.cylinder := by
    have h := hN.transport e hE.contDiff_squareMap_symm hE.contDiff_squareMap
    rw [hback N (by linarith [le_max_right M.length N.length])] at h
    refine h.mono fun q hq => ?_
    show 1 - η < E q.1
    exact (((le_max_left _ _).trans_lt hR₁).trans_eq (hEs _ ⟨by linarith, by linarith⟩).symm).trans
      (hE.strictMono (mem_Ioi.1 hq.1))
  have hright : SignedSubmanifold.AgreeOn (univ ×ˢ (Ioi R ×ˢ univ)) T₀ Y.sheet := by
    have h := hY.transport e hE.contDiff_squareMap_symm hE.contDiff_squareMap
    rw [hsheet] at h
    refine h.mono fun q hq => ?_
    show b < E q.2.1
    exact (((le_max_right _ _).trans_lt hR₁).trans_eq (hEs _ ⟨by linarith, by linarith⟩).symm).trans
      (hE.strictMono (mem_Ioi.1 hq.2.1))
  have hleft : SignedSubmanifold.AgreeOn (univ ×ˢ (Iio δ ×ˢ univ)) T₀ X.sheet := by
    have h := hX.transport e hE.contDiff_squareMap_symm hE.contDiff_squareMap
    rw [hsheet] at h
    refine h.mono fun q hq => ?_
    show E q.2.1 < a
    exact (hE.strictMono (mem_Iio.1 hq.2.1)).trans
      ((hEs _ ⟨by linarith, by linarith⟩).trans_lt hδa)
  let T : Canon.TwoBordism M N :=
    { toSubmanifold := T₀
      isCompact_inter := fun K hK => by
        have he : T₀.carrier ∩ heightTime ⁻¹' K = e ''
            (S.carrier ∩ heightTime ⁻¹' (Prod.map E E '' K)) := by
          rw [Homeomorph.image_eq_preimage_symm]
          ext q
          refine ⟨fun hq => ⟨(SignedSubmanifold.mem_transport _ _ _ _ _).1 hq.1, _, hq.2, rfl⟩,
            fun hq => ⟨(SignedSubmanifold.mem_transport _ _ _ _ _).2 hq.1, ?_⟩⟩
          obtain ⟨x, hx, hxq⟩ := hq.2
          show heightTime q ∈ K
          rwa [show heightTime q = x from
            ((hE.strictMono.injective.prodMap hE.strictMono.injective) hxq).symm]
        rw [he]
        exact (hcl _ (hK.image (hE.contDiff.continuous.prodMap hE.contDiff.continuous))).image
          e.continuous
      exists_bottom := ⟨-R, hbot⟩
      exists_top := ⟨R, htop⟩
      exists_left := ⟨δ, hδ, hleft⟩
      exists_right := ⟨R, hright⟩ }
  have hT : IsBoxed T R := ⟨by linarith [le_max_left M.length N.length],
    by linarith [le_max_right M.length N.length], hbot, htop, hright⟩
  refine ⟨T, (normaliseSurface_eq hT hE le_rfl).trans ?_⟩
  exact SignedSubmanifold.transport_transport_symm S e _ _ (hE.squareMap BordismAmbient) _ _
    fun x => (hE.squareMap BordismAmbient).apply_symm_apply x

end Bridge.Bord2
