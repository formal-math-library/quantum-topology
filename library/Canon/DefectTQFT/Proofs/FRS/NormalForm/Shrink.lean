/-
Models with small zones.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.ShrunkLoops
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkAgree

/-!
# Shrinking the zones of a model

If the embedding of a model rests near its zones, there is a model with as small zones as wished
such that every tidy network drawn in the first has the vectors of one drawn in the second along
the same net with the same discs, in the region if the first is, and loops can be added around its
fragments if they can in the first.

## Main definitions

* `DefectTQFT.FRS.Model.IsShrink`: models which differ at most in smaller zones.

## Main results

* `DefectTQFT.FRS.exists_shrink`: the models with small zones.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

namespace Model

/-- The model differs at most in smaller zones and in the network giving the fixed parts. -/
def IsShrink (P P' : Model D) : Prop :=
  P'.depth = P.depth ∧ P'.proj = P.proj ∧ P'.push = P.push ∧
    ∀ b, ∃ (r : ℝ) (hr : 0 < r) (hle : r ≤ (P.zone b).radius),
      P'.zone b = (P.zone b).shrink r hr hle

theorem IsShrink.refl (P : Model D) : P.IsShrink P :=
  ⟨rfl, rfl, rfl, fun b => ⟨_, (P.zone b).radius_pos, le_rfl, rfl⟩⟩

theorem isShrink_shrinkZone (P : Model D) (b₀ : X.Bulk) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ref : Network X) : P.IsShrink (P.shrinkZone b₀ c hc hc1 ref) := by
  refine ⟨rfl, rfl, rfl, fun b => ?_⟩
  rcases eq_or_ne b b₀ with rfl | h
  · exact ⟨_, _, _, P.shrinkZone_zone_self hc hc1 ref⟩
  · exact ⟨_, (P.zone b).radius_pos, le_rfl, P.shrinkZone_zone_of_ne hc hc1 ref h⟩

theorem IsShrink.trans {P P' P'' : Model D} (h : P.IsShrink P') (h' : P'.IsShrink P'') :
    P.IsShrink P'' := by
  refine ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun b => ?_⟩
  obtain ⟨r, hr, hle, e⟩ := h.2.2.2 b
  obtain ⟨r', hr', hle', e'⟩ := h'.2.2.2 b
  have hr'r : r' ≤ r := hle'.trans_eq (congrArg Net.Disc.radius e)
  refine ⟨r', hr', hr'r.trans hle, e'.trans ?_⟩
  have : ∀ (W W' : Net.Disc X.carrier) (_ : W = W') (hW : r' ≤ W.radius) (hW' : r' ≤ W'.radius),
      W.shrink r' hr' hW = W'.shrink r' hr' hW' := by
    rintro W _ rfl _ _
    rfl
  exact this _ _ e hle' hr'r

variable (P : Model D) (b₀ : X.Bulk) {c : ℝ}

/-- The heights for the squeeze of the zone of `b₀`, read off one drawn network. -/
theorem exists_heights (hc : 0 < c) (hc1 : c ≤ 1) (K : Network X) (hK : P.IsTidy K) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ y ∈ (P.zone b₀).carrier, b ^ 2 < D.height y) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (K.strand r s).1 ∈ (P.zone b₀).openPart →
        (K.strand r s).1 ∉ ((P.zone b₀).shrink (c * (P.zone b₀).radius)
          (mul_pos hc (P.zone b₀).radius_pos)
          (mul_le_of_le_one_left (P.zone b₀).radius_pos.le hc1)).openPart →
        |(K.strand r s).2| < a := by
  set Z := P.zone b₀
  set Z' := Z.shrink (c * Z.radius) (mul_pos hc Z.radius_pos)
    (mul_le_of_le_one_left Z.radius_pos.le hc1)
  obtain ⟨y₀, hy₀, hmin⟩ := Z.isCompact_carrier.exists_isMinOn
    ⟨_, Z.openPart_subset_carrier Z.centrePt_mem_openPart⟩
    D.isBoundaryDefining.contMDiff.continuous.continuousOn
  have hm : 0 < D.height y₀ := (D.isBoundaryDefining.nonneg y₀).lt_of_ne' fun e =>
    disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (P.zone_interior b₀ hy₀)
      ((D.isBoundaryDefining.eq_zero_iff y₀).1 e)
  set L : Set ℝ := insert 0 (⋃ r, (fun s => |(K.strand r s).2|) ''
    {s ∈ Icc (0 : ℝ) 1 | (K.strand r s).1 ∈ Z.carrier \ Z'.openPart})
  have hL : IsCompact L := by
    refine IsCompact.insert (isCompact_iUnion fun r => ?_) 0
    have hcont := (K.strand_contMDiffOn r).continuousOn
    refine IsCompact.image_of_continuousOn ?_
      ((continuous_abs.comp continuous_snd).comp_continuousOn (hcont.mono fun s hs => hs.1))
    exact isCompact_Icc.of_isClosed_subset ((continuous_fst.comp_continuousOn hcont
      ).preimage_isClosed_of_isClosed isClosed_Icc
        (Z.isClosed_carrier.sdiff Z'.isOpen_openPart)) inter_subset_left
  obtain ⟨M, hM, hmax⟩ := hL.exists_isGreatest (insert_nonempty _ _)
  have hM0 : 0 ≤ M := hmax (mem_insert _ _)
  have hlt : M < Real.sqrt (D.height y₀) := by
    rcases hM with rfl | hM
    · exact Real.sqrt_pos.2 hm
    obtain ⟨r, s, ⟨hs, hy, hy'⟩, rfl⟩ := mem_iUnion.1 hM
    show |(K.strand r s).2| < _
    by_cases ht : (K.strand r s).2 = 0
    · rw [ht, abs_zero]
      exact Real.sqrt_pos.2 hm
    have hb : (K.strand r s).1 ∉ range X.bulkPt := by
      rintro ⟨d, hd⟩
      obtain rfl := P.zone_eq_of_mem (hd ▸ hy)
        ((P.zone d).openPart_subset_carrier (P.bulkPt_mem_zone d))
      exact hy' (hd ▸ (P.zone_centre b₀ ▸ Z'.centrePt_mem_openPart : X.bulkPt b₀ ∈ Z'.openPart))
    obtain ⟨d, hd, hd'⟩ := hK.slab r s hs ht hb
    obtain rfl := P.zone_eq_of_mem hy ((P.zone d).openPart_subset_carrier hd)
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    exact hd' y₀ hy₀
  obtain ⟨a, hMa, ha⟩ := exists_between hlt
  obtain ⟨b, hab, hb⟩ := exists_between ha
  refine ⟨a, b, hM0.trans_lt hMa, hab, fun y hy => ?_, fun r s hs hy hy' => ?_⟩
  · exact ((Real.lt_sqrt ((hM0.trans_lt hMa).trans hab).le).1 hb).trans_le (hmin hy)
  · exact (hmax (mem_insert_of_mem _ (mem_iUnion.2
      ⟨r, s, ⟨hs, Z.openPart_subset_carrier hy, hy'⟩, rfl⟩))).trans_lt hMa

/-- A squeeze for a drawn network, with the given heights. -/
theorem exists_isShrinking (hc : 0 < c) (hc1 : c ≤ 1)
    (hpush : ∀ x ∈ (P.zone b₀).carrier, P.push =ᶠ[𝓝 x] id) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : ∀ y ∈ (P.zone b₀).carrier, b ^ 2 < D.height y) {G V E : Set X.carrier}
    {disc : X.carrier → Net.Disc X.carrier} {K : Network X} (hK : IsDrawnAlong P G V E disc K)
    (hT : P.IsTidy K)
    (hlow : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (K.strand r s).2 ≠ 0 →
      (K.strand r s).1 ∈ (P.zone b₀).openPart →
        (K.strand r s).1 ∉ ((P.zone b₀).shrink (c * (P.zone b₀).radius)
          (mul_pos hc (P.zone b₀).radius_pos)
          (mul_le_of_le_one_left (P.zone b₀).radius_pos.le hc1)).openPart →
        |(K.strand r s).2| < a) :
    ∃ ψ, P.IsShrinking K b₀ c a b ψ ∧ ψ.support ⊆ (disc (X.bulkPt b₀)).openPart := by
  set Z := P.zone b₀
  set U := (disc (X.bulkPt b₀)).openPart ∩ {x | P.push =ᶠ[𝓝 x] id} ∩
    ({x | 1 < P.depth x} ∩ {x | b ^ 2 < D.height x})
  have hU : IsOpen U := ((disc _).isOpen_openPart.inter isOpen_setOfPred_eventually_nhds).inter
    ((isOpen_lt continuous_const P.continuous_depth).inter
      (isOpen_lt continuous_const D.isBoundaryDefining.contMDiff.continuous))
  have hZ : Z.radius < Z.centre 0 := Z.centred.resolve_left fun h0 =>
    disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
      (P.zone_interior b₀ (Z.openPart_subset_carrier Z.centrePt_mem_openPart))
      (Z.isBoundaryPoint_centrePt_iff.2 h0)
  have hZU : Z.carrier ⊆ U := fun x hx => by
    refine ⟨⟨hK.zone_subset b₀ hx, hpush x hx⟩, ?_, hb x hx⟩
    have h := P.one_lt_depth_push (P.zone_interior b₀ hx)
    rwa [P.push_zone b₀ x hx] at h
  obtain ⟨ψ, hψU, hψ⟩ := Z.exists_zoneSqueeze hZ hU hZU hc hc1
  have hsub : ψ.support ⊆ (disc (X.bulkPt b₀)).openPart := fun x hx => (hψU hx).1.1
  exact ⟨ψ, ⟨hψ, fun x hx => (hψU hx).1.2.self_of_nhds, fun x hx => (hψU hx).2.1,
    fun d hd => (hK.disjoint_support hsub (Or.inl (hK.bulkPt_mem d))
      (X.bulkPt_injective.ne hd)).mono_right ((hK.zone_subset d).trans
        (disc _).openPart_subset_carrier),
    fun x hx => (hψU hx).2.2, ha, hab, hT, hlow⟩, hsub⟩

end Model

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **One zone is squeezed**, for all drawn networks at once, given one of them. -/
theorem exists_shrinkZone (P : Model D) (b₀ : X.Bulk)
    (hpush : ∀ x ∈ (P.zone b₀).carrier, P.push =ᶠ[𝓝 x] id) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {G₀ V₀ E₀ : Set X.carrier} {disc₀ : X.carrier → Net.Disc X.carrier} {K₀ : Network X}
    (hK₀ : IsDrawnAlong P G₀ V₀ E₀ disc₀ K₀) (hT₀ : P.IsTidy K₀) (hr₀ : K₀.IsInRegion D) :
    ∃ ref : Network X, (HasLoops Z P → HasLoops Z (P.shrinkZone b₀ c hc hc1 ref)) ∧
      ∀ {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier}
      {K : Network X}, IsDrawnAlong P G V E disc K → P.IsTidy K →
        P.HasStraightCuts G disc K →
        ∃ K', IsDrawnAlong (P.shrinkZone b₀ c hc hc1 ref) G V E disc K' ∧
          (P.shrinkZone b₀ c hc hc1 ref).IsTidy K' ∧
          (P.shrinkZone b₀ c hc hc1 ref).HasStraightCuts G disc K' ∧
          (K.IsInRegion D → K'.IsInRegion D) ∧ HaveEqualVectors Z.map Z.unit D K K' := by
  obtain ⟨a, b, ha, hab, hb, hlow₀⟩ := P.exists_heights b₀ hc hc1 K₀ hT₀
  obtain ⟨ψ₀, h₀, -⟩ := P.exists_isShrinking b₀ hc hc1 hpush ha hab hb hK₀ hT₀
    fun r s hs _ => hlow₀ r s hs
  refine ⟨h₀.network, fun hL => h₀.hasLoops Z hK₀ hr₀ hL, fun {G V E disc K} hK hT hst => ?_⟩
  have hag : Network.AgreeOn D.height K K₀ P.fixedPart := hK.agree.trans hK₀.agree.symm
  obtain ⟨ψ, h, hsub⟩ := P.exists_isShrinking b₀ hc hc1 hpush ha hab hb hK hT
    fun r s hs ht hy hy' => by
      have hbulk : (K.strand r s).1 ∉ range X.bulkPt := by
        rintro ⟨d, hd⟩
        obtain rfl := P.zone_eq_of_mem (hd ▸ (P.zone b₀).openPart_subset_carrier hy)
          ((P.zone d).openPart_subset_carrier (P.bulkPt_mem_zone d))
        refine hy' (hd ▸ ?_)
        rw [← P.zone_centre b₀]
        exact Net.Disc.centrePt_mem_openPart _
      obtain ⟨d, hd, hd'⟩ := hT.slab r s hs ht hbulk
      obtain rfl := P.zone_eq_of_mem ((P.zone b₀).openPart_subset_carrier hy)
        ((P.zone d).openPart_subset_carrier hd)
      have hz : (⟨K.strand r s, (1 : ℝ) • curveVelocity (K.strand r) s,
          (1 : ℝ) • K.framing r s + (0 : ℝ) • curveVelocity (K.strand r) s,
            K.colouring.ribbon r⟩ :
          Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈
          {z ∈ K.strandFigure D.height | z.1.1 ∈ P.fixedPart} :=
        ⟨⟨r, s, hs, hd' _ ((P.zone b₀).openPart_subset_carrier hy),
          1, one_pos, 1, one_pos, 0, rfl⟩, Or.inr (mem_iUnion.2 ⟨b₀, hy⟩)⟩
      rw [hag.1] at hz
      obtain ⟨r', s', hs', -, _, -, _, -, _, e⟩ := hz.1
      have hpt : K.strand r s = K₀.strand r' s' := congrArg Sigma.fst e
      rw [hpt] at hy hy' ⊢
      exact hlow₀ r' s' hs' hy hy'
  exact ⟨h.network, h.isDrawnAlong hK hsub hst (h.agreeOn h₀ hK h₀.network hag), h.isTidy _,
    h.hasStraightCuts hK hsub hst, fun hr => Network.isInRegion_slabMotion hr ψ h.pos h.lt h.height,
    K.haveEqualVectors_slabMotion Z ψ h.pos h.lt h.height⟩

/-- **The fragments fit any small zones**, whatever the network, given one tidy network drawn in
the model, and keep their loops. -/
theorem exists_shrink (P : Model D) (hpush : ∀ b, ∀ x ∈ (P.zone b).carrier, P.push =ᶠ[𝓝 x] id)
    {G₀ V₀ E₀ : Set X.carrier} {disc₀ : X.carrier → Net.Disc X.carrier} {K₀ : Network X}
    (hK₀ : IsDrawnAlong P G₀ V₀ E₀ disc₀ K₀) (hT₀ : P.IsTidy K₀)
    (hst₀ : P.HasStraightCuts G₀ disc₀ K₀) (hr₀ : K₀.IsInRegion D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P' : Model D, P.IsShrink P' ∧ (∀ b, (P'.zone b).radius < δ) ∧
      (∀ b, ∀ x ∈ (P'.zone b).carrier, P'.push =ᶠ[𝓝 x] id) ∧ (HasLoops Z P → HasLoops Z P') ∧
      ∀ {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X},
        IsDrawnAlong P G V E disc K → P.IsTidy K → P.HasStraightCuts G disc K →
          ∃ K', IsDrawnAlong P' G V E disc K' ∧ P'.IsTidy K' ∧ P'.HasStraightCuts G disc K' ∧
            (K.IsInRegion D → K'.IsInRegion D) ∧ HaveEqualVectors Z.map Z.unit D K K' := by
  classical
  suffices ∀ S : Finset X.Bulk, ∃ P' : Model D, P.IsShrink P' ∧
      (∀ b ∈ S, (P'.zone b).radius < δ) ∧
      (∀ b, ∀ x ∈ (P'.zone b).carrier, P'.push =ᶠ[𝓝 x] id) ∧ (HasLoops Z P → HasLoops Z P') ∧
      ∀ {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X},
        IsDrawnAlong P G V E disc K → P.IsTidy K → P.HasStraightCuts G disc K →
          ∃ K', IsDrawnAlong P' G V E disc K' ∧ P'.IsTidy K' ∧ P'.HasStraightCuts G disc K' ∧
            (K.IsInRegion D → K'.IsInRegion D) ∧ HaveEqualVectors Z.map Z.unit D K K' by
    obtain ⟨P', h1, h2, h3, h4, h5⟩ := this Finset.univ
    exact ⟨P', h1, fun b => h2 b (Finset.mem_univ b), h3, h4, h5⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨P, .refl P, by simp, hpush, id, fun {G V E disc K} hK hT hst => ⟨K, hK, hT, hst, id,
      Iff.rfl, fun M M' h h' => h.fillingVector_eq Z h'⟩⟩
  | insert b₀ S hb₀ ih =>
    obtain ⟨P₁, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨K₁, hK₁, hT₁, -, hr₁, -⟩ := h5 hK₀ hT₀ hst₀
    set r := (P₁.zone b₀).radius
    have hr : 0 < r := (P₁.zone b₀).radius_pos
    set c := min 1 (δ / (2 * r))
    have hc : 0 < c := lt_min one_pos (by positivity)
    have hc1 : c ≤ 1 := min_le_left _ _
    obtain ⟨ref, hloops, href⟩ := exists_shrinkZone Z P₁ b₀ (h3 b₀) hc hc1 hK₁ hT₁ (hr₁ hr₀)
    refine ⟨P₁.shrinkZone b₀ c hc hc1 ref, h1.trans (P₁.isShrink_shrinkZone b₀ hc hc1 ref),
      fun b hb => ?_, fun b x hx => h3 b x (P₁.shrinkZone_carrier_subset hc hc1 ref b hx),
      hloops ∘ h4, fun hK hT hst => ?_⟩
    · rcases eq_or_ne b b₀ with rfl | hne
      · rw [P₁.shrinkZone_zone_self hc hc1 ref]
        show c * r < δ
        calc c * r ≤ δ / (2 * r) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
          _ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ
      · rw [P₁.shrinkZone_zone_of_ne hc hc1 ref hne]
        exact h2 b (Finset.mem_of_mem_insert_of_ne hb hne)
    · obtain ⟨K₁, hK₁, hT₁, hst₁, hr₁, e₁⟩ := h5 hK hT hst
      obtain ⟨K₂, hK₂, hT₂, hst₂, hr₂, e₂⟩ := href hK₁ hT₁ hst₁
      exact ⟨K₂, hK₂, hT₂, hst₂, hr₂ ∘ hr₁, e₁.trans e₂⟩

end DefectTQFT.FRS

end
