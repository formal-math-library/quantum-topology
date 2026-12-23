/-
Smooth disoriented surfaces can be glued.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.EndCurves
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Retime
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Straight
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Surface
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Smooth disoriented surfaces can be glued

A smooth disoriented surface from `S` to `T` and one from `T` to `U` have a common end.  If its
intervals are traversed at speeds which agree at the marks, the two copies of the end are
diffeomorphic, and the surfaces are glued along straight collars.

## Main result

* `ClarkMorrisonWalker.SmoothCobordism.exists_gluing`.
-/

open Set Function Topology Manifold Sum Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

attribute [local instance] OpenClosedTFT.boundaryCurve OpenClosedTFT.isManifold_boundaryCurve

variable {S T U A B : DisorientedSmoothing} {M : SmoothCobordism S T} {M' : SmoothCobordism T U}

/-- An end is an open part of the boundary. -/
theorem IsPlacedEnd.isOpen_range {N : SmoothCobordism A B} {φ : T.Mark → N.carrier → ℝ}
    {f : EndPoint T → (𝓡∂ 2).boundary N.carrier} (h : N.IsPlacedEnd φ f) : IsOpen (range f) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, rfl⟩
  have h1 := (h.isLocalDiffeomorphAt p).map_nhds_eq'
  rw [EndPoint.curve_time] at h1
  rw [← h1]
  exact mem_map.2 (univ_mem' fun s => ⟨_, rfl⟩)

/-- Close to a point of an end the points of the end are those of the curve through it. -/
theorem IsPlacedEnd.eventually {N : SmoothCobordism A B} {φ : T.Mark → N.carrier → ℝ}
    {f : EndPoint T → (𝓡∂ 2).boundary N.carrier} (h : N.IsPlacedEnd φ f) {p : EndPoint T}
    {P : EndPoint T → Prop} (hP : ∀ᶠ s in 𝓝 p.time, P (p.curve s)) :
    ∀ᶠ b in 𝓝 (f p), ∀ q, f q = b → P q := by
  have h1 := (h.isLocalDiffeomorphAt p).map_nhds_eq'
  rw [EndPoint.curve_time] at h1
  rw [← h1, eventually_map]
  exact hP.mono fun s hs q hq => h.injective hq ▸ hs

/-- The map from one copy of an end to another is a local diffeomorphism. -/
theorem IsPlacedEnd.isLocalDiffeomorphAt_transfer {φ : T.Mark → M.carrier → ℝ}
    {f : EndPoint T → (𝓡∂ 2).boundary M.carrier} (h : M.IsPlacedEnd φ f)
    {φ' : T.Mark → M'.carrier → ℝ} {f' : EndPoint T → (𝓡∂ 2).boundary M'.carrier}
    (h' : M'.IsPlacedEnd φ' f') {Q : TopologicalSpace.Opens ((𝓡∂ 2).boundary M'.carrier)}
    {i : Q → EndPoint T} (hi : ∀ q, f' (i q) = q) :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun q => f (i q) := fun q => by
  have h1 := h'.isLocalDiffeomorphAt (i q)
  have h2 := h.isLocalDiffeomorphAt (i q)
  have h3 : f' ((i q).curve (i q).time) = q := by rw [EndPoint.curve_time, hi]
  have h4 := h1.localInverse_isLocalDiffeomorphAt
  have h5 : h1.localInverse (f' ((i q).curve (i q).time)) = (i q).time :=
    h1.localInverse_eventuallyEq_left.self_of_nhds
  have h6 := h1.localInverse_eventuallyEq_right
  rw [h3] at h4 h5 h6
  have h7 := isLocalDiffeomorph_subtype_val (I := 𝓡 1) (n := ∞) Q q
  have h8 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => f ((i q).curve s))
      (h1.localInverse q.1) := by
    rw [h5]
    exact h2
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    ((h7.comp 𝓘(ℝ, ℝ) ℝ h4).comp (𝓡 1) _ h8) ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually h6] with q' hq'
  exact congrArg f (h'.injective (hq'.trans (hi q').symm))

/-- **Two surfaces have collars of their common end.** -/
theorem exists_commonEnd {φ : EndMark S T → M.carrier → ℝ} {φ' : EndMark T U → M'.carrier → ℝ}
    (hφ : ∀ m, M.disorientation.Defines (φ m) (M.mark m))
    (hφ' : ∀ m, M'.disorientation.Defines (φ' m) (M'.mark m))
    {f : EndPoint T → (𝓡∂ 2).boundary M.carrier} (hf : M.IsPlacedEnd (fun m => φ (inr m)) f)
    (hfM : ∀ p, (f p).1 = M.target p)
    {f' : EndPoint T → (𝓡∂ 2).boundary M'.carrier} (hf' : M'.IsPlacedEnd (fun m => φ' (inl m)) f')
    (hfM' : ∀ p, (f' p).1 = M'.source p) (hcl : IsClosed (range f'))
    {c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary M.carrier → M.carrier} (hci : Injective c)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hc0 : ∀ b, c (halfLineMk 0, b) = b)
    (hcφ : ∀ m b, b.1 = M.mark m → ∀ᶠ p in 𝓝 (halfLineMk 0, b), φ m (c p) = φ m p.2)
    {c' : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary M'.carrier → M'.carrier} (hci' : Injective c')
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c')
    (hc0' : ∀ b, c' (halfLineMk 0, b) = b)
    (hcφ' : ∀ m b, b.1 = M'.mark m → ∀ᶠ p in 𝓝 (halfLineMk 0, b), φ' m (c' p) = φ' m p.2) :
    Nonempty (CommonEnd M M') := by
  let Q : TopologicalSpace.Opens ((𝓡∂ 2).boundary M'.carrier) := ⟨range f', hf'.isOpen_range⟩
  have : CompactSpace ((𝓡∂ 2).boundary M'.carrier) := compactSpace_boundary
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hcl.isCompact
  choose i hi using fun q : Q => q.2
  have hfi := hf.isLocalDiffeomorphAt_transfer hf' hi
  have hii : Injective i := fun q q' h =>
    Subtype.ext ((hi q).symm.trans ((congrArg f' h).trans (hi q')))
  refine ⟨{ base := Q
            lower := c ∘ Prod.map id fun q => f (i q)
            upper := c' ∘ Prod.map id Subtype.val
            isLocalDiffeomorph_lower := ?_
            injective_lower := hci.comp (injective_id.prodMap (hf.injective.comp hii))
            isLocalDiffeomorph_upper := ?_
            injective_upper := hci'.comp (injective_id.prodMap Subtype.val_injective)
            exists_base_iff := ?_
            exists_height := ?_ }⟩
  · exact fun p => ((((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p.1).prodMap (hfi p.2)).comp (𝓡∂ 2) _ (hc _))
  · exact fun p => ((((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      p.1).prodMap (isLocalDiffeomorph_subtype_val Q p.2)).comp (𝓡∂ 2) _ (hc' _))
  · intro x x'
    constructor
    · rintro ⟨q, rfl, rfl⟩
      refine ⟨i q, (hc0 _).trans (hfM _), (hc0' _).trans ?_⟩
      rw [← hi q]
      exact hfM' _
    · rintro ⟨p, rfl, rfl⟩
      let q : Q := ⟨f' p, mem_range_self p⟩
      refine ⟨q, ?_, ((hc0' q.1).trans (hfM' p)).symm⟩
      rw [← hfM, ← show i q = p from hf'.injective (hi q)]
      exact (hc0 _).symm
  · intro q hq
    have h1 : M.target (i q) ∈ M.seam := by
      rw [← hfM, ← hc0]
      exact hq
    obtain ⟨m, hm⟩ : ∃ m, i q = inl m := by
      rcases h2 : i q with m | ⟨k, z⟩ | ⟨k, t⟩
      · exact ⟨m, rfl⟩
      · exact (M.circle_notMem_seam _ _ (h2 ▸ h1)).elim
      · exact (M.interval_notMem_seam _ t.2 (h2 ▸ h1)).elim
    have e1 : (f (i q)).1 = M.mark (inr m) := by rw [hm, hfM]; rfl
    have e2 : q.1.1 = M'.mark (inl m) := by rw [← hi, hm, hfM']; rfl
    refine ⟨fun q' => φ' (inl m) q'.1.1, φ (inr m), φ' (inl m), ?_, ?_, ?_, ?_⟩
    · obtain ⟨V, hV, hs, -⟩ := hφ' (inl m)
      rw [← e2] at hV
      have h2 : ContinuousAt (fun q' : Q => q'.1.1) q :=
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt
      filter_upwards [h2.eventually (eventually_mem_nhds_iff.2 hV)] with q' hq'
      exact (hs.contMDiffAt hq').comp q' (OpenClosedTFT.contMDiff_boundary_val.contMDiffAt.comp q'
        (isLocalDiffeomorph_subtype_val (I := 𝓡 1) (n := ∞) Q q').contMDiffAt)
    · show M.disorientation.Defines (φ (inr m)) (c (halfLineMk 0, f (i q)))
      rw [hc0, e1]
      exact hφ _
    · show M'.disorientation.Defines (φ' (inl m)) (c' (halfLineMk 0, q.1))
      rw [hc0', e2]
      exact hφ' _
    · have h2 : ∀ᶠ q' in 𝓝 q, φ (inr m) (f (i q')).1 = φ' (inl m) q'.1.1 := by
        have h3 : ∀ᶠ s in 𝓝 (i q).time, φ (inr m) (f ((i q).curve s)).1 =
            φ' (inl m) (f' ((i q).curve s)).1 := by
          rw [hm]
          filter_upwards [hf.height m, hf'.height m] with s h4 h5 using h4.trans h5.symm
        have h4 := hf'.eventually
          (P := fun p => φ (inr m) (f p).1 = φ' (inl m) (f' p).1) h3
        rw [hi] at h4
        filter_upwards [continuous_subtype_val.continuousAt.eventually h4] with q' hq'
        have h5 := hq' (i q') (hi q')
        rwa [hi] at h5
      have h3 : Tendsto (Prod.map id fun q => f (i q)) (𝓝 ((halfLineMk 0, q) :
          EuclideanHalfSpace 1 × Q)) (𝓝 (halfLineMk 0, f (i q))) :=
        (continuous_id.prodMap hfi.contMDiff.continuous).continuousAt
      have h4 : Tendsto (Prod.map id Subtype.val) (𝓝 ((halfLineMk 0, q) :
          EuclideanHalfSpace 1 × Q)) (𝓝 (halfLineMk 0, q.1)) :=
        (continuous_id.prodMap continuous_subtype_val).continuousAt
      filter_upwards [h3.eventually (hcφ (inr m) _ e1), h4.eventually (hcφ' (inl m) _ e2),
        continuous_snd.continuousAt.eventually h2] with p h5 h6 h7
      exact ⟨h5.trans h7, h6⟩

/-- **Smooth disoriented surfaces can be glued** along a common end, if the intervals of the ends of
both are traversed at suitable speeds. -/
theorem exists_gluing (M : SmoothCobordism S T) (M' : SmoothCobordism T U) :
    ∃ (M₁ : SmoothCobordism S T) (M₁' : SmoothCobordism T U) (N : SmoothCobordism S U),
      (∀ Y, M.HasType Y → M₁.HasType Y) ∧ (∀ Y, M'.HasType Y → M₁'.HasType Y) ∧
        Nonempty (M₁.Gluing M₁' N) := by
  obtain ⟨φ, c, hφ, hci, hc, hc0, hcφ⟩ := M.exists_straightCollar
  obtain ⟨φ', c', hφ', hci', hc', hc0', hcφ'⟩ := M'.exists_straightCollar
  choose θ hθ hθd h0 h1 hτ using M.exists_time hφ
  choose θ' hθ' hθd' h0' h1' hτ' using M'.exists_time hφ'
  let M₁ := M.retime θ hθ hθd h0 h1
  let M₁' := M'.retime θ' hθ' hθd' h0' h1'
  let f : EndPoint T → (𝓡∂ 2).boundary M₁.carrier := fun p => ⟨_, M₁.isBoundaryPoint_target p⟩
  let f' : EndPoint T → (𝓡∂ 2).boundary M₁'.carrier := fun p => ⟨_, M₁'.isBoundaryPoint_source p⟩
  let g' : EndPoint U → (𝓡∂ 2).boundary M₁'.carrier := fun p => ⟨_, M₁'.isBoundaryPoint_target p⟩
  have hf : M₁.IsPlacedEnd (fun m => φ (inr m)) f :=
    isPlacedEnd (M := M₁) hφ hτ (km := inr) (kc := inr) (ki := inr) (fun _ => rfl) (fun _ => rfl)
      (fun p q h => M₁.injective_target (congrArg Subtype.val h)) (fun _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl
  have hf' : M₁'.IsPlacedEnd (fun m => φ' (inl m)) f' :=
    isPlacedEnd (M := M₁') hφ' hτ' (km := inl) (kc := inl) (ki := inl) (fun _ => rfl) (fun _ => rfl)
      (fun p q h => M₁'.injective_source (congrArg Subtype.val h)) (fun _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl
  have hg' : M₁'.IsPlacedEnd (fun m => φ' (inr m)) g' :=
    isPlacedEnd (M := M₁') hφ' hτ' (km := inr) (kc := inr) (ki := inr) (fun _ => rfl) (fun _ => rfl)
      (fun p q h => M₁'.injective_target (congrArg Subtype.val h)) (fun _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl
  have hcl : IsClosed (range f') := by
    have h2 : range f' = (range g')ᶜ := by
      ext b
      constructor
      · rintro ⟨p, rfl⟩ ⟨q, hq⟩
        exact M₁'.source_ne_target p q (congrArg Subtype.val hq).symm
      · intro hb
        rcases M₁'.source_or_target b.2 with ⟨p, hp⟩ | ⟨p, hp⟩
        exacts [⟨p, Subtype.ext hp⟩, (hb ⟨p, Subtype.ext hp⟩).elim]
    rw [h2]
    exact hg'.isOpen_range.isClosed_compl
  obtain ⟨C⟩ := exists_commonEnd (M := M₁) (M' := M₁') hφ hφ' hf (fun _ => rfl) hf' (fun _ => rfl)
    hcl hci hc hc0 hcφ hci' hc' hc0' hcφ'
  obtain ⟨N, hN⟩ := C.exists_gluing
  exact ⟨M₁, M₁', N, fun Y hY => hY, fun Y hY => hY, hN⟩

end ClarkMorrisonWalker.SmoothCobordism
