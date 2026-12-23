/-
A surface cut along the zero set of a band, with two caps glued to the sides.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.Bordism.SeamSignature
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensExtend

/-!
# Cutting a surface and capping it

Let `F : P → X` be an orientation preserving open embedding of the band `|h| < ε` of a compact
model surface `P` into a compact surface `X`.  The surface `X` without the image of `h = 0` and
the parts `h > -ε`, `h < ε` of two copies of `P` glue along the halves of the band to a compact
oriented surface.

## Main results

* `DefectTQFT.FRS.nonempty_cutSurface`: the surface exists.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [IsManifold (𝓡∂ 2) ∞ P]

/-- A surface cut along `F '' {h = 0}` and capped by two copies of parts of `P`. -/
structure CutSurface (oX : Manifold.Orientation (𝓡∂ 2) X) (oP : Manifold.Orientation (𝓡∂ 2) P)
    (F : P → X) (h : P → ℝ) (ε : ℝ) where
  /-- The points. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 2) carrier
  /-- The map of the old surface. -/
  rest : X → carrier
  /-- The maps of the caps. -/
  cap : Bool → P → carrier
  isClosed_cut : IsClosed (F '' {p | h p = 0})
  rest_spec : ∀ x ∉ F '' {p | h p = 0}, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ rest x ∧
    oX.PreservesAt orientation rest x
  cap_spec : ∀ b p, -ε < side b * h p → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (cap b) p ∧
    oP.PreservesAt orientation (cap b) p
  rest_injOn : InjOn rest (F '' {p | h p = 0})ᶜ
  cap_injective : ∀ b c p q, -ε < side b * h p → -ε < side c * h q → cap b p = cap c q →
    b = c ∧ p = q
  overlap : ∀ x ∉ F '' {p | h p = 0}, ∀ b p, -ε < side b * h p →
    (rest x = cap b p ↔ side b * h p < 0 ∧ x = F p)
  cover : ∀ y, (∃ x ∉ F '' {p | h p = 0}, rest x = y) ∨
    ∃ b p, -ε < side b * h p ∧ cap b p = y

namespace CutSurface

variable {oX : Manifold.Orientation (𝓡∂ 2) X} {oP : Manifold.Orientation (𝓡∂ 2) P} {F : P → X}
  {h : P → ℝ} {ε : ℝ} (Y : CutSurface oX oP F h ε)

instance : TopologicalSpace Y.carrier := Y.topologicalSpace

instance : T2Space Y.carrier := Y.t2Space

instance : CompactSpace Y.carrier := Y.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) Y.carrier := Y.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ Y.carrier := Y.isManifold

end CutSurface

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- A map which is a local diffeomorphism on an open set, read there, is one. -/
theorem isLocalDiffeomorphAt_of_comp_val {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Z] {U : Opens X} {f : X → Z} (y : U)
    (hf : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (f ∘ Subtype.val : U → Z) y) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f y := by
  have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) U y
  have h1 : hv.localInverse (y : X) = y := hv.localInverse_left_inv hv.localInverse_mem_target
  have h2 := hv.localInverse_isLocalDiffeomorphAt.comp (𝓡∂ 2) Z (by rw [h1]; exact hf)
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h2 ?_
  filter_upwards [hv.localInverse_eventuallyEq_right] with z hz
  exact congrArg f (show ((hv.localInverse z : U) : X) = z from hz)

/-- The point `p` of the copy of the model on the side `b`. -/
def capCopy (b : Bool) (p : P) : P ⊕ P :=
  if b then Sum.inl p else Sum.inr p

omit [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P] [TopologicalSpace P] in
theorem exists_capCopy (q : P ⊕ P) : ∃ b p, capCopy b p = q := by
  rcases q with p | p
  exacts [⟨true, p, rfl⟩, ⟨false, p, rfl⟩]

omit [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P] [TopologicalSpace P] in
theorem capCopy_injective {b c : Bool} {p q : P} (e : capCopy b p = capCopy c q) :
    b = c ∧ p = q := by
  cases b <;> cases c <;> simp [capCopy] at e ⊢ <;> exact e

/-- **The cut and capped surface exists.** -/
theorem nonempty_cutSurface [T2Space X] [CompactSpace X] [T2Space P] [CompactSpace P]
    (oX : Manifold.Orientation (𝓡∂ 2) X) (oP : Manifold.Orientation (𝓡∂ 2) P) {F : P → X}
    {h : P → ℝ} {ε : ℝ} (hε : 0 < ε) (hh : Continuous h)
    (hF : ∀ p, |h p| < ε →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ F p ∧ oP.PreservesAt oX F p)
    (hinj : InjOn F {p | |h p| < ε}) (hne : ∃ p, -ε < h p ∧ h p < 0) :
    Nonempty (CutSurface oX oP F h ε) := by
  classical
  set Z : Set X := F '' {p | h p = 0} with hZdef
  have hband : {p | h p = 0} ⊆ {p | |h p| < ε} := fun p hp => by
    simp [show h p = 0 from hp, hε]
  have hFc : ContinuousOn F {p | |h p| < ε} := fun p hp =>
    (hF p hp).1.contMDiffAt.continuousAt.continuousWithinAt
  have hZ : IsClosed Z := ((isClosed_eq hh continuous_const).isCompact.image_of_continuousOn
    (hFc.mono hband)).isClosed
  have hnZ : ∀ {p}, |h p| < ε → h p ≠ 0 → F p ∉ Z := by
    rintro p hp hp0 ⟨p', hp', e⟩
    exact hp0 (hinj (hband hp') hp e ▸ hp')
  -- the pieces
  set g : P ⊕ P → ℝ := Sum.elim (fun p => side true * h p) (fun p => side false * h p) with hg
  have hgc : Continuous g := ((continuous_const.mul hh).sumElim (continuous_const.mul hh))
  set pt : P ⊕ P → P := Sum.elim id id with hpt
  have hgcopy : ∀ b p, g (capCopy b p) = side b * h p := fun b p => by cases b <;> rfl
  have hptcopy : ∀ b p, pt (capCopy b p) = p := fun b p => by cases b <;> rfl
  have habs : ∀ b p, |side b * h p| = |h p| := fun b p => by cases b <;> simp [side]
  let A : Opens (P ⊕ P) := ⟨{q | -ε < g q}, isOpen_lt continuous_const hgc⟩
  let R : Opens X := ⟨Zᶜ, hZ.isOpen_compl⟩
  let U : Opens A := ⟨{q | g q < 0}, isOpen_lt (hgc.comp continuous_subtype_val) continuous_const⟩
  obtain ⟨p₀, hp₀, hp₀'⟩ := hne
  have hp₀ε : |h p₀| < ε := abs_lt.2 ⟨hp₀, hp₀'.trans hε⟩
  let q₀ : A := ⟨capCopy true p₀, by
    show -ε < g (capCopy true p₀)
    rw [hgcopy]; simpa [side] using hp₀⟩
  let r₀ : R := ⟨F p₀, hnZ hp₀ε hp₀'.ne⟩
  have : Nonempty A := ⟨q₀⟩
  let σ : A → R := fun q => if hq : F (pt q) ∉ Z then ⟨F (pt q), hq⟩ else r₀
  have hU : ∀ q ∈ U, ∃ b p, capCopy b p = (q : P ⊕ P) ∧ -ε < side b * h p ∧ side b * h p < 0 ∧
      |h p| < ε ∧ (σ q : X) = F p := by
    intro q hq
    obtain ⟨b, p, e⟩ := exists_capCopy (q : P ⊕ P)
    have h1 : -ε < side b * h p := hgcopy b p ▸ e ▸ q.2
    have h2 : side b * h p < 0 := hgcopy b p ▸ e ▸ hq
    have h3 : |h p| < ε := habs b p ▸ abs_lt.2 ⟨h1, h2.trans hε⟩
    have h4 : pt q = p := e ▸ hptcopy b p
    have h5 : F (pt q) ∉ Z := h4.symm ▸ hnZ h3 fun e0 => by simp [e0] at h2
    exact ⟨b, p, e, h1, h2, h3, by simp only [σ, dif_pos h5, h4]⟩
  have hσinj : InjOn σ U := by
    intro q hq q' hq' e
    obtain ⟨b, p, eb, -, hb, hp, ep⟩ := hU q hq
    obtain ⟨b', p', eb', -, hb', hp', ep'⟩ := hU q' hq'
    obtain rfl : p = p' := hinj hp hp' (ep.symm.trans ((congrArg Subtype.val e).trans ep'))
    obtain rfl : b = b' := by
      cases b <;> cases b' <;> first | rfl | (simp [side] at hb hb'; linarith)
    exact Subtype.ext (eb.symm.trans eb')
  have hσev : ∀ q ∈ U, (Subtype.val ∘ σ : A → X) =ᶠ[𝓝 q] (F ∘ pt) ∘ Subtype.val := fun q hq => by
    filter_upwards [U.isOpen.mem_nhds hq] with q' hq'
    obtain ⟨b, p, e, -, -, -, ep⟩ := hU q' hq'
    simp only [Function.comp_apply, ep, ← e, hptcopy]
  have hFpt : ∀ q ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (F ∘ pt) (q : P ⊕ P) ∧
      (oP.sum oP).PreservesAt oX (F ∘ pt) (q : P ⊕ P) := fun q hq => by
    obtain ⟨b, p, e, -, -, hp, -⟩ := hU q hq
    rw [← e]
    cases b
    · exact ⟨_root_.isLocalDiffeomorphAt_comp_inr_iff.1 (hF p hp).1,
        (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ (F ∘ pt) p).1 (hF p hp).2⟩
    · exact ⟨_root_.isLocalDiffeomorphAt_comp_inl_iff.1 (hF p hp).1,
        (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ (F ∘ pt) p).1 (hF p hp).2⟩
  have hσld : ∀ q ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ σ q := fun q hq =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val R (σ q))
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Manifold.isLocalDiffeomorph_subtype_val A q).comp (𝓡∂ 2) X (hFpt q hq).1)
        (hσev q hq).symm)
  have hσo : ∀ q ∈ U, ((oP.sum oP).restrictOpens A).PreservesAt (oX.restrictOpens R) σ q :=
    fun q hq => by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (oX.restrictOpens_preserves R (σ q)) ?_
      ((Manifold.isLocalDiffeomorph_subtype_val R (σ q)).mdifferentiableAt (n := ∞) (by simp))
      ((hσld q hq).mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (hσev q hq).symm
    exact (hFpt q hq).2.comp ((oP.sum oP).restrictOpens_preserves A q)
      ((hFpt q hq).1.mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val A q).mdifferentiableAt (n := ∞) (by simp))
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt U σ hσinj hσld
  have hV : ∀ y : R, ∀ p, |h p| < ε → (y : X) = F p → y ∈ D.V := fun y p hp e => by
    have hp0 : h p ≠ 0 := fun e0 => y.2 ⟨p, e0, e.symm⟩
    obtain ⟨b, hb⟩ : ∃ b, side b * h p < 0 := by
      rcases lt_or_gt_of_ne hp0 with h0 | h0
      exacts [⟨true, by simpa [side] using h0⟩, ⟨false, by simpa [side] using h0⟩]
    have hmem : -ε < g (capCopy b p) := by
      rw [hgcopy]; exact (abs_lt.1 ((habs b p).trans_lt hp)).1
    rw [← SetLike.mem_coe, hDV]
    refine ⟨⟨capCopy b p, hmem⟩, show g (capCopy b p) < 0 by rwa [hgcopy], Subtype.ext ?_⟩
    obtain ⟨b', p', eb, -, -, -, ep⟩ := hU ⟨capCopy b p, hmem⟩
      (show g (capCopy b p) < 0 by rwa [hgcopy])
    rw [ep, e, (capCopy_injective eb).2]
  -- Hausdorff and compact
  have : T2Space D.Space := by
    refine D.t2Space fun q y hq hy => ⟨{q | -(ε / 2) < g q},
      {y | (y : X) ∉ F '' {p | |h p| ≤ ε / 2}},
      isOpen_lt continuous_const (hgc.comp continuous_subtype_val),
      ((((isClosed_le (continuous_abs.comp hh) continuous_const).isCompact.image_of_continuousOn
        (hFc.mono fun p (hp : |h p| ≤ ε / 2) => show |h p| < ε by linarith)).isClosed).preimage
          continuous_subtype_val).isOpen_compl, ?_, ?_, ?_⟩
    · have : ¬ g q < 0 := fun hg0 => hq (hDU ▸ hg0)
      show -(ε / 2) < g q
      linarith
    · rintro ⟨p, hp, e⟩
      exact hy (hV y p (show |h p| < ε by linarith [show |h p| ≤ ε / 2 from hp]) e.symm)
    · intro q' hq' hqU hyB
      rw [hDU] at hqU
      obtain ⟨b, p, e, hb1, hb2, -, ep⟩ := hU q' hqU
      have hq'' : -(ε / 2) < side b * h p := hgcopy b p ▸ e ▸ hq'
      refine hyB ⟨p, ?_, by rw [hDσ]; exact ep.symm⟩
      show |h p| ≤ ε / 2
      rw [← habs b p, abs_le]
      constructor <;> linarith
  have : CompactSpace D.Space := by
    have hA2 : {q : P ⊕ P | -(ε / 2) ≤ g q} ⊆ A := fun q (hq : -(ε / 2) ≤ g q) =>
      show -ε < g q by linarith
    have hK₁ : IsCompact ((Subtype.val : A → P ⊕ P) ⁻¹' {q | -(ε / 2) ≤ g q}) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (isClosed_le
        continuous_const hgc).isCompact (by simpa [Subtype.range_coe_subtype] using hA2)
    have hsmall : {p | |h p| < ε / 2} ⊆ {p | |h p| < ε} := fun p (hp : |h p| < ε / 2) =>
      show |h p| < ε by linarith
    have hW : IsOpen (F '' {p | |h p| < ε / 2}) :=
      IsLocalDiffeomorphAt.isOpen_image_of_forall (isOpen_lt (continuous_abs.comp hh)
        continuous_const) fun p hp => (hF p (hsmall hp)).1
    have hK₂ : IsCompact ((Subtype.val : R → X) ⁻¹' (F '' {p | |h p| < ε / 2})ᶜ) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
        hW.isClosed_compl.isCompact (by
          intro x hx
          refine ⟨⟨x, fun hxZ => hx ?_⟩, rfl⟩
          obtain ⟨p, hp, rfl⟩ := hxZ
          exact ⟨p, by simp [show h p = 0 from hp, hε], rfl⟩)
    refine D.compactSpace hK₁ hK₂ (fun q => ?_) fun y => ?_
    · by_cases hq : -(ε / 2) ≤ g q
      · exact Or.inl hq
      · have hqU : q ∈ U := show g q < 0 by linarith [not_le.1 hq]
        obtain ⟨b, p, e, -, -, hp, ep⟩ := hU q hqU
        refine Or.inr ⟨hDU ▸ hqU, ?_⟩
        rintro ⟨p', hp', e'⟩
        rw [hDσ, ep] at e'
        obtain rfl := hinj (hsmall hp') hp e'
        rw [← e, hgcopy, not_le] at hq
        linarith [(abs_lt.1 ((habs b p').trans_lt hp')).1]
    · by_cases hy : (y : X) ∈ F '' {p | |h p| < ε / 2}
      · obtain ⟨p, hp, e⟩ := hy
        have hyV := hV y p (hsmall hp) e.symm
        refine Or.inr ⟨hyV, ?_⟩
        obtain ⟨b, p', eb, -, -, hp', ep⟩ := hU _ (hDU ▸ D.τ_mem y hyV)
        rw [← hDσ, D.σ_τ y hyV, ← e] at ep
        obtain rfl := hinj (hsmall hp) hp' ep
        show -(ε / 2) ≤ g (D.τ y)
        rw [← eb, hgcopy]
        linarith [(abs_lt.1 ((habs b p).trans_lt hp)).1]
      · exact Or.inl hy
  have : IsManifold (𝓡∂ 2) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have hD1 : D.IsSmooth (𝓡∂ 2) 1 := ⟨fun x hx => (hD.1 x hx).of_le (by simp),
    fun y hy => (hD.2 y hy).of_le (by simp)⟩
  obtain ⟨o, hol, hor⟩ := Manifold.OpenGluing.exists_orientation hD1
    ((oP.sum oP).restrictOpens A) (oX.restrictOpens R) (hDσ.symm ▸ hDU.symm ▸ hσo)
  let capExt : P ⊕ P → D.Space := fun q => if hq : q ∈ A then D.inl ⟨q, hq⟩ else D.inl q₀
  let rest : X → D.Space := fun x => if hx : x ∈ R then D.inr ⟨x, hx⟩ else D.inl q₀
  have hrest : (rest ∘ Subtype.val : R → D.Space) = D.inr := funext fun y => dif_pos y.2
  have hcapExt : (capExt ∘ Subtype.val : A → D.Space) = D.inl := funext fun q => dif_pos q.2
  have hmemA : ∀ {b p}, -ε < side b * h p → capCopy b p ∈ A := fun {b p} hp =>
    show -ε < g (capCopy b p) by rwa [hgcopy]
  have hcap : ∀ {b p} (hp : -ε < side b * h p),
      capExt (capCopy b p) = D.inl ⟨capCopy b p, hmemA hp⟩ := fun hp => dif_pos (hmemA hp)
  have hrestx : ∀ {x} (hx : x ∉ Z), rest x = D.inr ⟨x, hx⟩ := fun hx => dif_pos hx
  refine ⟨{
    carrier := D.Space
    orientation := o
    rest := rest
    cap := fun b p => capExt (capCopy b p)
    isClosed_cut := hZ
    rest_spec := fun x hx => ⟨isLocalDiffeomorphAt_of_comp_val (⟨x, hx⟩ : R)
        (hrest ▸ Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _),
      Manifold.Orientation.preservesAt_of_eq_on_opens (oX.restrictOpens_preserves R) hor
        ((Manifold.OpenGluing.contMDiff_inr hD).of_le (by simp))
        (fun y => congrFun hrest y) ⟨x, hx⟩⟩
    cap_spec := fun b p hp => ?_
    rest_injOn := fun x hx y hy e => ?_
    cap_injective := fun b c p q hp hq e => ?_
    overlap := fun x hx b p hp => ?_
    cover := fun y => ?_ }⟩
  · have hq : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ capExt (capCopy b p) ∧
        (oP.sum oP).PreservesAt o capExt (capCopy b p) :=
      ⟨isLocalDiffeomorphAt_of_comp_val (⟨_, hmemA hp⟩ : A)
        (hcapExt ▸ Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _),
      Manifold.Orientation.preservesAt_of_eq_on_opens ((oP.sum oP).restrictOpens_preserves A) hol
        ((Manifold.OpenGluing.contMDiff_inl hD).of_le (by simp))
        (fun y => congrFun hcapExt y) ⟨_, hmemA hp⟩⟩
    cases b
    · exact ⟨_root_.isLocalDiffeomorphAt_comp_inr_iff.2 hq.1,
        (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ capExt p).2 hq.2⟩
    · exact ⟨_root_.isLocalDiffeomorphAt_comp_inl_iff.2 hq.1,
        (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ capExt p).2 hq.2⟩
  · rw [hrestx hx, hrestx hy] at e
    exact congrArg Subtype.val (D.inr_injective e)
  · rw [hcap hp, hcap hq] at e
    exact capCopy_injective (congrArg Subtype.val (D.inl_injective e))
  · rw [hrestx hx, hcap hp, eq_comm, D.inl_eq_inr_iff, hDU, hDσ]
    constructor
    · rintro ⟨hqU, e⟩
      obtain ⟨b', p', eb, -, hb, -, ep⟩ := hU _ hqU
      obtain ⟨rfl, rfl⟩ := capCopy_injective eb
      exact ⟨hb, (congrArg Subtype.val e).symm.trans ep⟩
    · rintro ⟨hb, rfl⟩
      have hqU : (⟨capCopy b p, hmemA hp⟩ : A) ∈ U := show g (capCopy b p) < 0 by rwa [hgcopy]
      obtain ⟨b', p', eb, -, -, -, ep⟩ := hU _ hqU
      refine ⟨hqU, Subtype.ext ?_⟩
      rw [ep, (capCopy_injective eb).2]
  · obtain ⟨q | r, rfl⟩ := D.surjective_proj y
    · obtain ⟨b, p, e⟩ := exists_capCopy (q : P ⊕ P)
      have hp : -ε < side b * h p := hgcopy b p ▸ e ▸ q.2
      refine Or.inr ⟨b, p, hp, ?_⟩
      show capExt (capCopy b p) = D.inl q
      rw [hcap hp]
      congr 1
      exact Subtype.ext e
    · exact Or.inl ⟨r, r.2, congrFun hrest r⟩

end DefectTQFT.FRS

end
