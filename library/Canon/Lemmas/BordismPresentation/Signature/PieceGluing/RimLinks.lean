/-
Smoothness of the collar of a glued manifold near a rim.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimMap

/-!
# The collar of a rim on the smooth pieces

## Main results

* `BordismPresentation.Signature.exists_link_free_left`, `exists_link_free_right`: a product over
  a free part is smooth on the smooth pieces.
* `BordismPresentation.Signature.exists_link_rimMap`: so is the collar of the rim, off the rim.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold
open _root_.BordismB (halfLine)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H' PA] [IsManifold J ∞ PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H' PB] [IsManifold J ∞ PB]
  {P : Type} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
  {A : Type} [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B]
  {oF : Manifold.Orientation J F} {oP : Manifold.Orientation J P}
  {oPA : Manifold.Orientation J PA} {oPB : Manifold.Orientation J PB}
  {oA : Manifold.Orientation ((𝓡∂ 1).prod J) A} {oB : Manifold.Orientation ((𝓡∂ 1).prod J) B}
  {ιA : F → PA} {ιB : F → PB} {β : PA → P} {γ : PB → P}
  {cA : EuclideanHalfSpace 1 × PA → A} {cB : EuclideanHalfSpace 1 × PB → B}
  (hcA : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cA) (hiA : Injective cA)
  (hoA : (halfLine.prod oPA).Reverses oA cA)
  (hcB : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cB) (hiB : Injective cB)
  (hoB : (halfLine.prod oPB).Reverses oB cB)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ F] [IsManifold J ∞ P] [TopologicalSpace F]
  [TopologicalSpace PA] [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A] in
/-- The collar over a free point stays off the piece. -/
theorem notMem_range_pieceEnd (hi : Injective cA) {d : PA} (hd : d ∉ range ιA)
    (t : EuclideanHalfSpace 1) : cA (t, d) ∉ range (pieceEnd (pieceSide cA ιA)) := by
  rintro ⟨y, hy⟩
  exact hd ⟨y, congrArg Prod.snd (hi hy)⟩

omit [IsManifold J ∞ F] in
/-- The product of time with an oriented local diffeomorphism, followed by a collar. -/
theorem preservesAt_collar_prodMap {w : P → PA} {v : P}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cA)
    (ho : (halfLine.prod oPA).Reverses oA cA) (hw : IsLocalDiffeomorphAt J J ∞ w v)
    (hwo : oP.PreservesAt oPA w v) (T : EuclideanHalfSpace 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (fun x => cA (x.1, w x.2)) (T, v) ∧
      (-(halfLine.prod oP)).PreservesAt oA (fun x => cA (x.1, w x.2)) (T, v) := by
  have hid : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) T :=
    mdifferentiableAt_id
  refine ⟨IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod J) A
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph T) hw)
    (hc (T, w v)), ?_⟩
  have h : (halfLine.prod oP).PreservesAt (-oA) (cA ∘ Prod.map id w) (T, v) :=
    Orientation.PreservesAt.comp (f := Prod.map id w) (g := cA) (ho (T, w v))
      (Orientation.PreservesAt.prodMap (Orientation.preservesAt_id halfLine _) hwo hid
        (hw.mdifferentiableAt (by simp))) ((hc _).mdifferentiableAt (by simp))
      (hid.prodMap' (hw.mdifferentiableAt (by simp)))
  exact h.of_neg_right

variable [CompactSpace F] [T2Space A] [T2Space B]
  (h₁ : IsPieceCollar oF (-oA) (pieceSide cA ιA)) (h₂ : IsPieceCollar oF oB (pieceSide cB ιB))
include h₁ h₂

include hcA hiA hoA in
omit [TopologicalSpace PB] [ChartedSpace H' PB] [IsManifold J ∞ PB] in
/-- A product over the free part of the first side is smooth on the smooth pieces. -/
theorem exists_link_free_left {lam : P → PA} {v : P} (hd : IsLocalDiffeomorphAt J J ∞ lam v)
    (hdo : oP.PreservesAt oPA lam v) (hr : lam v ∉ range ιA) (T : EuclideanHalfSpace 1)
    {G : EuclideanHalfSpace 1 × P → Seam (pieceSide cA ιA) (pieceSide cB ιB)}
    (hG : ∀ᶠ x in 𝓝 (T, v), G x = GluedSpace.inl _ _ (cA (x.1, lam x.2))) :
    ∃ φ : _ → smoothPieces h₁ h₂,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ (T, v) ∧
      (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ (T, v) ∧
      ∀ᶠ x in 𝓝 (T, v), G x = smoothPart h₁ h₂ (φ x) :=
  exists_link_inl h₁ h₂ (preservesAt_collar_prodMap hcA hoA hd hdo T).1
    (preservesAt_collar_prodMap hcA hoA hd hdo T).2 (notMem_range_pieceEnd hiA hr T) hG

include hcB hiB hoB in
omit [TopologicalSpace PA] [ChartedSpace H' PA] [IsManifold J ∞ PA] in
/-- A product over the free part of the second side is smooth on the smooth pieces. -/
theorem exists_link_free_right {lam : P → PB} {v : P} (hd : IsLocalDiffeomorphAt J J ∞ lam v)
    (hdo : oP.PreservesAt oPB lam v) (hr : lam v ∉ range ιB) (T : EuclideanHalfSpace 1)
    {G : EuclideanHalfSpace 1 × P → Seam (pieceSide cA ιA) (pieceSide cB ιB)}
    (hG : ∀ᶠ x in 𝓝 (T, v), G x = GluedSpace.inr _ _ (cB (x.1, lam x.2))) :
    ∃ φ : _ → smoothPieces h₁ h₂,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ (T, v) ∧
      (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ (T, v) ∧
      ∀ᶠ x in 𝓝 (T, v), G x = smoothPart h₁ h₂ (φ x) :=
  exists_link_inr h₁ h₂ (preservesAt_collar_prodMap hcB hoB hd hdo T).1
    (preservesAt_collar_prodMap hcB hoB hd hdo T).2 (notMem_range_pieceEnd hiB hr T) hG

variable {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace HY Z]
  {D : Set (EuclideanHalfSpace 1 × (ℝ × Z))} {χ : ℝ × Z → P}
  {ΞA : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA}
  {ΞB : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PB} {q : ℝ × Z → F}

include hcA hoA in
omit [TopologicalSpace PB] [ChartedSpace H' PB] [IsManifold J ∞ PB] [CompactSpace F] [T2Space A]
  [T2Space B] in
/-- The coordinate of the seam, which on the first angle is the inverse of the collar, preserves
orientation. -/
theorem preservesAt_seamCoord [BoundarylessManifold J P] (hA : IsRimSide (J := J) K D ιA β χ ΞA q)
    (hfree : ∀ d, d ∉ range ιA → IsLocalDiffeomorphAt J J ∞ β d ∧ oPA.PreservesAt oP β d)
    {w : P → ℝ × Z} {v : P}
    (hw : ∀ᶠ v' in 𝓝 v, IsLocalDiffeomorphAt J (𝓘(ℝ).prod K) ∞ w v' ∧ χ (w v') = v') {δ : ℝ}
    (hdom : ∀ᶠ v' in 𝓝 v, ∀ τ : EuclideanHalfSpace 1, halfLineCoord τ < δ → (w v').1 ≤ 0 →
      (τ, w v') ∈ sideDomain D)
    {T : EuclideanHalfSpace 1} (hT : halfLineCoord T < δ) (hs : (w v).1 = 0)
    {oR : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ}
    (hpos : ∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → 0 < u →
      halfLine.PreservesAt oR (φ ∘ halfLineCoord) (halfLineMk t))
    (hneg : ∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → u < 0 →
      halfLine.PreservesAt (-oR) (φ ∘ halfLineCoord) (halfLineMk t))
    {g : EuclideanHalfSpace 1 × P → ℝ × innerPiece J F}
    (hgd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J) ∞ g (T, v))
    (hg₁ : ∀ x, (g x).1 = (w x.2).1)
    (hgA : ∀ᶠ x in 𝓝 (T, v), (g x).1 ≤ 0 → sideMap cA ΞA (x.1, w x.2) =
      innerCollar J (pieceSide cA ιA) (halfLineMk (-(g x).1), (g x).2)) :
    (-(halfLine.prod oP)).PreservesAt (oR.prod (oF.restrictOpens (innerPiece J F))) g (T, v) := by
  have : Nonempty (innerPiece J F) := ⟨(g (T, v)).2⟩
  refine Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) hgd ?_
  have hfreq : ∃ᶠ x in 𝓝 (T, v), (w x.2).1 < 0 := by
    have h0 : ∃ᶠ u : ℝ × Z in 𝓝 (w v), u.1 < 0 := by
      rw [show w v = ((0 : ℝ), (w v).2) from Prod.ext hs rfl]
      have h : ∃ᶠ u : ℝ in 𝓝 (0 : ℝ), u ∈ Iio (0 : ℝ) :=
        mem_closure_iff_frequently.1 (by rw [closure_Iio]; exact self_mem_Iic)
      exact (tendsto_id.prodMk_nhds tendsto_const_nhds).frequently
        (f := fun e : ℝ => (e, (w v).2)) h
    rw [← hw.self_of_nhds.1.map_nhds_eq', frequently_map] at h0
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).frequently (f := fun v' => (T, v')) h0
  rw [mem_closure_iff_frequently]
  have hTev : ∀ᶠ x : EuclideanHalfSpace 1 × P in 𝓝 (T, v), halfLineCoord x.1 < δ :=
    ((continuous_halfLineCoord.comp continuous_fst).tendsto (T, v)).eventually
      (eventually_lt_nhds hT)
  refine (hfreq.and_eventually (hgA.eventually_nhds.and (hTev.and
    ((continuous_snd.tendsto (T, v)).eventually (hw.eventually_nhds.and hdom))))).mono ?_
  rintro ⟨T', v'⟩ ⟨hneg', hgA', hT', hw', hdom'⟩
  obtain ⟨hgl, hgo⟩ := preservesAt_sideMap hA hfree hcA hoA
    hw'.self_of_nhds.1 (hw'.mono fun _ h => h.2) hneg' (T := T') fun τ hτ =>
      (hdom' _ (by rw [halfLineCoord_mk_of_nonneg hτ.1]; exact hτ.2.trans_lt hT') hneg'.le).2
  have hpos' : 0 < halfLineCoord ((halfLineMk (-(g (T', v')).1), (g (T', v')).2) :
      EuclideanHalfSpace 1 × innerPiece J F).1 := by
    simp [hg₁, hneg']
  have hκ := isLocalDiffeomorphAt_collarCoord h₁.isLocalDiffeomorph_innerCollar
    h₁.injective_innerCollar (φ := fun u => (0 : ℝ) - u) (ψ := fun u => (0 : ℝ) - u)
    (by fun_prop) (by fun_prop) (fun u => by ring) (fun u => by ring) hpos'
  have hκo := (preservesAt_innerCoord h₁ h₂ hpos hneg hpos').1 0
  have hκv : ∀ p : EuclideanHalfSpace 1 × innerPiece J F,
      collarCoord (innerCollar J (pieceSide cA ιA)) (fun u => (0 : ℝ) - u)
        (innerCollar J (pieceSide cA ιA) p) = (0 - halfLineCoord p.1, p.2) :=
    fun p => collarCoord_apply h₁.injective_innerCollar _ p
  generalize collarCoord (innerCollar J (pieceSide cA ιA)) (fun u => (0 : ℝ) - u) = κ
    at hκ hκo hκv
  rw [← hgA'.self_of_nhds (by rw [hg₁]; exact hneg'.le)] at hκ hκo
  have hc : (-(halfLine.prod oP)).PreservesAt (oR.prod (oF.restrictOpens (innerPiece J F)))
      (κ ∘ fun x : EuclideanHalfSpace 1 × P => sideMap cA ΞA (x.1, w x.2)) (T', v') :=
    Orientation.PreservesAt.comp
      (f := fun x : EuclideanHalfSpace 1 × P => sideMap cA ΞA (x.1, w x.2)) (g := κ) hκo hgo
      (hκ.mdifferentiableAt (by simp)) (hgl.mdifferentiableAt (by simp))
  have hn : ∀ᶠ x in 𝓝 (T', v'), (w x.2).1 < 0 :=
    ((continuous_fst.tendsto _).comp (hw'.self_of_nhds.1.contMDiffAt.continuousAt.tendsto.comp
      (continuous_snd.tendsto (T', v')))).eventually (eventually_lt_nhds hneg')
  refine Orientation.PreservesAt.congr_of_eventuallyEq hc ?_
  filter_upwards [hgA', hn] with x hx hx'
  rw [← hg₁] at hx'
  rw [comp_apply, hx hx'.le, hκv]
  simp [max_eq_left (neg_nonneg.2 hx'.le)]

include hcA hiA hoA hcB hiB hoB in
/-- Off the rim the collar of the rim is smooth on the smooth pieces. -/
theorem exists_link_rimMap [BoundarylessManifold J P]
    (hfree : IsFreeSides oPA oPB oP ιA ιB β γ) (hA : IsRimSide (J := J) K D ιA β χ ΞA q)
    (hB : IsRimSide (J := J) K D ιB γ (fun p => χ (-p.1, p.2)) ΞB q) {w : P → ℝ × Z} {v : P}
    (hw : ∀ᶠ v' in 𝓝 v, IsLocalDiffeomorphAt J (𝓘(ℝ).prod K) ∞ w v' ∧ χ (w v') = v') {δ : ℝ}
    (hdom : ∀ᶠ v' in 𝓝 v, ∀ τ : EuclideanHalfSpace 1, halfLineCoord τ < δ →
      ((w v').1 ≤ 0 → (τ, w v') ∈ sideDomain D) ∧
        (0 ≤ (w v').1 → flipRim (τ, w v') ∈ sideDomain D))
    {T : EuclideanHalfSpace 1} (hT : halfLineCoord T < δ)
    (hne : 0 < halfLineCoord T ∨ (w v).1 ≠ 0)
    {G : EuclideanHalfSpace 1 × P → Seam (pieceSide cA ιA) (pieceSide cB ιB)}
    (hG : ∀ᶠ x in 𝓝 (T, v), G x = rimMap cA cB ιA ιB ΞA ΞB (x.1, w x.2)) :
    ∃ φ : _ → smoothPieces h₁ h₂,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ (T, v) ∧
      (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ (T, v) ∧
      ∀ᶠ x in 𝓝 (T, v), G x = smoothPart h₁ h₂ (φ x) := by
  obtain ⟨hwv, -⟩ := hw.self_of_nhds
  have hχw : ∀ᶠ v' in 𝓝 v, χ (w v') = v' := hw.mono fun _ h => h.2
  have hwc : Tendsto (fun x : EuclideanHalfSpace 1 × P => (w x.2).1) (𝓝 (T, v)) (𝓝 (w v).1) :=
    (continuous_fst.tendsto _).comp (hwv.contMDiffAt.continuousAt.tendsto.comp
      (continuous_snd.tendsto (T, v)))
  have hTT : ∀ {τ : ℝ}, τ ∈ Icc 0 (halfLineCoord T) → halfLineCoord (halfLineMk τ) < δ :=
    fun hτ => by rw [halfLineCoord_mk_of_nonneg hτ.1]; exact hτ.2.trans_lt hT
  rcases lt_trichotomy (w v).1 0 with hs | hs | hs
  · obtain ⟨h1, h2⟩ := preservesAt_sideMap hA hfree.free_left hcA hoA hwv hχw hs (T := T)
      fun τ hτ => ((hdom.self_of_nhds _ (hTT hτ)).1 hs.le).2
    refine exists_link_inl h₁ h₂ h1 h2 (fun h => hs.ne
      ((sideMap_mem_range_iff hA hiA ((hdom.self_of_nhds T hT).1 hs.le)).1 h)) ?_
    filter_upwards [hG, hwc.eventually (eventually_lt_nhds hs)] with x hx hx'
    rw [hx, rimMap_of_nonpos (r := (x.1, w x.2)) hx'.le]
  · obtain ⟨hT0, hz⟩ : 0 < halfLineCoord T ∧ w v = ((0 : ℝ), (w v).2) :=
      ⟨hne.resolve_right (not_not_intro hs), Prod.ext hs rfl⟩
    have hmA : (T, ((0 : ℝ), (w v).2)) ∈ sideDomain D := hz ▸ (hdom.self_of_nhds T hT).1 hs.le
    obtain ⟨hy, hqd, hformA⟩ := eventually_sideMap_inner (c := cA) hA hT0 hmA
    obtain ⟨-, -, hformB⟩ := eventually_sideMap_inner (c := cB) hB hT0 hmA
    set y : innerPiece J F := ⟨q (halfLineCoord T, (w v).2), hy⟩
    have : Nonempty (innerPiece J F) := ⟨y⟩
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := J) (n := ∞) (innerPiece J F) y
    let g : EuclideanHalfSpace 1 × P → ℝ × innerPiece J F := fun x =>
      ((w x.2).1, hv.localInverse (q (halfLineCoord x.1, (w x.2).2)))
    have hgd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J) ∞ g (T, v) := by
      have e1 := IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph T) hwv
      have e2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ).prod K))
          (𝓘(ℝ).prod (𝓘(ℝ).prod K)) ∞
          (fun r : EuclideanHalfSpace 1 × (ℝ × Z) => (halfLineCoord r.1, r.2)) (T, w v) :=
        isLocalDiffeomorphAt_prod_comp_halfLineCoord (κ := id) contDiff_id (fun u => by simp) hT0
      have e3 := (creaseSwap K Z).isLocalDiffeomorph (halfLineCoord T, w v)
      have e4 := IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph (w v).1)
        (IsLocalDiffeomorphAt.comp J (innerPiece J F) hqd hv.localInverse_isLocalDiffeomorphAt)
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × innerPiece J F)
        (IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod (𝓘(ℝ).prod K)) (ℝ × (ℝ × Z))
          (IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod (𝓘(ℝ).prod K)) (ℝ × (ℝ × Z)) e1 e2) e3) e4
    obtain ⟨oR, hpos, hneg⟩ := exists_lineOrientation
    have hpair : Tendsto (fun x : EuclideanHalfSpace 1 × P => (x.1, w x.2)) (𝓝 (T, v))
        (𝓝 (T, ((0 : ℝ), (w v).2))) := by
      rw [← hz]
      exact continuousAt_fst.prodMk
        (hwv.contMDiffAt.continuousAt.comp (f := Prod.snd) continuousAt_snd)
    have hflip : Tendsto (flipRim (Z := Z)) (𝓝 (T, ((0 : ℝ), (w v).2)))
        (𝓝 (T, ((0 : ℝ), (w v).2))) := by
      simpa [flipRim] using continuous_flipRim.tendsto (T, ((0 : ℝ), (w v).2))
    have hqv : ∀ᶠ x in 𝓝 (T, v), ((g x).2 : F) = q (halfLineCoord x.1, (w x.2).2) := by
      have hl : Tendsto (fun x : EuclideanHalfSpace 1 × P => q (halfLineCoord x.1, (w x.2).2))
          (𝓝 (T, v)) (𝓝 (q (halfLineCoord T, (w v).2))) :=
        hqd.contMDiffAt.continuousAt.tendsto.comp
          (((continuous_halfLineCoord.comp continuous_fst).tendsto (T, v)).prodMk_nhds
            ((continuous_snd.tendsto _).comp (hwv.contMDiffAt.continuousAt.tendsto.comp
              (continuous_snd.tendsto (T, v)))))
      exact hl.eventually hv.localInverse_eventuallyEq_right
    have hTev : ∀ᶠ x : EuclideanHalfSpace 1 × P in 𝓝 (T, v), halfLineCoord x.1 < δ :=
      ((continuous_halfLineCoord.comp continuous_fst).tendsto (T, v)).eventually
        (eventually_lt_nhds hT)
    have hgA : ∀ᶠ x in 𝓝 (T, v), (w x.2).1 ≤ 0 → sideMap cA ΞA (x.1, w x.2) =
        innerCollar J (pieceSide cA ιA) (halfLineMk (-(w x.2).1), (g x).2) := by
      filter_upwards [hpair.eventually hformA, hqv] with x hx hx' h
      rw [hx h]
      exact congrArg (fun y => cA (_, ιA y)) hx'.symm
    refine exists_link_bicollar h₁ h₂ hpos hneg hgd
      (preservesAt_seamCoord hcA hoA h₁ h₂ hA hfree.free_left hw
        (hdom.mono fun v' h τ hτ => (h τ hτ).1) hT hs hpos hneg hgd (fun _ => rfl) hgA)
      (show (w v).1 < 1 by rw [hs]; exact one_pos) ?_
    filter_upwards [hG, hgA, hqv, hTev, (continuous_snd.tendsto (T, v)).eventually hdom,
        (hflip.comp hpair).eventually hformB] with x hx hxA hxq hxT hxd hxB
    rw [hx]
    rcases le_total (w x.2).1 0 with h | h
    · rw [rimMap_of_nonpos (r := (x.1, w x.2)) h, innerBicollar,
        glueBicollar_of_nonpos (show (g x).1 ≤ 0 from h), hxA h]
      rfl
    · rw [rimMap_of_nonneg hA hB (r := (x.1, w x.2)) h (fun h0 => (hxd _ hxT).1 h0.le)
        ((hxd _ hxT).2 h), innerBicollar, glueBicollar_of_nonneg (a := pieceEnd (pieceSide cA ιA))
          (b := pieceEnd (pieceSide cB ιB)) (fun _ => rfl) (fun _ => rfl)
          (show 0 ≤ (g x).1 from h)]
      have hB' := hxB (show -(w x.2).1 ≤ 0 by linarith)
      simp only [comp_apply, flipRim, neg_neg] at hB' ⊢
      rw [hB', ← hxq]
  · have hwv' : IsLocalDiffeomorphAt J (𝓘(ℝ).prod K) ∞
        (fun v' => ((-(w v').1, (w v').2) : ℝ × Z)) v :=
      IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod K) (ℝ × Z) hwv
        ((creaseFlip K Z).isLocalDiffeomorph (w v))
    obtain ⟨h1, h2⟩ := preservesAt_sideMap (χ := fun p => χ (-p.1, p.2)) hB hfree.free_right hcB
      hoB hwv' (hχw.mono fun v' h => by simpa using h) (neg_lt_zero.2 hs) (T := T)
      fun τ hτ => ((hdom.self_of_nhds _ (hTT hτ)).2 hs.le).2
    refine exists_link_inr h₁ h₂ h1 h2 (fun h => (neg_lt_zero.2 hs).ne
      ((sideMap_mem_range_iff hB hiB ((hdom.self_of_nhds T hT).2 hs.le)).1 h)) ?_
    filter_upwards [hG, hwc.eventually (eventually_gt_nhds hs)] with x hx hx'
    rw [hx]
    exact if_neg (not_le.2 (show 0 < ((x.1, w x.2) : EuclideanHalfSpace 1 × (ℝ × Z)).2.1 from hx'))

end BordismPresentation.Signature

end
