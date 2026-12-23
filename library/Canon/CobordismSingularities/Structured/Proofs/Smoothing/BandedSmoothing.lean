import Canon.CobordismSingularities.Proofs.Excision.Product.NormalProduct
import Canon.CobordismSingularities.Proofs.Excision.ProperNhd
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandNhd
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Intertwine
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smoothing banded families of strata

The defects of a banded family over an open set of times and parameters are all smoothed by one
operator in the parameter, where a linear map of the fibres gives the times and is kept by the
projections and the radial lines.  The operator is affine and sees the point only through its
time, so the segments to the smoothed defects are intertwined by the reflections, by the moves
along the radial lines and by the projections to the deeper strata as the defects are, and so are
the equations of their zero sets: the smoothings of the strata form a banded family over the
times and the parameters times the segment, compact over compact sets of these, equal to the
given one at the start and over the closed set of parameters, smooth at the end.  Without times
the time map is zero.

## Main definitions

* `CobordismSingularities.StrataSmoothing.segmentZeros`
* `CobordismSingularities.StrataSmoothing.IsSegmentSmoothing`

## Main results

* `StrataCoords.IsBandedDefect.exists_smoothing`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology unitInterval

namespace CobordismSingularities.StrataSmoothing

open Excision (ParamOperator operatorJets exists_regularNhd exists_nested_properNhds)

variable {E V T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T] {Bx : Set (T × V)}

/-- The zeros over `N` of the equation of the segment from a map to its image under an
operator. -/
noncomputable def segmentZeros (A : ParamOperator Bx) (τ : E →L[ℝ] T)
    (Q : (E →L[ℝ] E) → E →L[ℝ] E) (g : E × V → E) (N : Set (E × V)) : Set (E × (V × I)) :=
  {z | (z.1, z.2.1) ∈ N ∧ eqMap Q (fibreJet (A.segment τ g) z) = 0}

/-- The projections onto their tangent spaces. -/
noncomputable def segmentProj (A : ParamOperator Bx) (τ : E →L[ℝ] T)
    (Q : (E →L[ℝ] E) → E →L[ℝ] E) (g : E × V → E) (z : E × (V × I)) : E →L[ℝ] E :=
  eqProj Q (fibreJet (A.segment τ g) z)

variable [FiniteDimensional ℝ E] in
/-- The segment from a defect to its image under an operator is, on an open neighbourhood of the
family, smooth along fibres with derivatives in the domain of the retraction, its end is smooth,
and its zeros are regular and smooth the family over the open set of times and parameters. -/
structure IsSegmentSmoothing (n : ℕ) (A : ParamOperator Bx) (τ : E →L[ℝ] T)
    (O : Set (E →L[ℝ] E)) (Q : (E →L[ℝ] E) → E →L[ℝ] E) (g : E × V → E) (W S : Set (E × V))
    (H : Set V) (R : Set ((E × V) × (E →L[ℝ] E))) (N : Set (E × V)) : Prop where
  isOpen : IsOpen N
  subset : S ⊆ N
  subset_dom : N ⊆ W
  contDiffOn : ContDiffOn ℝ ∞ (A.apply τ g) N
  smooth : IsSmoothAlongFibres (A.segment τ g) ((fun z : E × (V × I) ↦ (z.1, z.2.1)) ⁻¹' N)
  deriv_mem : ∀ z : E × (V × I), (z.1, z.2.1) ∈ N → fibreDeriv (A.segment τ g) z ∈ O
  regular : ∀ z ∈ segmentZeros A τ Q g N, fibreJet (A.segment τ g) z ∈ regularJets n O Q
  smoothing : IsFamilySmoothing n S ((fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx) H R
    (segmentZeros A τ Q g N) (segmentProj A τ Q g)

/-- The segment of a map of the point alone is that map. -/
theorem segment_comp_fst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ParamOperator Bx) {τ : E →L[ℝ] T} (M : E →L[ℝ] F) {q : E × V}
    (hq : (τ q.1, q.2) ∈ Bx) (t : I) :
    A.segment τ (fun x : E × V ↦ M x.1) (q.1, (q.2, t)) = M q.1 := by
  simp [ParamOperator.segment,
    A.apply_const τ (fun x : E × V ↦ M x.1) (q := q) hq fun _ _ _ ↦ rfl]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ T] {k : ℕ}
  (B : StrataCoords E k) {Γ : Set (V → V)} {d : Fin (k + 1) → ℕ}
  {S : Fin (k + 1) → Set (E × V)} {ε w : E × V → ℝ} {g : Fin (k + 1) → E × V → E}
  {W : Fin (k + 1) → Set (E × V)} {H : Set V} {τ : E →L[ℝ] T}

/-- **Smoothing banded families.** The defects of a banded family over an open set of times and
parameters, compact over its compact subsets, are smoothed by one operator so that the zeros of
the segments are banded and compact in the same way, keep the family at the start and over `H`,
are smooth at the end and are as near their feet as wished, with projections as near those of the
family as wished. -/
theorem StrataCoords.IsBandedDefect.exists_smoothing (hBx : IsOpen Bx)
    (hτproj : ∀ j v, τ (B.proj j v) = τ v) (hτdir : ∀ i, τ (B.dir i) = 0)
    (hS : B.IsBandedStrata d S ((fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx) ε)
    (hScpt : ∀ j, ∀ K ⊆ Bx, IsCompact K → IsCompact (S j ∩ (fun q ↦ (τ q.1, q.2)) ⁻¹' K))
    (hg : B.IsBandedDefect Γ S w g W)
    (hw : ContinuousOn w ((fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx))
    (hw0 : ∀ q : E × V, (τ q.1, q.2) ∈ Bx → 0 < w q)
    (hwε : ∀ q : E × V, (τ q.1, q.2) ∈ Bx → w q ≤ ε q)
    (hH : IsClosed H) (hgH : Excision.IsCommonRelSmooth g W H)
    {G₀ : Fin (k + 1) → Set ((E × V) × E)} (hG₀ : ∀ j, IsOpen (G₀ j))
    (hSG₀ : ∀ j, ∀ p ∈ S j, (p, p.1) ∈ G₀ j)
    {R : Fin (k + 1) → Set ((E × V) × (E →L[ℝ] E))} (hR : ∀ j, IsOpen (R j))
    (hSR : ∀ j, ∀ q ∈ S j, ∀ P : E →L[ℝ] E, IsIdempotentElem P →
      LinearMap.range P.toLinearMap = StrataCoords.tangent (S j) q → (q, P) ∈ R j) :
    ∃ (A : ParamOperator Bx) (O : Set (E →L[ℝ] E)) (Q : (E →L[ℝ] E) → E →L[ℝ] E)
      (N : Fin (k + 1) → Set (E × V)),
      Product.IsSpectralRetraction O Q ∧
      (∀ j, IsSegmentSmoothing (d j) A τ O Q (g j) (W j) (S j) H (R j) (N j)) ∧
      B.IsBandedStrata d (fun j ↦ segmentZeros A τ Q (g j) (N j))
        ((fun z : E × (V × I) ↦ (τ z.1, z.2.1)) ⁻¹' Bx) (fun z ↦ w (z.1, z.2.1) / 4) ∧
      (∀ j, ∀ K : Set (T × (V × I)), (∀ x ∈ K, (x.1, x.2.1) ∈ Bx) → IsCompact K →
        IsCompact (segmentZeros A τ Q (g j) (N j) ∩ (fun z ↦ (τ z.1, z.2)) ⁻¹' K)) ∧
      ∀ j, ∀ z ∈ segmentZeros A τ Q (g j) (N j),
        ((z.1 - g j (z.1, z.2.1), z.2.1), z.1) ∈ G₀ j := by
  have := FiniteDimensional.proper ℝ (E × V)
  have := FiniteDimensional.proper ℝ V
  obtain ⟨O, Q, hQ⟩ := Product.exists_isSpectralRetraction (E →L[ℝ] E)
  let π₀ : E × V → T × V := fun q ↦ (τ q.1, q.2)
  have hπ₀ : Continuous π₀ := (τ.continuous.comp continuous_fst).prodMk continuous_snd
  let D : Set (E × V) := π₀ ⁻¹' Bx
  have hD : IsOpen D := hBx.preimage hπ₀
  have hgS : ∀ j, ∀ q ∈ S j, g j q = 0 ∧ IsIdempotentElem (fibreDeriv (g j) q) ∧
      LinearMap.ker (fibreDeriv (g j) q).toLinearMap = StrataCoords.tangent (S j) q := fun j q hq ↦
    ⟨hg.eq_zero j q hq, hg.idem j q hq, hg.ker_eq j q hq⟩
  choose W₁ hW₁ hSW₁ hW₁W hreg using fun j ↦ exists_regularNhd hQ.isOpen hQ.contDiffOn
    hQ.isIdempotentElem hQ.fix (hS.submanifold j) (hg.isOpen j) (hg.subset j)
    (hg.controlled j).smooth (hgS j)
  let c : E × V → ℝ := fun q ↦ w q / 2
  have hc : ContinuousOn c D := hw.div_const 2
  have hcε : ∀ q ∈ D, c q < ε q := fun q hq ↦
    (half_lt_self (hw0 q hq)).trans_le (hwε q hq)
  let Wb : Fin (k + 1) → Set (E × V) := fun j ↦ W₁ j ∩ B.bandNhd c D W₁ j
  have hWb : ∀ j, IsOpen (Wb j) := fun j ↦ (hW₁ j).inter (B.isOpen_bandNhd hW₁ hD hc j)
  have hSWb : ∀ j, S j ⊆ Wb j := fun j q hq ↦
    ⟨hSW₁ j hq, hS.subset_bandNhd B hSW₁ hcε j hq⟩
  have hWbW : ∀ j, Wb j ⊆ W j := fun j q hq ↦ hW₁W j hq.1
  choose N₀ U hN₀W hN₀ hU hSU hUN using fun j ↦ exists_nested_properNhds hπ₀ hBx
    (fun q hq ↦ hS.dom j q hq : S j ⊆ π₀ ⁻¹' Bx) (hScpt j) (hWb j) (hSWb j)
  let N : Fin (k + 1) → Set (E × V) := fun j ↦ interior (N₀ j) ∩ D
  have hN : ∀ j, IsOpen (N j) := fun j ↦ isOpen_interior.inter hD
  have hSN : ∀ j, S j ⊆ N j := fun j q hq ↦
    ⟨hUN j q (subset_closure (hSU j hq)) (hS.dom j q hq), hS.dom j q hq⟩
  let foot : Fin (k + 1) → E × V → (E × V) × E := fun j q ↦ ((q.1 - g j q, q.2), q.1)
  have hfoot : ∀ j, ContinuousOn (foot j) (W j) := fun j ↦
    ((continuous_fst.continuousOn.sub (hg.controlled j).smooth.continuousOn).prodMk
      continuous_snd.continuousOn).prodMk continuous_fst.continuousOn
  let U₁ : Fin (k + 1) → Set (E × V) := fun j ↦
    U j ∩ (B.bandNhd c D N j ∩ (W j ∩ foot j ⁻¹' G₀ j))
  have hU₁ : ∀ j, IsOpen (U₁ j) := fun j ↦ (hU j).inter ((B.isOpen_bandNhd hN hD hc j).inter
    ((hfoot j).isOpen_inter_preimage (hg.isOpen j) (hG₀ j)))
  have hSU₁ : ∀ j, S j ⊆ U₁ j := fun j q hq ↦
    ⟨hSU j hq, hS.subset_bandNhd B hSN hcε j hq, hg.subset j hq, by
      show foot j q ∈ G₀ j
      simpa [foot, hg.eq_zero j q hq] using hSG₀ j q hq⟩
  -- the projections keep the rank over the deeper strata
  let R' : Fin (k + 1) → Set ((E × V) × (E →L[ℝ] E)) := fun j ↦ R j ∩ ⋂ i : Fin k,
    {x | j ≤ i.castSucc → (x.1 ∈ D ∧ c x.1 < |B.radial i x.1.1|) ∨
      (d i.succ : Cardinal) ≤ ((B.proj i.succ).comp x.2).toLinearMap.rank}
  have hR' : ∀ j, IsOpen (R' j) := fun j ↦ (hR j).inter (isOpen_iInter_of_finite fun i ↦ by
    by_cases hi : j ≤ i.castSucc
    · simp only [hi, forall_const]
      refine IsOpen.union ?_ ((isOpen_setOfPred_nat_le_rank _).preimage
        (continuous_const.clm_comp continuous_snd))
      exact ((hc.comp continuous_fst.continuousOn fun x hx ↦ hx).prodMk
        ((B.radial i).continuous.comp continuous_fst.fst).abs.continuousOn).isOpen_inter_preimage
          (hD.preimage continuous_fst) (isOpen_lt continuous_fst continuous_snd)
    · simp [hi])
  have hSR' : ∀ j, ∀ q ∈ S j, ∀ P : E →L[ℝ] E, IsIdempotentElem P →
      LinearMap.range P.toLinearMap = StrataCoords.tangent (S j) q → (q, P) ∈ R' j := by
    refine fun j q hq P hP hrange ↦ ⟨hSR j q hq P hP hrange, mem_iInter.2 fun i hi ↦ ?_⟩
    by_cases hlt : c q < |B.radial i q.1|
    · exact Or.inl ⟨hS.dom j q hq, hlt⟩
    · refine Or.inr ?_
      have hr : |B.radial i q.1| < ε q := (not_lt.1 hlt).trans_lt (hcε _ (hS.dom j q hq))
      rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hrange,
        hS.submersive i j hi q hq hr,
        StrataCoords.tangent, (hS.submanifold i.succ).finrank_span_tangentConeAt
          (hS.proj_mem i j hi q hq hr)]
  -- one operator
  let Dg : Set ((E × V) × V) :=
    {x | x.1 ∈ D ∧ (x.1.1, x.2) ∈ D ∧ w x.1 / 2 < w (x.1.1, x.2)}
  have hDg : IsOpen Dg := by
    have hshift : Continuous fun x : (E × V) × V ↦ ((x.1.1, x.2) : E × V) :=
      continuous_fst.fst.prodMk continuous_snd
    have h1 : IsOpen {x : (E × V) × V | x.1 ∈ D ∧ (x.1.1, x.2) ∈ D} :=
      (hD.preimage continuous_fst).inter (hD.preimage hshift)
    have h2 := ((hc.comp continuous_fst.continuousOn
        (fun x hx ↦ hx.1 : MapsTo (fun x : (E × V) × V ↦ x.1) _ D)).prodMk
      (hw.comp hshift.continuousOn
        (fun x hx ↦ hx.2 : MapsTo (fun x : (E × V) × V ↦ (x.1.1, x.2)) _ D))).isOpen_inter_preimage
      h1 (isOpen_lt continuous_fst continuous_snd)
    convert h2 using 1
    ext x
    simp [Dg, c, and_assoc]
  obtain ⟨A, hA⟩ := Excision.exists_paramOperator (T := T)
    (fun _ : Fin (k + 1) ↦ τ) hBx hWb
    (fun j ↦ (hg.controlled j).smooth.mono (hWbW j)) hH
    (fun s₀ hs₀ ↦
      let ⟨m, cf, ψ, O', hO', hsO, hcf, hψ, hex⟩ := hgH s₀ hs₀
      ⟨m, cf, ψ, O', hO', hsO, hcf,
        fun i ↦ ⟨(hψ i).1, (hψ i).2.1, fun j ↦ ((hψ i).2.2 j).mono fun _ hx ↦ hWbW j hx⟩,
        fun s hs j e he ↦ hex s hs j e fun i ↦ hWbW j (he i)⟩)
    hN₀W hN₀
    (fun j ↦ Excision.isOpen_operatorJets (n := d j) hQ.isOpen hQ.contDiffOn hQ.isIdempotentElem
      (hU₁ j) isOpen_univ (hR' j))
    (fun j ↦ Excision.fibreJet_mem_operatorJets hQ.fix (hgS j)
      (fun q hq ↦ hreg j q hq.1) (hSU₁ j) (fun _ _ ↦ mem_univ _) (hSR' j))
    (D := fun _ ↦ Dg) (fun _ ↦ hDg)
    fun j q hq ↦ ⟨hq.2.2.1, hq.2.2.1, half_lt_self (hw0 _ hq.2.2.1)⟩
  choose W' hW' hW'W hW'Bx hN₀W' hshift hAs hAH hseg using hA
  have hspec := fun j ↦ A.isFamilySmoothing_segment τ hBx hQ.isOpen
    hQ.contDiffOn hQ.isIdempotentElem hQ.fix
    (fun q hq ↦ hS.dom j q hq : S j ⊆ π₀ ⁻¹' Bx)
    ((hg.controlled j).smooth.mono (hWbW j)) (hgS j) (fun q hq ↦ hreg j q hq.1) (hSU₁ j)
    (fun q hq hqB ↦ hUN j q (closure_mono inter_subset_left hq) hqB) (hR' j) (hW'W j) (hN₀W' j)
    (hAs j) (hAH j) (hseg j)
  have hNW' : ∀ j, N j ⊆ W' j := fun j q hq ↦ hN₀W' j q (interior_subset hq.1) hq.2
  have hNWb : ∀ j, N j ⊆ Wb j := fun j ↦ (hNW' j).trans (hW'W j)
  have hsmooth : ∀ j, IsSmoothAlongFibres (A.segment τ (g j))
      ((fun z : E × (V × I) ↦ (z.1, z.2.1)) ⁻¹' N j) := fun j ↦
    (hspec j).1.mono fun z hz ↦ ⟨hz.1, hz.2⟩
  have hderiv : ∀ j, ∀ z : E × (V × I), (z.1, z.2.1) ∈ N j →
      fibreDeriv (A.segment τ (g j)) z ∈ O := fun j z hz ↦
    ((hspec j).2.1 z hz.1 hz.2).1
  have hzeros : ∀ j, ∀ z ∈ segmentZeros A τ Q (g j) (N j), (z.1, z.2.1) ∈ U₁ j ∧
      fibreJet (A.segment τ (g j)) z ∈ regularJets (d j) O Q := fun j z hz ↦
    (hspec j).2.2.1 z hz.1.1 hz.1.2 hz.2
  have hsm : ∀ j, IsFamilySmoothing (d j) (S j) D H (R' j)
      (segmentZeros A τ Q (g j) (N j)) (segmentProj A τ Q (g j)) := fun j ↦ (hspec j).2.2.2
  have hseg' : ∀ j, IsSegmentSmoothing (d j) A τ O Q (g j) (W j) (S j) H (R j) (N j) := fun j ↦
    ⟨hN j, hSN j, (hNWb j).trans (hWbW j), (hAs j).mono (hNW' j), hsmooth j, hderiv j,
      fun z hz ↦ (hzeros j z hz).2,
      { hsm j with mem := fun z hz ↦ ⟨((hsm j).mem z hz).1, ((hsm j).mem z hz).2.1⟩ }⟩
  have hnhds : ∀ j (e : E) (s : V), (e, s) ∈ N j → ∀ᶠ x in 𝓝 e, (x, s) ∈ N j := fun j e s h ↦
    ((hN j).preimage (continuous_id.prodMk continuous_const)).mem_nhds h
  -- intertwined defects have intertwined zeros
  have hkey : ∀ (j j' : Fin (k + 1)) (L : E →L[ℝ] E) (b : E) (z : E × (V × I)),
      z ∈ segmentZeros A τ Q (g j) (N j) → (∀ x, τ (L x + b) = τ x) →
      (L z.1 + b, z.2.1) ∈ N j' →
      (∀ᶠ x in 𝓝 z.1, ∀ s', (x, s') ∈ Wb j → w (x, z.2.1) / 2 < w (x, s') →
        g j' (L x + b, s') = L (g j (x, s'))) →
      (L z.1 + b, z.2) ∈ segmentZeros A τ Q (g j') (N j') := by
    rintro j j' L b ⟨e, s, t⟩ hz hτL hz' hev
    refine ⟨hz', ?_⟩
    have hq : (e, s) ∈ N j := hz.1
    have hev' : ∀ᶠ x in 𝓝 e, A.segment τ (g j') (L x + b, (s, t)) =
        L (A.segment τ (g j) (x, (s, t))) := by
      refine segment_intertwine A (hs := hq.2) L hτL L ?_ ?_ t
      · filter_upwards [hev, hnhds j e s hq] with x hx hxN
        exact hx s (hNWb j hxN) (half_lt_self (hw0 _ hxN.2))
      · filter_upwards [hev, hnhds j e s hq] with x hx hxN a i ha
        obtain ⟨h1, h2⟩ := hshift j (x, s) (hNW' j hxN) a i ha
        exact hx _ h1 h2.2.2
    rw [fibreJet_intertwine hQ hQ (hsmooth j) (hsmooth j') (p := (s, t)) (p' := (s, t))
      (show (e, (s, t)) ∈ (fun z : E × (V × I) ↦ (z.1, z.2.1)) ⁻¹' N j from hq)
      (show (L e + b, (s, t)) ∈ (fun z : E × (V × I) ↦ (z.1, z.2.1)) ⁻¹' N j' from hz') hev'
      (hderiv j (e, (s, t)) hq) (hderiv j' _ hz')]
    exact (congrArg L hz.2).trans (map_zero L)
  -- near a point of a band are points of narrower bands
  have hband : ∀ j, ∀ z ∈ segmentZeros A τ Q (g j) (N j), ∀ i : Fin k, ∀ a : ℝ,
      |B.radial i z.1| < w (z.1, z.2.1) / 4 → |a| < w (z.1, z.2.1) / 4 →
        ∀ᶠ x in 𝓝 z.1, |B.radial i x| < w (x, z.2.1) / 4 ∧ |a| < w (x, z.2.1) / 4 :=
    fun j z hz i a hr ha ↦
      have hwc : ContinuousAt (fun x : E ↦ w (x, z.2.1) / 4) z.1 :=
        ((hw.continuousAt (hD.mem_nhds hz.1.2)).comp
          (f := fun x : E ↦ (x, z.2.1)) (x := z.1)
          (continuousAt_id.prodMk continuousAt_const)).div_const 4
      (((B.radial i).continuous.abs).continuousAt.eventually_lt hwc hr).and
        (continuousAt_const.eventually_lt hwc ha)
  have hflip : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc →
      ∀ q ∈ segmentZeros A τ Q (g j) (N j),
        (B.flip i q.1, q.2) ∈ segmentZeros A τ Q (g j) (N j) := by
    intro i j hi z hz
    have h := hkey j j (B.flip i) 0 z hz (fun x ↦ by simp [B.flip_apply, hτdir])
      (by rw [add_zero]; exact (((hzeros j z hz).1.2.1).2.2 i hi).1)
      (Eventually.of_forall fun x s' hx _ ↦ by
        rw [add_zero]
        exact hg.flip i j hi (x, s') (hWbW j hx) (hW₁W j ((hx.2.2.2 i hi).1)))
    rwa [add_zero] at h
  have hproj : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc →
      ∀ q ∈ segmentZeros A τ Q (g j) (N j), |B.radial i q.1| < w (q.1, q.2.1) / 4 →
        (B.proj i.succ q.1, q.2) ∈ segmentZeros A τ Q (g i.succ) (N i.succ) := by
    intro i j hi z hz hr
    have hw' : 0 < w (z.1, z.2.1) := hw0 _ hz.1.2
    have h := hkey j i.succ (B.proj i.succ) 0 z hz (fun x ↦ by rw [add_zero, hτproj])
      (by
        rw [add_zero]
        exact (B.mem_of_mem_bandNhd (hzeros j z hz).1.2.1 hi (half_pos hw')
          (show |B.radial i z.1| ≤ w (z.1, z.2.1) / 2 by linarith)).1)
      ((hband j z hz i 0 hr (by rw [abs_zero]; linarith)).mono fun x hxb s' hx hws ↦ by
        have hxr : |B.radial i x| < w (x, s') / 2 := by linarith [hxb.1]
        rw [add_zero]
        have hp : (B.proj i.succ x, s') ∈ W₁ i.succ :=
          (B.mem_of_mem_bandNhd hx.2 hi
            (show 0 < w (x, s') / 2 by linarith [abs_nonneg (B.radial i x)]) hxr.le).1
        exact (hg.proj i j hi (x, s') (hWbW j hx)
          (show |B.radial i x| < w (x, s') by linarith [abs_nonneg (B.radial i x)])
          (hW₁W _ hp)).symm)
    rwa [add_zero] at h
  refine ⟨A, O, Q, N, hQ, hseg', ⟨fun j z hz ↦ hz.1.2,
    fun j ↦ (hsm j).isFibrewiseSubmanifold, fun j z hz ↦ ?_, hflip, hproj,
    fun i j hi z hz hr a ha ↦ ?_, fun i j hi z hz hr ↦ ?_⟩, fun j K hKD hK ↦ ?_,
    fun j z hz ↦ (hzeros j z hz).1.2.2.2⟩
  · -- supports
    obtain ⟨e, s, t⟩ := z
    have hq : (e, s) ∈ N j := hz.1
    let L : E →L[ℝ] E := 1 - B.proj j
    have hfst : ∀ x : E × V, x ∈ Wb j → L x.1 = L (g j x) := fun x hx ↦ by
      have h1 := hS.support j _ (hg.foot_mem j x (hWbW j hx))
      simp only [map_sub] at h1
      show x.1 - B.proj j x.1 = g j x - B.proj j (g j x)
      linear_combination (norm := abel) -h1
    have hev : ∀ᶠ x in 𝓝 e, L x + 0 = L (A.segment τ (g j) (x, (s, t))) := by
      have h := segment_intertwine A (τ' := τ) (b := 0) (hs := hq.2) (g := g j)
        (g' := fun x : E × V ↦ L x.1) (ContinuousLinearMap.id ℝ E) (fun x ↦ by simp) L
        ((hnhds j e s hq).mono fun x hx ↦ by simpa using hfst _ (hNWb j hx))
        ((hnhds j e s hq).mono fun x hx a i ha ↦ by
          simpa using hfst _ (hshift j (x, s) (hNW' j hx) a i ha).1) t
      filter_upwards [h, hnhds j e s hq] with x hx hxN
      rw [← hx, add_zero]
      show L x = A.segment τ _ (x + 0, (s, t))
      rw [add_zero, segment_comp_fst A L (q := (x, s)) hxN.2]
    have hid : IsSmoothAlongFibres (fun z : E × (V × I) ↦ z.1) univ :=
      IsSmoothAlongFibres.of_contDiffOn_fst isOpen_univ contDiff_id.contDiffOn fun _ _ ↦ trivial
    have hd1 : fibreDeriv (fun z : E × (V × I) ↦ z.1) (L e + 0, (s, t)) = 1 := fderiv_fun_id
    have h1 := hQ.fix 1 IsIdempotentElem.one
    have heq := fibreJet_intertwine hQ hQ (f' := fun z : E × (V × I) ↦ z.1) (hsmooth j) hid
      (p := (s, t)) (p' := (s, t)) (b := 0) (L := L)
      (show (e, (s, t)) ∈ (fun z : E × (V × I) ↦ (z.1, z.2.1)) ⁻¹' N j from hq) trivial
      hev (hderiv j (e, (s, t)) hq) (hd1 ▸ h1.1)
    rw [show eqMap Q (fibreJet (fun z : E × (V × I) ↦ z.1) (L e + 0, (s, t))) = L e + 0 from
      (congrArg (fun T ↦ Q T (L e + 0)) hd1).trans (by rw [h1.2]; rfl),
      show eqMap Q (fibreJet (A.segment τ (g j)) (e, (s, t))) = 0 from hz.2,
      map_zero, add_zero] at heq
    exact (sub_eq_zero.1 heq).symm
  · -- moves along the radial lines
    have hw' : 0 < w (z.1, z.2.1) := hw0 _ hz.1.2
    let L : E →L[ℝ] E := 1 - (B.radial i).smulRight (B.dir i)
    have hL : ∀ x, L x + a • B.dir i = B.slide i a x := fun x ↦ by
      simp [L, StrataCoords.slide, sub_smul]
      abel
    have h := hkey j j L (a • B.dir i) z hz
      (fun x ↦ by simp [L, hτdir])
      (by
        rw [hL]
        exact (B.mem_of_mem_bandNhd (hzeros j z hz).1.2.1 hi (half_pos hw')
          (show |B.radial i z.1| ≤ w (z.1, z.2.1) / 2 by linarith)).2 a
            (show |a| ≤ w (z.1, z.2.1) / 2 by linarith))
      ((hband j z hz i a hr ha).mono fun x ⟨hxr, hxa⟩ s' hx hws ↦ by
        rw [hL]
        have hlt : |a| < w (x, s') / 2 := by linarith
        have hxr' : |B.radial i x| < w (x, s') := by linarith [abs_nonneg (B.radial i x)]
        rw [hg.slide i j hi (x, s') (hWbW j hx) hxr' a
          (show |a| < w (x, s') by linarith [abs_nonneg a])
          (hW₁W j ((B.mem_of_mem_bandNhd hx.2 hi (show 0 < w (x, s') / 2 by linarith [abs_nonneg a])
            (show |B.radial i x| ≤ w (x, s') / 2 by linarith)).2 a hlt.le))]
        simp [L, hg.radial_eq_zero i j hi (x, s') (hWbW j hx) hxr'])
    rwa [hL] at h
  · -- submersions
    have hzZ' := hproj i j hi z hz hr
    have hle : (StrataCoords.tangent (segmentZeros A τ Q (g j) (N j)) z).map
        (B.proj i.succ).toLinearMap ≤
          StrataCoords.tangent (segmentZeros A τ Q (g i.succ) (N i.succ))
            (B.proj i.succ z.1, z.2) := by
      rintro _ ⟨v, hv, rfl⟩
      have hO : {e' : E | |B.radial i e'| < w (e', z.2.1) / 4} ∈ 𝓝 z.1 :=
        (hband j z hz i 0 hr (by rw [abs_zero]; linarith [hw0 _ hz.1.2])).mono fun x hx ↦ hx.1
      have hv' : v ∈ Submodule.span ℝ (tangentConeAt ℝ
          ({e' | (e', z.2) ∈ segmentZeros A τ Q (g j) (N j)} ∩
            {e' | |B.radial i e'| < w (e', z.2.1) / 4}) z.1) := by
        rw [tangentConeAt_congr (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hO))]
        exact hv
      exact Product.map_mem_span_tangentConeAt (B.proj i.succ)
        (fun e' he' ↦ hproj i j hi (e', z.2) he'.1 he'.2) hv'
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [(hsm i.succ).isFibrewiseSubmanifold.finrank_span_tangentConeAt hzZ',
      show StrataCoords.tangent (segmentZeros A τ Q (g j) (N j)) z = _ from
        ((hsm j).range_eq z hz).symm, ← LinearMap.range_comp,
      ← ContinuousLinearMap.toLinearMap_comp, ← Nat.cast_le (α := Cardinal),
      Module.finrank_eq_rank]
    refine (mem_iInter.1 ((hsm j).mem z hz).2.2 i hi).resolve_left fun h ↦ ?_
    have : w (z.1, z.2.1) / 2 < |B.radial i z.1| := h.2
    linarith [hw0 _ hz.1.2]
  · -- compactness
    have hK₁ : IsCompact ((fun x : T × (V × I) ↦ (x.1, x.2.1)) '' K) :=
      hK.image (continuous_fst.prodMk continuous_snd.fst)
    have hC := hN₀ j _ (by rintro _ ⟨x, hx, rfl⟩; exact hKD x hx) hK₁
    have hbig : IsCompact ((fun x : (E × V) × I ↦ ((x.1.1, (x.1.2, x.2)) : E × (V × I))) ''
        ((N₀ j ∩ π₀ ⁻¹' ((fun x : T × (V × I) ↦ (x.1, x.2.1)) '' K)) ×ˢ univ)) :=
      (hC.prod isCompact_univ).image (by fun_prop)
    refine hbig.of_isClosed_subset (isClosed_of_closure_subset fun z hz ↦ ?_) fun z hz ↦ ?_
    · have hzK : (τ z.1, z.2) ∈ K :=
        closure_minimal (t := (fun z : E × (V × I) ↦ (τ z.1, z.2)) ⁻¹' K) (fun _ h ↦ h.2)
          (hK.isClosed.preimage (by fun_prop)) hz
      exact ⟨(hsm j).isClosed z (closure_mono inter_subset_left hz) (hKD _ hzK), hzK⟩
    · exact ⟨((z.1, z.2.1), z.2.2), ⟨⟨interior_subset hz.1.1.1,
        (τ z.1, z.2), hz.2, rfl⟩, trivial⟩, rfl⟩

end CobordismSingularities.StrataSmoothing
