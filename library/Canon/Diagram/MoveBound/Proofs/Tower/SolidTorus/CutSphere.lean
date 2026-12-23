/-
A solid torus cut along a meridian disc.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TwoSheets
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Discs
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.FlatDisc
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutProducer

/-!
# The cut along an essential disc is a ball

A piece of space with one torus cut along a flat essential disc has two sheets over the disc.
Their rims are essential on the torus, being homotopic to the rim of the disc, so the part of the
torus between them is one of the two annuli, and the frontier of the cut piece is the annulus
with the two sheets, a sphere.

## Main results

* `LowDimensionalTopology.Tower.isDiscWithRim_union_annulus`: a disc and an annulus at its rim.
* `LowDimensionalTopology.Tower.exists_cut_ball`: **the cut piece**.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open Manifold3 NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A disc and an annulus at its rim** make a disc. -/
theorem isDiscWithRim_union_annulus {E C : Set Space3} (hE : IsDiscWithRim E C)
    (k : C(Circle × unitInterval, Space3)) (hk : Injective k)
    (h0 : (range fun z => k (z, 0)) = C) (hmeet : E ∩ range k = C) :
    IsDiscWithRim (E ∪ range k) (range fun z => k (z, 1)) := by
  obtain ⟨j, hjc, hji, rfl, hjC⟩ := hE
  have hmem : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => sphere_subset_closedBall z.2
  -- the circle of the annulus read on the rim of the disc
  set e₀ : Circle → Space3 := fun z => k (z, 0)
  have he₀c : Continuous e₀ := k.continuous.comp (continuous_id.prodMk continuous_const)
  have he₀i : Injective e₀ := fun a b h => congrArg Prod.fst (hk h)
  let σ : Circle → Circle := fun z => invFunOn e₀ univ (j z)
  have hσ : ∀ z, k (σ z, 0) = j z := fun z => by
    have : j z ∈ e₀ '' univ := by
      rw [image_univ, h0, ← hjC]
      exact mem_image_of_mem j z.2
    exact invFunOn_eq this
  have hσc : Continuous σ :=
    (Jordan.continuousOn_invFunOn isCompact_univ he₀c.continuousOn he₀i.injOn).comp_continuous
      (hjc.comp_continuous continuous_subtype_val hmem) fun z => by
        rw [image_univ, h0, ← hjC]
        exact mem_image_of_mem j z.2
  have hσi : Injective σ := fun a b h => Subtype.ext (hji (hmem a) (hmem b) (by
    rw [← hσ a, ← hσ b, h]))
  have hσs : Surjective σ := fun w => by
    obtain ⟨z, hz, hzw⟩ := hjC.superset (h0.subset ⟨w, rfl⟩)
    exact ⟨⟨z, hz⟩, he₀i ((hσ ⟨z, hz⟩).trans hzw)⟩
  -- the inner half is the disc, the outer half the annulus
  let tm : ℂ → unitInterval := fun z => projIcc 0 1 zero_le_one (2 * ‖z‖ - 1)
  let J : ℂ → Space3 := fun z =>
    if ‖z‖ ≤ 1 / 2 then j (2 * z) else k (σ (Jordan.dir z), tm z)
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → (2 : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_mul, RCLike.norm_ofNat]
    linarith
  have htm : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → (tm z : ℝ) = 2 * ‖z‖ - 1 := fun z h1 h2 => by
    simp only [tm, projIcc_of_mem zero_le_one (show 2 * ‖z‖ - 1 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith, by linarith⟩)]
  have hin0 : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → J z = j (2 * z) := fun z hz => if_pos hz
  have hout : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → J z = k (σ (Jordan.dir z), tm z) := fun z hz => by
    rcases hz.eq_or_lt with h | h
    · have hz0 : z ≠ 0 := fun h' => by rw [h', norm_zero] at h; norm_num at h
      have ht0 : tm z = 0 := Subtype.ext (by
        rw [htm z h.le (by linarith), ← h]
        norm_num)
      rw [hin0 z h.ge, ht0, hσ]
      congr 1
      conv_lhs => rw [← Jordan.norm_mul_dir hz0, ← h]
      push_cast
      ring
    · exact if_neg h.not_ge
  refine ⟨J, ?_, fun z hz w hw he => ?_, ?_, ?_⟩
  · have h1 : ContinuousOn J {z | ‖z‖ ≤ 1 / 2} := ((hjc.comp (by fun_prop) hin).congr hin0)
    have h2 : ContinuousOn J {z | 1 / 2 ≤ ‖z‖} := by
      refine (k.continuous.comp_continuousOn ((hσc.comp_continuousOn
        (Jordan.continuousOn_dir.mono fun z hz h0' => ?_)).prodMk
          (continuous_projIcc.comp_continuousOn (by fun_prop)))).congr hout
      rw [mem_singleton_iff.1 h0', mem_ofPred_eq, norm_zero] at hz
      norm_num at hz
    refine (h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)).mono fun z _ => ?_
    exact le_total ‖z‖ (1 / 2)
  · rw [mem_closedBall_zero_iff] at hz hw
    have hmix : ∀ z w : ℂ, ‖z‖ ≤ 1 / 2 → 1 / 2 < ‖w‖ → ‖w‖ ≤ 1 → J z ≠ J w := by
      intro z w hz hw hw1 he
      rw [hin0 z hz, hout w hw.le] at he
      have hC : k (σ (Jordan.dir w), tm w) ∈ C :=
        hmeet.subset ⟨he ▸ mem_image_of_mem j (hin z hz), mem_range_self _⟩
      obtain ⟨a, ha⟩ := h0.superset hC
      have ht := congrArg (fun p : Circle × unitInterval => (p.2 : ℝ)) (hk ha)
      simp only [Icc.coe_zero, htm w hw.le hw1] at ht
      linarith
    rcases le_or_gt ‖z‖ (1 / 2) with hz' | hz' <;> rcases le_or_gt ‖w‖ (1 / 2) with hw' | hw'
    · rw [hin0 z hz', hin0 w hw'] at he
      exact mul_left_cancel₀ two_ne_zero (hji (hin z hz') (hin w hw') he)
    · exact absurd he (hmix z w hz' hw' hw)
    · exact absurd he.symm (hmix w z hw' hz' hz)
    · rw [hout z hz'.le, hout w hw'.le] at he
      obtain ⟨hd, ht⟩ := Prod.ext_iff.1 (hk he)
      have ht' := congrArg Subtype.val ht
      simp only [htm z hz'.le hz, htm w hw'.le hw] at ht'
      have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz'; norm_num at hz'
      have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw'; norm_num at hw'
      rw [← Jordan.norm_mul_dir hz0, ← Jordan.norm_mul_dir hw0, hσi hd,
        show ‖z‖ = ‖w‖ by linarith]
  · refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      rcases le_total ‖z‖ (1 / 2) with h | h
      · exact .inl (hin0 z h ▸ mem_image_of_mem j (hin z h))
      · exact .inr (hout z h ▸ mem_range_self _)
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hz
      have hn : ‖z / 2‖ ≤ 1 / 2 := by
        rw [norm_div, RCLike.norm_ofNat]
        linarith
      exact ⟨z / 2, mem_closedBall_zero_iff.2 (hn.trans (by norm_num)),
        by rw [hin0 _ hn, mul_div_cancel₀ z two_ne_zero]⟩
    · rintro _ ⟨⟨a, s⟩, rfl⟩
      obtain ⟨b, rfl⟩ := hσs a
      have hr : (0 : ℝ) < (1 + s) / 2 := by linarith [s.2.1]
      have hn := Jordan.norm_ofReal_mul_circle hr.le b
      refine ⟨((1 + s) / 2 : ℝ) * b, mem_closedBall_zero_iff.2
        (hn.trans_le (by linarith [s.2.2])), ?_⟩
      rw [hout _ (by rw [hn]; linarith [s.2.1]), Jordan.dir_ofReal_mul hr]
      congr 2
      refine Subtype.ext ?_
      rw [htm _ (by rw [hn]; linarith [s.2.1]) (by rw [hn]; linarith [s.2.2]), hn]
      ring
  · have h1 : ∀ z ∈ sphere (0 : ℂ) 1, J z = k (σ (Jordan.dir z), 1) := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      rw [hout z (by rw [hz]; norm_num), show tm z = 1 from Subtype.ext (by
        rw [htm z (by rw [hz]; norm_num) hz.le, hz]; norm_num)]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (h1 z hz).symm⟩
    · rintro _ ⟨w, rfl⟩
      obtain ⟨b, rfl⟩ := hσs w
      refine ⟨(b : ℂ), b.2, ?_⟩
      rw [h1 _ b.2]
      congr 2
      conv_lhs => rw [show (b : ℂ) = ((1 : ℝ) : ℂ) * b by simp]
      rw [Jordan.dir_ofReal_mul one_pos]

/-- A compact set of space with connected frontier is connected. -/
theorem isPreconnected_of_frontier {K : Set Space3} (hK : IsCompact K)
    (h : IsPreconnected (frontier K)) : IsPreconnected K := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB hsub hAB
  have hA' : IsCompact (K ∩ A) := hK.inter_right hA
  have hB' : IsCompact (K ∩ B) := hK.inter_right hB
  have hfrA : ∀ {S T : Set Space3}, IsClosed S → IsClosed T → K ⊆ S ∪ T → K ∩ (S ∩ T) = ∅ →
      frontier (K ∩ S) ⊆ frontier K := fun {S T} hS hT hsub hST y hy => by
    have hyS : y ∈ K ∩ S := (hK.isClosed.inter hS).frontier_subset hy
    refine ⟨subset_closure hyS.1, fun hint => hy.2 (mem_interior.2 ⟨interior K \ T, ?_,
      isOpen_interior.sdiff hT, hint, fun hyT => hST.subset ⟨hyS.1, hyS.2, hyT⟩⟩)⟩
    exact fun z hz => ⟨interior_subset hz.1, (hsub (interior_subset hz.1)).resolve_right hz.2⟩
  have hfr : ∀ {S : Set Space3}, IsCompact S → S.Nonempty → (frontier S).Nonempty := fun hS hne =>
    nonempty_frontier_iff.2 ⟨hne, fun h => NormedSpace.unbounded_univ ℝ Space3 (h ▸ hS.isBounded)⟩
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnA, hnB⟩ := hcon
  have hneB : (K ∩ B).Nonempty := by
    obtain ⟨z, hz, hzA⟩ := not_subset.1 hnA
    exact ⟨z, hz, (hsub hz).resolve_left hzA⟩
  have hneA : (K ∩ A).Nonempty := by
    obtain ⟨z, hz, hzB⟩ := not_subset.1 hnB
    exact ⟨z, hz, (hsub hz).resolve_right hzB⟩
  have hsA := hfrA hA hB hsub hAB
  have hsB := hfrA hB hA (union_comm A B ▸ hsub) (inter_comm A B ▸ hAB)
  obtain ⟨a, ha⟩ := hfr hA' hneA
  obtain ⟨b, hb⟩ := hfr hB' hneB
  obtain ⟨z, hz, hzA, hzB⟩ := isPreconnected_closed_iff.1 h A B hA hB
    (hK.isClosed.frontier_subset.trans hsub)
    ⟨a, hsA ha, ((hK.isClosed.inter hA).frontier_subset ha).2⟩
    ⟨b, hsB hb, ((hK.isClosed.inter hB).frontier_subset hb).2⟩
  exact hAB.subset ⟨hK.isClosed.frontier_subset hz, hzA, hzB⟩

/-- A disc has no interior in space. -/
theorem IsDiscWithRim.interior_eq_empty {D Z : Set Space3} (h : IsDiscWithRim D Z) :
    interior D = ∅ := by
  obtain ⟨j, hj, hji, rfl, -⟩ := h
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  set D := j '' closedBall (0 : ℂ) 1
  let φ : Space3 → Space3 := fun y => atLevel 0 (invFunOn j (closedBall (0 : ℂ) 1) y)
  have hφc : ContinuousOn φ (interior D) := (continuous_atLevel.comp (continuous_const.prodMk
    continuous_id)).comp_continuousOn ((Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1)
      hj hji).mono interior_subset)
  have hφi : InjOn φ (interior D) := fun a ha b hb hab =>
    invFunOn_injOn_image j _ (interior_subset ha) (interior_subset hb) (atLevel_injective hab).2
  have hopen := Brouwer.isOpen_image_of_injOn isOpen_interior hφc hφi
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen _ (mem_image_of_mem φ hp)
  obtain ⟨z, -, hz⟩ := hsub (show φ p + EuclideanSpace.single 2 (ε / 2) ∈ ball (φ p) ε by
    simpa [abs_of_pos hε] using hε)
  have h2 := congrArg (fun y : Space3 => y 2) hz
  simp [φ, atLevel_apply_two] at h2
  linarith

/-- An embedded round disc is a disc, its circle the rim. -/
theorem isDiscWithRim_range {f : closedBall (0 : ℂ) 1 → Space3} (hf : Continuous f)
    (hfi : Injective f) : IsDiscWithRim (range f) (f '' {z | ‖(z : ℂ)‖ = 1}) := by
  classical
  refine ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else 0, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (hf.congr fun z => ?_)
    simp only [Set.domRestrict, dif_pos z.2]
  · intro a ha b hb hab
    simp only [dif_pos ha, dif_pos hb] at hab
    exact congrArg Subtype.val (hfi hab)
  · ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, by simp only [dif_pos hz]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, dif_pos z.2⟩
  · ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz,
        by simp only [dif_pos (sphere_subset_closedBall hz)]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, dif_pos z.2⟩

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ} {w : ℕ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Space3} {X : Set Space3}

/-- **The cut piece.**  Cutting a piece of space with one torus along a flat essential disc leaves
a ball with two sheets over the disc. -/
theorem exists_cut_ball
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (h : IsLabelledNumbers V x) (hw : ∀ t, ∑ k, x (t, k) ≤ w)
    (hplace : tetrahedraSpace d = ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4))
    (hP : InjOn P (tetrahedraSpace d)) (himg : P '' tetrahedraSpace d = X)
    (hfront : ∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d,
      (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X)
    (hXc : IsCompact X) (hXne : (interior X).Nonempty) (hreg : X ⊆ closure (interior X))
    (hman : TopManifold.IsTopologicalManifold 3 X)
    (htorus : Nonempty (frontier X ≃ₜ Circle × Circle)) (hess : IsEssentialDisc (flatSet V x)) :
    ∃ (X₁ E E' : Set Space3) (q : Space3 → Space3) (m : ℕ),
      m = 1400 * ((tetraList d).length * (w + 1) ^ 7) ∧ IsPolyhedronWith m X₁ ∧
      IsConnected X₁ ∧ (interior X₁).Nonempty ∧
      Nonempty (frontier X₁ ≃ₜ sphere (0 : Space3) 1) ∧
      HasPiecesOn m q X₁ ∧ ContinuousOn q X₁ ∧ q '' X₁ = X ∧
      (∃ e, HasPiecesOn m e X ∧ MapsTo e X X₁ ∧ ∀ z ∈ X, q (e z) = z) ∧
      frontier X₁ = X₁ ∩ q ⁻¹' (frontier X ∪ P '' placedBand V x {0}) ∧
      InjOn q (X₁ \ q ⁻¹' (P '' placedBand V x {0})) ∧
      IsDiscWithRim (P '' placedBand V x {0}) (frontier X ∩ P '' placedBand V x {0}) ∧
      IsDiscWithRim E (E ∩ q ⁻¹' frontier X) ∧ IsDiscWithRim E' (E' ∩ q ⁻¹' frontier X) ∧
      E ∪ E' = X₁ ∩ q ⁻¹' (P '' placedBand V x {0}) ∧ InjOn q E ∧ InjOn q E' ∧
      q '' E = P '' placedBand V x {0} ∧ q '' E' = P '' placedBand V x {0} := by
  classical
  have hX' : P '' (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) = X := hplace ▸ himg
  obtain ⟨X₁, q, hpoly, hpieces, hqc, hmaps, ⟨e, he, hemaps, hqe⟩, hfr, hinj, htwo, hloc, hnhds,
    hdisj, hsame⟩ := exists_cut hV h hw (hplace ▸ hP) hX' hreg (hplace ▸ hfront)
  rw [← hplace] at hsame
  set D := P '' placedBand V x {0} with hDdef
  have hband := placedBand_subset_tetrahedraSpace x hplace
  obtain ⟨hsp, Φ, hΦ⟩ := exists_homeomorph_of_triangulation hplace hP himg
  obtain ⟨j, γ, hjc, hji, hjD, hjf, hγj, hγess⟩ :=
    exists_rim_of_flat Φ hΦ hXc.isClosed hman htorus hband hess
  rw [← hDdef] at hjD
  -- the disc
  have hDdisc : IsDiscWithRim D (frontier X ∩ D) := by
    convert isDiscWithRim_range hjc hji using 1
    · exact hjD.symm
    · rw [← hjD]
      ext a
      constructor
      · rintro ⟨ha, z, rfl⟩
        exact ⟨z, (hjf z).1 ha, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(hjf z).2 hz, mem_range_self _⟩
  -- a point and its image lie in one open face
  have hzero : ∀ a ∈ X₁, (a ∈ frontier X ↔ q a ∈ frontier X) := fun a ha => by
    obtain ⟨u, hu, v, hv, rfl, hvq, hiff⟩ := hsame a ha
    rw [← hvq]
    exact ⟨hfront u hu v hv fun i => (hiff i).1, hfront v hv u hu fun i => (hiff i).2⟩
  -- the two sheets
  have hK : IsCompact (X₁ ∩ q ⁻¹' D) := hpoly.isCompact.of_isClosed_subset
    (hqc.preimage_isClosed_of_isClosed hpoly.isClosed hDdisc.isCompact.isClosed)
    inter_subset_left
  have : CompactSpace (X₁ ∩ q ⁻¹' D : Set Space3) := isCompact_iff_compactSpace.1 hK
  let p : (X₁ ∩ q ⁻¹' D : Set Space3) → D := fun a => ⟨q a, a.2.2⟩
  have hp : Continuous p :=
    ((hqc.mono inter_subset_left).domRestrict).subtype_mk _
  have hploc : ∀ a, ∃ U ∈ 𝓝 a, InjOn p U := fun a => by
    obtain ⟨U, hU, haU, hUi⟩ := hloc a a.2.1
    exact ⟨Subtype.val ⁻¹' U, (hU.preimage continuous_subtype_val).mem_nhds haU,
      fun b hb c hc hbc => Subtype.ext (hUi ⟨hb, b.2.1⟩ ⟨hc, c.2.1⟩ (congrArg Subtype.val hbc))⟩
  have hptwo : ∀ y, (p ⁻¹' {y}).ncard = 2 := fun y => by
    rw [← htwo y y.2, ← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.2.1, congrArg Subtype.val (hb : p b = y)⟩
    · rintro ⟨ha, hay⟩
      have hay' : q a = y := hay
      exact ⟨⟨a, ha, show q a ∈ D from hay' ▸ y.2⟩, Subtype.ext hay', rfl⟩
  obtain ⟨F, hF, hpF, hFun, hFdisj⟩ := exists_two_sheets hp hploc hptwo
    (f := fun z => (⟨j z, hjD ▸ mem_range_self z⟩ : D)) (hjc.subtype_mk _)
    (fun a b hab => hji (congrArg Subtype.val hab)) (fun a => by
      obtain ⟨z, hz⟩ := hjD.symm.subset a.2
      exact ⟨z, Subtype.ext hz⟩)
  have hqF : ∀ i z, q (F i z : Space3) = j z := fun i z => congrArg Subtype.val (hpF i z)
  let E : Fin 2 → Set Space3 := fun i => range fun z => (F i z : Space3)
  have hEq : ∀ i, InjOn q (E i) ∧ q '' E i = D := fun i => by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      rw [hqF, hqF] at hab
      rw [hji hab]
    · rw [← range_comp]
      exact (congrArg range (funext (hqF i))).trans hjD
  have hFK : ∀ i z, (F i z : Space3) ∈ X₁ ∩ q ⁻¹' D := fun i z => (F i z).2
  have hEd : ∀ i, IsDiscWithRim (E i) (E i ∩ q ⁻¹' frontier X) := fun i => by
    have hrimset : E i ∩ q ⁻¹' frontier X =
        (fun z => (F i z : Space3)) '' {z | ‖(z : ℂ)‖ = 1} := by
      ext a
      constructor
      · rintro ⟨⟨z, rfl⟩, ha⟩
        rw [mem_preimage, hqF] at ha
        exact ⟨z, (hjf z).1 ha, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_range_self _, ?_⟩
        rw [mem_preimage, hqF]
        exact (hjf z).2 hz
    rw [hrimset]
    exact isDiscWithRim_range (continuous_subtype_val.comp (hF i).continuous)
      (Subtype.val_injective.comp (hF i).injective)
  have hEun : E 0 ∪ E 1 = X₁ ∩ q ⁻¹' D := by
    ext a
    refine ⟨?_, fun ha => ?_⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) <;> exact Subtype.coe_prop _
    · exact (hFun.symm.subset (mem_univ (⟨a, ha⟩ : (X₁ ∩ q ⁻¹' D : Set Space3)))).imp
        (fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩) fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩
  have hEdisj : Disjoint (E 0) (E 1) := disjoint_left.2 fun a ⟨z, hz⟩ ⟨z', hz'⟩ =>
    disjoint_left.1 hFdisj (mem_range_self z)
      ⟨z', Subtype.ext (hz'.trans hz.symm)⟩
  -- the rims on the torus
  have hrimX : ∀ i (ζ : Circle), (F i ⟨ζ, sphere_subset_closedBall ζ.2⟩ : Space3) ∈ frontier X :=
    fun i ζ => (hzero _ (hFK i _).1).2 (by
      rw [hqF]
      exact (hjf _).2 (mem_sphere_zero_iff_norm.1 ζ.2))
  let δ : Fin 2 → C(Circle, frontier X) := fun i =>
    ⟨fun ζ => ⟨_, hrimX i ζ⟩, by fun_prop (disch := exact (hF i).continuous)⟩
  have hδinj : ∀ i, Injective (δ i) := fun i a b hab => by
    have h' := (hF i).injective (Subtype.ext (congrArg (fun z : frontier X => (z : Space3)) hab))
    exact Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h')
  let R : Fin 2 → Set (frontier X) := fun i => range (δ i)
  have hR : ∀ i (a : frontier X), a ∈ R i ↔ (a : Space3) ∈ E i := fun i a => by
    refine ⟨fun ⟨ζ, hζ⟩ => ⟨_, congrArg Subtype.val hζ⟩, fun ⟨z, hz⟩ => ?_⟩
    have hz1 : ‖(z : ℂ)‖ = 1 := by
      refine (hjf z).1 ?_
      rw [← hqF i z]
      exact (hzero _ (hFK i z).1).1 ((show (F i z : Space3) = a from hz).symm ▸ a.2)
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, Subtype.ext hz⟩
  have hδess : ∀ i, ¬ (δ i).Nullhomotopic := fun i hnull => by
    refine hγess ?_
    obtain ⟨c, hc⟩ := hnull
    refine ⟨c, ?_⟩
    refine ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm ?_) hc
    set Pi := invFunOn P (tetrahedraSpace d)
    have hPi : ContinuousOn Pi X := himg ▸ Jordan.continuousOn_invFunOn hsp
      P.continuous_of_finiteDimensional.continuousOn hP
    have hPu : ∀ u ∈ tetrahedraSpace d, Pi (P u) = u := fun u hu => hP.leftInvOn_invFunOn hu
    set A : Circle → Space3 := fun ζ => (δ i ζ : Space3)
    set B : Circle → Space3 := fun ζ => (γ ζ : Space3)
    have hAX : ∀ ζ, A ζ ∈ X := fun ζ => hXc.isClosed.frontier_subset (δ i ζ).2
    have hBX : ∀ ζ, B ζ ∈ X := fun ζ => hXc.isClosed.frontier_subset (γ ζ).2
    have hpair : ∀ (ζ : Circle) (s : unitInterval),
        P ((1 - (s : ℝ)) • Pi (A ζ) + (s : ℝ) • Pi (B ζ)) ∈ frontier X := fun ζ s => by
      obtain ⟨u, hu, v, hv, hua, hvq, hiff⟩ := hsame (A ζ)
        (hFK i _).1
      have hvB : P v = B ζ := hvq.trans ((hqF i _).trans (hγj ζ).symm)
      rw [← hua, ← hvB, hPu u hu, hPu v hv]
      have hufr : P u ∈ frontier X := hua ▸ (δ i ζ).2
      have hsum : ∀ k, u k = 0 → ((1 - (s : ℝ)) • u + (s : ℝ) • v) k = 0 := fun k hk => by
        simp [hk, (hiff k).1 hk]
      refine hfront u hu _ ?_ hsum hufr
      obtain ⟨l, hl, hu1, hsupp⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
      obtain ⟨-, -, hv1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hv
      exact NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨l, hl,
        (convex_stdSimplex ℝ _) hu1 hv1 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _),
        fun k hk => hsum k (hsupp k hk)⟩
    have hAc : Continuous A := continuous_subtype_val.comp (δ i).continuous
    have hBc : Continuous B := continuous_subtype_val.comp γ.continuous
    refine ⟨{
      toFun := fun z => ⟨P ((1 - (z.1 : ℝ)) • Pi (A z.2) + (z.1 : ℝ) • Pi (B z.2)),
        hpair z.2 z.1⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (P.continuous_of_finiteDimensional.comp ?_) _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          ((hPi.comp_continuous hAc hAX).comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((hPi.comp_continuous hBc hBX).comp continuous_snd))
      map_zero_left := fun ζ => Subtype.ext (by
        simp only [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact invFunOn_eq (himg.symm.subset (hAX ζ)))
      map_one_left := fun ζ => Subtype.ext (by
        simp only [Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
        exact invFunOn_eq (himg.symm.subset (hBX ζ))) }⟩
  have hRdisj : Disjoint (R 0) (R 1) := disjoint_left.2 fun a h0 h1 =>
    disjoint_left.1 hEdisj ((hR 0 a).1 h0) ((hR 1 a).1 h1)
  obtain ⟨k, hk, hkun, hkmeet⟩ :=
    exists_torus_annuli htorus.some (hδinj 0) (hδinj 1) (hδess 0) (hδess 1) hRdisj
  -- the part of the cut piece on the torus is one annulus
  set F₁ : Set (frontier X) := Subtype.val ⁻¹' X₁
  have hF₁ : IsClosed F₁ := hpoly.isClosed.preimage continuous_subtype_val
  have hCsub : R 0 ∪ R 1 ⊆ F₁ := by
    rintro a (h | h)
    exacts [(hEun.subset (.inl ((hR 0 a).1 h))).1, (hEun.subset (.inr ((hR 1 a).1 h))).1]
  have hopen : ∀ a ∈ F₁ \ (R 0 ∪ R 1), F₁ ∈ 𝓝 a := fun a ha => by
    have hqa : q a ∉ D := fun hD => ha.2 ((hEun.symm.subset ⟨ha.1, hD⟩).imp (hR 0 a).2 (hR 1 a).2)
    rw [mem_nhds_subtype_iff_nhdsWithin]
    refine Filter.mem_of_superset (Filter.inter_mem
      (nhdsWithin_mono _ hXc.isClosed.frontier_subset (hnhds a ha.1 hqa)) self_mem_nhdsWithin) ?_
    exact fun b hb => ⟨⟨b, hb.2⟩, hb.1, rfl⟩
  have hcases : ∀ i, range (k i) ⊆ F₁ ∨ range (k i) ∩ F₁ ⊆ R 0 ∪ R 1 := fun i => by
    by_cases hne : (range (k i) \ (R 0 ∪ R 1) ∩ F₁).Nonempty
    swap
    · refine .inr fun a ha => by_contra fun hn => hne ⟨a, ⟨ha.1, hn⟩, ha.2⟩
    refine .inl fun a ha => ?_
    by_cases haR : a ∈ R 0 ∪ R 1
    · exact hCsub haR
    have hsub : range (k i) \ (R 0 ∪ R 1) ⊆ interior F₁ ∪ F₁ᶜ := fun b hb =>
      or_iff_not_imp_right.2 fun hb' => mem_interior_iff_mem_nhds.2
        (hopen b ⟨not_not.1 hb', hb.2⟩)
    rcases (hk i).2.2.2.subset_or_subset isOpen_interior hF₁.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) hsub with h' | h'
    · exact interior_subset (h' ⟨ha, haR⟩)
    · obtain ⟨b, hb, hb'⟩ := hne
      exact absurd hb' (h' hb)
  have hγX₁ : ∀ ζ, γ ζ ∉ F₁ := fun ζ hmem =>
    disjoint_left.1 hdisj hmem (hγj ζ ▸ hjD ▸ mem_range_self _)
  have hnotall : ¬ ∀ i, range (k i) ⊆ F₁ := fun hall =>
    hγX₁ 1 (union_subset (hall 0) (hall 1) (hkun.superset (mem_univ _)))
  have hsome : ¬ ∀ i, range (k i) ∩ F₁ ⊆ R 0 ∪ R 1 := fun hall => by
    have hsub : F₁ ⊆ R 0 ∪ R 1 := fun a ha => (hkun.superset (mem_univ a)).elim
      (fun h' => hall 0 ⟨h', ha⟩) fun h' => hall 1 ⟨h', ha⟩
    -- every point would be on the rim of the disc
    set a := δ 0 1
    have haX : (a : Space3) ∈ X := hXc.isClosed.frontier_subset a.2
    have hea : (⟨e a, (hzero _ (hemaps haX)).2 ((hqe a haX).symm ▸ a.2)⟩ : frontier X) ∈ F₁ :=
      hemaps haX
    have hqD : q (e a) ∈ D := by
      rcases hsub hea with h' | h'
      · exact (hEun.subset (.inl ((hR 0 _).1 h'))).2
      · exact (hEun.subset (.inr ((hR 1 _).1 h'))).2
    rw [hqe a haX] at hqD
    exact disjoint_left.1 hdisj (hFK 0 _).1 hqD
  obtain ⟨i, hi⟩ : ∃ i, F₁ = range (k i) := by
    have hpick : ∀ i i' : Fin 2, range (k i) ⊆ F₁ → range (k i') ∩ F₁ ⊆ R 0 ∪ R 1 →
        range (k i) ∪ range (k i') = univ → range (k i) ∩ range (k i') = R 0 ∪ R 1 →
        F₁ = range (k i) := fun i i' h1 h2 hun hmeet => subset_antisymm (fun a ha => by
      rcases hun.superset (mem_univ a) with h' | h'
      exacts [h', (hmeet.superset (h2 ⟨h', ha⟩)).1]) h1
    rcases hcases 0 with h0 | h0 <;> rcases hcases 1 with h1 | h1
    · exact absurd (Fin.forall_fin_two.2 ⟨h0, h1⟩) hnotall
    · exact ⟨0, hpick 0 1 h0 h1 hkun hkmeet⟩
    · exact ⟨1, hpick 1 0 h1 h0 ((union_comm _ _).trans hkun) ((inter_comm _ _).trans hkmeet)⟩
    · exact absurd (Fin.forall_fin_two.2 ⟨h0, h1⟩) hsome
  -- the sphere
  set kA : C(Circle × unitInterval, Space3) :=
    ⟨fun z => (k i z : Space3), continuous_subtype_val.comp (k i).continuous⟩
  have hkA : range kA = X₁ ∩ frontier X := by
    rw [show range kA = Subtype.val '' range (k i) from range_comp Subtype.val (k i), ← hi,
      Subtype.image_preimage_coe, inter_comm]
  have hrim : ∀ (b : Fin 2) (t : unitInterval), (range fun z => k i (z, t)) = R b →
      (range fun z => kA (z, t)) = E b ∩ q ⁻¹' frontier X := fun b t ht => by
    rw [show (range fun z => kA (z, t)) = Subtype.val '' range fun z => k i (z, t) from
      range_comp Subtype.val fun z => k i (z, t), ht]
    ext a
    constructor
    · rintro ⟨a, ha, rfl⟩
      have haE := (hR b a).1 ha
      obtain ⟨z, hz⟩ := id haE
      exact ⟨haE, (hzero _ (hz ▸ (Subtype.coe_prop (F b z)).1)).1 a.2⟩
    · rintro ⟨ha, hqa⟩
      obtain ⟨z, hz⟩ := id ha
      exact ⟨⟨a, (hzero a (hz ▸ (Subtype.coe_prop (F b z)).1)).2 hqa⟩,
        (hR b _).2 ha, rfl⟩
  have hEX : ∀ b, E b ⊆ X₁ := fun b a ⟨z, hz⟩ => hz ▸ (Subtype.coe_prop (F b z)).1
  have hEA : ∀ b, E b ∩ range kA = E b ∩ q ⁻¹' frontier X := fun b => by
    ext a
    rw [hkA]
    exact ⟨fun h' => ⟨h'.1, (hzero a h'.2.1).1 h'.2.2⟩,
      fun h' => ⟨h'.1, hEX b h'.1, (hzero a (hEX b h'.1)).2 h'.2⟩⟩
  obtain ⟨hki, hk0, hk1, -⟩ := hk i
  have hone := isDiscWithRim_union_annulus (hEd 0) kA
    (fun a b hab => hki (Subtype.ext hab)) (hrim 0 0 hk0) (hEA 0)
  rw [hrim 1 1 hk1] at hone
  have hmeet : (E 0 ∪ range kA) ∩ E 1 = E 1 ∩ q ⁻¹' frontier X := by
    rw [union_inter_distrib_right, hEdisj.inter_eq, empty_union, inter_comm, hEA 1]
  have hfrU : frontier X₁ = (E 0 ∪ range kA) ∪ E 1 := by
    rw [hfr, hkA, union_right_comm, hEun]
    ext a
    simp only [mem_inter_iff, mem_preimage, mem_union]
    constructor
    · rintro ⟨ha, h' | h'⟩
      exacts [.inr ⟨ha, (hzero a ha).2 h'⟩, .inl ⟨ha, h'⟩]
    · rintro (⟨ha, h'⟩ | ⟨ha, h'⟩)
      exacts [⟨ha, .inr h'⟩, ⟨ha, .inl ((hzero a ha).1 h')⟩]
  have hsph : Nonempty (frontier X₁ ≃ₜ sphere (0 : Space3) 1) := by
    rw [hfrU]
    exact hone.nonempty_homeomorph_union (hEd 1) hmeet
  -- an interior point
  have hint : (interior X₁).Nonempty := by
    obtain ⟨z, hz, hzD⟩ : (interior X \ D).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hcon
      obtain ⟨a, ha⟩ := hXne
      exact (hDdisc.interior_eq_empty.subset (isOpen_interior.subset_interior_iff.2 hcon ha)).elim
    have hzX := interior_subset hz
    have hnot : e z ∉ frontier X := fun h' =>
      ((hzero _ (hemaps hzX)).1 h' |> (hqe z hzX ▸ ·) : z ∈ frontier X).2 hz
    have hX₁X : e z ∈ interior X := by
      have hezX : e z ∈ X := by
        obtain ⟨u, hu, -, -, hue, -⟩ := hsame _ (hemaps hzX)
        exact hue ▸ himg ▸ mem_image_of_mem P hu
      exact by_contra fun h' => hnot ⟨subset_closure hezX, h'⟩
    refine ⟨e z, mem_interior_iff_mem_nhds.2 ?_⟩
    have h' := hnhds _ (hemaps hzX) (by rw [hqe z hzX]; exact hzD)
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hX₁X)] at h'
  have himgq : q '' X₁ = X := subset_antisymm (image_subset_iff.2 hmaps)
    fun z hz => ⟨e z, hemaps hz, hqe z hz⟩
  have hconn : IsConnected X₁ := by
    refine ⟨hint.mono interior_subset, isPreconnected_of_frontier hpoly.isCompact ?_⟩
    obtain ⟨φ⟩ := hsph
    have := (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : Space3) zero_le_one).isPreconnected
    rw [isPreconnected_iff_preconnectedSpace] at this ⊢
    exact φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
  exact ⟨X₁, E 0, E 1, q, _, rfl, hpoly, hconn, hint, hsph, hpieces, hqc, himgq,
    ⟨e, he, hemaps, hqe⟩, hfr, hinj, hDdisc, hEd 0, hEd 1, hEun, (hEq 0).1, (hEq 1).1,
    (hEq 0).2, (hEq 1).2⟩

end LowDimensionalTopology.Tower
