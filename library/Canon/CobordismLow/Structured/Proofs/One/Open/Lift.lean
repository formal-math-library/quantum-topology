import Canon.CobordismLow.Structured.Proofs.One.Colour.Lift
import Canon.CobordismLow.Structured.Proofs.One.Open.DoubleCover
import Canon.CobordismLow.Structured.Proofs.One.Open.Halving

/-!
# Orientations of families of open bordisms of dimension one

An open half of the orientation double cover is a continuous choice of a unit tangent vector, so a
family without compact pieces has a framing.  A field of classes of tangential structures then
has at each point one representative whose vector is a positive multiple of the framing, and
these representatives vary continuously.

## Main results

* `CobordismLow.DimensionOne.exists_framing_lift`: a family without compact pieces has a framing.
* `CobordismLow.DimensionOne.exists_framing_colour`: a tangential structure on it is a framing and
  a colour.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}

/-- A family without compact pieces has a framing. -/
theorem exists_framing_lift (h : HasNoCompactPiece σ) : Nonempty (Framing σ.total) := by
  obtain ⟨N, hN, hS⟩ := σ.isBordismFamily_total.exists_chart
  let ψ := coverFraming hN hS
  have hA : IsMirror ψ (coverMirror N) :=
    ⟨coverMirror_mem hN hS, fun hp ↦ (coverMirror_spec hN hS hp).1,
      fun hp ↦ (coverMirror_spec hN hS hp).2.1, fun hp ↦ (coverMirror_spec hN hS hp).2.2,
      fun p _ ↦ coverFraming_mirror hN hS p⟩
  obtain ⟨G, hG, hhalf⟩ :=
    exists_isOpen_half (hasNoCompactPiece_doubleCover hN hS h) hA
  obtain ⟨G', hG', hGG'⟩ := isOpen_induced_iff.1 hG
  set S := inclPoint N ⁻¹' σ.total
  have hmirror : ∀ q : CoordSpace N × Canon.TopologicalSimplex a.len, ∀ w : CoordSpace N,
      (coverMirror N (coverPoint N ((q.1, w), q.2)).1, q.2) = coverPoint N ((q.1, -w), q.2) :=
    fun q w ↦ Prod.ext (coverMirror_inclLinear (q.1, w)) rfl
  have hex : ∀ q ∈ S, ∃! w, ((q.1, w), q.2) ∈ unitTangents S ∧
      coverPoint N ((q.1, w), q.2) ∈ G := fun q hq ↦ by
    obtain ⟨w, hw⟩ := exists_mem_unitTangents hS hq
    have hp : coverPoint N ((q.1, w), q.2) ∈ (doubleCover hN hS).total :=
      (doubleCover_total hN hS).superset ⟨_, hw, rfl⟩
    have hiff := hhalf _ hp
    change (coverMirror N (coverPoint N ((q.1, w), q.2)).1, q.2) ∈ G ↔ _ at hiff
    rw [hmirror q w] at hiff
    by_cases hwG : coverPoint N ((q.1, w), q.2) ∈ G
    · refine ⟨w, ⟨hw, hwG⟩, fun w' ⟨hw', hw'G⟩ ↦ ?_⟩
      rcases eq_or_eq_neg_of_mem_unitTangents hS hw hw' with rfl | rfl
      · rfl
      · exact absurd hwG (hiff.1 hw'G)
    · refine ⟨-w, ⟨neg_mem_unitTangents hw, hiff.2 hwG⟩, fun w' ⟨hw', hw'G⟩ ↦ ?_⟩
      rcases eq_or_eq_neg_of_mem_unitTangents hS hw hw' with rfl | rfl
      · exact absurd hw'G hwG
      · rfl
  let pr : Point 1 a.len → CoordSpace N × Canon.TopologicalSimplex a.len := fun p ↦
    (projLinear 1 N p.1, p.2)
  have hpr : Continuous pr :=
    ((projLinear 1 N).continuous.comp continuous_fst).prodMk continuous_snd
  have hprS : ∀ x : σ.total, pr x.1 ∈ S := fun x ↦ by
    rw [mem_preimage, inclPoint_projLinear (hN x.1 x.2)]
    exact x.2
  choose w hw hu using fun x : σ.total ↦ hex _ (hprS x)
  have hcont : Continuous w := continuous_iff_continuousAt.2 fun x₀ ↦ by
    obtain ⟨ℓ, O, τ, W, W', hO, hW, hqW, -, -, hτ, hval, hbase, hτ₀, -⟩ :=
      exists_unitTangents_chart hS (hw x₀).1
    let f : σ.total → CoordSpace N × CoordSpace N := fun x ↦ τ (ℓ (pr x.1).1, (pr x.1).2)
    have hf : ContinuousAt f x₀ :=
      ContinuousAt.comp (g := τ) (hτ.continuousOn.continuousAt
        (hO.mem_nhds (hbase _ hqW (hprS x₀)).1)) (by fun_prop)
    have hmem : ∀ x : σ.total, (pr x.1) ∈ W →
        (((pr x.1).1, (f x).2), (pr x.1).2) ∈ unitTangents S := fun x hx ↦ by
      obtain ⟨hxO, hxτ⟩ := hbase _ hx (hprS x)
      rw [show ((pr x.1).1, (f x).2) = f x from Prod.ext hxτ.symm rfl]
      exact (hval _ hxO).1
    have h₀ : coverPoint N (((pr x₀.1).1, (f x₀).2), (pr x₀.1).2) ∈ G' := by
      have hp : coverPoint N (((pr x₀.1).1, (f x₀).2), (pr x₀.1).2) ∈
          (doubleCover hN hS).total :=
        (doubleCover_total hN hS).superset ⟨_, hmem x₀ hqW, rfl⟩
      refine (Set.ext_iff.1 hGG' ⟨_, hp⟩).2 ?_
      change coverPoint N _ ∈ G
      rw [show (f x₀).2 = w x₀ from congrArg Prod.snd hτ₀]
      exact (hw x₀).2
    have h₁ : ∀ᶠ x in 𝓝 x₀, coverPoint N (((pr x.1).1, (f x).2), (pr x.1).2) ∈ G' := by
      refine ContinuousAt.preimage_mem_nhds ?_ (hG'.mem_nhds h₀)
      exact continuous_coverPoint.continuousAt.comp
        (((continuous_fst.comp (hpr.comp continuous_subtype_val)).continuousAt.prodMk
          (continuous_snd.continuousAt.comp hf)).prodMk
            (continuous_snd.comp (hpr.comp continuous_subtype_val)).continuousAt)
    have h₂ : ∀ᶠ x in 𝓝 x₀, pr x.1 ∈ W :=
      (hpr.comp continuous_subtype_val).continuousAt.eventually (hW.mem_nhds hqW)
    refine ((continuous_snd.continuousAt.comp hf)).congr ?_
    filter_upwards [h₁, h₂] with x hxG hxW
    have hp : coverPoint N (((pr x.1).1, (f x).2), (pr x.1).2) ∈ (doubleCover hN hS).total :=
      (doubleCover_total hN hS).superset ⟨_, hmem x hxW, rfl⟩
    exact hu x _ ⟨hmem x hxW, (Set.ext_iff.1 hGG' ⟨_, hp⟩).1 hxG⟩
  refine ⟨⟨fun x _ ↦ inclLinear 1 N (w x),
    continuous_pi fun _ ↦ (inclLinear 1 N).continuous.comp hcont, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · refine linearIndependent_unique_iff.2 fun h0 ↦ ?_
    have h0' : w x = 0 := by
      simpa [projLinear_inclLinear] using congrArg (projLinear 1 N) h0
    simpa [h0'] using (hw x).1.2.2
  · have hx : x.1 = inclPoint N (pr x.1) := (inclPoint_projLinear (hN x.1 x.2)).symm
    rw [hx, range_const, verticalTangent_inclPoint hN]
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.mem_map_of_mem (f := (inclLinear 1 N).toLinearMap) (hw x).1.2.1))
      (Submodule.map_le_iff_le_comap.2 fun v hv ↦ ?_)
    have hw₀ : (⟨w x, (hw x).1.2.1⟩ : tangentLine S (pr x.1)) ≠ 0 := fun h ↦ by
      simpa [show w x = 0 from congrArg Subtype.val h] using (hw x).1.2.2
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hw₀).1
      (hS.finrank_span_tangentConeAt (hprS x)) ⟨v, hv⟩
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    rw [← show c • w x = v from congrArg Subtype.val hc]
    simp

section Colour

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  {T : Set (Point 1 a.len)}

/-- Over a framing a field of classes of tangential structures is a colour and a positive
multiple of the framing. -/
theorem exists_colour_of_framing (φ : Framing T) (θ : TangentField (structureClassType 1 P) T) :
    ∃ (ψ : Framing T) (u : C(T, P)), ∀ p, θ.value p = Quotient.mk _ (u p, ψ.vec p) := by
  have hsmul : ∀ (g : Matrix.orthogonalGroup (Fin 1) ℝ) (v : Fin 1 → Canon.Bordism.Ambient 1),
      frameSMul g v 0 = (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • v 0 := fun g v ↦ by
    simp [frameSMul]
  have hne : ∀ p, φ.vec p 0 ≠ 0 := fun p ↦ (φ.linearIndependent p).ne_zero 0
  -- every representative has a multiple of the framing as vector
  have hrep : ∀ p (x : P × (Fin 1 → Canon.Bordism.Ambient 1)),
      θ.value p = Quotient.mk _ x → ∃ c : ℝ, c ≠ 0 ∧ x.2 0 = c • φ.vec p 0 := fun p x hx ↦ by
    obtain ⟨hli, hspan⟩ := θ.isAdmissible p x.1 x.2 hx
    have hm : x.2 0 ∈ Submodule.span ℝ (range (φ.vec p)) := by
      rw [φ.span_eq, ← hspan]
      exact Submodule.subset_span (mem_range_self 0)
    rw [show range (φ.vec p) = {φ.vec p 0} by simp [Set.range_unique],
      Submodule.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    refine ⟨c, fun h0 ↦ hli.ne_zero 0 ?_, hc.symm⟩
    rw [← hc, h0, zero_smul]
  have hex : ∀ p, ∃! x : P × (Fin 1 → Canon.Bordism.Ambient 1),
      θ.value p = Quotient.mk _ x ∧ ∃ c : ℝ, 0 < c ∧ x.2 0 = c • φ.vec p 0 := fun p ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (θ.value p)
    have huniq : ∀ x y : P × (Fin 1 → Canon.Bordism.Ambient 1),
        (θ.value p = Quotient.mk _ x ∧ ∃ c : ℝ, 0 < c ∧ x.2 0 = c • φ.vec p 0) →
        (θ.value p = Quotient.mk _ y ∧ ∃ c : ℝ, 0 < c ∧ y.2 0 = c • φ.vec p 0) → y = x := by
      rintro x y ⟨hx, c, hc, hxc⟩ ⟨hy, d, hd, hyd⟩
      obtain ⟨g, h₁, h₂⟩ := Quotient.exact (hx.symm.trans hy)
      rcases eq_one_or_apply_eq_neg_one g with rfl | hg
      · exact Prod.ext (h₁.symm.trans (one_smul _ _)) (h₂.symm.trans (frameSMul_one _))
      · rw [← congrFun h₂ 0, hsmul, hg, hxc, smul_smul] at hyd
        have := smul_left_injective ℝ (hne p) hyd
        linarith
    suffices h : ∃ y : P × (Fin 1 → Canon.Bordism.Ambient 1),
        θ.value p = Quotient.mk _ y ∧ ∃ c : ℝ, 0 < c ∧ y.2 0 = c • φ.vec p 0 by
      obtain ⟨y, hy⟩ := h
      exact ⟨y, hy, fun z hz ↦ huniq y z hy hz⟩
    obtain ⟨c, hc₀, hc⟩ := hrep p x hx.symm
    rcases hc₀.lt_or_gt with hneg | hpos
    · let g : Matrix.orthogonalGroup (Fin 1) ℝ :=
        ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩
      refine ⟨(g • x.1, frameSMul g x.2),
        hx.symm.trans (Quotient.sound (s := structureClassSetoid P) ⟨g, rfl, rfl⟩),
        -c, neg_pos.2 hneg, ?_⟩
      change frameSMul g x.2 0 = -c • φ.vec p 0
      rw [hsmul, hc, smul_smul]
      simp [g]
    · exact ⟨x, hx.symm, c, hpos, hc⟩
  choose x hx hu using hex
  have hcont : Continuous x := continuous_iff_continuousAt.2 fun p₀ ↦ by
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) (hne p₀)
    obtain ⟨-, c, hc, hxc⟩ := hx p₀
    refine tendsto_def.2 fun V hV ↦ ?_
    obtain ⟨V', hV'V, hV', hxV'⟩ := mem_nhds_iff.1 hV
    let V'' : Set (P × (Fin 1 → Canon.Bordism.Ambient 1)) := V' ∩ {y | 0 < ℓ (y.2 0)}
    have hV'' : IsOpen V'' := hV'.inter (isOpen_lt continuous_const (by fun_prop))
    have hx'' : x p₀ ∈ V'' := ⟨hxV', by
      rw [mem_ofPred_eq, hxc, map_smul, hℓ, smul_eq_mul, mul_one]
      exact hc⟩
    have h₁ : ∀ᶠ p in 𝓝 p₀, θ.value p ∈ Quotient.mk (structureClassSetoid P) '' V'' :=
      θ.continuous_value.continuousAt.eventually
        ((isOpenQuotientMap_class.isOpenMap _ hV'').mem_nhds ⟨_, hx'', (hx p₀).1.symm⟩)
    have h₂ : ∀ᶠ p in 𝓝 p₀, 0 < ℓ (φ.vec p 0) :=
      ((ℓ.continuous.comp ((continuous_apply 0).comp φ.continuous_vec)).continuousAt
        (x := p₀)).eventually (lt_mem_nhds (show (0 : ℝ) < ℓ (φ.vec p₀ 0) by rw [hℓ]; norm_num))
    filter_upwards [h₁, h₂] with p ⟨y, ⟨hyV, hyℓ⟩, hyp⟩ hpℓ
    obtain ⟨d, -, hyd⟩ := hrep p y hyp.symm
    rw [mem_ofPred_eq, hyd, map_smul, smul_eq_mul] at hyℓ
    have hd : 0 < d := pos_of_mul_pos_left hyℓ hpℓ.le
    exact hV'V (hu p y ⟨hyp.symm, d, hd, hyd⟩ ▸ hyV)
  let ψ : Framing T :=
    { vec := fun p ↦ (x p).2
      continuous_vec := continuous_snd.comp hcont
      linearIndependent := fun p ↦ (θ.isAdmissible p _ _ (hx p).1).1
      span_eq := fun p ↦ (θ.isAdmissible p _ _ (hx p).1).2 }
  exact ⟨ψ, ⟨fun p ↦ (x p).1, continuous_fst.comp hcont⟩, fun p ↦ (hx p).1⟩

/-- A tangential structure on a family without compact pieces is given by a framing and a
colour. -/
theorem exists_framing_colour (h : HasNoCompactPiece σ)
    (θ : TangentField (structureClassType 1 P) σ.total) :
    ∃ (ψ : Framing σ.total) (u : C(σ.total, P)),
      ∀ p, θ.value p = Quotient.mk _ (u p, ψ.vec p) :=
  exists_colour_of_framing (exists_framing_lift h).some θ

end Colour

end CobordismLow.DimensionOne
