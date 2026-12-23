/-
A graph-like vector of the solid torus at all levels.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.Functional
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RaisedCores
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.FurtherTheorems.GraphLikeBasis.Witnesses.FlatRings

/-!
# One circle round the hole

The loop coloured one has the vector `(1 - A²)⁻¹ (2 v₀ + z)`, where `v₀` is the vector of the solid
torus and `z` that of the solid torus with a flat band round the hole.

## Main results

* `FurtherTheorems.GraphLikeBasis.RingVectors.isFlatGraphVector_one`: this vector.
* `FurtherTheorems.GraphLikeBasis.RingVectors.exists_isFlatGraphVector`: a solid torus and a flat band
  that have it.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Skein Skein.RingGraph FurtherTheorems.GraphLikeBasis.FlatLinks
  FurtherTheorems.GraphLikeBasis.FlatRings

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.RingVectors

variable {S E : ExtendedSurface} {p : ℕ} {A : ℂˣ} [IsEmpty E.surface.carrier]
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → region × ℝ}

/-- A flat band over the core of the annulus is a circle above the loop coloured zero. -/
theorem isFlatVector_band {colour : Fin 1 → ℕ} (h0 : ∀ e, colour e = 0)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) {n : Fin 1 → ℕ}
    [Subsingleton (Σ i, Fin (n i))] (s : Finset (Σ i, Fin (n i))) {l : ℝ} (hl : 0 < l)
    {b : ℝ × ℝ → H.toBordismB.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) fun _ : Fin 1 => b)
    (hlev : ∀ q, (κ (b q)).2 = l) (hcore : range (fun r => (κ (b (r, 0))).1) = core) :
    IsFlatVector StripGraphExamples.ring id H κ colour D s
      (if s.Nonempty then
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, _, isTangle_bandSet hb⟩
      else emptyVector p A H) := by
  have hs : s.card ≤ 1 := Finset.card_le_one_of_subsingleton s
  have hb' : IsBandFamily (𝓡∂ (2 + 1)) fun _ : Fin s.card => b :=
    hb.reindex (σ := fun _ => 0) fun i j _ => Fin.ext (by omega)
  have h := isFlatVector_of_bands (p := p) (A := A) (l := fun _ => l) h0 D (fun _ _ => hl)
    (fun _ _ _ _ _ => Subsingleton.elim _ _) hb' (fun _ => hlev) fun _ => hcore
  split_ifs with hne
  · have hset : bandSet (fun _ : Fin s.card => b) = bandSet fun _ : Fin 1 => b := by
      have h1 : s.card = 1 := le_antisymm hs (Finset.card_pos.2 hne)
      rw [h1]
    have hT := isTangle_bandSet hb'
    simp only [hset] at h
    exact h
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hne
    rwa [mk_eq_emptyVector] at h
    rintro ⟨x, i, -⟩
    exact i.elim0

/-- A graph coloured zero without circles has one vector, that of the handlebody. -/
theorem isFlatGraphVector_iff_of_isEmpty {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE g : ℕ} {G : StripGraph F nV nE}
    {loop : Fin g → Fin nE} {κ : H.toBordismB.carrier → F × ℝ} {σ : Fin nE → ℕ}
    (h0 : ∀ e, halfStickColouring G loop σ e = 0)
    (h1 : relLollipopFactor G loop A σ = 1) (hi : ∀ i, loopExponent G loop σ i = 0)
    (v : PointStateSpace p A (BandedPoints.empty S)) :
    IsFlatGraphVector G loop H κ σ v ↔ v = emptyVector p A H := by
  have he : IsEmpty (Σ i, Fin (loopExponent G loop σ i)) :=
    ⟨fun q => (Fin.cast (hi q.1) q.2).elim0⟩
  have hs : ∀ s : Finset (Σ i, Fin (loopExponent G loop σ i)), ¬ s.Nonempty :=
    fun s ⟨q, _⟩ => he.elim q
  let f : Finset (Σ i, Fin (loopExponent G loop σ i)) → ℂ := fun s =>
    (1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, loopExponent G loop σ i) * 2 ^ sᶜ.card
  have hf : f ∅ = 1 := by simp [f, hi]
  have hval : ∀ D s (w : PointStateSpace p A (BandedPoints.empty S)),
      IsFlatVector G loop H κ (n := loopExponent G loop σ) (halfStickColouring G loop σ) D s w →
        w = emptyVector p A H := by
    rintro D s w ⟨C, Z, l, T, K, hT, hC, hZ, -, hK, hκK, -, rfl⟩
    exact mk_eq_emptyVector hT ((nonempty_iff_of_image_eq h0 hC hZ ⟨hT.1.1, hK.2⟩ hκK).not.2 (hs s))
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [graphLikeSum, h1, one_smul]
    refine (sum_eq h0 f (fun D => hval D ∅ _ (hw D ∅)) fun D s h => absurd h (hs s)).trans ?_
    rw [hf, one_smul]
  · rintro rfl
    refine ⟨fun _ _ => emptyVector p A H, fun D s => ?_, ?_⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 (hs s)
      refine ⟨∅, fun _ => ∅, fun _ => 0, _, ∅, _, isTangleState_empty h0, by simp, by simp,
        ?_, by simp, by simp, rfl⟩
      rw [Skein.FramedLink.coe_empty]
      exact isRelFramingOf_empty
    · rw [graphLikeSum, h1, one_smul]
      refine Eq.symm ((sum_eq h0 f (fun _ => rfl) fun D s h => absurd h (hs s)).trans ?_)
      rw [hf, one_smul]

/-- The loop coloured one has the vector `(1 - A²)⁻¹ (2 v₀ + z)`, where `v₀` is the vector of the
solid torus and `z` that with a flat band round the hole. -/
theorem isFlatGraphVector_one {l : ℝ} (hl : 0 < l) {b : ℝ × ℝ → H.toBordismB.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) fun _ : Fin 1 => b) (hlev : ∀ q, (κ (b q)).2 = l)
    (hcore : range (fun r => (κ (b (r, 0))).1) = core) :
    IsFlatGraphVector StripGraphExamples.ring id H κ (fun _ => 1)
      ((1 - (A : ℂ) ^ 2)⁻¹ • ((2 : ℂ) • emptyVector p A H +
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, _, isTangle_bandSet hb⟩)) := by
  have h0 := halfStickColouring_ring (R := StripGraphExamples.ring) fun _ => 1
  have hn := sum_loopExponent_ring (R := StripGraphExamples.ring) 1
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (show
    Fintype.card (Σ i, Fin (loopExponent StripGraphExamples.ring id (fun _ => 1) i)) = 1 by
      rw [Fintype.card_sigma]; simpa using hn)
  have hsub := fun e => FurtherTheory.subsingleton_diagram ((h0 e).trans_le zero_le_one)
  refine ⟨_, fun D s => isFlatVector_band h0 D s hl hb hlev hcore, ?_⟩
  rw [graphLikeSum, relLollipopFactor_ring, one_smul,
    Fintype.sum_subsingleton _ fun e => TemperleyLiebB.Diagram.id _, ← Finset.powerset_univ,
    Finset.univ_unique, ← insert_empty_eq, Finset.sum_powerset_insert (Finset.notMem_empty _),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton]
  have hJ : ∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) _).repr
      (TemperleyLiebB.jonesWenzl ℂ _
        (halfStickColouring StripGraphExamples.ring id (fun _ => 1) e))
      (TemperleyLiebB.Diagram.id _) = 1 := Finset.prod_eq_one fun e _ =>
    FurtherTheory.repr_jonesWenzl_le_one _ ((h0 e).trans_le zero_le_one) _
  rw [hJ, hn]
  simp [mul_smul, show ({default} : Finset
    (Σ i, Fin (loopExponent StripGraphExamples.ring id (fun _ => 1) i)))ᶜ = ∅ by
      rw [← Finset.univ_unique, Finset.compl_univ]]

section Torus

variable {H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended}
  {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier} {b : ℝ × ℝ → H.toBordismB.carrier}

/-- The raised band is flat in the presentation of the solid torus. -/
theorem snd_present (hr : ∀ w, Clifford.normSq₂ (SolidTorus.coords j₁ w) ≤ 1 / 2)
    (hb : ∀ q, CGP.UnitBall.s3Diffeo.symm (j₁ (b q)) =
      push (TorusCores.thinTube 0 (2 * Real.pi * q.1, (q.2 : ℂ)))) (q : ℝ × ℝ) :
    (SolidTorus.present hr (b q)).2 = SolidTorus.scale * (5 / 13) := by
  have h := Real.sqrt_pos.2 (show 0 < 1 + squash q.2 ^ 2 by positivity)
  show SolidTorus.scale * (CGP.UnitBall.s3Diffeo.symm (j₁ (b q))).1 3 = _
  rw [hb, coe_push_thinTube]
  simp
  left
  field_simp

/-- Its centre line lies over the core of the annulus. -/
theorem range_fst_present (hr : ∀ w, Clifford.normSq₂ (SolidTorus.coords j₁ w) ≤ 1 / 2)
    (hb : ∀ q, CGP.UnitBall.s3Diffeo.symm (j₁ (b q)) =
      push (TorusCores.thinTube 0 (2 * Real.pi * q.1, (q.2 : ℂ)))) :
    range (fun r => (SolidTorus.present hr (b (r, 0))).1) = core := by
  have h : (fun r => (SolidTorus.present hr (b (r, 0))).1) =
      (fun s => half true (2 * s, 0)) ∘ fun r => 1 / 4 - r := by
    funext r
    apply Subtype.ext
    show SolidTorus.planePoint (CGP.UnitBall.s3Diffeo.symm (j₁ (b (r, 0)))).1 =
      halfPlane true (2 * (1 / 4 - r), 0)
    rw [hb, coe_push_thinTube, squash_zero]
    have hθ : Real.pi * (2 * (1 / 4 - r)) = Real.pi / 2 - 2 * Real.pi * r := by ring
    set v : EuclideanSpace ℝ (Fin 4) := (13 * √(1 + (0 : ℝ) ^ 2))⁻¹ •
      !₂[12 * Real.cos (2 * Real.pi * r), 12 * Real.sin (2 * Real.pi * r), 12 * 0,
        5 * √(1 + (0 : ℝ) ^ 2)] with hv
    have h0 : v 0 = 12 / 13 * Real.cos (2 * Real.pi * r) := by simp [hv]; ring
    have h1 : v 1 = 12 / 13 * Real.sin (2 * Real.pi * r) := by simp [hv]; ring
    have h2 : v 2 = 0 := by simp [hv]
    have hn : √(Clifford.normSq₁ v) = 12 / 13 := by
      rw [Clifford.normSq₁, h0, h1, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
        Real.sqrt_sq (by norm_num)]
    ext i
    fin_cases i
    · refine Eq.trans ?_ (halfPlane_apply_zero true _).symm
      rw [hθ, Real.sin_pi_div_two_sub]
      simp [SolidTorus.planePoint, hn, h0, h2, sign]
      ring
    · refine Eq.trans ?_ (halfPlane_apply_one true _).symm
      rw [hθ, Real.cos_pi_div_two_sub]
      simp [SolidTorus.planePoint, hn, h1, h2]
      ring
  rw [h, Function.Surjective.range_comp (fun x => ⟨1 / 4 - x, by simp⟩), range_core]

end Torus

/-- **The solid torus with one circle.**  The loop coloured one has the graph-like vector
`(1 - A²)⁻¹ (2 v₀ + z)`.  With the other solid torus of the 3-sphere the flat band glues to an
unknot with framing zero, and where `η`, `δ` and `δ + A⁴ + A⁻⁴` are not zero its vector `z` and the vector
`v₀` of the solid torus are independent. -/
theorem exists_isFlatGraphVector (p : ℕ) (A : ℂˣ) :
    ∃ (o : Manifold.Orientation (𝓡 2) region)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → region × ℝ)
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty) (T : Set H.toBordismB.carrier)
      (hT : (BandedPoints.empty flatTorusExtended).IsTangle H.toBordismB.outCollar T),
      let F : PointFilling (BandedPoints.empty flatTorusExtended) :=
        ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩
      (∀ point, IsPlanarHandlebody StripGraphExamples.ring o point
        (BandedPoints.empty flatTorusExtended) H κ) ∧
      F.IsGluedValue p A N ∅ (eta p A * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
      IsFlatGraphVector StripGraphExamples.ring id H κ (fun _ => 1)
        ((1 - (A : ℂ) ^ 2)⁻¹ • ((2 : ℂ) • emptyVector p A H + PointStateSpace.mk p A F)) ∧
      (eta p A ≠ 0 → -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 →
        -(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4 ≠ -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 →
        LinearIndependent ℂ ![emptyVector p A H, PointStateSpace.mk p A F]) := by
  obtain ⟨H, N, j₁, j₂, hG, hc, hrange, hbd⟩ := exists_torusGluing
  have hr := SolidTorus.normSq_coords_le hrange
  obtain ⟨o, ho⟩ := SolidTorus.exists_isPlanarHandlebody_present hG hr hrange hbd
  obtain ⟨b, K, L₀, L₁, L₂, L₃, a, c, hb, hjb, h₀, h₁, h₂, h₃, v₀, v₁, v₂, v₃⟩ :=
    exists_raisedCores p A hG hrange hbd
  have hT := isTangle_bandSet hb
  let F₀ : PointFilling (BandedPoints.empty flatTorusExtended) :=
    ⟨⟨ExtendedSurface.empty, inferInstance⟩, H,
      ((∅ : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) : Set H.toBordismB.carrier),
      (PointStateSpace.isTangle_empty_outCollar_iff H _).2 ⟨∅, rfl⟩⟩
  let F₁ : PointFilling (BandedPoints.empty flatTorusExtended) :=
    ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, _, hT⟩
  have hglue : ∀ {X : Set H.toBordismB.carrier} {M : Set N.toBordismB.carrier} {z : ℂ}
      (hX : (BandedPoints.empty flatTorusExtended).IsTangle H.toBordismB.outCollar X)
      (L : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier),
      (L : Set (BordismB.sphere 2).carrier) = j₁ '' X ∪ j₂ '' M →
      IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L z →
      PointFilling.IsGluedValue (P := BandedPoints.empty flatTorusExtended)
        ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, X, hX⟩ p A N M z :=
    fun hX L hL hz => ⟨⟨BordismB.sphere 2, 0⟩, L, j₁, j₂, hG, hL, hz⟩
  refine ⟨o, H, SolidTorus.present hr, N, _, hT, ho, hglue hT L₀ (by simpa using h₀) v₀,
    isFlatGraphVector_one (mul_pos SolidTorus.scale_pos (by norm_num)) hb (snd_present hr hjb)
      (range_fst_present hr hjb), fun hη hδ hν => ?_⟩
  have hF : Function.Injective ![F₀, F₁] := injective_pair_iff_ne.2 fun h => by
    have h' : ((∅ : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) : Set H.toBordismB.carrier) =
        bandSet fun _ : Fin 1 => b := congrArg Subtype.val
      (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2)
    rw [FramedLink.coe_empty] at h'
    exact h'.symm.subset (show b (0, 0) ∈ _ from ⟨0, 0, 0, by simp, rfl⟩)
  have hpair : ∀ (M : FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) {u v : ℂ},
      F₀.IsGluedValue p A N (M : Set N.toBordismB.carrier) u →
      F₁.IsGluedValue p A N (M : Set N.toBordismB.carrier) v →
      ∃ φ : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ] ℂ,
        φ (emptyVector p A H) = u ∧ φ (PointStateSpace.mk p A F₁) = v := fun M u v hu hv => by
    obtain ⟨φ, hφ⟩ := FurtherTheory.TwistEigenvalue.exists_linearMap_mk_eq N
      ((PointStateSpace.isTangle_empty_inCollar_iff N _).2 ⟨M, rfl⟩) hF
      (v := ![u, v]) (Fin.forall_fin_two.2 ⟨hu, hv⟩)
    exact ⟨φ, hφ 0, hφ 1⟩
  obtain ⟨φ, hφ₀, hφ₁⟩ := hpair ∅ (hglue _ ∅ (by simp [FramedLink.coe_empty])
    (FurtherTheory.TwistEigenvalue.isExtendedValue_sphere_empty p A 0))
    (hglue hT L₁ (by simpa [FramedLink.coe_empty] using h₁) v₁)
  obtain ⟨ψ, hψ₀, hψ₁⟩ := hpair K (hglue _ L₂ (by simpa [FramedLink.coe_empty] using h₂) v₂)
    (hglue hT L₃ h₃ v₃)
  refine LinearIndependent.pair_iff.2 fun s t (hst : s • emptyVector p A H +
    t • PointStateSpace.mk p A F₁ = 0) => ?_
  have e₁ := congrArg φ hst
  have e₂ := congrArg ψ hst
  simp only [map_add, map_smul, map_zero, hφ₀, hφ₁, hψ₀, hψ₁, smul_eq_mul, zpow_zero,
    one_mul] at e₁ e₂
  set δ : ℂ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2
  set ν : ℂ := -(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4
  have ht : t * (eta p A * ((twistFactor A 1 ^ a : ℂˣ) : ℂ) * ((twistFactor A 1 ^ c : ℂˣ) : ℂ) *
      δ * (ν - δ)) = 0 := by
    linear_combination e₂ - ((twistFactor A 1 ^ c : ℂˣ) : ℂ) * δ * e₁
  obtain rfl : t = 0 := (mul_eq_zero.1 ht).resolve_right <| mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hη (Units.ne_zero _)) (Units.ne_zero _)) hδ) (sub_ne_zero.2 hν)
  exact ⟨(mul_eq_zero.1 (by linear_combination e₁ : s * eta p A = 0)).resolve_right hη, rfl⟩

end FurtherTheorems.GraphLikeBasis.RingVectors
