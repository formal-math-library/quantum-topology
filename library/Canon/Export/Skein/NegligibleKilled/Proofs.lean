/-
Negligible elements inserted in a box are killed: the proof.
-/
import Canon.Bridge.Proofs.Export.Skein.BoxInsertionPlanar
import Canon.Bridge.Proofs.Export.Skein.BoxInterior
import Canon.Bridge.Proofs.Export.Skein.NegligibleBox
import Canon.Bridge.Proofs.Export.Skein.NegligibleDrawings
import Canon.Export.Skein.NegligibleKilled.Statements
import Canon.Lemmas.Export.Skein.ColouredLink

/-!
# Proof that negligible elements inserted in a box are killed

The box is lifted to the interior, where the links become planar drawings of the diagrams.
-/

open Set Function Module Polynomial
open scoped Manifold ContDiff
open TemperleyLiebB (TL Diagram)

namespace Export

universe u

namespace NegligibleKilled

variable {M : Type*} {K : Type u} [Field K] {δ : K}

/-- On no strands a negligible element is zero. -/
theorem repr_eq_zero_of_zero {z : TL K δ 0}
    (hz : TemperleyLiebB.IsNegligible K δ
      (z : TemperleyLiebB.TLCat.obj K δ 0 ⟶ TemperleyLiebB.TLCat.obj K δ 0))
    (D : Diagram 0 0) : (TL.basis K δ 0).repr z D = 0 := by
  have hsub : ∀ a b : Diagram 0 0, a = b := fun a b =>
    Subtype.ext (funext fun i => (Sum.elim Fin.elim0 Fin.elim0 i : Empty).elim)
  have h := hz (Finsupp.single (Diagram.id 0) (1 : K))
  have e : (show Diagram 0 0 →₀ K from z) =
      Finsupp.single (Diagram.id 0) ((TL.basis K δ 0).repr z D) := by
    ext a
    rw [hsub a (Diagram.id 0), Finsupp.single_eq_same, hsub D (Diagram.id 0)]
    rfl
  change TemperleyLiebB.markovTrace K δ 0 (TemperleyLiebB.compose δ
    (Finsupp.single (Diagram.id 0) (1 : K)) (show Diagram 0 0 →₀ K from z)) = 0 at h
  erw [e, TemperleyLiebB.compose_single_single, TemperleyLiebB.markovTrace_single] at h
  have h0 : ((Diagram.id 0).comp (Diagram.id 0)).closureLoops = 0 := by
    rw [hsub ((Diagram.id 0).comp (Diagram.id 0)) (Diagram.id 0)]
    decide
  simp only [one_mul, mul_eq_zero, pow_eq_zero_iff', ne_eq] at h
  rcases h with (h | ⟨-, h⟩) | ⟨-, h⟩
  exacts [h, absurd (TemperleyLiebB.Diagram.loops_id_left _) h, absurd h0 h]

/-- A band family around a drawing with strands in a box has a band. -/
theorem exists_fin_of_centreLines {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {k : ℕ} {b : Fin k → ℝ × ℝ → M} {T : Set (ℝ × ℝ)}
    (hcore : centreLines b ∩ range φ = (fun w => φ (boxPlane w)) '' (T ∪ boxTails x x)) :
    0 < k := by
  obtain ⟨⟨i, -⟩, -⟩ := hcore.superset
    (mem_image_of_mem (fun w => φ (boxPlane w))
      (show (x ⟨0, hN⟩, (1 : ℝ)) ∈ T ∪ boxTails x x from .inr (.inr ⟨le_rfl, ⟨0, hN⟩, rfl⟩)))
  exact lt_of_le_of_lt (Nat.zero_le _) i.isLt

end NegligibleKilled

open NegligibleKilled

/-- Negligible elements inserted in a box are killed, as `Export.negligible_mem_killed` states.

Route: for `r = 2` a link with a component is the threading of `S_1 = X`
(`map_mk_eq_zero_of_two`), and on no strands a negligible element is zero
(`repr_eq_zero_of_zero`).  For `r ≥ 3` the box and the bands are lifted to the interior
(`exists_box_lift`, `exists_band_lift`), where the links are isotopic to links planar over the
coordinates along drawings of the diagrams and equal off them (`exists_planar_links_of_box`);
above the drawing of the identity the tails are a straight row, and there the combination of the
planar matchings of a negligible element is killed (`sum_smul_apply_mk_drawing_eq_zero`). -/
theorem negligible_mem_killed_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace H M]
    [IsManifold I ∞ M] (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M)
    {K : Type u} [Field K] {A : Kˣ} {δ : K} (hδ : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)
    {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module K V] (q : Skein.SkeinModule o K A →ₗ[K] V)
    (hq : ∀ (L : Skein.FramedLink I M) (k : ℕ) (b : Fin k → ℝ × ℝ → M),
      IsBandParametrisation L b → ∀ (P : Fin k → Polynomial K) (i : Fin k),
        P i = Polynomial.Chebyshev.S K ((r : ℤ) - 1) → q (colouredLink o A P b) = 0)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {N : ℕ} {x : Fin N → ℝ}
    {L : TemperleyLiebB.Diagram N N → Skein.FramedLink I M} (hL : IsBoxInsertion o φ x x L)
    {z : TemperleyLiebB.TL K δ N} (hz : TemperleyLiebB.IsNegligible K δ (a := N) (b := N) z) :
    ∑ D, (TemperleyLiebB.TL.basis K δ N).repr z D • q (Skein.SkeinModule.mk o K A (L D)) = 0 := by
  obtain ⟨k, b, hbands, hout⟩ := hL.exists_bands
  choose hbp hflat T hT hcore using hbands
  have hq' : ∀ (n : ℕ) (c : Fin n → ℝ × ℝ → M), Skein.IsBandFamily I c →
      ∀ (P : Fin n → K[X]) (i : Fin n), P i = Chebyshev.S K ((r : ℤ) - 1) →
        q (Skein.threadFamily o A P c) = 0 := fun n c hc P i hP => by
    rw [← colouredLink_eq_threadFamily o A P hc]
    exact hq ⟨Skein.bandSet c, ⟨n, c, hc, rfl⟩⟩ n c ⟨hc, rfl⟩ P i hP
  rcases hr.eq_or_lt with rfl | hr3
  · refine Finset.sum_eq_zero fun D _ => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [repr_eq_zero_of_zero hz D, zero_smul]
    · rw [map_mk_eq_zero_of_two o A q hq' (hbp D).1
        ⟨0, exists_fin_of_centreLines hN (hcore D)⟩ (hbp D).2, smul_zero]
  have hδ0 : δ ≠ 0 := by
    intro h
    have h2 : (A ^ 4) ^ 2 = 1 := by
      apply Units.ext
      have hinv : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := A.mul_inv
      have e : (A : K) ^ 4 = -1 := by
        linear_combination (A : K) ^ 2 * hδ + (-(A : K) ^ 2) * h +
          (-((A : K) * ((A⁻¹ : Kˣ) : K)) - 1) * hinv
      push_cast
      rw [e]
      ring
    exact absurd (Nat.le_of_dvd two_pos (hA ▸ orderOf_dvd_of_pow_eq_one h2)) (not_le.2 hr3)
  obtain ⟨φ', hsm, hpr, hinj, hφ'⟩ := exists_box_lift o hL.contMDiff hL.preserves hL.injective
  choose b' hb' hval hcl hbs using fun D => exists_band_lift (hbp D).1
  have hj : Injective (interiorModelVal : InteriorModel I M → M) := injective_interiorModelVal
  have hrange : range φ' = interiorModelVal ⁻¹' range φ := by
    rw [← (funext hφ' : interiorModelVal ∘ φ' = φ), range_comp interiorModelVal φ',
      hj.preimage_image]
  have hbox : φ' '' {p | ∀ a, |p a| ≤ 1} = interiorModelVal ⁻¹' closedBox φ := by
    rw [closedBox, ← (funext hφ' : interiorModelVal ∘ φ' = φ), image_comp, hj.preimage_image]
  have : Nonempty (Diagram N N) := ⟨Diagram.id N⟩
  obtain ⟨ψ, L', S, hψ, hagree, hL'⟩ := exists_planar_links_of_box
    (o := interiorModelOrientation o) hE hsm hpr hinj hL.abs_bottom_lt hL.abs_top_lt hb'
    (fun D => IsFlatInBox.of_interiorModelVal (hflat D) hφ' (hval D)) hT
    (fun D => by
      rw [hcl D, hrange, ← preimage_inter, hcore D,
        ← image_congr (fun w _ => hφ' (boxPlane w)), ← image_image interiorModelVal,
        hj.preimage_image])
    (fun D D' => by
      rw [hcl, hcl, hbs, hbs, hbox, ← preimage_sdiff, ← preimage_sdiff, ← preimage_sdiff,
        ← preimage_sdiff, ← (hbp D).2, ← (hbp D').2, (hout D D').1, (hout D D').2]
      exact ⟨rfl, rfl⟩)
  let U : Diagram N N → Skein.FramedLink 𝓘(ℝ, E) (InteriorModel I M) := fun D =>
    ⟨Skein.bandSet (b' D), ⟨k D, b' D, hb' D, rfl⟩⟩
  let q' : Skein.SkeinModule (interiorModelOrientation o) K A →ₗ[K] V :=
    q ∘ₗ Skein.SkeinModule.map (interiorModelOrientation o) o K A interiorModelVal
  have hq'' : ∀ (n : ℕ) (c : Fin n → ℝ × ℝ → InteriorModel I M),
      Skein.IsBandFamily 𝓘(ℝ, E) c → ∀ (P : Fin n → K[X]) (i : Fin n),
        P i = Chebyshev.S K ((r : ℤ) - 1) →
          q' (Skein.threadFamily (interiorModelOrientation o) A P c) = 0 := by
    intro n c hc P i hP
    rw [LinearMap.comp_apply, Skein.SkeinModule.map_thread_comp contMDiff_interiorModelVal hj
      (preserves_interiorModelVal o) P hc]
    exact hq' n _ (hc.comp_of_preserves contMDiff_interiorModelVal hj
      (preserves_interiorModelVal o)) P i hP
  let Φ := Skein.OtherBridge.skeinModuleEquiv (interiorModelOrientation o) hE K A
  have hkill := sum_smul_apply_mk_drawing_eq_zero hE hδ hδ0 hr hA hrK (q' ∘ₗ Φ.toLinearMap)
    (fun G i Q hQ => map_threadEach_eq_zero (interiorModelOrientation o) hE A q' _ hq'' G i Q hQ)
    hz hψ hL.abs_bottom_lt hL.strictMono_bottom
    (fun D => (hL' D).1) (fun D => (hL' D).2.1) (fun D => (hL' D).2.2.1) hagree
  refine Eq.trans (Finset.sum_congr rfl fun D _ => ?_) hkill
  refine congrArg ((TL.basis K δ N).repr z D • ·) ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    Skein.OtherBridge.skeinModuleEquiv_mk _ hE K A (L' D) (U D) ((hL' D).2.2.2 (U D) rfl),
    LinearMap.comp_apply, Skein.SkeinModule.map_mk_of_coe_eq contMDiff_interiorModelVal hj
      (preserves_interiorModelVal o) (L' := L D)]
  show (L D : Set M) = interiorModelVal '' Skein.bandSet (b' D)
  rw [(hbp D).2, hbs D, image_preimage_eq_of_subset]
  rintro _ ⟨i, s, t, ht, rfl⟩
  exact ⟨_, hval D i s t ht⟩

end Export
