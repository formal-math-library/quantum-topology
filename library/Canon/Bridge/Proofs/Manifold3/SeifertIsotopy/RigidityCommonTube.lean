/-
A common tube about a common fibre of two fibrations.
-/
import Canon.Bridge.Proofs.Manifold3.CoreExterior.SolidTorus
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.RigidityTubeFit
import Canon.Bridge.Proofs.Manifold3.TubeTorus.Sides
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.Transport
import Canon.Lemmas.Manifold3.SeifertFibred.TubeSection
import Canon.Lemmas.Manifold3.SeifertIsotopy.TorusSlope
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Bounded
import Canon.Manifold3.TorusDecomposition.Proofs.BandFibration
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.SolidTorus

/-!
# A common tube

Let two fibrations have tubes about one core such that on the first only the slope of the fibre
generates a normal subgroup in the complement, while the fibre of the second does so.  The tubes
are given one image; the change of parametrisation is then on the boundary homotopic, so isotopic,
to a linear map carrying one slope to the other, and an isotopy of the manifold makes it linear.
So the second fibration is isotopic to one with the tube of the first.

## Main results

* `Manifold3.SeifertIsotopy.exists_isotopicTo_sameTube`
-/

open Set Function Topology Metric
open Canon (SolidTorus IsTube tubeCore IsIsotopicToIdRel)
open Manifold3.TubeTorus (unpolar)
open NormalSurfaces.SeifertClass (boundaryMap torusClass)
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The point of the boundary of the solid torus with the given coordinates. -/
def rimPoint (t : Circle × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨t.1, mem_closedBall_zero_iff.2 t.1.norm_coe.le⟩, t.2)

/-- The boundary torus is embedded. -/
theorem isEmbedding_rimPoint : IsEmbedding rimPoint :=
  (IsEmbedding.subtypeVal.codRestrict (closedBall (0 : ℂ) 1)
    fun z : Circle => mem_closedBall_zero_iff.2 z.norm_coe.le).prodMap IsEmbedding.id

/-- The boundary of the solid torus consists of these points. -/
theorem exists_rimPoint_eq {x : closedBall (0 : ℂ) 1 × Circle} (hx : ‖(x.1 : ℂ)‖ = 1) :
    ∃ t, rimPoint t = x :=
  ⟨(⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, x.2), rfl⟩

/-- The inside of the image of a tube is that of its open part. -/
theorem interior_range_tube {X : Type} [TopologicalSpace X] {τ : SolidTorus → X}
    (hτ : IsTube τ) : interior (range τ) = τ '' SolidTorus.openPart := by
  refine Subset.antisymm (fun y hy => ?_)
    (interior_maximal (image_subset_range _ _) (CoreExterior.isOpen_image_openPart hτ))
  obtain ⟨⟨w, z⟩, rfl⟩ := interior_subset hy
  refine ⟨_, ?_, rfl⟩
  obtain ⟨f, hf, hfτ⟩ := hτ
  by_contra hz
  have hz1 : ‖(z : ℂ)‖ = 1 := (mem_closedBall_zero_iff.1 z.2).antisymm (not_lt.1 hz)
  have hc : Continuous fun s : ℝ => f (w, (s : ℂ) * z) :=
    hf.continuous.comp (by fun_prop)
  have h := hc.continuousAt.preimage_mem_nhds (x := (1 : ℝ))
    (show range τ ∈ 𝓝 (f (w, ((1 : ℝ) : ℂ) * z)) by
      rw [Complex.ofReal_one, one_mul, ← hfτ (w, z)]
      exact mem_interior_iff_mem_nhds.1 hy)
  have h' : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), 1 < s ∧ f (w, (s : ℂ) * z) ∈ range τ :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds h)
  obtain ⟨s, hs, ⟨q, hq⟩⟩ := h'.exists
  rw [hfτ] at hq
  have hn := congrArg (fun p : Circle × ℂ => ‖p.2‖) (hf.injective hq)
  have := mem_closedBall_zero_iff.1 q.2.2
  simp only [norm_mul, Complex.norm_real, hz1, mul_one,
    Real.norm_of_nonneg (zero_le_one.trans (le_of_lt hs))] at hn
  linarith [show (1 : ℝ) < s from hs]

/-- A homeomorphism of the solid torus acts on its boundary homotopically by a triangular matrix
with units on the diagonal. -/
theorem exists_triangular (ψ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle)
    (hψ : ∀ x, ‖((ψ x).1 : ℂ)‖ = 1 ↔ ‖(x.1 : ℂ)‖ = 1) :
    ∃ (γ : Circle × Circle ≃ₜ Circle × Circle) (U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ),
      (∀ t, ψ (rimPoint t) = rimPoint (γ t)) ∧
      (γ : C(Circle × Circle, Circle × Circle)).Homotopic (Torus.monomialMap U.1) ∧
      U.1 1 0 = 0 ∧ (U.1 0 0 = 1 ∨ U.1 0 0 = -1) ∧ (U.1 1 1 = 1 ∨ U.1 1 1 = -1) := by
  have hrest : ∀ (e : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      (∀ x, ‖((e x).1 : ℂ)‖ = 1 ↔ ‖(x.1 : ℂ)‖ = 1) →
      ∃ g : C(Circle × Circle, Circle × Circle), ∀ t, e (rimPoint t) = rimPoint (g t) := fun e he =>
    by
      obtain ⟨g, hg⟩ := exists_lift_of_isEmbedding isEmbedding_rimPoint
        (e.continuous.comp isEmbedding_rimPoint.continuous) fun t =>
          exists_rimPoint_eq ((he _).2 (t.1.norm_coe))
      exact ⟨g, fun t => (hg t).symm⟩
  obtain ⟨g, hg⟩ := hrest ψ hψ
  obtain ⟨g', hg'⟩ := hrest ψ.symm fun x => by rw [← hψ, ψ.apply_symm_apply]
  let γ : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := g
      invFun := g'
      left_inv := fun t => isEmbedding_rimPoint.injective (by
        rw [← hg', ← hg, ψ.symm_apply_apply])
      right_inv := fun t => isEmbedding_rimPoint.injective (by
        rw [← hg, ← hg', ψ.apply_symm_apply])
      continuous_toFun := g.continuous
      continuous_invFun := g'.continuous }
  obtain ⟨A, hA, hA10⟩ := Torus.exists_homotopic_monomialMap
    (γ : C(Circle × Circle, Circle × Circle))
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap
    (γ.symm : C(Circle × Circle, Circle × Circle))
  have hAB : A * B = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    have h := hA.comp hB
    rw [show (γ : C(Circle × Circle, Circle × Circle)).comp
      (γ.symm : C(Circle × Circle, Circle × Circle)) = ContinuousMap.id _ from
        ContinuousMap.ext γ.apply_symm_apply] at h
    exact h.symm)
  have h0 : A 1 0 = 0 := by
    rw [hA10]
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      Metric.contractibleSpace_closedBall zero_le_one
    let disc : C(closedBall (0 : ℂ) 1, Circle) :=
      ⟨fun z => (ψ (z, 1)).2, continuous_snd.comp (ψ.continuous.comp (by fun_prop))⟩
    have hd : ContinuousMap.snd.comp ((γ : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst) =
        disc.comp ⟨fun u : Circle => (rimPoint (u, 1)).1,
          continuous_fst.comp (isEmbedding_rimPoint.continuous.comp (by fun_prop))⟩ :=
      ContinuousMap.ext fun u => (congrArg Prod.snd (hg (u, 1))).symm
    rw [hd]
    obtain ⟨c, hc⟩ := ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_right disc).comp_left
      (⟨fun u : Circle => (rimPoint (u, 1)).1,
          continuous_fst.comp (isEmbedding_rimPoint.continuous.comp (by fun_prop))⟩ :
        C(Circle, closedBall (0 : ℂ) 1))
    rw [ContinuousMap.comp_id] at hc
    rw [Circle.degree_eq_of_homotopic hc, Circle.degree_const]
  have hdet := congrArg Matrix.det hAB
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_fin_two, h0, mul_zero, sub_zero, mul_assoc]
    at hdet
  refine ⟨γ, ⟨A, B, hAB, mul_eq_one_comm.1 hAB⟩, hg, hA, h0,
    Int.eq_one_or_neg_one_of_mul_eq_one hdet, Int.eq_one_or_neg_one_of_mul_eq_one
      (v := A 0 0 * B.det) (by linear_combination hdet)⟩

/-- A homeomorphism of the solid torus that is homotopic to the identity on the boundary is the
restriction of a homeomorphism of the manifold round it that is isotopic to the identity. -/
theorem exists_isIsotopicToIdRel_eq {M : Type} [TopologicalSpace M] [T2Space M]
    {f : Circle × ℂ → M} (hf : IsOpenEmbedding f)
    (η : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle)
    (θ : Circle × Circle ≃ₜ Circle × Circle) (hθ : ∀ t, η (rimPoint t) = rimPoint (θ t))
    (hhom : (θ : C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _)) :
    ∃ g : M ≃ₜ M, IsIsotopicToIdRel ∅ g ∧
      ∀ x : closedBall (0 : ℂ) 1 × Circle, g (f (x.2, x.1)) = f ((η x).2, (η x).1) := by
  -- the isotopy of the torus in a collar
  let sw := Homeomorph.prodComm Circle Circle
  obtain ⟨F, hF, hF0, hF1⟩ := NormalSurfaces.TorusFamily.exists_isotopy_of_homotopic_id
    (sw.trans (θ.trans sw)) (by
      have h := ((ContinuousMap.Homotopic.refl (sw : C(Circle × Circle, Circle × Circle))).comp
        (hhom.comp (ContinuousMap.Homotopic.refl (sw : C(Circle × Circle, Circle × Circle)))))
      rw [show (sw : C(Circle × Circle, Circle × Circle)).comp
        ((ContinuousMap.id _).comp (sw : C(Circle × Circle, Circle × Circle))) =
          ContinuousMap.id _ from ContinuousMap.ext fun t => rfl] at h
      exact h)
  have hFs : ∀ p, (F.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← F.apply_symm_apply p, hF]
  let T := Circle × Circle
  let cut : ℝ → unitInterval := fun ρ => projIcc 0 1 zero_le_one (1 - |ρ|)
  let tm : unitInterval × (T × ℝ) → unitInterval := fun q =>
    ⟨q.1 * cut q.2.2, unitInterval.mul_mem q.1.2 (cut q.2.2).2⟩
  have htm : Continuous tm :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
      (continuous_projIcc.comp (by fun_prop)))).subtype_mk _
  let H : unitInterval × (T × ℝ) ≃ₜ unitInterval × (T × ℝ) :=
    { toFun := fun q => (q.1, ((F (tm q, q.2.1)).2, q.2.2))
      invFun := fun q => (q.1, ((F.symm (tm q, q.2.1)).2, q.2.2))
      left_inv := fun q => by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        show (F.symm (tm q, (F (tm q, q.2.1)).2)).2 = _
        rw [show (tm q, (F (tm q, q.2.1)).2) = F (tm q, q.2.1) from
          Prod.ext (hF (tm q, q.2.1)).symm rfl, F.symm_apply_apply]
      right_inv := fun q => by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        show (F (tm q, (F.symm (tm q, q.2.1)).2)).2 = _
        rw [show (tm q, (F.symm (tm q, q.2.1)).2) = F.symm (tm q, q.2.1) from
          Prod.ext (hFs (tm q, q.2.1)).symm rfl, F.apply_symm_apply]
      continuous_toFun := continuous_fst.prodMk ((continuous_snd.comp (F.continuous.comp
        (htm.prodMk (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk ((continuous_snd.comp (F.symm.continuous.comp
        (htm.prodMk (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd)) }
  let K : T × ℝ ≃ₜ T × ℝ :=
    { toFun := fun x => (H (1, x)).2
      invFun := fun x => (H.symm (1, x)).2
      left_inv := fun x => by
        show (H.symm (1, (H (1, x)).2)).2 = x
        rw [show ((1 : unitInterval), (H (1, x)).2) = H (1, x) from rfl, H.symm_apply_apply]
      right_inv := fun x => by
        show (H (1, (H.symm (1, x)).2)).2 = x
        rw [show ((1 : unitInterval), (H.symm (1, x)).2) = H.symm (1, x) from rfl,
          H.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (H.continuous.comp (by fun_prop))
      continuous_invFun := continuous_snd.comp (H.symm.continuous.comp (by fun_prop)) }
  have hK : IsIsotopicToIdRel {x : T × ℝ | 1 ≤ |x.2|} K := by
    refine ⟨H, fun _ => rfl, fun x => Prod.ext rfl (Prod.ext ?_ rfl), fun x => rfl,
      fun s x hx => Prod.ext rfl (Prod.ext ?_ rfl)⟩
    · show (F (tm (0, x), x.1)).2 = x.1
      rw [show tm (0, x) = 0 from Subtype.ext (zero_mul _), hF0]
    · show (F (tm (s, x), x.1)).2 = x.1
      rw [show tm (s, x) = 0 from Subtype.ext (by
        simp [tm, cut, projIcc_of_le_left _ (show 1 - |x.2| ≤ 0 by linarith [show 1 ≤ |x.2| from hx])]),
        hF0]
  have hKsnd : ∀ x, (K x).2 = x.2 := fun _ => rfl
  have hKzero : ∀ t, K (t, 0) = (sw (θ (sw t)), 0) := fun t => by
    refine Prod.ext ?_ rfl
    show (F (tm (1, (t, 0)), t)).2 = _
    rw [show tm (1, (t, (0 : ℝ))) = 1 from Subtype.ext (by simp [tm, cut]), hF1]
    rfl
  obtain ⟨G, hG, hGj, hGout⟩ := hK.exists_extend TubeTorus.isOpenEmbedding_unpolar
    (D := univ ×ˢ Icc (-1) 1) (isCompact_univ.prod isCompact_Icc) fun x hx => by
      by_contra h
      exact hx ⟨trivial, abs_le.1 (not_le.1 h).le⟩
  have hGn : ∀ p : Circle × ℂ, ‖(G p).2‖ = ‖p.2‖ := fun p => by
    by_cases hp : p ∈ unpolar '' (univ ×ˢ Icc (-1) 1)
    · obtain ⟨x, -, rfl⟩ := hp
      rw [hGj, TubeTorus.norm_unpolar_snd, TubeTorus.norm_unpolar_snd, hKsnd]
    · rw [hGout p hp]
  have hGrim : ∀ t : Circle × Circle, G (t.2, t.1) = ((θ t).2, ((θ t).1 : ℂ)) := fun t => by
    have h := hGj (((t.2, t.1) : Circle × Circle), 0)
    rw [hKzero] at h
    simpa [unpolar, sw] using h
  -- what is left fixes the boundary
  let S : Set (Circle × ℂ) := {p | ‖p.2‖ ≤ 1}
  let u : closedBall (0 : ℂ) 1 × Circle ≃ₜ S :=
    { toFun := fun x => ⟨(x.2, x.1), mem_closedBall_zero_iff.1 x.1.2⟩
      invFun := fun p => (⟨p.1.2, mem_closedBall_zero_iff.2 p.2⟩, p.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let k : S ≃ₜ S := (u.symm.trans (η.trans u)).trans
    (G.symm.subtype fun p => show ‖p.2‖ ≤ 1 ↔ ‖(G.symm p).2‖ ≤ 1 by
      rw [← hGn (G.symm p), G.apply_symm_apply])
  have hkfix : ∀ p : S, ‖p.1.2‖ = 1 → (k p : Circle × ℂ) = p := fun p hp => by
    obtain ⟨t, ht⟩ := exists_rimPoint_eq (x := u.symm p) hp
    show G.symm ((η (u.symm p)).2, ((η (u.symm p)).1 : ℂ)) = p
    rw [← ht, hθ, G.symm_apply_eq]
    obtain rfl : p = u (rimPoint t) := by rw [ht, u.apply_symm_apply]
    exact (hGrim t).symm
  have hkfix' : ∀ p : S, ‖p.1.2‖ = 1 → (k.symm p : Circle × ℂ) = p := fun p hp => by
    rw [show k.symm p = p from k.symm_apply_eq.2 (Subtype.ext (hkfix p hp).symm)]
  have hext : ∀ e : S ≃ₜ S, (∀ p : S, ‖p.1.2‖ = 1 → (e p : Circle × ℂ) = p) →
      ∃ Φ : C(Circle × ℂ, Circle × ℂ), (∀ p : S, Φ p = e p) ∧ ∀ p, 1 ≤ ‖p.2‖ → Φ p = p :=
    fun e he => by
      have hcover : S ∪ {p | 1 ≤ ‖p.2‖} = univ :=
        eq_univ_of_forall fun p => le_total ‖p.2‖ 1
      classical
      let Φ : Circle × ℂ → Circle × ℂ := fun p => if h : p ∈ S then (e ⟨p, h⟩).1 else p
      have h2 : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ → Φ p = p := fun p hp => by
        by_cases h : p ∈ S
        · simp only [Φ, dif_pos h]
          exact he ⟨p, h⟩ (le_antisymm h hp)
        · simp only [Φ, dif_neg h]
      have h1 : ContinuousOn Φ S := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (continuous_subtype_val.comp e.continuous).congr fun p => by simp [Φ, p.2]
      refine ⟨⟨Φ, continuousOn_univ.1 (hcover ▸ h1.union_of_isClosed
        (continuousOn_id.congr h2) (isClosed_le continuous_snd.norm continuous_const)
          (isClosed_le continuous_const continuous_snd.norm))⟩, fun p => dif_pos p.2, h2⟩
  obtain ⟨Φ, hΦ, hΦout⟩ := hext k hkfix
  obtain ⟨Φ', hΦ', hΦ'out⟩ := hext k.symm hkfix'
  have hinv : ∀ (A B : C(Circle × ℂ, Circle × ℂ)) (e : S ≃ₜ S), (∀ p : S, A p = e p) →
      (∀ p, 1 ≤ ‖p.2‖ → A p = p) → (∀ p : S, B p = e.symm p) →
      (∀ p, 1 ≤ ‖p.2‖ → B p = p) → ∀ p, B (A p) = p := fun A B e hA hA' hB hB' p => by
    rcases le_total ‖p.2‖ 1 with h | h
    · rw [hA ⟨p, h⟩, hB, e.symm_apply_apply]
    · rw [hA' p h, hB' p h]
  let φ : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := Φ
      invFun := Φ'
      left_inv := hinv Φ Φ' k hΦ hΦout hΦ' hΦ'out
      right_inv := hinv Φ' Φ k.symm hΦ' hΦ'out (by simpa using hΦ) hΦout
      continuous_toFun := Φ.continuous
      continuous_invFun := Φ'.continuous }
  have hφ := SpineCalculus.isIsotopicToIdRel_solidTorus φ hΦout
  have hG' : IsIsotopicToIdRel {p : Circle × ℂ | Real.exp 1 ≤ ‖p.2‖} G := hG.mono fun p hp => by
    have hp0 : p.2 ≠ 0 := fun h => by
      have := (Real.exp_pos 1).trans_le (show Real.exp 1 ≤ ‖p.2‖ from hp)
      simp [h] at this
    by_cases hmem : p ∈ unpolar '' (univ ×ˢ Icc (-1) 1)
    · obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hmem
      refine Or.inr ⟨x, ?_, rfl⟩
      have h1 : Real.exp 1 ≤ Real.exp x.2 := TubeTorus.norm_unpolar_snd x ▸ hp
      exact le_abs.2 (Or.inl (Real.exp_le_exp.1 h1))
    · exact Or.inl hmem
  obtain ⟨g, hg, hgj, -⟩ := ((hφ.mono fun p hp => le_trans (Real.one_le_exp zero_le_one) hp).trans
    hG').exists_extend hf (D := univ ×ˢ closedBall (0 : ℂ) (Real.exp 1))
      (isCompact_univ.prod (isCompact_closedBall _ _)) fun p hp => by
        by_contra h
        exact hp ⟨trivial, mem_closedBall_zero_iff.2 (not_le.1 h).le⟩
  refine ⟨g, hg.mono (empty_subset _), fun x => ?_⟩
  rw [hgj]
  congr 1
  refine (congrArg G (hΦ (u x))).trans ?_
  show G (G.symm ((η (u.symm (u x))).2, ((η (u.symm (u x))).1 : ℂ))) = _
  rw [u.symm_apply_apply, G.apply_symm_apply]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {S S' : SeifertFibration M}

/-- **A common tube.** -/
theorem exists_isotopicTo_sameTube (V : S.FibredTube) (V' : S'.FibredTube)
    (hV : ∀ z, V.boundaryPoint z ∈ V.coreᶜ) (hV' : ∀ z, V'.boundaryPoint z ∈ V'.coreᶜ)
    (hτ : IsTube fun a : SolidTorus => V.toFun (a.2, a.1))
    (hτ' : IsTube fun a : SolidTorus => V'.toFun (a.2, a.1))
    (hcore : V'.core = V.core)
    (hslope : ∀ z (m n : ℤ), (Subgroup.zpowers
      (FundamentalGroup.map (boundaryMap V hV) z (torusClass z m n))).Normal → m * V.α = n * V.p)
    (hnormal : ∀ z, (Subgroup.zpowers (FundamentalGroup.map (boundaryMap V' hV') z
      (torusClass z V'.p V'.α))).Normal) :
    ∃ (S'' : SeifertFibration M) (V'' : S''.FibredTube), S''.IsotopicTo S' ∧
      V''.toFun = V.toFun ∧ V''.p = V.p ∧ V''.α = V.α := by
  have hcoreEq : ∀ {R : SeifertFibration M} (W : R.FibredTube),
      tubeCore (fun a : SolidTorus => W.toFun (a.2, a.1)) = W.core := fun W => Set.ext fun y =>
    ⟨fun ⟨z, hz⟩ => ⟨_, rfl, hz⟩, fun ⟨⟨x, w⟩, (hx : (x : ℂ) = 0), hy⟩ =>
      ⟨w, by rw [← hy]; exact congrArg W.toFun (Prod.ext (Subtype.ext hx.symm) rfl)⟩⟩
  have hswap : ∀ {R : SeifertFibration M} (W : R.FibredTube),
      range (fun a : SolidTorus => W.toFun (a.2, a.1)) = range W.toFun := fun W =>
    (Homeomorph.prodComm Circle (closedBall (0 : ℂ) 1)).surjective.range_comp W.toFun
  have hopen : ∀ {R : SeifertFibration M} (W : R.FibredTube),
      IsTube (fun a : SolidTorus => W.toFun (a.2, a.1)) → W.openPart = interior (range W.toFun) :=
    fun W hW => by
      rw [← hswap W, interior_range_tube hW]
      exact Set.ext fun y => ⟨fun ⟨x, hx, hy⟩ => ⟨(x.2, x.1), hx, hy⟩,
        fun ⟨x, hx, hy⟩ => ⟨(x.2, x.1), hx, hy⟩⟩
  -- one image
  obtain ⟨φ, hφ, hφrange⟩ :=
    exists_isotopy_image_range hτ' hτ (by rw [hcoreEq, hcoreEq, hcore])
  rw [hcoreEq] at hφ
  rw [hswap, hswap] at hφrange
  have hfib : ∀ x y, S'.fibres x y ↔ (S'.map φ).fibres (φ x) (φ y) := fun x y => by
    show _ ↔ S'.fibres (φ.symm (φ x)) (φ.symm (φ y))
    rw [φ.symm_apply_apply, φ.symm_apply_apply]
  set V₂ := V'.map φ hfib with hV₂
  have hτ₂ : IsTube fun a : SolidTorus => V₂.toFun (a.2, a.1) := by
    obtain ⟨f, hf, hfτ⟩ := hτ'
    exact ⟨φ ∘ f, φ.isOpenEmbedding.comp hf, fun a => congrArg φ (hfτ a)⟩
  have hrange : range V₂.toFun = range V.toFun := (V'.range_map φ hfib).trans hφrange
  let ψ := V₂.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans V.isClosedEmbedding.isEmbedding.toHomeomorph.symm)
  have hψ : ∀ x, V.toFun (ψ x) = V₂.toFun x := fun x =>
    congrArg Subtype.val (V.isClosedEmbedding.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨V₂.toFun x, hrange.subset (mem_range_self x)⟩)
  have hψ1 : ∀ x, ‖((ψ x).1 : ℂ)‖ = 1 ↔ ‖(x.1 : ℂ)‖ = 1 := fun x => by
    have h : ‖((ψ x).1 : ℂ)‖ < 1 ↔ ‖(x.1 : ℂ)‖ < 1 := by
      rw [← V.toFun_mem_openPart_iff, hψ, hopen V hτ, ← hrange, ← hopen V₂ hτ₂,
        V₂.toFun_mem_openPart_iff]
    exact ⟨fun h' => (mem_closedBall_zero_iff.1 x.1.2).antisymm
        (not_lt.1 fun hlt => (h.2 hlt).ne h'),
      fun h' => (mem_closedBall_zero_iff.1 (ψ x).1.2).antisymm
        (not_lt.1 fun hlt => (h.1 hlt).ne h')⟩
  obtain ⟨γ, U, hγ, hhom, h10, h00, h11⟩ := exists_triangular ψ hψ1
  -- one slope
  have hfix : ∀ y, y ∈ V'.coreᶜ ↔ φ y ∈ V.coreᶜ := fun y => by
    rw [← hcore, mem_compl_iff, mem_compl_iff, not_iff_not]
    refine ⟨fun h => (apply_of_isIsotopicToIdRel hφ h).symm ▸ h, fun h => ?_⟩
    rwa [φ.injective (apply_of_isIsotopicToIdRel hφ h)] at h
  let e : ↥V'.coreᶜ ≃ₜ ↥V.coreᶜ := φ.subtype hfix
  have hb : (boundaryMap V hV).comp (γ : C(Circle × Circle, Circle × Circle)) =
      (e : C(↥V'.coreᶜ, ↥V.coreᶜ)).comp (boundaryMap V' hV') :=
    ContinuousMap.ext fun t => Subtype.ext ((congrArg V.toFun (hγ t)).symm.trans (hψ _))
  have hn := (hnormal (1, 1)).map _
    (FundamentalGroup.map_homeomorph_bijective e (boundaryMap V' hV' (1, 1))).surjective
  rw [MonoidHom.map_zpowers] at hn
  have hn' : (Subgroup.zpowers (FundamentalGroup.map ((boundaryMap V hV).comp
      (γ : C(Circle × Circle, Circle × Circle))) (1, 1) (torusClass (1, 1) V'.p V'.α))).Normal := by
    rw [hb, FundamentalGroup.map_comp_apply]
    exact hn
  rw [FundamentalGroup.map_comp_apply, map_torusClass_of_homotopic hhom] at hn'
  have hXY := hslope _ _ _ hn'
  rw [h10, zero_mul, zero_add] at hXY
  set X := U.1 0 0 * V'.p + U.1 0 1 * V'.α with hX
  set Y := U.1 1 1 * (V'.α : ℤ) with hY
  have hcop : IsCoprime X Y := by
    obtain ⟨u, v, huv⟩ := V'.isCoprime
    refine ⟨U.1 0 0 * u, U.1 1 1 * (v - U.1 0 0 * U.1 0 1 * (U.1 0 0 * u) * U.1 0 0), ?_⟩
    rcases h00 with h | h <;> rcases h11 with h' | h' <;> rw [hX, hY, h, h'] <;>
      linear_combination huv
  have hα : (V.α : ℤ) ≠ 0 := Int.natCast_ne_zero.2 V.α_pos.ne'
  have hmodel : (X = V.p ∧ Y = V.α) ∨ (X = -V.p ∧ Y = -(V.α : ℤ)) := by
    have h1 : (V.α : ℤ) ∣ Y := V.isCoprime.symm.dvd_of_dvd_mul_right
      ⟨X, by linear_combination -hXY⟩
    have h2 : Y ∣ V.α := hcop.symm.dvd_of_dvd_mul_left ⟨V.p, hXY⟩
    have h3 : V.α = V'.α := by
      have := Int.natAbs_eq_of_dvd_dvd h1 h2
      rcases h11 with h | h <;> simpa [hY, h] using this
    rcases h11 with h | h
    · left
      have hY' : Y = V.α := by rw [hY, h, h3, one_mul]
      exact ⟨mul_right_cancel₀ hα (by rw [hXY, hY']; ring), hY'⟩
    · right
      have hY' : Y = -(V.α : ℤ) := by rw [hY, h, h3, neg_one_mul]
      exact ⟨mul_right_cancel₀ hα (by rw [hXY, hY']; ring), hY'⟩
  obtain ⟨L, hL, hLrim⟩ := exists_solidTorusLinear h00 h11 (U.1 0 1) (p' := V'.p)
    (q' := (V'.α : ℤ)) (p := V.p) (q := (V.α : ℤ)) hmodel
  -- the change of parametrisation made linear
  have hLrim' : ∀ t, L (rimPoint t) = rimPoint (Torus.monomialMap U.1 t) := fun t => by
    refine Prod.ext (Subtype.ext ((hLrim t.1 t.2).1.trans ?_)) ((hLrim t.1 t.2).2.trans ?_)
    · rfl
    · simp [rimPoint, Torus.monomialMap_apply, h10]
  let θ := (Torus.monomialHomeo U).symm.trans γ
  obtain ⟨f, hf, hfτ⟩ := id hτ
  obtain ⟨g, hg, hgf⟩ := exists_isIsotopicToIdRel_eq hf (L.symm.trans ψ) θ
    (fun t => by
      rw [Homeomorph.trans_apply, show L.symm (rimPoint t) =
        rimPoint ((Torus.monomialHomeo U).symm t) from L.symm_apply_eq.2 (by
          rw [hLrim', ← Torus.monomialHomeo_apply, Homeomorph.apply_symm_apply]), hγ]
      rfl)
    (by
      have h := hhom.comp (ContinuousMap.Homotopic.refl
        ((Torus.monomialHomeo U).symm : C(Circle × Circle, Circle × Circle)))
      rw [show (Torus.monomialMap U.1).comp
          ((Torus.monomialHomeo U).symm : C(Circle × Circle, Circle × Circle)) =
            ContinuousMap.id _ from
          ContinuousMap.ext fun t => (Torus.monomialHomeo U).apply_symm_apply t] at h
      exact h)
  have hg' : ∀ y, g.symm (V₂.toFun y) = V.toFun (L y) := fun y => by
    rw [g.symm_apply_eq]
    have h := hgf (L y)
    rw [← hfτ ((L y).2, (L y).1)] at h
    refine (Eq.trans h ?_).symm
    rw [← hfτ ((L.symm.trans ψ (L y)).2, (L.symm.trans ψ (L y)).1)]
    simp [hψ]
  have hfib₂ : ∀ x y, (S'.map φ).fibres x y ↔
      ((S'.map φ).map g.symm).fibres (g.symm x) (g.symm y) := fun x y => by
    show _ ↔ (S'.map φ).fibres (g.symm.symm (g.symm x)) (g.symm.symm (g.symm y))
    rw [g.symm.symm_apply_apply, g.symm.symm_apply_apply]
  set W := V₂.map g.symm hfib₂
  have hW : ∀ a, W.toFun (L.symm a) = V.toFun a := fun a =>
    (hg' _).trans (by rw [L.apply_symm_apply])
  have hWrange : range W.toFun = range V.toFun := by
    rw [← L.symm.surjective.range_comp W.toFun]
    exact congrArg range (funext hW)
  let T : ((S'.map φ).map g.symm).FibredTube :=
    { toFun := V.toFun
      p := V.p
      α := V.α
      isClosedEmbedding := V.isClosedEmbedding
      isCoprime := V.isCoprime
      α_pos := V.α_pos
      comap_fibres := by
        ext a b
        rw [Setoid.comap_rel, ← hW a, ← hW b, ← Setoid.comap_rel (f := W.toFun), W.comap_fibres]
        show fibredSolidTorus V'.p V'.α (L.symm a) (L.symm b) ↔ _
        rw [← hL, Setoid.comap_rel, L.apply_symm_apply, L.apply_symm_apply]
      mem_range_of_rel := fun x y h hx => hWrange ▸ W.mem_range_of_rel x y h (hWrange ▸ hx)
      range_mem_nhdsSet := V.range_mem_nhdsSet }
  refine ⟨_, T, ?_, rfl, rfl, rfl⟩
  exact SeifertFibration.IsotopicTo.symm (SeifertFibration.IsotopicTo.trans
      (SeifertFibration.isotopicTo_of_isotopicThrough
        (isotopicThrough_of_isIsotopicToIdRel hφ) hfib)
      (SeifertFibration.isotopicTo_of_isotopicThrough
        (isotopicThrough_of_isIsotopicToIdRel hg.symm) hfib₂))

end Manifold3.SeifertIsotopy

end
