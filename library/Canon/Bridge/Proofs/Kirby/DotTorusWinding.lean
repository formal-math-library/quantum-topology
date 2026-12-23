/-
Winding of the core of a solid torus of a dot about the round circle.
-/
import Canon.Bridge.Proofs.Kirby.DotTorus
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.LoopLinking
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Topology.CircleDegree

/-!
# The core of the solid torus of a dot

The round circle `{w = c}` is a core of the solid torus `{x ∈ S³ | ‖w x - c‖ ≤ ε}`.  A tube with
this solid torus has a core homotopic in it to the round circle run through with a degree `m ≠ 0`,
so its Gauss integral with every curve outside the solid torus is `m` times that of the round
circle.

## Main results

* `Knot.Tube.exists_homotopic_dotCircle_comp`
* `Knot.Tube.exists_linkingIntegral_eq_mul_dotCircle`
-/

open scoped Manifold ContDiff unitInterval
open Set Metric Function

noncomputable section

namespace Knot.Tube

open Kirby

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) {i : Fin n} {c : ℂ} {ε : ℝ}

include T

/-- A core of the solid torus of a dot is homotopic in it to the round circle run through with
non-zero degree. -/
theorem exists_homotopic_dotCircle_comp (hε : 0 < ε) (hc : ‖c‖ + ε < 1)
    (hT : T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c‖ ≤ ε})
    (α β : C(Circle, {x : S3 // ‖secondCoord x - c‖ ≤ ε}))
    (hα : ∀ t, (α (Circle.exp t)).1 = L i t)
    (hβ : ∀ u : Circle, ((β u).1 : EuclideanSpace ℝ (Fin 4)) = overDisc ((u : ℂ), c)) :
    ∃ u : C(Circle, Circle), Circle.degree u ≠ 0 ∧ α.Homotopic (β.comp u) := by
  set X := {x : S3 // ‖secondCoord x - c‖ ≤ ε}
  let v : X → EuclideanSpace ℝ (Fin 4) := fun x => x.1.1
  have hv : Continuous v := continuous_subtype_val.comp continuous_subtype_val
  have hw : ∀ x : X, ‖secondCoord (v x)‖ < 1 := fun x => by
    linarith [x.2, norm_sub_norm_le (secondCoord (v x)) c]
  -- the phase of the first coordinate
  let p : X → ℂ := fun x => (√(1 - ‖secondCoord (v x)‖ ^ 2))⁻¹ • firstCoord (v x)
  have hp : ∀ x : X, ‖p x‖ = 1 ∧ overDisc (p x, secondCoord (v x)) = v x := fun x => by
    obtain ⟨ζ, -, hζ⟩ := exists_overDisc_eq (p := v x) (mem_sphere_zero_iff_norm.1 x.1.2).le
    have hs : (√(1 - ‖secondCoord (v x)‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (by nlinarith [hw x, norm_nonneg (secondCoord (v x))])).ne'
    have e : p x = ζ := by
      have h := congrArg firstCoord hζ
      rw [firstCoord_overDisc] at h
      simp only [p, Complex.real_smul, ← h, Complex.ofReal_inv, inv_mul_cancel_left₀ hs]
    rw [e]
    refine ⟨?_, hζ⟩
    exact (norm_overDisc_eq_one_iff (q := (ζ, _)) (hw x)).1
      ((congrArg norm hζ).trans (mem_sphere_zero_iff_norm.1 x.1.2))
  have hpc : Continuous p := by
    have h4 : ∀ k : Fin 4, Continuous fun x : X => v x k :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hv
    refine Continuous.smul (Continuous.inv₀ ?_ fun x => (Real.sqrt_pos.2 ?_).ne')
      (Complex.equivRealProdCLM.symm.continuous.comp ((h4 0).prodMk (h4 1)))
    · exact (continuous_const.sub ((continuous_secondCoord.comp hv).norm.pow 2)).sqrt
    · nlinarith [hw x, norm_nonneg (secondCoord (v x))]
  let P : C(X, Circle) :=
    ⟨fun x => ⟨p x, mem_sphere_zero_iff_norm.2 (hp x).1⟩, hpc.subtype_mk _⟩
  have hPβ : P.comp β = ContinuousMap.id Circle := by
    refine ContinuousMap.ext fun u => Circle.ext ?_
    have h : v (β u) = overDisc ((u : ℂ), c) := hβ u
    have h2 : secondCoord (v (β u)) = c := by rw [h, secondCoord_overDisc]
    have e := (hp (β u)).2
    rw [h2] at e
    exact congrArg Prod.fst (overDisc_injOn (q := (p (β u), c))
      (by linarith [norm_nonneg c]) (e.trans h))
  -- the torus contracts onto the round circle
  have h1 : (β.comp P).Homotopic (ContinuousMap.id X) := by
    set q : I × X → ℂ := fun r => c + (r.1 : ℝ) • (secondCoord (v r.2) - c) with hq
    have hqd : ∀ r, ‖q r - c‖ ≤ ε := fun r => by
      simp only [hq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg r.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) r.1.2.2).trans r.2.2
    have hq1 : ∀ r, ‖q r‖ < 1 := fun r => by
      linarith [hqd r, norm_sub_norm_le (q r) c]
    have hF : Continuous fun r : I × X => overDisc ((P r.2 : ℂ), q r) :=
      continuous_overDisc.comp ((hpc.comp continuous_snd).prodMk (continuous_const.add
        ((continuous_subtype_val.comp continuous_fst).smul
          (((continuous_secondCoord.comp hv).comp continuous_snd).sub continuous_const))))
    have hqX : ∀ r : I × X, ‖secondCoord (overDisc ((P r.2 : ℂ), q r)) - c‖ ≤ ε := fun r => by
      rw [secondCoord_overDisc]
      exact hqd r
    refine ⟨{
      toFun := fun r => ⟨⟨overDisc ((P r.2 : ℂ), q r),
        mem_sphere_zero_iff_norm.2 (norm_overDisc_circle _ (hq1 r).le)⟩,
          hqX r⟩
      continuous_toFun := (hF.subtype_mk _).subtype_mk _
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · refine Subtype.ext (Subtype.ext ?_)
      simp [hq, hβ]
    · refine Subtype.ext (Subtype.ext ?_)
      change overDisc (p x, c + ((1 : I) : ℝ) • (secondCoord (v x) - c)) = v x
      simpa using (hp x).2
  -- the torus contracts onto the core of the tube
  let f : Circle × closedBall (0 : ℂ) 1 → X := fun r =>
    ⟨T.circleTube i (r.1, r.2),
      hT.subset ⟨(Complex.arg (r.1 : ℂ), (r.2 : ℂ)), ⟨trivial, r.2.2⟩, rfl⟩⟩
  have hfb : Bijective f := by
    refine ⟨fun r r' h => ?_, fun x => ?_⟩
    · have h' := T.injective_circleTube i (congrArg Subtype.val h)
      exact Prod.ext (Prod.ext_iff.1 h').1 (Subtype.ext (Prod.ext_iff.1 h').2)
    · obtain ⟨⟨t, b⟩, ⟨-, hb⟩, e⟩ := hT.superset x.2
      exact ⟨(Circle.exp t, ⟨b, hb⟩), Subtype.ext ((T.circleTube_exp i t b).trans e)⟩
  have hfc : Continuous f :=
    ((T.isLocalDiffeomorph_circleTube i).contMDiff.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let e : Circle × closedBall (0 : ℂ) 1 ≃ₜ X :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
  let τ : C(X, Circle) := ⟨fun x => (e.symm x).1, continuous_fst.comp e.symm.continuous⟩
  have h2 : (ContinuousMap.id X).Homotopic (α.comp τ) := by
    have hb : ∀ r : I × X, ((1 - (r.1 : ℝ)) • ((e.symm r.2).2 : ℂ)) ∈ closedBall (0 : ℂ) 1 :=
      fun r => mem_closedBall_zero_iff.2 <| by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [r.1.2.2])]
        exact mul_le_one₀ (by linarith [r.1.2.1]) (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (e.symm r.2).2.2)
    refine ⟨{
      toFun := fun r => e ((e.symm r.2).1, ⟨_, hb r⟩)
      continuous_toFun := e.continuous.comp ((continuous_fst.comp (e.symm.continuous.comp
        continuous_snd)).prodMk ((Continuous.smul (continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)) (continuous_subtype_val.comp
            (continuous_snd.comp (e.symm.continuous.comp continuous_snd)))).subtype_mk _))
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · simp
    · refine Subtype.ext ?_
      change T.circleTube i ((e.symm x).1, _) = (α (e.symm x).1).1
      obtain ⟨t, ht⟩ := Circle.exp_surjective (e.symm x).1
      rw [← ht, hα, T.circleTube_exp]
      simp [T.core]
  refine ⟨P.comp α, fun h0 => ?_, ?_⟩
  · have h := Circle.degree_eq_of_homotopic
      (((ContinuousMap.Homotopic.refl P).comp h2).comp (ContinuousMap.Homotopic.refl β))
    rw [show (P.comp (α.comp τ)).comp β = (P.comp α).comp (τ.comp β) from rfl,
      Circle.degree_comp, h0, zero_mul, ContinuousMap.comp_id, hPβ, Circle.degree_id] at h
    exact one_ne_zero h
  · simpa using (h1.comp (ContinuousMap.Homotopic.refl α)).symm

/-- The Gauss integrals with curves outside the solid torus of a dot of a core and of the round
circle differ by a non-zero integral factor. -/
theorem exists_linkingIntegral_eq_mul_dotCircle (hε : 0 < ε) (hc : ‖c‖ + ε < 1)
    (hT : T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c‖ ≤ ε})
    {k k' : ℝ → EuclideanSpace ℝ (Fin 3)} (hk : ContDiff ℝ 1 k) (hk' : ContDiff ℝ 1 k')
    (hkL : ∀ t, stereoInv (k t) = L i t)
    (hk'c : ∀ t, (stereoInv (k' t) : EuclideanSpace ℝ (Fin 4)) =
      overDisc ((Circle.exp t : ℂ), c)) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ K : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 1 K →
      Periodic K (2 * Real.pi) → (∀ s, ε < ‖secondCoord (stereoInv (K s)) - c‖) →
      linkingIntegral K k = m * linkingIntegral K k' := by
  set X := {x : S3 // ‖secondCoord x - c‖ ≤ ε}
  have hβX : ∀ u : Circle, ‖secondCoord (overDisc ((u : ℂ), c)) - c‖ ≤ ε := fun u => by
    simp [secondCoord_overDisc, hε.le]
  let α : C(Circle, X) := ⟨fun u => ⟨T.circleTube i (u, 0),
    hT.subset ⟨(Complex.arg (u : ℂ), 0), ⟨trivial, by simp⟩, rfl⟩⟩,
    ((T.isLocalDiffeomorph_circleTube i).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let β : C(Circle, X) := ⟨fun u => ⟨⟨overDisc ((u : ℂ), c),
    mem_sphere_zero_iff_norm.2 (norm_overDisc_circle u (by linarith [norm_nonneg c]))⟩,
    hβX u⟩,
    ((continuous_overDisc.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk
      _).subtype_mk _⟩
  have hα : ∀ t, (α (Circle.exp t)).1 = L i t := fun t =>
    (T.circleTube_exp i t 0).trans (T.core i t)
  obtain ⟨u, hu, hαβ⟩ := T.exists_homotopic_dotCircle_comp hε hc hT α β hα fun _ => rfl
  refine ⟨Circle.degree u, hu, fun K hK hp hd => ?_⟩
  have hne : ∀ x : X, x.1 ≠ spherePole := fun x e => by
    have h : ‖secondCoord (spherePole : EuclideanSpace ℝ (Fin 4)) - c‖ ≤ ε := e ▸ x.2
    have h1 : ‖secondCoord (spherePole : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      simp [secondCoord, spherePole, Complex.norm_def, Complex.normSq_apply]
    linarith [norm_sub_norm_le (secondCoord (spherePole : EuclideanSpace ℝ (Fin 4))) c]
  have hj : ∀ x : X, stereoProj (x.1 : EuclideanSpace ℝ (Fin 4)) ∈ (range K)ᶜ := by
    rintro x ⟨s, hs⟩
    have := hd s
    rw [hs, stereoInv_stereoProj_of_ne_spherePole (hne x)] at this
    exact this.not_ge x.2
  let j : C(X, ↥(range K)ᶜ) := ⟨fun x => ⟨_, hj x⟩,
    ((continuousOn_iff_continuous_domRestrict.1 contMDiffOn_stereoProj_coe.continuousOn).comp
      (continuous_subtype_val.subtype_mk hne)).subtype_mk _⟩
  have hlk : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (l : C(Circle, X)), ContDiff ℝ 1 γ →
      (∀ t, (l (Circle.exp t)).1 = stereoInv (γ t)) →
      linkingIntegral K γ = loopLinking hK hp (j.comp l) * (4 * Real.pi) := fun γ l hγ hl => by
    have e : ∀ t, ((j.comp l) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = γ t := fun t => by
      change stereoProj ((l (Circle.exp t)).1 : EuclideanSpace ℝ (Fin 4)) = γ t
      rw [hl, stereoProj_stereoInv]
    exact (loopLinking_mul_eq_linkingIntegral hK hp hγ
      (fun s t est => ((j.comp l) (Circle.exp t)).2 ⟨s, est.trans (e t).symm⟩) _
      fun s => e _).symm
  rw [hlk k α hk fun t => (hα t).trans (hkL t).symm,
    hlk k' β hk' fun t => Subtype.ext (hk'c t).symm,
    loopLinking_eq_of_homotopic hK hp ((ContinuousMap.Homotopic.refl j).comp hαβ),
    ← ContinuousMap.comp_assoc, loopLinking_comp]
  push_cast
  ring

end Knot.Tube

end
