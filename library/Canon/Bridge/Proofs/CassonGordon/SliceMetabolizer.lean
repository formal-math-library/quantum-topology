/-
The metabolizer of a slice knot on which the signature invariants vanish.
-/
import Canon.Bridge.Proofs.CassonGordon.SliceMetabolizer.KernelPerp
import Canon.Bridge.Proofs.CassonGordon.SliceVanishing
import Canon.Bridge.Proofs.CassonGordon.ZeroSurgeryExists
import Canon.Bridge.Proofs.Manifold.FundamentalCycleHalfSpace
import Canon.Lemmas.CassonGordon.RationalSphere.Basic
import Canon.Lemmas.CassonGordon.SliceExterior.BoundarySurgery
import Canon.Lemmas.CassonGordon.SliceExterior.CutFunctionExists
import Canon.Lemmas.CassonGordon.SliceExterior.ExteriorRegular
import Canon.Lemmas.CassonGordon.SliceExterior.RootBallHomology
import Canon.Lemmas.CassonGordon.SliceExterior.RootEmbedding
import Canon.Lemmas.CassonGordon.SliceExterior.RootManifold
import Canon.Lemmas.Manifold.FundamentalCycleMaps

/-!
# The metabolizer of a slice knot

A slice knot has a disc cut out by a function.  The roots of that function over the ball form a
compact oriented manifold bounded by the cyclic branched cover, in which the 2-cycles are torsion,
so the classes of the cover that die in it form a metabolizer.  The roots over the exterior of the
disc are bounded by the zero surgery and a character killing the metabolizer kills what dies
there, so its signature invariants vanish.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.exists_isMetabolizer_of_isSlice`.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology Metric Set Function
open SingularHomology (integralH1)
open Knot.CassonGordon
open Knot.IsZeroSurgeryOfLift (chainClass)

noncomputable section

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

namespace IsSmoothCyclicBranchedCover

/-- A root of the phase of a cut out knot takes degree one on some class of the complement of the
lift. -/
private theorem exists_degree_root_eq_one [NeZero n] (hc : IsSmoothCyclicBranchedCover n K o p)
    (C : CutOut K) (A : C(↥((p ⁻¹' K.carrier)ᶜ), Circle))
    (hA : ∀ x, A x ^ n = C.u (hc.coverMap x)) :
    ∃ c : integralH1 ↥((p ⁻¹' K.carrier)ᶜ),
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map A c) = 1 := by
  have := hc.pathConnectedSpace_preimage_compl
  let x : ↥(p ⁻¹' K.carrierᶜ) := Classical.arbitrary ↥((p ⁻¹' K.carrier)ᶜ)
  obtain ⟨g₁, hg₁⟩ := K.exists_isMeridian_at 0 (hc.coverMap x)
  have hw : C.windingHom (hc.coverMap x) g₁ = Multiplicative.ofAdd 1 := C.winding _ g₁ hg₁
  obtain ⟨g, hg⟩ := (hc.1.range_map x).ge
    ((C.mem_kerModPow_iff (n := n) (hc.coverMap x) (g₁ ^ n)).2 ⟨1, by
      rw [map_pow, hw, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]⟩)
  induction g using Quotient.inductionOn with | h Γ =>
  let Γ' : Path (show ↥((p ⁻¹' K.carrier)ᶜ) from x) x := Γ
  refine ⟨chainClass (Finsupp.single (SingularSimplex.ofPath Γ') 1), ?_⟩
  rw [circleHomologyOneEquiv_map_chainClass_ofPath]
  let u : C(↥K.carrierᶜ, Circle) := C.u
  have hu : phaseCochain u (SingularSimplex.ofPath (Γ'.map hc.coverMap.continuous)) = n := by
    rw [← circleHomologyOneEquiv_map_chainClass_ofPath, chainClass_ofPath, ← loopClass_path_map]
    refine (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) _ _).trans ?_
    have h := congrArg (fun a => (C.windingHom (hc.coverMap x) a).toAdd) hg
    simp only [map_pow, hw, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at h
    exact h
  have h := phaseCochain_map_eq_mul (u := u) (r := hc.coverMap) (v := A) hA Γ'
  rw [hu] at h
  exact (mul_right_eq_self₀.1 h.symm).resolve_right (Nat.cast_ne_zero.2 (NeZero.ne n))

/-- **A character killing the classes that die in the branched cover of the ball has vanishing
signature invariants.** -/
private theorem signature_eq_zero_of_cutFunction {m : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m)
    [NeZero n] (hc : IsSmoothCyclicBranchedCover n K o p) {E : ConicalTube K}
    (G : E.CutFunction) {j : C(M, G.rootBall n)} (hjp : ∀ x, (j x).1.1 = p x) (hji : Injective j)
    (χ : integralH1 M →+ ZMod m) (hχ : ∀ x, integralH1.map j x = 0 → χ x = 0) (ζ₀ : Circle)
    (σ : ℚ) (hσ : IsCassonGordonSignature K o p χ ζ₀ σ) : σ = 0 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨N, _, _, _, oN, f, μ, hN⟩ := hc.exists_isLiftMeridian
  obtain ⟨H, hH⟩ := G.exists_homeomorph_zeroSurgery hn0 hc j hjp hji hN
  -- the roots over the exterior
  have hG : Continuous G.toFun := G.contDiff.continuous
  have hG0 : ∀ y ∈ G.exterior, G.toFun y ≠ 0 := fun y => G.apply_ne_zero_of_mem_exterior
  obtain ⟨_, _, _, _, _, -, oW, i, hi, -, -, -, -, hir, -⟩ :=
    G.exists_boundedManifold_rootExterior n
  have : CompactSpace G.exterior := isCompact_iff_compactSpace.1 G.isCompact_exterior
  have := G.pathConnectedSpace_exterior
  let g : C(N, G.rootExterior n) :=
    ContinuousMap.comp ⟨inclusion (G.rootExteriorBoundary_subset n), continuous_inclusion _⟩
      (H : C(N, G.rootExteriorBoundary n))
  have hgi : Injective g :=
    (inclusion_injective (G.rootExteriorBoundary_subset n)).comp H.injective
  have hgr : range g = (𝓡∂ 4).boundary (G.rootExterior n) := by
    rw [← hir, show ⇑g = i ∘ H from funext fun x => Subtype.ext (hi (H x)).symm,
      H.surjective.range_comp]
  -- the complement of the lift in the roots off the disc
  let J : C(↥((p ⁻¹' K.carrier)ᶜ), G.rootPunctured n) :=
    ⟨fun x => ⟨(j x.1).1, (j x.1).2, fun h => x.2 ((G.sphereFun_eq_zero_iff (p x.1)).1 (by
        rw [ConicalTube.CutFunction.sphereFun, ← hjp, ← (j x.1).2.2, h, zero_pow hn0]))⟩,
      (continuous_subtype_val.comp (j.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hJ := hH J fun x => rfl
  -- the phase of the root off the disc
  let θ : C(G.rootPunctured n, Circle) :=
    ⟨fun q => ⟨q.1.2 / (‖q.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [q.2.2])⟩,
      ((continuous_snd.comp continuous_subtype_val).div₀ (Complex.continuous_ofReal.comp
        (continuous_snd.comp continuous_subtype_val).norm) fun q => by simp [q.2.2]).subtype_mk _⟩
  obtain ⟨C, hC⟩ := G.exists_cutOut
  obtain ⟨c₀, hc₀⟩ := hc.exists_degree_root_eq_one C (θ.comp J) fun x => Subtype.ext (by
    refine Eq.trans ?_ (C.phase _).symm
    rw [hC]
    show ((j x.1).1.2 / (‖(j x.1).1.2‖ : ℂ)) ^ n =
      G.toFun (p x.1) / (‖G.toFun (p x.1)‖ : ℂ)
    rw [div_pow, ← Complex.ofReal_pow, ← norm_pow, (j x.1).2.2, hjp])
  let v : C(G.rootExterior n, Circle) := G.rootExteriorPhase n
  have hvg : integralH1.map (v.comp g) (integralH1.map f c₀) = integralH1.map (θ.comp J) c₀ := by
    rw [← integralH1.map_comp_apply, ← integralH1.map_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl θ).comp hJ)]
    rfl
  -- the meridian has degree one or minus one
  let d : integralH1 N →+ ℤ :=
    (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toLinearMap.toAddMonoidHom.comp
      (integralH1.map (v.comp g)).toAddMonoidHom
  obtain ⟨Φ, hΦμ, -, -⟩ := hc.exists_addEquiv_zeroSurgery_degree hN
  have : Finite (integralH1 M) := (hc.isRationalHomologySphere hn).2.2.2.2.2
  have htors : d (Φ.symm ((Φ (integralH1.map f c₀)).1, 0)) = 0 := by
    obtain ⟨k, hk, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1
      (isOfFinAddOrder_of_finite (Φ (integralH1.map f c₀)).1)
    have h : k • d (Φ.symm ((Φ (integralH1.map f c₀)).1, 0)) = 0 := by
      rw [← map_nsmul, ← map_nsmul, Prod.smul_mk, hk0, nsmul_zero]
      exact (congrArg d (map_zero Φ.symm)).trans (map_zero d)
    exact (smul_eq_zero.1 h).resolve_left hk.ne'
  have hunit : d μ = 1 ∨ d μ = -1 := by
    refine Int.eq_one_or_neg_one_of_mul_eq_one (v := (Φ (integralH1.map f c₀)).2) ?_
    have hsplit : integralH1.map f c₀ =
        Φ.symm ((Φ (integralH1.map f c₀)).1, 0) + (Φ (integralH1.map f c₀)).2 • μ :=
      Φ.injective (by
        rw [map_add, map_zsmul, Φ.apply_symm_apply, hΦμ]
        exact Prod.ext (by rw [Prod.fst_add, Prod.smul_fst, zsmul_zero, add_zero]) (by simp))
    have h1 : d (integralH1.map f c₀) = 1 := (congrArg _ hvg).trans hc₀
    rw [hsplit, map_add, map_zsmul, htors, zero_add, smul_eq_mul] at h1
    rw [mul_comm]
    exact h1
  obtain ⟨d₀, hμ⟩ : ∃ d₀ : integralH1 Circle ≃+ ℤ, d₀ (integralH1.map (v.comp g) μ) = 1 := by
    let e := (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toAddEquiv
    rcases hunit with h | h
    · exact ⟨e, h⟩
    · exact ⟨e.trans (AddEquiv.neg ℤ), neg_eq_iff_eq_neg.2 h⟩
  refine hc.signature_eq_zero_of_rootCover hn hm hN G.convexModel_exterior
    (u := domainPhase hG hG0) G.bijective_map_domainPhase
    (fun k => G.subsingleton_homology_exterior) oW
    (q := domainProj _ _ n) (v := v) (rootPhase_pow hG hG0)
    (bijective_domainProj_rootPhase hG hG0) g hgi hgr d₀ hμ χ (fun x hx => hχ _ ?_) ζ₀ σ hσ
  -- classes dying over the exterior die in the ball
  let toBall : C(G.rootPunctured n, G.rootBall n) :=
    ⟨inclusion fun _ h => h.1, continuous_inclusion _⟩
  have h0 := congrArg (integralH1.map (toBall.comp (G.rootExteriorIncl n hn0))) hx
  rw [map_zero, ← integralH1.map_comp_apply] at h0
  rw [← integralH1.map_comp_apply, ← h0]
  exact LinearMap.congr_fun (integralH1.map_eq_of_homotopic
    (show ((toBall.comp (G.rootExteriorIncl n hn0)).comp (g.comp f)).Homotopic _ from
      (ContinuousMap.Homotopic.refl toBall).comp hJ)).symm x

/-- The classes that die in the branched cover of the ball form a metabolizer, if it is
path connected with torsion 2-cycles. -/
private theorem isMetabolizer_ker_of_cutFunction [NeZero n] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [Finite (integralH1 M)] {E : ConicalTube K} (G : E.CutFunction)
    [PathConnectedSpace (G.rootBall n)] {j : C(M, G.rootBall n)} (hji : Injective j)
    (hjr : range j = {q | ‖q.1.1‖ = 1})
    (htor : ∀ z : singularChain (G.rootBall n) 2, singularChainBoundary _ 2 z = 0 →
      ∃ (k : ℤ) (B : singularChain (G.rootBall n) 3),
        k ≠ 0 ∧ singularChainBoundary _ 3 B = k • z)
    {l : AddCommGroup.torsion (integralH1 M) →+
      AddCommGroup.torsion (integralH1 M) →+ AddCircle (1 : ℚ)}
    (hl : Manifold3.IsLinkingPairing o l) :
    AddMonoidHom.IsMetabolizer l (AddMonoidHom.ker ((integralH1.map j).toAddMonoidHom.comp
      (AddCommGroup.torsion (integralH1 M)).subtype)) := by
  obtain ⟨_, _, _, _, _, -, oX, i, hi, -, -, -, -, hir, -⟩ := G.exists_boundedManifold_rootBall n
  have hb : range j = (𝓡∂ 4).boundary (G.rootBall n) := by
    rw [← hir, hjr]
    ext q
    refine ⟨fun h => ⟨⟨q.1, h, q.2.2⟩, Subtype.ext (hi _)⟩, ?_⟩
    rintro ⟨s, rfl⟩
    show ‖(i s).1.1‖ = 1
    rw [hi]
    exact s.2.1
  obtain ⟨o', z, zM, b, hz, hzM, hb4, hdz⟩ :=
    Manifold.exists_isFundamentalCycle_boundary_eq_push_add oX o hji hb
  exact Manifold3.isMetabolizer_ker_of_boundary o hl
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
    (j.continuous.isClosedEmbedding hji).isEmbedding
    (hb.trans Canon.manifoldBoundary_eq_boundary.symm)
    ((hz.add_of_mem_boundary (neg_mem hb4)).isLocalGenerator_otherChainEquiv ℤ) hzM
    (by rw [map_add, map_neg, hdz, add_neg_cancel_right]) htor

/-- **A slice knot has a metabolizer on which the signature invariants of characters of prime
power order vanish.**

Route: the classes of the cover that die in the branched cover of the ball along a slice disc. -/
theorem exists_isMetabolizer_of_isSlice (hn : IsPrimePow n)
    (hc : IsSmoothCyclicBranchedCover n K o p) (hK : IsSlice K)
    {l : AddCommGroup.torsion (integralH1 M) →+
      AddCommGroup.torsion (integralH1 M) →+ AddCircle (1 : ℚ)}
    (hl : Manifold3.IsLinkingPairing o l) :
    ∃ L, AddMonoidHom.IsMetabolizer l L ∧ ∀ m : ℕ, IsPrimePow m → ∀ χ : integralH1 M →+ ZMod m,
      (∀ x ∈ L, χ x.1 = 0) →
        ∀ (ζ₀ : Circle) (σ : ℚ), IsCassonGordonSignature K o p χ ζ₀ σ → σ = 0 := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have := hc.1.compactSpace
  have := hc.1.t2Space
  have := hc.connectedSpace
  have : Finite (integralH1 M) := (hc.isRationalHomologySphere hn).2.2.2.2.2
  obtain ⟨E⟩ := hK.nonempty_conicalTube
  obtain ⟨G⟩ := E.nonempty_cutFunction
  obtain ⟨j, hjp, hji, hjr⟩ := G.exists_embedding_rootBall hc
  have := G.pathConnectedSpace_rootBall (n := n)
  obtain ⟨q, e, hq, -, hnq⟩ := (isPrimePow_nat_iff n).1 hn
  refine ⟨_, isMetabolizer_ker_of_cutFunction G hji hjr
    (fun z hz => G.exists_zsmul_eq_boundary_rootBall hq hnq.symm hz) hl,
    fun m hm χ hχ ζ₀ σ hσ => hc.signature_eq_zero_of_cutFunction hn hm G hjp hji χ
      (fun x hx => hχ ⟨x, isOfFinAddOrder_of_finite x⟩ hx) ζ₀ σ hσ⟩

end IsSmoothCyclicBranchedCover

end Knot
