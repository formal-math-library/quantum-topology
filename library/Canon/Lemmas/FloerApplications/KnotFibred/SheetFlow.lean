/-
A flow that turns a circle map at unit speed near a level and rotates a tube about its core.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The flow of a sheet

Let a map of a closed three-manifold to the plane have modulus one on an open set and be the
direction of the meridian disc where this set meets a tube.  Around a compact part of its level
over `1` on which it is regular, the manifold has a smooth flow that turns the map at unit speed
and that rotates a smaller tube rigidly about the core.

## Main results

* `FarFloer.FibredDetection.exists_rotationField`
* `FarFloer.FibredDetection.exists_sheetFlow`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Filter Bundle Function

noncomputable section

namespace FarFloer.FibredDetection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {σ : Circle × ℂ → M}

/-- The field of the rotations of the meridian discs of a tube is smooth on the tube. -/
theorem exists_rotationField (hσe : Topology.IsOpenEmbedding σ)
    (hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ) :
    ∃ rot : ∀ x : M, TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, rot x⟩ : TangentBundle (𝓡 3) M))
        (range σ) ∧
      ∀ p : Circle × ℂ, rot (σ p) =
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ p
          ((0 : EuclideanSpace ℝ (Fin 1)), Complex.I * p.2) := by
  classical
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  let inv : M → Circle × ℂ := Function.invFun σ
  have hinv : ∀ p, inv (σ p) = p := Function.leftInverse_invFun hσe.injective
  let X : Circle × ℂ → TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) := fun p =>
    (equivTangentBundleProd (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ).symm
      ((⟨p.1, 0⟩ : TangentBundle (𝓡 1) Circle),
        (⟨p.2, Complex.I * p.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))
  have hX : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)).tangent ∞ X := by
    refine contMDiff_equivTangentBundleProd_symm.comp (ContMDiff.prodMk ?_ ?_)
    · exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type _)).comp
        contMDiff_fst
    · have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
          (fun w : ℂ => ((w, Complex.I * w) : ModelProd ℂ ℂ)) :=
        contMDiff_id.prodMk (contDiff_const.mul contDiff_id).contMDiff
      rw [chartedSpaceSelf_prod] at h
      exact ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (𝕜 := ℝ) (E := ℂ) (H := ℂ)
        (I := 𝓘(ℝ, ℂ))).comp h).comp contMDiff_snd
  let T : M → TangentBundle (𝓡 3) M := fun x =>
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (X (inv x))
  have hTproj : ∀ p, (T (σ p)).proj = σ p := fun p => by
    show σ (inv (σ p)) = σ p
    rw [hinv]
  let rot : ∀ x : M, TangentSpace (𝓡 3) x := fun x => (T x).2
  refine ⟨rot, ?_, fun p => ?_⟩
  · rintro _ ⟨p, rfl⟩
    have hT : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ T (σ p) := by
      have hi : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ inv (σ p) := by
        refine IsLocalDiffeomorphAt.contMDiffAt_comp_iff (hσd p) |>.1 ?_
        exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall hinv)
      exact ((ContMDiff.contMDiff_tangentMap (fun x => (hσd x).contMDiffAt) (m := ∞)
        le_rfl).comp hX).contMDiffAt.comp _ hi
    refine (hT.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hσe.isOpen_range.mem_nhds (mem_range_self p)] with x hx
    obtain ⟨q, rfl⟩ := hx
    exact TotalSpace.ext (hTproj q).symm HEq.rfl
  · show (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (X (inv (σ p)))).2 = _
    rw [hinv]
    rfl

variable [T2Space M] [CompactSpace M]

/-- **The flow of a sheet.**  A map to the plane of modulus one on an open set `Ω`, regular on the
part of its level over `1` in a compact subset `W` of `Ω` and equal to the direction of the disc
where `Ω` meets the tube of radius two, is turned at unit speed near that part by a smooth flow
that rotates the tube of radius `3 / 2` about its core. -/
theorem exists_sheetFlow (hσe : Topology.IsOpenEmbedding σ)
    (hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ) {φ : M → ℂ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {Ω W : Set M} (hΩ : IsOpen Ω)
    (hnorm : ∀ x ∈ Ω, ‖φ x‖ = 1) (hW : IsCompact W) (hWΩ : W ⊆ Ω)
    (hreg : ∀ x ∈ W, φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0)
    (htube : ∀ z w, ‖w‖ < 2 → σ (z, w) ∈ Ω → φ (σ (z, w)) = w / (‖w‖ : ℂ)) :
    ∃ (Θ : ℝ → M → M) (ε : ℝ), 0 < ε ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ (t : ℝ) z w, ‖w‖ ≤ 3 / 2 →
        Θ t (σ (z, w)) = σ (z, Complex.exp (t * Complex.I) * w)) ∧
      ∀ x ∈ W, ‖φ x - 1‖ ≤ ε → ∀ t : ℝ, |t| ≤ ε →
        φ (Θ t x) = Complex.exp (t * Complex.I) * φ x := by
  classical
  obtain ⟨rot, hrot, hrotσ⟩ := exists_rotationField hσe hσd
  let sp : ∀ x : M, TangentSpace (𝓡 3) x → ℝ := fun x v =>
    (conj (φ x) * mvfderiv (𝓡 3) φ x v).im
  have hsp_smul : ∀ x (c : ℝ) v, sp x (c • v) = c * sp x v := fun x c v => by
    simp only [sp, map_smul, Complex.real_smul]
    rw [mul_left_comm, Complex.im_ofReal_mul]
  have hsp_add : ∀ x v w, sp x (v + w) = sp x v + sp x w := fun x v w => by
    simp only [sp, map_add, mul_add, Complex.add_im]
  -- turning the disc turns the map at unit speed
  have hcurve : ∀ z (w : ℂ) (t : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => σ (z, Complex.exp (s * Complex.I) * w)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (rot (σ (z, Complex.exp (t * Complex.I) * w)))) := by
    intro z w t
    set q := Complex.exp (t * Complex.I) * w with hq
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * w) (Complex.I * q) t := by
      refine ((((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp.mul_const w).congr_deriv ?_
      simp [hq]
      ring
    have h : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (fun s : ℝ => (z, Complex.exp (s * Complex.I) * w)) t
        (ContinuousLinearMap.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Complex.I * q))) :=
      HasMFDerivAt.prodMk (hasMFDerivAt_const z t) h2.hasFDerivAt.hasMFDerivAt
    refine ((((hσd (z, q)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).comp t
      h).congr_mfderiv (ContinuousLinearMap.ext fun a => ?_)
    have e := hrotσ (z, q)
    show mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (z, q)
      ((0 : EuclideanSpace ℝ (Fin 1)), (show ℝ from a) • (Complex.I * q)) =
        (show ℝ from a) • rot (σ (z, q))
    rw [e]
    refine Eq.trans ?_ (map_smul (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (z, q))
      (show ℝ from a) ((0 : EuclideanSpace ℝ (Fin 1)), Complex.I * q))
    congr 1
    exact Prod.ext (smul_zero _).symm rfl
  have hsp_rot : ∀ z w, ‖w‖ < 2 → σ (z, w) ∈ Ω → sp (σ (z, w)) (rot (σ (z, w))) = 1 := by
    intro z w hw hΩw
    have h0 : σ (z, Complex.exp ((0 : ℝ) * Complex.I) * w) = σ (z, w) := by simp
    have hc := hcurve z w 0
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (φ ∘ fun s : ℝ => σ (z, Complex.exp (s * Complex.I) * w)) 0 _ :=
      ((hφ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hc
    have hev : (φ ∘ fun s : ℝ => σ (z, Complex.exp (s * Complex.I) * w)) =ᶠ[𝓝 0]
        fun s : ℝ => Complex.exp (s * Complex.I) * φ (σ (z, w)) := by
      have hcc : ContinuousAt (fun s : ℝ => σ (z, Complex.exp (s * Complex.I) * w)) 0 :=
        hc.continuousAt
      filter_upwards [hcc.preimage_mem_nhds (hΩ.mem_nhds (h0 ▸ hΩw))] with s hs
      have hn : ‖Complex.exp (s * Complex.I) * w‖ = ‖w‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [Function.comp_apply, htube _ _ (hn ▸ hw) hs, htube z w hw hΩw, hn, mul_div_assoc]
    have hd' : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * φ (σ (z, w)))
        (Complex.I * φ (σ (z, w))) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.mul_const
        _).congr_deriv ?_
      simp
    show (conj (φ _) * _).im = 1
    have e' : mvfderiv (𝓡 3) φ (σ (z, w)) (rot (σ (z, w))) = Complex.I * φ (σ (z, w)) := by
      have h1 := hd'.hasFDerivAt
      have h2 := hasMFDerivAt_unique (hd.congr_of_eventuallyEq hev.symm) h1.hasMFDerivAt
      have h3 := congrArg (fun A => A (1 : ℝ)) h2
      rw [show mvfderiv (𝓡 3) φ (σ (z, w)) (rot (σ (z, w))) =
        mvfderiv (𝓡 3) φ (σ (z, Complex.exp ((0 : ℝ) * Complex.I) * w))
          ((1 : ℝ) • rot (σ (z, Complex.exp ((0 : ℝ) * Complex.I) * w))) by rw [h0, one_smul]]
      refine h3.trans ?_
      show (1 : ℝ) • (Complex.I * φ (σ (z, w))) = _
      rw [one_smul]
    rw [e', mul_left_comm, Complex.conj_mul', hnorm _ hΩw]
    simp
  -- the set near which the map can be turned
  let R : Set M := {x | ∃ U ∈ 𝓝 x, ∃ s : ∀ y : M, TangentSpace (𝓡 3) y,
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle (𝓡 3) M)) U ∧
    ∀ y ∈ U, sp y (s y) = 1}
  have hRo : IsOpen R := isOpen_iff_mem_nhds.2 fun x ⟨U, hU, s, hs, hs1⟩ => by
    obtain ⟨U', hU'U, hU', hxU'⟩ := mem_nhds_iff.1 hU
    exact mem_of_superset (hU'.mem_nhds hxU') fun y hy =>
      ⟨U', hU'.mem_nhds hy, s, hs.mono hU'U, fun y' hy' => hs1 y' (hU'U hy')⟩
  have hWR : W ∩ φ ⁻¹' {1} ⊆ R ∩ Ω := fun x hx => ⟨by
    have hx1 : φ x = 1 := hx.2
    obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v ≠ (0 : ℝ) := by
      by_contra! h
      exact hreg x hx.1 hx1 (ContinuousLinearMap.ext h)
    have hv' : sp x v ≠ 0 := by
      have h := ((Complex.imCLM.hasFDerivAt (x := φ x)).hasMFDerivAt.comp x
        ((hφ x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      show (conj (φ x) * mvfderiv (𝓡 3) φ x v).im ≠ 0
      rw [hx1, map_one, one_mul]
      exact fun h' => hv (((congrArg (fun A : TangentSpace (𝓡 3) x →L[ℝ] ℝ => A v) h) :).trans h')
    obtain ⟨U, hU, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) v
    set s : ∀ y : M, TangentSpace (𝓡 3) y := FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) v
      with hsdef
    have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => sp y (s y)) U := by
      have hd : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => mvfderiv (𝓡 3) φ y (s y)) U :=
        ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp
          (ContMDiff.contMDiff_tangentMap hφ (m := ∞) le_rfl)).comp_contMDiffOn hs
      exact Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn
        ((contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn
          ((Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff.comp hφ).contMDiffOn.prodMk_space
            hd))
    have hsx : sp x (s x) ≠ 0 := by rwa [hsdef, FiberBundle.extend_apply_self]
    have hU' : IsOpen (interior U ∩ {y | sp y (s y) ≠ 0}) :=
      (hg.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_ne
    refine ⟨_, hU'.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hU, hsx⟩,
      fun y => (sp y (s y))⁻¹ • s y, ?_, fun y hy => ?_⟩
    · exact ((hg.mono fun y hy => interior_subset hy.1).inv₀ fun y hy => hy.2).smul_section
        (hs.mono fun y hy => interior_subset hy.1)
    · rw [hsp_smul, inv_mul_cancel₀ hy.2], hWΩ hx.1⟩
  obtain ⟨L, hL, hWL, hLR⟩ := exists_compact_between
    (hW.inter_right (isClosed_singleton.preimage hφ.continuous)) (hRo.inter hΩ) hWR
  set D : Set M := σ '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2)) with hDdef
  have hD : IsClosed D :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hσe.continuous).isClosed
  -- the field
  let t : ∀ x : M, Set (TangentSpace (𝓡 3) x) := fun x =>
    {v | (x ∈ D → v = rot x) ∧ (x ∈ L → sp x v = 1)}
  have ht : ∀ x, Convex ℝ (t x) := fun x v hv w hw a b _ _ hab =>
    ⟨fun hx => by rw [hv.1 hx, hw.1 hx, ← add_smul, hab, one_smul], fun hx => by
      rw [hsp_add, hsp_smul, hsp_smul, hv.2 hx, hw.2 hx, mul_one, mul_one, hab]⟩
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓡 3) (n := (⊤ : ℕ∞))
    (TangentSpace (𝓡 3) : M → Type _) t ht fun x₀ => by
    by_cases hD₀ : x₀ ∈ D
    · obtain ⟨p, hp, rfl⟩ := hD₀
      have hB : IsOpen (σ '' (univ ×ˢ ball (0 : ℂ) 2)) :=
        hσe.isOpenMap _ (isOpen_univ.prod isOpen_ball)
      refine ⟨_, hB.mem_nhds ⟨p, ⟨trivial, mem_ball_zero_iff.2
        (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.2) (by norm_num))⟩, rfl⟩, rot,
        hrot.mono (image_subset_range _ _), ?_⟩
      rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨fun _ => rfl, fun hy => hsp_rot z w (mem_ball_zero_iff.1 hw) (hLR hy).2⟩
    by_cases hL₀ : x₀ ∈ L
    · obtain ⟨U, hU, s, hs, hs1⟩ := (hLR hL₀).1
      exact ⟨U \ D, inter_mem hU (hD.isOpen_compl.mem_nhds hD₀), s, hs.mono sdiff_subset,
        fun y hy => ⟨fun h => absurd h hy.2, fun _ => hs1 y hy.1⟩⟩
    · exact ⟨(D ∪ L)ᶜ, (hD.union hL.isClosed).isOpen_compl.mem_nhds (by simp [hD₀, hL₀]),
        fun _ => 0, (Bundle.contMDiff_zeroSection ℝ
          (TangentSpace (𝓡 3) : M → Type _)).contMDiffOn,
        fun y hy => ⟨fun h => absurd (Or.inl h) hy, fun h => absurd (Or.inr h) hy⟩⟩
  obtain ⟨Θ, hΘs, hΘ0, hΘv, hΘadd, -, -, huniq⟩ := Manifold.exists_contMDiff_flow (I := 𝓡 3)
    v.contMDiff isCompact_univ (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx =>
      absurd (mem_univ x) hx
  have hΘc : Continuous fun p : ℝ × M => Θ p.1 p.2 := hΘs.continuous
  have hΘrot : ∀ (t : ℝ) z w, ‖w‖ ≤ 3 / 2 →
      Θ t (σ (z, w)) = σ (z, Complex.exp (t * Complex.I) * w) := fun t z w hw => by
    have hγ : IsMIntegralCurve (fun s : ℝ => σ (z, Complex.exp (s * Complex.I) * w)) v :=
      fun s => by
        have hmem : σ (z, Complex.exp (s * Complex.I) * w) ∈ D := ⟨_, ⟨trivial, by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact hw⟩, rfl⟩
        rw [(hv _).1 hmem]
        exact hcurve z w s
    have h := huniq _ (-(|t| + 1)) (|t| + 1)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (hγ.isMIntegralCurveOn _) t
      (abs_lt.1 (lt_add_one _))
    simpa using h.symm
  -- the time for which a point near the level stays where the speed is one
  obtain ⟨U, V, hU, hV, h0U, hWV, hUV⟩ := generalized_tube_lemma isCompact_singleton
    (hW.inter_right (isClosed_singleton.preimage hφ.continuous))
    (isOpen_interior.preimage hΘc) (s := ({0} : Set ℝ)) (n := (fun p : ℝ × M => Θ p.1 p.2) ⁻¹' interior L)
    (by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      obtain rfl : s = 0 := hs
      show Θ 0 x ∈ interior L
      rw [hΘ0]
      exact hWL hx)
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
  obtain ⟨θ, hθ, hθV⟩ : ∃ θ > (0 : ℝ), ∀ x ∈ W, ‖φ x - 1‖ ≤ θ → x ∈ V := by
    rcases (W \ V).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun h => (he.subset ⟨hx, h⟩).elim⟩
    obtain ⟨m, hm, hmin⟩ := (hW.diff hV).exists_isMinOn hne
      ((hφ.continuous.sub continuous_const).norm.continuousOn (s := W \ V))
    have hm0 : 0 < ‖φ m - 1‖ := norm_pos_iff.2 fun h => hm.2 (hWV ⟨hm.1, sub_eq_zero.1 h⟩)
    refine ⟨‖φ m - 1‖ / 2, half_pos hm0, fun x hx hle => by_contra fun h => ?_⟩
    have h1 : ‖φ m - 1‖ ≤ ‖φ x - 1‖ := hmin ⟨hx, h⟩
    linarith
  refine ⟨Θ, min θ (η / 2), lt_min hθ (half_pos hη), hΘs, hΘ0, hΘadd, hΘrot,
    fun x hx hxθ t ht => ?_⟩
  have hstay : ∀ s ∈ Ioo (-η) η, Θ s x ∈ interior L := fun s hs => hUV
    (show (s, x) ∈ U ×ˢ V from ⟨hηU (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]),
      hθV x hx (hxθ.trans (min_le_left _ _))⟩)
  let q : ℝ → ℂ := fun s => Complex.exp ((-s : ℝ) * Complex.I) * φ (Θ s x)
  have hq : ∀ s ∈ Ioo (-η) η, HasDerivAt q 0 s := fun s hs => by
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (φ ∘ fun r => Θ r x) s _ :=
      ((hφ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hΘv x s)
    set d := mvfderiv (𝓡 3) φ (Θ s x) (v (Θ s x)) with hd_def
    have hdd : HasDerivAt (fun r => φ (Θ r x)) d s := by
      have h : HasFDerivAt (fun r => φ (Θ r x))
          ((1 : ℝ →L[ℝ] ℝ).smulRight d : ℝ →L[ℝ] ℂ) s :=
        hasMFDerivAt_iff_hasFDerivAt.1 (hd.congr_mfderiv
          (ContinuousLinearMap.ext (g := (1 : ℝ →L[ℝ] ℝ).smulRight d) fun a =>
            map_smul (mvfderiv (𝓡 3) φ (Θ s x)) (show ℝ from a) (v (Θ s x))))
      simpa using h.hasDerivAt
    have him : (conj (φ (Θ s x)) * d).im = 1 := (hv _).2 (interior_subset (hstay s hs))
    have hsq : HasDerivAt (fun r => ‖φ (Θ r x)‖ ^ 2) (2 * inner ℝ (φ (Θ s x)) d) s := hdd.norm_sq
    have hre : inner ℝ (φ (Θ s x)) d = 0 := by
      have hc : HasDerivAt (fun r => ‖φ (Θ r x)‖ ^ 2) 0 s := by
        refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        rw [hnorm _ (hLR (interior_subset (hstay r hr))).2, one_pow]
      linarith [hsq.unique hc]
    have hdI : d = Complex.I * φ (Θ s x) := by
      have hn := hnorm _ (hLR (interior_subset (hstay s hs))).2
      have h1 : conj (φ (Θ s x)) * d = Complex.I := Complex.ext (by
        rw [Complex.inner] at hre
        simpa [mul_comm] using hre) (by simpa using him)
      calc d = (φ (Θ s x) * conj (φ (Θ s x))) * d := by
              rw [Complex.mul_conj', hn]; simp
        _ = _ := by rw [mul_assoc, h1, mul_comm]
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp ((-r : ℝ) * Complex.I))
        (Complex.exp ((-s : ℝ) * Complex.I) * -Complex.I) s := by
      simpa using ((((hasDerivAt_id s).neg).ofReal_comp).mul_const Complex.I).cexp
    refine (hexp.mul hdd).congr_deriv ?_
    rw [hdI]
    ring
  have ht' : t ∈ Ioo (-η) η := abs_lt.1
    (lt_of_le_of_lt (ht.trans (min_le_right _ _)) (half_lt_self hη))
  have hconst : q t = q 0 := (isOpen_Ioo.is_const_of_deriv_eq_zero (f := q) isPreconnected_Ioo
    (fun s hs => (hq s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hq s hs).deriv)
    ht' ⟨neg_lt_zero.2 hη, hη⟩)
  simp only [q, hΘ0, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

end FarFloer.FibredDetection
