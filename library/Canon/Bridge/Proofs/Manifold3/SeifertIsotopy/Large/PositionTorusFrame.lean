/-
A vertical torus off a tube is moved to cross the frame of a radial system essentially.
-/
import Canon.Bridge.Proofs.Manifold3.CoreExterior.Irreducible
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.PositionFrames
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.TorusPosition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Tori

/-!
# Position of a vertical torus against a frame

Let a tube with injective core lie in an irreducible manifold. A collared torus off the closed
tube that is injective on groups becomes a smooth surface of the outside by an isotopy supported
in a thin collar, and then an isotopy that is still on the tube makes it cross the smoothed frame
of a radial system in circles that are essential in both.

## Main results

* `Manifold3.SeifertIsotopy.exists_isEssentialCrossing_torus_frame`
-/

open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- A collar of a compact set off a closed set can be thinned to one off it. -/
theorem exists_collar_notMem {K : Type*} [TopologicalSpace K] [CompactSpace K] {c : K × ℝ → M}
    (hc : IsOpenEmbedding c) {Z : Set M} (hZ : IsClosed Z) (h0 : ∀ p, c (p, 0) ∉ Z) :
    ∃ c' : K × ℝ → M, IsOpenEmbedding c' ∧ (∀ p, c' (p, 0) = c (p, 0)) ∧ Disjoint (range c') Z := by
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (s := (univ : Set K))
    isCompact_univ (t := ({0} : Set ℝ)) isCompact_singleton
    (hZ.isOpen_compl.preimage hc.continuous) fun q hq => by
      rw [mem_preimage, mem_compl_iff, show q = (q.1, 0) from Prod.ext rfl hq.2]
      exact h0 q.1
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨fun q => c (q.1, ε / 2 * Real.arctan q.2), hc.comp (IsOpenEmbedding.id.prodMap
    ((Homeomorph.mulLeft₀ (ε / 2) (by positivity)).isOpenEmbedding.comp
      ⟨Real.arctan_strictMono.isEmbedding_of_ordConnected
        (by rw [Real.range_arctan]; exact ordConnected_Ioo),
        by rw [Real.range_arctan]; exact isOpen_Ioo⟩)), fun p => by simp, ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩
  refine huv (show (q.1, ε / 2 * Real.arctan q.2) ∈ u ×ˢ v from ⟨hu trivial, hεv ?_⟩)
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ε / 2)]
  have h := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan q.2, Real.arctan_lt_pi_div_two q.2⟩
  nlinarith [Real.pi_le_four]

/-- A torus is not simply connected. -/
theorem not_isSimplyConnected_of_homeomorph {X : Type*} [TopologicalSpace X] {s : Set X}
    (e : Circle × Circle ≃ₜ s) : ¬ IsSimplyConnected s := fun hs => by
  have := hs.simplyConnectedSpace
  have : SimplyConnectedSpace (Circle × Circle) := e.toHomotopyEquiv.simplyConnectedSpace
  exact Circle.not_nullhomotopic_id ((Canon.nullhomotopic_of_simplyConnectedSpace
    (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × Circle))).comp_right ContinuousMap.fst)

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A smooth collared torus in a side.** A torus with a smooth collar in the open side is a
smooth two-sided surface of the side. -/
theorem isSmoothTwoSidedSurface_collarTorus {h : M → ℝ}
    [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → M))
    (hbd : Canon.manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hinv : ∀ r : M → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    {e : (Circle × Circle) × ℝ → M} (he : IsOpenEmbedding e)
    (hloc : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e)
    (hepos : ∀ q, 0 < h (e q)) :
    Canon.IsSmoothTwoSidedSurface (range fun p => (⟨e (p, 0), (hepos _).le⟩ : {x // 0 ≤ h x})) := by
  let Φ := hloc.toPartialDiffeomorphOfInjective he.injective
  let f : M → ℝ := fun y => (Φ.invFun y).2
  have hfe : ∀ q, f (e q) = q.2 := fun q => congrArg Prod.snd (Φ.left_inv' (mem_univ q))
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (range e) :=
    contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn_invFun
  set U : Set {x // 0 ≤ h x} := Subtype.val ⁻¹' range e
  have hUo : IsOpen U := he.isOpen_range.preimage continuous_subtype_val
  have hl : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x : {x // 0 ≤ h x} => f x.1) U :=
    hf.comp hval.contMDiffOn subset_rfl
  have hS : (range fun p => (⟨e (p, 0), (hepos _).le⟩ : {x // 0 ≤ h x})) =
      {x ∈ U | f x.1 = 0} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨mem_range_self _, hfe _⟩
    · rintro ⟨⟨⟨p, t⟩, hq⟩, h0⟩
      obtain rfl : t = 0 := (hfe (p, t)).symm.trans ((congrArg f hq).trans h0)
      exact ⟨p, Subtype.ext hq⟩
  refine ⟨(isCompact_range ((he.continuous.comp (by fun_prop)).subtype_mk _)).isClosed, U, _,
    hUo, hl, hS, ?_⟩
  rintro _ ⟨p, rfl⟩
  classical
  let ψ : ℝ → {x // 0 ≤ h x} := fun t => ⟨e (p, t), (hepos _).le⟩
  let r : M → {x // 0 ≤ h x} := fun y => if hy : 0 ≤ h y then ⟨y, hy⟩ else ψ 0
  have hr : ∀ x : {x // 0 ≤ h x}, r x = x := fun x => dif_pos x.2
  have hψ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ψ 0 := by
    have h0 : ContMDiff 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ fun t : ℝ => (p, t) :=
      contMDiff_const.prodMk contMDiff_id
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => (ψ t).1) 0 :=
      (hloc.contMDiff.comp h0).mdifferentiableAt (by simp)
    have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (r ∘ fun t => (ψ t).1) univ 0 :=
      MDifferentiableWithinAt.comp _ ((hinv r hr _ (ψ 0).2).mdifferentiableWithinAt (by simp))
        h1.mdifferentiableWithinAt fun t _ => (ψ t).2
    exact (mdifferentiableWithinAt_univ.1 h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (hr (ψ t)).symm)
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) ψ 0 (1 : ℝ), fun hb => ?_, fun h0 => ?_⟩
  · rw [← Canon.manifoldBoundary_eq_boundary, hbd] at hb
    exact absurd hb (hepos _).ne'
  · have hd := mfderiv_comp (0 : ℝ)
      ((hl.contMDiffAt (hUo.mem_nhds (show ψ 0 ∈ U from mem_range_self _))).mdifferentiableAt
        (by simp)) hψ
    rw [show (fun x : {x // 0 ≤ h x} => f x.1) ∘ ψ = id from funext fun t => hfe (p, t),
      mfderiv_id] at hd
    exact one_ne_zero (α := ℝ) ((DFunLike.congr_fun hd (1 : ℝ)).trans h0)

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- If the core of a tube is injective on groups in the manifold, so is the fibre on the edge off
the core, being homotopic to it. -/
theorem injective_map_rimLoop {φ : ℂ × Circle → M} (hφ : IsOpenEmbedding φ) (p : ℤ)
    (hcore : Injective (FundamentalGroup.map
      (⟨fun z => φ (0, z), hφ.continuous.comp (by fun_prop)⟩ : C(Circle, M)) 1)) :
    Injective (FundamentalGroup.map (rimLoop hφ p) 1) := by
  refine Canon.fundamentalGroup_map_injective_of_comp
    (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range fun z => φ (0, z))ᶜ, M)))
    (Canon.fundamentalGroup_map_injective_of_homotopic ?_ hcore)
  exact ⟨{
    toFun := fun q => φ (radialPoint p (q.1 : ℝ) 1 q.2)
    continuous_toFun := hφ.continuous.comp (continuous_radialPoint
      (continuous_subtype_val.comp continuous_fst) continuous_const continuous_snd)
    map_zero_left := fun z => by simp [radialPoint]
    map_one_left := fun z => by simp [rimLoop] }⟩

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The complement of an injective core in an irreducible manifold is irreducible. -/
theorem isIrreducible_compl_core {φ : ℂ × Circle → M} (hirr : Manifold3.IsIrreducible M)
    (hφ : IsOpenEmbedding φ) (hcore : Injective (FundamentalGroup.map
      (⟨fun z => φ (0, z), hφ.continuous.comp (by fun_prop)⟩ : C(Circle, M)) 1)) :
    Manifold3.IsIrreducible ↥(range fun z => φ (0, z))ᶜ := by
  let τ : Canon.SolidTorus → M := fun a => φ ((a.2 : ℂ), a.1)
  have hτ : Canon.IsTube τ :=
    ⟨φ ∘ Prod.swap, hφ.comp (Homeomorph.prodComm Circle ℂ).isOpenEmbedding, fun a => rfl⟩
  exact CoreExterior.isIrreducible_compl_tubeCore hirr hτ fun hn =>
    Circle.not_nullhomotopic_id (Canon.nullhomotopic_of_injective _ (ContinuousMap.id Circle)
      hcore hn)

/-- **Position of a torus against a frame.** In an irreducible manifold a vertical torus of a
fibration off a tube with injective core of another crosses the frame of a radial system about
the tube essentially after an isotopy that is still on the tube. -/
theorem exists_isEssentialCrossing_torus_frame [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {R S : SeifertFibration M} {T : R.FibredTube}
    (φ : ℂ × Circle → M) (hφ : R.IsTube T.p 1 φ) (hT : ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2))
    (hirr : Manifold3.IsIrreducible M)
    (hinj : Injective (FundamentalGroup.map (⟨fun z => φ (0, z),
      hφ.isOpenEmbedding.continuous.comp (by fun_prop)⟩ : C(Circle, M)) 1))
    (A : TorusSystem R T) (hA : IsRadialSystem φ A) (τ : C(Circle × Circle, M))
    (hτ : IsVerticalTorus S τ) (hdis : Disjoint (range τ) (range T.toFun)) :
    ∃ k, Canon.IsIsotopicToIdRel (range T.toFun) k ∧
      IsEssentialCrossing (k '' range τ) A.frame (range T.toFun)ᶜ := by
  obtain ⟨T₀, -, hφ₁, hreg⟩ := exists_isIsotopicToIdRel_regular_tube hφ.isOpenEmbedding
  obtain ⟨h, hh, hnn, hpos⟩ := exists_tubeSide hφ₁ hreg
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hh.exists_sideManifold
  have hrange : range T.toFun = φ '' (closedBall 0 1 ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a.1.2, trivial⟩, (hT a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(⟨a.1, ha.1⟩, a.2), hT _⟩
  set Z : Set M := T₀ ∘ φ '' (closedBall 0 1 ×ˢ univ) with hZ
  have hZr : Z = T₀ '' range T.toFun := by rw [hZ, image_comp, hrange]
  have hZc : IsClosed Z :=
    (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_univ).image hφ₁.continuous).isClosed
  have hcore : Injective (FundamentalGroup.map (⟨fun z => T₀ (φ (0, z)), hφ₁.continuous.comp
      (by fun_prop)⟩ : C(Circle, M)) 1) := by
    intro u v huv
    rw [show (⟨fun z => T₀ (φ (0, z)), hφ₁.continuous.comp (by fun_prop)⟩ : C(Circle, M)) =
      (T₀ : C(M, M)).comp ⟨fun z => φ (0, z), hφ.isOpenEmbedding.continuous.comp (by fun_prop)⟩
      from rfl, Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply]
      at huv
    exact hinj ((Canon.fundamentalGroup_map_bijective_of_homeomorph T₀ _).injective huv)
  obtain ⟨GA, FA, hGA, hFA, hFAinj, hFAmeet, hFAeq⟩ :=
    exists_smooth_frame hφ hT A hA T₀ hreg hnn hpos hval hbd hinv
      (injective_map_rimLoop hφ₁ T.p hcore)
  -- the torus with a smooth collar off the tube
  obtain ⟨c, hc, hcτ⟩ := hτ.exists_collar
  obtain ⟨c', hc', hc'0, hc'Z⟩ := exists_collar_notMem (T₀.isOpenEmbedding.comp hc) hZc
    fun p hp => by
    rw [hZr, comp_apply, T₀.injective.mem_set_image, hcτ] at hp
    exact disjoint_left.1 hdis (mem_range_self p) hp
  obtain ⟨G, e, hG, he, hloc, he0, hec⟩ := exists_smooth_collar hc'
  have hGZ : Canon.IsIsotopicToIdRel Z G := hG.mono fun x hx hxc => disjoint_left.1 hc'Z hxc hx
  have hepos : ∀ q, 0 < h (e q) := fun q =>
    (hpos _).2 fun hq => disjoint_left.1 hc'Z (hec (mem_range_self q)) hq
  let τ₁ : C(Circle × Circle, {x // 0 ≤ h x}) :=
    ⟨fun p => ⟨e (p, 0), (hepos _).le⟩, (he.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hemb : IsEmbedding τ₁ :=
    IsEmbedding.of_comp τ₁.continuous continuous_subtype_val
      (he.isEmbedding.comp (isEmbedding_prodMkLeft 0))
  have hinj₁ : ∀ p, Injective (FundamentalGroup.map τ₁ p) := fun p => by
    refine Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C({x // 0 ≤ h x}, M))) ?_
    intro u v huv
    rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C({x // 0 ≤ h x}, M)).comp τ₁ =
        ((T₀.trans G : M ≃ₜ M) : C(M, M)).comp τ from ContinuousMap.ext fun q => by
      show e (q, 0) = G (T₀ (τ q))
      rw [he0, hc'0, comp_apply, hcτ],
      Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv
    exact hτ.injective_map p
      ((Canon.fundamentalGroup_map_bijective_of_homeomorph (T₀.trans G) _).injective huv)
  have hTs : Canon.IsSmoothTwoSidedSurface (range τ₁) :=
    isSmoothTwoSidedSurface_collarTorus hval hbd hinv he hloc hepos
  have hTinj : Canon.IsPi1Injective (range τ₁) := isPi1Injective_range_of_injective_map hemb hinj₁
  have hTns : ∀ x ∈ range τ₁,
      (connectedComponentIn (range τ₁) x ∩ Canon.manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty ∨
        ¬ IsSimplyConnected (connectedComponentIn (range τ₁) x) := fun x hx => .inr (by
    rw [Subset.antisymm (connectedComponentIn_subset _ _)
      ((isConnected_range τ₁.continuous).isPreconnected.subset_connectedComponentIn hx subset_rfl)]
    exact not_isSimplyConnected_of_homeomorph hemb.toHomeomorph)
  have hrims : ∀ x ∈ FA ∩ range τ₁, h x.1 ≠ 0 := by
    rintro x ⟨-, p, rfl⟩
    exact (hepos _).ne'
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hball : Canon.Chartwise.SpheresBoundBalls {x | 0 < h x} := by
    rw [show {x | 0 < h x} = Zᶜ from Set.ext hpos]
    exact Canon.Chartwise.spheresBoundBalls_of_isIrreducible o.toOther
      ⟨Zᶜ, hZc.isOpen_compl⟩ ((isIrreducible_outside hφ₁ (isIrreducible_compl_core hirr hφ₁ hcore)).toOther
        (((TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
          (n := 3) (X := M))).of_isOpen hZc.isOpen_compl))
  obtain ⟨ψ, hψ, hoff, ⟨C⟩, hcirc, -, hess⟩ :=
    exists_position_side o.toOther hh hbd hball hFA hFAinj hFAmeet hTs hTinj hTns hrims
  obtain ⟨Ψ, hΨ, hΨψ⟩ := exists_isIsotopicToIdRel_extend_side hh.contMDiff.continuous hψ
  rw [show {x | h x ≤ 0} = Z from Set.ext fun x => by
    rw [mem_ofPred_eq, ← not_lt, hpos, not_not]] at hΨ
  -- back to the tube
  set k := (G.trans Ψ).trans GA.symm with hk
  set F := (T₀.trans GA).symm with hF
  have hfix : ∀ x ∈ Z, GA x = x := fun x hx => apply_of_isIsotopicToIdRel hGA hx
  have hTinv : T₀.symm '' Z = range T.toFun := by
    rw [hZr, ← image_comp, Homeomorph.symm_comp_self, image_id]
  have hkT : Canon.IsIsotopicToIdRel (range T.toFun) (T₀.trans (k.trans T₀.symm)) := by
    have := ((hGZ.trans hΨ).trans hGA.symm).conj T₀.symm
    rwa [hTinv] at this
  refine ⟨_, hkT, ?_⟩
  have hFimg : F '' {x | 0 < h x} = (range T.toFun)ᶜ := by
    rw [show {x | 0 < h x} = Zᶜ from Set.ext hpos, image_compl_eq F.bijective, ← hTinv, hF,
      show ((T₀.trans GA).symm : M → M) = T₀.symm ∘ GA.symm from rfl, image_comp,
      Set.EqOn.image_eq (fun x hx => GA.symm_apply_eq.2 (hfix x hx).symm : EqOn GA.symm id Z),
      image_id]
  have hAF : A.frame = F '' (Subtype.val '' FA) := by
    rw [hFAeq, show GA '' (T₀ '' A.frame) = T₀.trans GA '' A.frame from (image_comp GA T₀ _).symm,
      hF, ← image_comp, Homeomorph.symm_comp_self, image_id]
  have hτF : (T₀.trans (k.trans T₀.symm)) '' range τ = F '' (Subtype.val '' (ψ '' range τ₁)) := by
    simp only [← range_comp]
    refine congrArg range (funext fun p => ?_)
    show T₀.symm (GA.symm (Ψ (G (T₀ (τ p))))) = T₀.symm (GA.symm (ψ (τ₁ p)).1)
    rw [show G (T₀ (τ p)) = (τ₁ p).1 by
      show G (T₀ (τ p)) = e (p, 0)
      rw [he0, hc'0, comp_apply, hcτ], hΨψ]
  rw [hτF, hAF]
  exact (isEssentialCrossing_image hh.isOpen_pos F hFimg hbd hoff C hcirc hess).symm

end Manifold3.SeifertIsotopy

end
