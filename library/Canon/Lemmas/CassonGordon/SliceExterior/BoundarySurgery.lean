import Canon.Lemmas.CassonGordon.SliceExterior.BlownUpTube
import Canon.Lemmas.CassonGordon.SliceExterior.BoundaryPush
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The boundary of the root cover of the exterior of a slice disc is the zero surgery

Over the sphere the root cover of the ball is the cyclic branched cover of the knot.  Pushed onto
it, the boundary of the root cover of the exterior is, off the core of its solid torus, the
complement of the lift; in polar coordinates of a tube of the lift the map extends to radius zero,
so the boundary is homeomorphic to the zero surgery along the lift, compatibly with the complement
up to homotopy in the cover of the punctured ball.

## Main results

* `CassonGordon.exists_homeomorph_compl_of_polarLimit`: inverting a map with a polar limit.
* `Knot.ConicalTube.CutFunction.exists_homeomorph_zeroSurgery`: the boundary is the zero surgery.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace CassonGordon

/-- A continuous bijection between complements of circles whose polar values extend to radius
zero, with values on the circle there, is a homeomorphism. -/
theorem exists_homeomorph_compl_of_polarLimit {X N : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace N] [T2Space N] {τ : C(ℂ × Circle, X)} (hτ : IsOpenEmbedding τ) {C : Set N}
    (h₀ : C(↥(tubeCore τ)ᶜ, N)) (hinj : Injective h₀) (hrange : range h₀ = Cᶜ)
    (Q : C(I × Circle × Circle, N))
    (hQ : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) → ∀ x : ↥(tubeCore τ)ᶜ,
      (x : X) = τ ((s : ℝ) • (u : ℂ), v) → Q (s, u, v) = h₀ x)
    (hQ0 : ∀ u v, Q (0, u, v) ∈ C) :
    ∃ h : ↥(tubeCore τ)ᶜ ≃ₜ ↥Cᶜ, ∀ x, (h x : N) = h₀ x := by
  have hmem : ∀ x, h₀ x ∈ Cᶜ := fun x => hrange.subset ⟨x, rfl⟩
  let b : ↥(tubeCore τ)ᶜ → ↥Cᶜ := fun x => ⟨h₀ x, hmem x⟩
  have hb : Continuous b := h₀.continuous.subtype_mk _
  have hbij : Bijective b := ⟨fun x y e => hinj (congrArg Subtype.val e), fun y => by
    obtain ⟨x, hx⟩ := hrange.symm.subset y.2
    exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨(Equiv.ofBijective b hbij).toHomeomorphOfContinuousClosed hb fun A hA => ?_,
    fun x => rfl⟩
  obtain ⟨A₀, hA₀, rfl⟩ := isClosed_induced_iff.1 hA
  set T : Set ↥(tubeCore τ)ᶜ :=
    Subtype.val ⁻¹' (A₀ \ τ '' (ball (0 : ℂ) 1 ×ˢ univ)) with hTdef
  have hT : IsCompact T := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, hTdef, image_preimage_eq_inter_range,
      Subtype.range_coe]
    have hsub : A₀ \ τ '' (ball (0 : ℂ) 1 ×ˢ univ) ∩ (tubeCore τ)ᶜ =
        A₀ \ τ '' (ball (0 : ℂ) 1 ×ˢ univ) := inter_eq_left.2 fun x hx ⟨v, hv⟩ =>
      hx.2 ⟨(0, v), ⟨mem_ball_self one_pos, mem_univ _⟩, hv⟩
    rw [hsub]
    exact (hA₀.sdiff (hτ.isOpenMap _ (isOpen_ball.prod isOpen_univ))).isCompact
  have hD : IsCompact {q : I × Circle × Circle | τ ((q.1 : ℝ) • (q.2.1 : ℂ), q.2.2) ∈ A₀} :=
    (hA₀.preimage (τ.continuous.comp (f := fun q : I × Circle × Circle =>
      (((q.1 : ℝ) • (q.2.1 : ℂ)), q.2.2)) (by fun_prop))).isCompact
  have hcl : IsClosed (Q '' {q : I × Circle × Circle | τ ((q.1 : ℝ) • (q.2.1 : ℂ), q.2.2) ∈ A₀} ∪
      h₀ '' T) := (hD.image Q.continuous).isClosed.union (hT.image h₀.continuous).isClosed
  refine (isClosed_induced_iff.2 ⟨_, hcl, ?_⟩ : IsClosed (b '' (Subtype.val ⁻¹' A₀)))
  ext y
  constructor
  · rintro (⟨⟨s, u, v⟩, hd, hy⟩ | ⟨x, hx, hy⟩)
    · rcases eq_or_lt_of_le s.2.1 with hs | hs
      · obtain rfl : s = 0 := Subtype.ext hs.symm
        exact absurd (hy ▸ hQ0 u v) y.2
      · have hx : τ ((s : ℝ) • (u : ℂ), v) ∈ (tubeCore τ)ᶜ := fun ⟨v', hv'⟩ =>
          smul_ne_zero hs.ne' (Circle.coe_ne_zero u) (congrArg Prod.fst (hτ.injective hv')).symm
        exact ⟨⟨_, hx⟩, hd, Subtype.ext ((hQ s u v hs ⟨_, hx⟩ rfl).symm.trans hy)⟩
    · exact ⟨x, hx.1, Subtype.ext hy⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases ht : (x : X) ∈ τ '' (ball (0 : ℂ) 1 ×ˢ univ)
    · obtain ⟨⟨z, v⟩, ⟨hz, -⟩, hzx⟩ := ht
      have hz0 : z ≠ 0 := fun h => x.2 ⟨v, (congrArg (fun w => τ (w, v)) h.symm).trans hzx⟩
      obtain ⟨s, u, hs, rfl⟩ := exists_polarTube_eq hz0 (mem_ball_zero_iff.1 hz).le
      refine Or.inl ⟨(s, u, v), ?_, hQ s u v hs x hzx.symm⟩
      change τ ((s : ℝ) • (u : ℂ), v) ∈ A₀
      rw [hzx]
      exact hx
    · exact Or.inr ⟨x, ⟨hx, ht⟩, rfl⟩

end CassonGordon

namespace Knot.ConicalTube.CutFunction

open CassonGordon

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : ConicalTube K}
  (G : CutFunction E)

/-- The cut function on the sphere. -/
def sphereFun (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ := G.toFun y

theorem contMDiff_sphereFun : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G.sphereFun :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  G.contDiff.contMDiff.comp contMDiff_coe_sphere

/-- The rim of the plane is the knot. -/
theorem toFun_rim_zero (θ : ℝ) :
    E.toFun ((Circle.exp θ : ℂ), 0) = (K 0 θ : EuclideanSpace ℝ (Fin 4)) := by
  rw [E.rim θ 0 (by simp), mul_zero, E.tube.core]

/-- On the sphere the cut function vanishes exactly on the knot. -/
theorem sphereFun_eq_zero_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    G.sphereFun y = 0 ↔ y ∈ K.carrier := by
  constructor
  · intro h
    obtain ⟨z, w, hw, hzw⟩ := G.mem_tube y (by rw [show G.toFun y = 0 from h]; norm_num)
    have hw0 : w = 0 := by
      rw [← G.apply_tube z w (by linarith), hzw]
      exact h
    subst hw0
    have hy : ‖E.toFun (z, 0)‖ = 1 := by rw [hzw]; exact mem_sphere_zero_iff_norm.1 y.2
    have hz : ‖z‖ = 1 := by
      rw [← norm_eq_of_shellRadius_le E (w := 0) (by simp) (hy ▸ (shellRadius_lt_one E).le), hy]
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    refine mem_iUnion.2 ⟨0, θ, Subtype.ext ?_⟩
    rw [← toFun_rim_zero, show (Circle.exp θ : ℂ) = z from congrArg Subtype.val hθ, hzw]
  · intro h
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [sphereFun, ← toFun_rim_zero, G.apply_tube _ _ (by norm_num)]

/-- On the knot the cut function is a submersion of the sphere. -/
theorem surjective_mfderiv_sphereFun {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ K.carrier) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G.sphereFun y) := by
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hy
  obtain rfl : i = 0 := Subsingleton.elim _ _
  set a : ℂ := (Circle.exp (E.twist * θ) : ℂ)
  let k : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun w => E.tube 0 (θ, a * w)
  have hk : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k :=
    (E.tube.contMDiff 0).comp (contMDiff_const.prodMk (contDiff_const.mul contDiff_id).contMDiff)
  have hk0 : k 0 = K 0 θ := by simpa [k] using E.tube.core 0 θ
  have hev : (G.sphereFun ∘ k) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_half_pos] with w hw
    have hw' := mem_ball_zero_iff.1 hw
    rw [comp_apply, sphereFun, ← E.rim θ w (by linarith), G.apply_tube _ _ hw', id]
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G.sphereFun ∘ k) 0 =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_id
  rw [mfderiv_comp (I' := 𝓡 3) (0 : ℂ) (G.contMDiff_sphereFun.mdifferentiable (by simp) _)
    (hk.mdifferentiable (by simp) _), hk0] at hd
  intro w
  exact ⟨_, (DFunLike.congr_fun hd w :)⟩

variable (E) in
/-- The sphere point and direction of a polar point of the solid torus. -/
def polarPoint (n : ℕ) :
    C(I × Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Circle) :=
  ⟨fun q => (⟨E.toFun ((q.2.1 : ℂ), ((squeeze q.1 * levelRadius : ℝ) : ℂ) * (q.2.2 : ℂ) ^ n),
      mem_sphere_zero_iff_norm.2 (by
        rw [E.norm_apply (by rw [Circle.norm_coe]; linarith [E.δ_pos]) ?_, Circle.norm_coe]
        rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (squeeze_mem q.1).1 levelRadius_pos.le)]
        nlinarith [(squeeze_mem q.1).2, levelRadius_lt, levelRadius_pos])⟩, q.2.2),
    (Continuous.subtype_mk (E.contDiffOn.continuousOn.comp_continuous
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        ((Complex.continuous_ofReal.comp ((continuous_squeeze.comp
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const)).mul
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).pow n)))
      fun q => ⟨mem_univ _, mem_ball_zero_iff.2 (by
        change ‖((squeeze q.1 * levelRadius : ℝ) : ℂ) * (q.2.2 : ℂ) ^ n‖ < 1
        rw [norm_mul, norm_pow, Circle.norm_coe (q.2.2), one_pow, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (squeeze_mem q.1).1 levelRadius_pos.le)]
        nlinarith [(squeeze_mem q.1).2, levelRadius_lt, levelRadius_pos])⟩) _).prodMk (by fun_prop)⟩

/-- The cut function at a polar point. -/
theorem sphereFun_polarPoint (n : ℕ) (q : I × Circle × Circle) :
    G.sphereFun (polarPoint E n q).1 =
      ((squeeze q.1 * levelRadius : ℝ) : ℂ) * (q.2.2 : ℂ) ^ n := by
  refine G.apply_tube _ _ ?_
  rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (squeeze_mem q.1).1 levelRadius_pos.le)]
  nlinarith [(squeeze_mem q.1).2, levelRadius_lt, levelRadius_pos]

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {oN : Manifold.Orientation (𝓡 3) N}
  {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)}
  {μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)}

/-- **The boundary of the root cover of the exterior is the zero surgery.**  With `j` the
identification of the branched cover with the part of the root cover over the sphere, the
complement of the lift pushed into the boundary is homotopic to `j` in the punctured cover. -/
theorem exists_homeomorph_zeroSurgery (hn : n ≠ 0) (hc : IsSmoothCyclicBranchedCover n K o p)
    (j : C(M, ↥(G.rootBall n))) (hjp : ∀ x, (j x).1.1 = p x) (hji : Injective j)
    (hN : IsLiftMeridian K o p oN f μ) :
    ∃ H : N ≃ₜ ↥(G.rootExteriorBoundary n),
      ∀ J : C(↥((p ⁻¹' K.carrier)ᶜ), ↥(G.rootPunctured n)), (∀ x, (J x).1 = (j x).1) →
        ((⟨Set.inclusion fun _ h => G.rootExterior_subset_punctured n hn
            (G.rootExteriorBoundary_subset n h), continuous_inclusion _⟩ :
            C(↥(G.rootExteriorBoundary n), ↥(G.rootPunctured n))).comp
          ((H : C(N, ↥(G.rootExteriorBoundary n))).comp f)).Homotopic J := by
  obtain ⟨-, ν, ψ, γ, hν, ⟨hT2, hC, hsrc, ν', hν', htgt, -, hform⟩, hf, -, -⟩ := hN
  classical
  have := hc.1.compactSpace
  have := hc.1.t2Space
  have : CompactSpace ↥(G.rootExteriorBoundary n) := by
    refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
      (G.isCompact_exterior.prod (isCompact_closedBall (0 : ℂ)
        (max 1 (sSup ((fun y => ‖G.toFun y‖) '' G.exterior))))) ?_ ?_)
    · exact (isClosed_eq (G.contDiff_level.continuous.comp continuous_fst) continuous_const).inter
        (isClosed_eq (continuous_snd.pow n) (G.contDiff.continuous.comp continuous_fst))
    · rintro ⟨y, w⟩ hq
      refine ⟨hq.1.ge, mem_closedBall_zero_iff.2 ?_⟩
      rcases le_or_gt ‖w‖ 1 with h | h
      · exact h.trans (le_max_left _ _)
      · refine (le_self_pow₀ h.le hn).trans (le_trans ?_ (le_max_right _ _))
        rw [← norm_pow, hq.2]
        exact le_csSup (G.isCompact_exterior.bddAbove_image
          G.contDiff.continuous.norm.continuousOn) ⟨y, hq.1.ge, rfl⟩
  set ξ : C(M, ℂ) := ⟨fun x => (j x).1.2, by fun_prop⟩
  have hξ : ∀ x, ξ x ^ n = G.sphereFun (p x) := fun x => (j x).2.2.trans (by
    rw [hjp x]; rfl)
  have hinj : Injective fun x => (p x, ξ x) := fun x y h =>
    hji (Subtype.ext (Prod.ext (by rw [hjp, hjp, show p x = p y from congrArg Prod.fst h])
      (Prod.ext_iff.1 h).2))
  -- the pushed boundary, read in the cover
  set τ := G.boundaryTube (n := n) hn
  have hτ : IsOpenEmbedding τ := G.isOpenEmbedding_boundaryTube hn
  obtain ⟨Φ, hΦ0, hΦ1, hΦi, hΦs, hΦτ⟩ := G.exists_boundaryPush (n := n) hn
  have hje : IsClosedEmbedding j := j.continuous.isClosedEmbedding hji
  let e := hje.isEmbedding.toHomeomorph
  have hpre : ∀ x, ∃ m, (j m).1 = (Φ (1, x)).1 := fun x => by
    have hne : G.sphereFun ⟨_, mem_sphere_zero_iff_norm.2 (hΦ1 x)⟩ ≠ 0 := by
      rw [sphereFun, ← (Φ (1, x)).2.1.2]
      exact pow_ne_zero n (Φ (1, x)).2.2
    obtain ⟨m, hm, hmξ⟩ := exists_root_preimage hn hc hξ hinj
      (fun hK => hne ((G.sphereFun_eq_zero_iff _).2 hK)) (Φ (1, x)).2.1.2
    exact ⟨m, Prod.ext ((hjp m).trans (congrArg Subtype.val hm)) hmξ⟩
  have hrj : ∀ x, (⟨(Φ (1, x)).1, (Φ (1, x)).2.1⟩ : ↥(G.rootBall n)) ∈ range j := fun x => by
    obtain ⟨m, hm⟩ := hpre x
    exact ⟨m, Subtype.ext hm⟩
  let pre : ↥(tubeCore τ)ᶜ → M := fun x => e.symm ⟨⟨(Φ (1, x)).1, (Φ (1, x)).2.1⟩, hrj x⟩
  have hprec : Continuous pre := e.symm.continuous.comp
    ((Continuous.subtype_mk (continuous_subtype_val.comp
      (Φ.continuous.comp (Continuous.prodMk_right 1))) _).subtype_mk _)
  have hjpre : ∀ x, (j (pre x)).1 = (Φ (1, x)).1 := fun x =>
    congrArg (fun q : range j => q.1.1) (e.apply_symm_apply _)
  have hpre_eq : ∀ x m, (j m).1 = (Φ (1, x)).1 → pre x = m := fun x m hm =>
    hji (Subtype.ext ((hjpre x).trans hm.symm))
  have hoffj : ∀ m, (j m).1.2 ≠ 0 → m ∈ (p ⁻¹' K.carrier)ᶜ := fun m hm hK => hm (by
    have h := hξ m
    rw [(G.sphereFun_eq_zero_iff _).2 hK] at h
    exact (pow_eq_zero_iff hn).1 h)
  have hpreK : ∀ x, pre x ∈ (p ⁻¹' K.carrier)ᶜ := fun x =>
    hoffj _ (by rw [hjpre]; exact (Φ (1, x)).2.2)
  let h₀ : C(↥(tubeCore τ)ᶜ, N) :=
    ⟨fun x => f ⟨pre x, hpreK x⟩, f.continuous.comp (hprec.subtype_mk hpreK)⟩
  let c : C(Circle, N) := ⟨fun v => ν' (0, v), ν'.contMDiffOn_toFun.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) fun v => hν'.symm.subset ⟨mem_ball_self one_pos,
      trivial⟩⟩
  have hcr : ψ.target = (range c)ᶜ := by
    rw [htgt]
    congr 1
    ext y
    exact ⟨fun ⟨⟨a, v⟩, ⟨ha, _⟩, hy⟩ => ⟨v, by rw [← hy, show a = 0 from ha]; rfl⟩,
      fun ⟨v, hy⟩ => ⟨(0, v), ⟨rfl, trivial⟩, hy⟩⟩
  have hci : Injective c := fun v w h =>
    (Prod.ext_iff.1 (ν'.injOn (hν'.symm.subset ⟨mem_ball_self one_pos, trivial⟩)
      (hν'.symm.subset ⟨mem_ball_self one_pos, trivial⟩) h)).2
  have hfr : range h₀ = (range c)ᶜ := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      rw [← hcr]
      exact (hf _).symm ▸ ψ.map_source (hsrc.symm.subset (hpreK x))
    · have hy' : y ∈ ψ.target := hcr.symm.subset hy
      have hm : ψ.symm y ∈ (p ⁻¹' K.carrier)ᶜ := hsrc.subset (ψ.map_target hy')
      have hm0 : ξ (ψ.symm y) ≠ 0 := fun h => hm ((G.sphereFun_eq_zero_iff _).1
        (by rw [← hξ, h, zero_pow hn]))
      obtain ⟨x, hx⟩ := hΦs (j (ψ.symm y)).1 ⟨(j (ψ.symm y)).2, hm0⟩
        (by rw [hjp]; exact mem_sphere_zero_iff_norm.1 (p _).2)
      refine ⟨x, (hf _).trans ?_⟩
      change ψ (pre x) = y
      rw [hpre_eq x _ hx.symm]
      exact ψ.right_inv hy'
  have hh₀i : Injective h₀ := fun x y h => by
    have h' : ψ (pre x) = ψ (pre y) := (hf _).symm.trans (h.trans (hf _))
    have h1 := ψ.injOn (hsrc.symm.subset (hpreK x)) (hsrc.symm.subset (hpreK y)) h'
    exact hΦi (Subtype.ext (by rw [← hjpre, ← hjpre, h1]))
  -- the blown-up tube of the lift
  obtain ⟨Ψ, O, ℓ, hΨ, hO, hKO, hΨpos, hΨ0, hℓ, hrg⟩ := exists_blowUp hn hc hν
    G.contMDiff_sphereFun G.sphereFun_eq_zero_iff (fun y => G.surjective_mfderiv_sphereFun) hξ hinj
  let Θ₀ : C(Circle × Circle, Circle) := ⟨fun q => (Ψ (q.1, 0, q.2)).2, by fun_prop⟩
  have hΘ₀i : ∀ u, Injective fun v => Θ₀ (u, v) := fun u v v' h =>
    congrArg (fun q : Circle × I × Circle => q.2.2)
      (hΨ.injective (Prod.ext ((hΨ0 u v).trans (hΨ0 u v').symm) h))
  have hΘ₀s : ∀ u, Surjective fun v => Θ₀ (u, v) := fun u =>
    Circle.surjective_of_continuous_of_injective (by fun_prop) (hΘ₀i u)
  let F₀ : C(Circle × Circle, Circle × Circle) := ⟨fun q => (q.1, Θ₀ q), by fun_prop⟩
  have hF₀ : Bijective F₀ :=
    ⟨fun q q' h => Prod.ext (Prod.ext_iff.1 h).1 (hΘ₀i q.1 (by
      have h' := (Prod.ext_iff.1 h).2
      rwa [show q' = (q.1, q'.2) from Prod.ext (Prod.ext_iff.1 h).1.symm rfl] at h')),
    fun q => let ⟨v, hv⟩ := hΘ₀s q.1 q.2; ⟨(q.1, v), Prod.ext rfl hv⟩⟩
  let F₁ := (show Continuous (Equiv.ofBijective F₀ hF₀) from F₀.continuous).homeoOfEquivCompactToT2
  let V : C(Circle × Circle, Circle) := ⟨fun q => (F₁.symm q).2, by fun_prop⟩
  have hV : ∀ u v, Θ₀ (u, V (u, v)) = v := fun u v => by
    have h : F₀ (F₁.symm (u, v)) = (u, v) := F₁.apply_symm_apply (u, v)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact (congrArg Θ₀ (Prod.ext h1.symm rfl : ((u, (F₁.symm (u, v)).2) : Circle × Circle) =
      F₁.symm (u, v))).trans h2
  have hVi : ∀ u, Injective fun v => V (u, v) := fun u v v' h => by
    rw [← hV u v, show V (u, v) = V (u, v') from h, hV]
  obtain ⟨A, -, hA1, hAb, hA0⟩ := exists_circleFamily_straightening Θ₀ hΘ₀i ℓ hℓ
  obtain ⟨w₀, hw₀⟩ := hAb.2 1
  obtain ⟨ℓV, hℓV⟩ := Circle.exists_lift_of_nullhomotopic
    (⟨fun u => A (0, u, w₀), by fun_prop⟩ : C(Circle, Circle))
    ⟨w₀, ⟨⟨⟨fun q => A (q.1, q.2, w₀), by fun_prop⟩, fun u => rfl, fun u => hA1 u w₀⟩⟩⟩
  have hV1 : ∀ u, V (u, 1) = A (0, u, w₀) := fun u =>
    hΘ₀i u (by
      change Θ₀ (u, V (u, 1)) = Θ₀ (u, A (0, u, w₀))
      rw [hV, hA0]; exact hw₀.symm)
  -- the polar values
  let eΨ := hΨ.isEmbedding.toHomeomorph
  have hrg' : ∀ q, (polarPoint E n q).1 ∈ O → polarPoint E n q ∈ range Ψ := fun q hq => by
    refine hrg _ hq _ ?_
    rcases eq_or_lt_of_le (squeeze_mem q.1).1 with h | h
    · exact Or.inl (by rw [sphereFun_polarPoint, ← h]; simp)
    · refine Or.inr ?_
      rw [sphereFun_polarPoint, Complex.circleArg_ofReal_mul (mul_pos h levelRadius_pos),
        ← Circle.coe_pow, Complex.circleArg_coe]
  have hcoreS : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) →
      τ ((s : ℝ) • (u : ℂ), v) ∈ (tubeCore τ)ᶜ := fun s u v hs ⟨v', hv'⟩ =>
    smul_ne_zero hs.ne' (Circle.coe_ne_zero u) (congrArg Prod.fst (hτ.injective hv')).symm
  let Q : I × Circle × Circle → N := fun q =>
    if h : polarPoint E n q ∈ range Ψ then
      ν' ((((eΨ.symm ⟨_, h⟩).2.1 : ℝ) / 2) • ((eΨ.symm ⟨_, h⟩).1 : ℂ), (eΨ.symm ⟨_, h⟩).2.2)
    else if hs : 0 < (q.1 : ℝ) then h₀ ⟨τ ((q.1 : ℝ) • (q.2.1 : ℂ), q.2.2), hcoreS _ _ _ hs⟩
    else c 1
  have hK0 : ∀ u : Circle, (polarPoint E n (0, u, 1)).1 ∈ K.carrier := fun u => by
    rw [← G.sphereFun_eq_zero_iff, sphereFun_polarPoint]
    simp [squeeze]
  have hQpos : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) → ∀ x : ↥(tubeCore τ)ᶜ,
      (x : ↥(G.rootExteriorBoundary n)) = τ ((s : ℝ) • (u : ℂ), v) → Q (s, u, v) = h₀ x := by
    intro s u v hs x hx
    obtain ⟨x, hx'⟩ := x
    dsimp only at hx
    subst hx
    by_cases h : polarPoint E n (s, u, v) ∈ range Ψ
    · simp only [Q, dif_pos h]
      obtain ⟨⟨u', r, v'⟩, hq⟩ := id h
      rw [show eΨ.symm ⟨_, h⟩ = (u', r, v') from
        (Homeomorph.symm_apply_eq eΨ).2 (Subtype.ext hq.symm)]
      have hσ : 0 < squeeze s := mul_pos hs (by positivity)
      have hg : G.sphereFun (polarPoint E n (s, u, v)).1 ≠ 0 := by
        rw [sphereFun_polarPoint]
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hσ levelRadius_pos).ne')
          (pow_ne_zero _ (Circle.coe_ne_zero v))
      have hr : 0 < (r : ℝ) := by
        refine lt_of_le_of_ne r.2.1 fun hr => hg ?_
        obtain rfl : r = 0 := Subtype.ext hr.symm
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u'
        rw [← hq, hΨ0, hν.2.1 θ]
        exact (G.sphereFun_eq_zero_iff _).2 (mem_iUnion.2 ⟨0, θ, rfl⟩)
      rw [hΨpos u' r v' hr] at hq
      obtain ⟨hq1, hq2⟩ := Prod.ext_iff.1 hq
      dsimp only at hq1 hq2
      set m := ν (u', ((r : ℝ) / 2) • (v' : ℂ))
      obtain ⟨hy, hz⟩ := Prod.ext_iff.1 (hΦτ s u v hs ⟨_, hx'⟩ rfl)
      have hzm : ξ m = (((squeeze s) ^ (n⁻¹ : ℝ) * rootRadius n : ℝ) : ℂ) * v := by
        have hρ : ‖ξ m‖ = (squeeze s) ^ (n⁻¹ : ℝ) * rootRadius n := by
          refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hσ.le _)
            rootRadius_pos.le) hn).1 ?_
          rw [← norm_pow, hξ, hq1, sphereFun_polarPoint, norm_mul, norm_pow, Circle.norm_coe,
            one_pow, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (mul_pos hσ levelRadius_pos).le, mul_pow,
            Real.rpow_inv_natCast_pow hσ.le hn, rootRadius_pow hn]
        rw [← Complex.norm_mul_circleArg (ξ m), hρ, show Complex.circleArg (ξ m) = v from hq2]
      have hm : pre ⟨_, hx'⟩ = m := hpre_eq _ _ (Prod.ext
        (((hjp m).trans (congrArg Subtype.val hq1)).trans hy.symm) (hzm.trans hz.symm))
      change _ = f ⟨pre _, _⟩
      rw [hf]
      dsimp only
      rw [hm]
      exact (hform u' v' ((r : ℝ) / 2) ⟨half_pos hr, by linarith [r.2.2]⟩).symm
    · simp only [Q, dif_neg h, dif_pos hs]
  have hQ0 : ∀ u v, Q (0, u, v) = c (V (u, v)) := fun u v => by
    have hP : Ψ (u, 0, V (u, v)) = polarPoint E n (0, u, v) := by
      refine Prod.ext ((hΨ0 _ _).trans (Subtype.ext ?_)) (hV u v)
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      rw [hν.2.1 θ, ← toFun_rim_zero (E := E)]
      simp [polarPoint, squeeze]
    have h : polarPoint E n (0, u, v) ∈ range Ψ := ⟨_, hP⟩
    simp only [Q, dif_pos h]
    rw [show eΨ.symm ⟨_, h⟩ = (u, 0, V (u, v)) from
      (Homeomorph.symm_apply_eq eΨ).2 (Subtype.ext hP.symm)]
    simp [c]
  have hQc : Continuous Q := by
    rw [← continuousOn_univ, show (univ : Set (I × Circle × Circle)) =
      polarPoint E n ⁻¹' range Ψ ∪ {q | (polarPoint E n q).1 ∉ O} from
      (eq_univ_of_forall fun q => (em ((polarPoint E n q).1 ∈ O)).imp (hrg' q) id).symm]
    have hP1 : Continuous fun q => (polarPoint E n q).1 :=
      continuous_fst.comp (polarPoint E n).continuous
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hΨ.isClosed_range.preimage (polarPoint E n).continuous)
      (hO.isClosed_compl.preimage hP1)
    · rw [continuousOn_iff_continuous_domRestrict]
      let D := polarPoint E n ⁻¹' range Ψ
      let co : D → Circle × I × Circle := fun q => eΨ.symm ⟨polarPoint E n q.1, q.2⟩
      have hco : Continuous co := eΨ.symm.continuous.comp
        (((polarPoint E n).continuous.comp continuous_subtype_val).subtype_mk _)
      refine (ν'.contMDiffOn_toFun.continuousOn.comp_continuous
        (f := fun q : D => ((((co q).2.1 : ℝ) / 2) • ((co q).1 : ℂ), (co q).2.2)) (by fun_prop)
        fun q => hν'.symm.subset ⟨mem_ball_zero_iff.2 ?_, trivial⟩).congr fun q => ?_
      · rw [norm_smul, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (by linarith [(co q).2.1.2.1])]
        linarith [(co q).2.1.2.2]
      · simp only [Function.comp_apply, Set.domRestrict, Q]
        rw [dif_pos (show polarPoint E n q.1 ∈ range Ψ from q.2)]
    · have hpos : ∀ q : I × Circle × Circle, (polarPoint E n q).1 ∉ O → 0 < (q.1 : ℝ) :=
        fun q hq => lt_of_le_of_ne q.1.2.1 fun h => hq (hKO (by
          rw [← G.sphereFun_eq_zero_iff, sphereFun_polarPoint]
          simp [squeeze, ← h]))
      rw [continuousOn_iff_continuous_domRestrict]
      refine (h₀.continuous.comp (Continuous.subtype_mk (τ.continuous.comp
        (by fun_prop : Continuous fun q : {q : I × Circle × Circle |
            (polarPoint E n q).1 ∉ O} => (((q.1.1 : ℝ) • (q.1.2.1 : ℂ)), q.1.2.2))) fun q =>
              hcoreS _ _ _ (hpos q.1 q.2))).congr fun q => ?_
      exact (hQpos _ _ _ (hpos q.1 q.2) ⟨_, hcoreS _ _ _ (hpos q.1 q.2)⟩ rfl).symm
  -- regluing
  obtain ⟨h, hh⟩ := exists_homeomorph_compl_of_polarLimit hτ h₀ hh₀i hfr ⟨Q, hQc⟩ hQpos
    fun u v => ⟨V (u, v), (hQ0 u v).symm⟩
  obtain ⟨H', hH'⟩ := exists_homeomorph_polarRegluing hτ hci h ⟨Q, hQc⟩
    (fun s u v hs x hx => (hQpos s u v hs x hx).trans (hh x).symm) V hVi ℓV
    (fun u => (hℓV u).trans (hV1 u).symm) hQ0
  refine ⟨H'.symm, fun J hJ => ?_⟩
  have hfc : ∀ m, f m ∈ (range c)ᶜ := fun m => by
    rw [hf m, ← hcr]
    exact ψ.map_source (hsrc.symm.subset m.2)
  let k : C(↥((p ⁻¹' K.carrier)ᶜ), ↥(tubeCore τ)ᶜ) :=
    ⟨fun m => h.symm ⟨f m, hfc m⟩, h.symm.continuous.comp (f.continuous.subtype_mk _)⟩
  let valS : C(↥(tubeCore τ)ᶜ, ↥(G.rootExteriorBoundary n)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hk : ∀ m, h₀ (k m) = f m := fun m =>
    (hh (k m)).symm.trans (congrArg Subtype.val (h.apply_symm_apply ⟨f m, hfc m⟩))
  have h1 : (valS.comp k).Homotopic
      ((H'.symm : C(N, ↥(G.rootExteriorBoundary n))).comp f) := by
    have h2 := (ContinuousMap.Homotopic.refl (H'.symm : C(N, ↥(G.rootExteriorBoundary n)))).comp
      (hH'.comp (ContinuousMap.Homotopic.refl k))
    convert h2 using 1
    · exact ContinuousMap.ext fun m => (H'.symm_apply_apply _).symm
    · exact ContinuousMap.ext fun m => congrArg H'.symm ((hk m).symm.trans (hh (k m)).symm)
  refine ((ContinuousMap.Homotopic.refl _).comp h1.symm).trans ⟨⟨⟨fun q => Φ (q.1, k q.2),
    Φ.continuous.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))⟩,
      fun m => Subtype.ext (hΦ0 (k m)), fun m => Subtype.ext ?_⟩⟩
  change (Φ (1, k m)).1 = (J m).1
  rw [hJ, ← hjpre]
  have hm : ψ (pre (k m)) = ψ m := ((hf _).symm.trans (hk m)).trans (hf m)
  rw [ψ.injOn (hsrc.symm.subset (hpreK _)) (hsrc.symm.subset m.2) hm]

end Knot.ConicalTube.CutFunction
