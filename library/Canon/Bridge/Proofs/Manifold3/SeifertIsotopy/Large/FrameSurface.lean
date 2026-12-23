/-
The middles of standard products form a smooth π₁-injective surface of the outside of a tube.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.SmoothFrame
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Regular
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Surfaces of middles of standard products

Disjoint standard products outside a tube have middles that form a smooth two-sided surface of
the outside, each component of which meets the edge. If the fibre on the edge is injective on
groups off the core, so is the surface: each component is an annulus that is homotopic off the
core onto this fibre, as a circle that winds once.

## Main definitions

* `Manifold3.SeifertIsotopy.rimLoop`

## Main results

* `Manifold3.SeifertIsotopy.exists_surface_of_products`
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Canon (manifoldBoundary)
open Path.Homotopic.Quotient (mk mk_map mk_trans mk_symm)

/-- Injectivity on groups passes along paths between base points. -/
theorem injective_map_of_joined {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {x y : X} (h : Joined x y) (hf : Injective (FundamentalGroup.map f x)) :
    Injective (FundamentalGroup.map f y) := by
  rw [Canon.fundamentalGroup_map_injective_iff] at hf ⊢
  obtain ⟨γ⟩ := h
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk l =>
  have h1 := hf (mk ((γ.trans l).trans γ.symm)) (by
    rw [← mk_map, Path.map_trans, Path.map_trans, ← Path.map_symm, mk_trans, mk_trans, mk_symm,
      mk_map l, hq, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm])
  rw [mk_trans, mk_trans, mk_symm] at h1
  calc mk l = (mk γ).symm.trans ((((mk γ).trans (mk l)).trans (mk γ).symm).trans (mk γ)) := by
        simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
    _ = .refl y := by
        rw [h1, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]

/-- Projection off a factor whose loops are trivial is injective on groups. -/
theorem injective_map_fst_of_trivial {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hY : ∀ (y : Y) (q : Path.Homotopic.Quotient y y), q = .refl y) (x : X × Y) :
    Injective (FundamentalGroup.map (ContinuousMap.fst : C(X × Y, X)) x) := by
  rw [Canon.fundamentalGroup_map_injective_iff]
  intro q hq
  obtain ⟨a, b⟩ := x
  rw [← Path.Homotopic.prod_projLeft_projRight q, hY b (Path.Homotopic.projRight q)]
  rw [show Path.Homotopic.projLeft q = .refl a from hq]
  rfl

/-- A middle of finitely many annuli maps to the circle injectively on groups. -/
theorem injective_map_annuli_circle {n : ℕ} (x : (Fin n × I) × Circle) :
    Injective (FundamentalGroup.map (ContinuousMap.snd : C((Fin n × I) × Circle, Circle)) x) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hY : ∀ (y : Fin n × I) (q : Path.Homotopic.Quotient y y), q = .refl y := by
    rintro ⟨i, t⟩ q
    rw [← Path.Homotopic.prod_projLeft_projRight q]
    induction Path.Homotopic.projLeft q using Path.Homotopic.Quotient.ind with | mk γ =>
    rw [show γ = Path.refl i from Path.ext (funext fun s =>
      (PreconnectedSpace.constant inferInstance γ.continuous (x := s) (y := 0)).trans γ.source),
      Subsingleton.elim (Path.Homotopic.projRight q) (.refl t)]
    rfl
  refine Canon.fundamentalGroup_map_injective_of_comp (g := ContinuousMap.id Circle) ?_
  let τ : (Fin n × I) × Circle ≃ₜ Circle × (Fin n × I) := Homeomorph.prodComm _ _
  rw [ContinuousMap.id_comp, show (ContinuousMap.snd : C((Fin n × I) × Circle, Circle)) =
    (ContinuousMap.fst : C(Circle × (Fin n × I), Circle)).comp
      (τ : C((Fin n × I) × Circle, Circle × (Fin n × I))) from rfl]
  intro u v huv
  rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv
  exact (Canon.fundamentalGroup_map_bijective_of_homeomorph _ x).injective
    (injective_map_fst_of_trivial hY _ huv)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {φ : ℂ × Circle → M} {p : ℤ} {h : M → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
  [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] in
/-- A standard product meets the side exactly between its ends, the edge exactly at them. -/
theorem IsStandardProduct.side_iff {e : (Circle × ℝ) × ℝ → M} (he : IsStandardProduct φ p e)
    (hφ : IsOpenEmbedding φ) (hnn : ∀ x, 0 ≤ h x ↔ x ∉ φ '' (ball 0 1 ×ˢ univ))
    (hpos : ∀ x, 0 < h x ↔ x ∉ φ '' (closedBall 0 1 ×ˢ univ)) (z : Circle) (u r : ℝ) :
    (0 ≤ h (e ((z, u), r)) ↔ u ∈ Icc (0 : ℝ) 1) ∧
      (u ∈ Icc (0 : ℝ) 1 → (h (e ((z, u), r)) = 0 ↔ u = 0 ∨ u = 1)) := by
  have hedge : u = 0 ∨ u = 1 → h (e ((z, u), r)) = 0 := fun hu => by
    obtain ⟨a, ha, hae⟩ := he.mem_edge z u r hu
    have ha' : ‖a.1‖ = 1 := mem_sphere_zero_iff_norm.1 ha.1
    refine le_antisymm (not_lt.1 fun hc => (hpos _).1 hc
      ⟨a, ⟨mem_closedBall_zero_iff.2 ha'.le, trivial⟩, hae⟩) ((hnn _).2 ?_)
    rintro ⟨b, hb, hbe⟩
    obtain rfl := hφ.injective (hbe.trans hae.symm)
    linarith [mem_ball_zero_iff.1 hb.1]
  have hmid : 0 < u → u < 1 → 0 < h (e ((z, u), r)) := fun h0 h1 =>
    (hpos _).2 (he.notMem z u r h0 h1)
  refine ⟨⟨fun hu => ?_, fun hu => ?_⟩, fun hu => ⟨fun h0 => ?_, hedge⟩⟩
  · by_contra hc
    rw [mem_Icc, not_and_or, not_le, not_le] at hc
    exact (hnn _).1 hu (he.mem_inner z u r hc)
  · rcases hu.1.eq_or_lt with rfl | h0
    · exact (hedge (.inl rfl)).ge
    rcases hu.2.eq_or_lt with rfl | h1
    · exact (hedge (.inr rfl)).ge
    · exact (hmid h0 h1).le
  · by_contra hc
    rw [not_or] at hc
    exact (hmid (lt_of_le_of_ne hu.1 (Ne.symm hc.1)) (lt_of_le_of_ne hu.2 hc.2)).ne' h0

/-- The fibre on the edge of the tube, off the core. -/
def rimLoop {M : Type*} [TopologicalSpace M] {φ : ℂ × Circle → M} (hφ : IsOpenEmbedding φ)
    (p : ℤ) : C(Circle, ↥(range fun z => φ (0, z))ᶜ) :=
  ⟨fun z => ⟨φ (radialPoint p 1 1 z), fun ⟨w, hw⟩ => by
      have h := congrArg (fun a : ℂ × Circle => ‖a.1‖) (hφ.injective hw)
      simp at h⟩,
    (hφ.continuous.comp (continuous_radialPoint continuous_const continuous_const
      continuous_id)).subtype_mk _⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The surface of middles.** The middles of disjoint standard products form a smooth two-sided
surface of the side; each component meets the edge, and the surface is injective on groups when
the fibre on the edge is so off the core. -/
theorem exists_surface_of_products (hφ : IsOpenEmbedding φ)
    (hnn : ∀ x, 0 ≤ h x ↔ x ∉ φ '' (ball 0 1 ×ˢ univ))
    (hpos : ∀ x, 0 < h x ↔ x ∉ φ '' (closedBall 0 1 ×ˢ univ))
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → M))
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hinv : ∀ r : M → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    (hloop : Injective (FundamentalGroup.map (rimLoop hφ p) 1))
    {n : ℕ} {e : Fin n → (Circle × ℝ) × ℝ → M} (he : ∀ i, IsStandardProduct φ p (e i))
    (hdis : ∀ i j q q', q.1.2 ∈ Icc (0 : ℝ) 1 → q'.1.2 ∈ Icc (0 : ℝ) 1 → e i q = e j q' → i = j) :
    ∃ S : Set {x // 0 ≤ h x}, Canon.IsSmoothTwoSidedSurface S ∧ Canon.IsPi1Injective S ∧
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty) ∧
      Subtype.val '' S = ⋃ i, range fun q : Circle × I => e i ((q.1, (q.2 : ℝ)), 0) := by
  classical
  have hside := fun i => (he i).side_iff hφ hnn hpos
  have hmemI : ∀ i q, 0 ≤ h (e i q) → q.1.2 ∈ Icc (0 : ℝ) 1 := fun i q hq =>
    (hside i q.1.1 q.1.2 q.2).1.1 hq
  have huniq : ∀ i j q q', 0 ≤ h (e i q) → e i q = e j q' → i = j ∧ q = q' := fun i j q q' hq h' => by
    obtain rfl := hdis i j q q' (hmemI i q hq) (hmemI j q' (h' ▸ hq)) h'
    exact ⟨rfl, (he i).isOpenEmbedding.injective h'⟩
  -- the annuli
  let E : (Fin n × I) × Circle → {x // 0 ≤ h x} := fun a =>
    ⟨e a.1.1 ((a.2, (a.1.2 : ℝ)), 0), (hside _ _ _ _).1.2 a.1.2.2⟩
  have hEc : Continuous E := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_prod_of_discrete_left (f := fun b : Fin n × (I × Circle) =>
      e b.1 ((b.2.2, (b.2.1 : ℝ)), 0))).2
        (fun i => (he i).isOpenEmbedding.continuous.comp (by fun_prop)) |>.comp
      (show Continuous fun a : (Fin n × I) × Circle => (a.1.1, (a.1.2, a.2)) by fun_prop)
  have hEi : Injective E := fun a b hab => by
    obtain ⟨h1, h2⟩ := huniq _ _ ((a.2, (a.1.2 : ℝ)), 0) _ (E a).2 (congrArg Subtype.val hab)
    simp only [Prod.mk.injEq, and_true] at h2
    exact Prod.ext (Prod.ext h1 (Subtype.ext h2.2)) h2.1
  set S := range E with hS
  -- the coordinate across
  set U : Set {x // 0 ≤ h x} := {x | ∃ i q, |q.2| < 1 ∧ e i q = x.1} with hU
  let l : {x // 0 ≤ h x} → ℝ := fun x => if hx : x ∈ U then hx.choose_spec.choose.2 else 1
  have hl : ∀ (x : {x // 0 ≤ h x}) i q, |q.2| < 1 → e i q = x.1 → l x = q.2 := fun x i q hq hx => by
    have hxU : x ∈ U := ⟨i, q, hq, hx⟩
    simp only [l, dif_pos hxU]
    refine congrArg Prod.snd (huniq _ _ _ q ?_ (hxU.choose_spec.choose_spec.2.trans hx.symm)).2
    rw [hxU.choose_spec.choose_spec.2]
    exact x.2
  have hUo : IsOpen U := by
    rw [show U = Subtype.val ⁻¹' ⋃ i, e i '' {q | |q.2| < 1} from Set.ext fun x => by simp [U]]
    exact (isOpen_iUnion fun i => (he i).isOpenEmbedding.isOpenMap _
      (isOpen_lt (by fun_prop) continuous_const)).preimage continuous_subtype_val
  have hSU : S = {x ∈ U | l x = 0} := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a.1.1, ((a.2, (a.1.2 : ℝ)), 0), by simp, rfl⟩,
        hl (E a) a.1.1 ((a.2, (a.1.2 : ℝ)), 0) (show |(0 : ℝ)| < 1 by simp) rfl⟩
    · rintro ⟨⟨i, q, hq, hx⟩, h0⟩
      rw [hl x i q hq hx] at h0
      refine ⟨((i, ⟨q.1.2, hmemI i q (hx.symm ▸ x.2)⟩), q.1.1), Subtype.ext ?_⟩
      show e i ((q.1.1, q.1.2), 0) = x.1
      exact (congrArg (fun s => e i ((q.1.1, q.1.2), s)) h0.symm).trans hx
  have hls : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ l U := by
    rintro x ⟨i, q, hq, hx⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hr := (he i).regular q hq.le
    have h1 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => (hr.localInverse y.1).2) x :=
      contMDiff_snd.contMDiffAt.comp x
        ((hx ▸ hr.localInverse_contMDiffAt).comp x hval.contMDiffAt)
    refine h1.congr_of_eventuallyEq ?_
    have hq0 : hr.localInverse x.1 = q := hx ▸ hr.localInverse_left_inv hr.localInverse_mem_target
    have hc : ContinuousAt (fun y : {x // 0 ≤ h x} => |(hr.localInverse y.1).2|) x :=
      (h1.continuousAt).abs
    filter_upwards [hc.eventually_lt_const (show |(hr.localInverse x.1).2| < 1 by rwa [hq0]),
      (hx ▸ hr.localInverse_eventuallyEq_right :
        e i ∘ hr.localInverse =ᶠ[𝓝 x.1] id).comp_tendsto continuous_subtype_val.continuousAt]
      with y hy hy'
    exact hl y i _ hy hy'
  have hScl : IsClosed S := (isCompact_range hEc).isClosed
  refine ⟨S, ⟨hScl, U, l, hUo, hls, hSU, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨⟨i, t⟩, z⟩, rfl⟩
    let Φ : EuclideanSpace ℝ (Fin 2) → {x // 0 ≤ h x} := fun w =>
      ⟨e i ((z, (t : ℝ)), w 0), (hside _ _ _ _).1.2 t.2⟩
    have hΦ0 : Φ 0 = E ((i, t), z) := Subtype.ext rfl
    have hΦ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) Φ 0 := by
      let r : M → {x // 0 ≤ h x} := fun y => if hy : 0 ≤ h y then ⟨y, hy⟩ else E ((i, t), z)
      have hr : ∀ x : {x // 0 ≤ h x}, r x = x := fun x => dif_pos x.2
      have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 3) (fun w => (Φ w).1) 0 := by
        have h0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
            fun w : EuclideanSpace ℝ (Fin 2) => ((z, (t : ℝ)), w 0) :=
          contMDiff_const.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff
        refine MDifferentiableAt.comp (g := e i)
          (f := fun w : EuclideanSpace ℝ (Fin 2) => ((z, (t : ℝ)), w 0)) _ ?_
          (h0.mdifferentiableAt (by simp))
        exact ((he i).regular _ (by simp)).mdifferentiableAt (by simp)
      have h2 : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3)
          (r ∘ fun w => (Φ w).1) univ 0 := MDifferentiableWithinAt.comp _
        ((hinv r hr _ (Φ 0).2).mdifferentiableWithinAt (by simp)) h1.mdifferentiableWithinAt
        fun w _ => (Φ w).2
      exact (mdifferentiableWithinAt_univ.1 h2).congr_of_eventuallyEq
        (Eventually.of_forall fun w => (hr (Φ w)).symm)
    refine ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) Φ 0 (EuclideanSpace.single 0 1),
      fun hb => Canon.mfderiv_apply_zero_of_eventually_mem_boundary hΦ
        (Eventually.of_forall fun w => ?_) _, fun h0 => ?_⟩
    · rw [← Canon.manifoldBoundary_eq_boundary, hbd] at hb ⊢
      exact ((hside i z t (w 0)).2 t.2).2 (((hside i z t 0).2 t.2).1 hb)
    · have hlU : E ((i, t), z) ∈ U := (hSU.subset (mem_range_self _)).1
      have h1 := (((hls.contMDiffAt (hUo.mem_nhds hlU)).mdifferentiableAt
        (by simp)).hasMFDerivAt)
      rw [← hΦ0] at h1 h0
      have h2 := h1.comp (0 : EuclideanSpace ℝ (Fin 2)) hΦ.hasMFDerivAt
      have h3 : HasFDerivAt (l ∘ Φ) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
          (0 : EuclideanSpace ℝ (Fin 2)) := by
        refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_of_eventuallyEq ?_
        have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | |w 0| < 1} :=
          isOpen_lt ((PiLp.continuous_apply 2 _ 0).abs) continuous_const
        filter_upwards [hopen.mem_nhds (show |(0 : EuclideanSpace ℝ (Fin 2)) 0| < 1 by simp)]
          with w hw
        exact hl (Φ w) i ((z, (t : ℝ)), w 0) hw rfl
      have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h3.hasMFDerivAt)
        (EuclideanSpace.single 0 1)
      have h5 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = (1 : ℝ) := by
        simp
      exact one_ne_zero (h5.symm.trans (h4.symm.trans h0))
  · -- injective on groups: off the core onto the fibre on the edge
    choose a d hd hrim using fun i => (he i).rim
    choose s hs using fun i => Circle.exp_surjective (a i)
    let C : Set M := (range fun z => φ (0, z))ᶜ
    have hC : ∀ x, 0 ≤ h x → x ∈ C := fun x hx ⟨w, hw⟩ =>
      (hnn x).1 hx ⟨(0, w), ⟨by simp, trivial⟩, hw⟩
    let P : C((Fin n × I) × Circle, C) :=
      ⟨fun q => ⟨(E q).1, hC _ (E q).2⟩, (continuous_subtype_val.comp hEc).subtype_mk _⟩
    have hdis' : ∀ {Z : Type} [TopologicalSpace Z] {g : Fin n × Z → M},
        (∀ i, Continuous fun z => g (i, z)) → Continuous g := fun hg =>
      continuous_prod_of_discrete_left.2 hg
    let F : C((Fin n × I) × Circle, Circle) :=
      ⟨fun q => q.2 ^ d q.1.1, (continuous_prod_of_discrete_left
        (f := fun b : Fin n × Circle => b.2 ^ d b.1)).2 (fun i => continuous_zpow (d i))
        |>.comp (show Continuous fun q : (Fin n × I) × Circle => (q.1.1, q.2) by fun_prop)⟩
    have hP : P.Homotopic ((rimLoop hφ p).comp F) := by
      refine ContinuousMap.Homotopic.trans (g := ⟨fun q => ⟨e q.1.1 ((q.2, (0 : ℝ)), 0),
          hC _ ((hside _ _ _ _).1.2 ⟨le_rfl, zero_le_one⟩)⟩,
        ((hdis' (g := fun b : Fin n × Circle => e b.1 ((b.2, 0), 0)) fun i =>
          (he i).isOpenEmbedding.continuous.comp (by fun_prop)).comp
        (show Continuous fun q : (Fin n × I) × Circle => (q.1.1, q.2) by fun_prop)).subtype_mk _⟩)
        ?_ ?_
      · exact ⟨{
          toFun := fun q => ⟨e q.2.1.1 ((q.2.2, (1 - (q.1 : ℝ)) * q.2.1.2), 0),
            hC _ ((hside _ _ _ _).1.2 ⟨mul_nonneg (sub_nonneg.2 q.1.2.2) q.2.1.2.2.1,
              mul_le_one₀ (sub_le_self 1 q.1.2.1) q.2.1.2.2.1 q.2.1.2.2.2⟩)⟩
          continuous_toFun := ((hdis' (g := fun b : Fin n × (I × I × Circle) =>
              e b.1 ((b.2.2.2, (1 - (b.2.1 : ℝ)) * b.2.2.1), 0)) fun i =>
              (he i).isOpenEmbedding.continuous.comp (by fun_prop)).comp
            (show Continuous fun q : I × (Fin n × I) × Circle =>
              (q.2.1.1, (q.1, q.2.1.2, q.2.2)) by fun_prop)).subtype_mk _
          map_zero_left := fun q => Subtype.ext (by simp [P, E])
          map_one_left := fun q => Subtype.ext (by simp) }⟩
      · exact ⟨{
          toFun := fun q => ⟨φ (radialPoint p 1 (Circle.exp ((1 - (q.1 : ℝ)) * s q.2.1.1))
              (q.2.2 ^ d q.2.1.1)), fun ⟨w, hw⟩ => by
            have h' := congrArg (fun a : ℂ × Circle => ‖a.1‖) (hφ.injective hw)
            simp at h'⟩
          continuous_toFun := ((hdis' (g := fun b : Fin n × (I × Circle) =>
              φ (radialPoint p 1 (Circle.exp ((1 - (b.2.1 : ℝ)) * s b.1)) (b.2.2 ^ d b.1))) fun i =>
              hφ.continuous.comp (continuous_radialPoint continuous_const (by fun_prop)
                ((continuous_zpow (d i)).comp continuous_snd))).comp
            (show Continuous fun q : I × (Fin n × I) × Circle =>
              (q.2.1.1, (q.1, q.2.2)) by fun_prop)).subtype_mk _
          map_zero_left := fun q => Subtype.ext (by simp [hrim, hs])
          map_one_left := fun q => Subtype.ext (by simp [rimLoop, F]) }⟩
    have hF : ∀ x, Injective (FundamentalGroup.map F x) := fun x => by
      let τ : (Fin n × I) × Circle ≃ₜ (Fin n × I) × Circle :=
        { toFun := fun q => (q.1, q.2 ^ d q.1.1)
          invFun := fun q => (q.1, q.2 ^ d q.1.1)
          left_inv := fun q => Prod.ext rfl (by rcases hd q.1.1 with h | h <;> simp [h])
          right_inv := fun q => Prod.ext rfl (by rcases hd q.1.1 with h | h <;> simp [h])
          continuous_toFun := continuous_fst.prodMk F.continuous
          continuous_invFun := continuous_fst.prodMk F.continuous }
      rw [show F = (ContinuousMap.snd : C((Fin n × I) × Circle, Circle)).comp
        (τ : C((Fin n × I) × Circle, (Fin n × I) × Circle)) from ContinuousMap.ext fun q => rfl]
      intro u v huv
      rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv
      exact (Canon.fundamentalGroup_map_bijective_of_homeomorph τ x).injective
        (injective_map_annuli_circle _ huv)
    have hPinj : ∀ x, Injective (FundamentalGroup.map P x) := fun x => by
      refine Canon.fundamentalGroup_map_injective_of_homotopic hP.symm fun u v huv => hF x ?_
      rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv
      refine injective_map_of_joined ?_ hloop huv
      obtain ⟨u, hu⟩ := Circle.exp_surjective (F x)
      exact ⟨⟨⟨fun t => Circle.exp ((t : ℝ) * u), by fun_prop⟩, by simp, by simp [hu]⟩⟩
    intro x
    let j : C(S, (Fin n × I) × Circle) :=
      ⟨(hEc.isClosedEmbedding hEi).isEmbedding.toHomeomorph.symm,
        (hEc.isClosedEmbedding hEi).isEmbedding.toHomeomorph.symm.continuous⟩
    refine Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨fun y => ⟨y.1, hC _ y.2⟩, continuous_subtype_val.subtype_mk _⟩ :
        C({x // 0 ≤ h x}, C))) ?_
    rw [show ((⟨fun y => ⟨y.1, hC _ y.2⟩, continuous_subtype_val.subtype_mk _⟩ :
          C({x // 0 ≤ h x}, C))).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S, {x // 0 ≤ h x})) = P.comp j from
      ContinuousMap.ext fun y => Subtype.ext (congrArg (fun w : S => (w.1.1 : M))
        ((hEc.isClosedEmbedding hEi).isEmbedding.toHomeomorph.apply_symm_apply y).symm)]
    intro u v huv
    rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv
    exact (Canon.fundamentalGroup_map_bijective_of_homeomorph
      (hEc.isClosedEmbedding hEi).isEmbedding.toHomeomorph.symm x).injective (hPinj _ huv)
  · rintro _ ⟨⟨⟨i, t⟩, z⟩, rfl⟩
    refine ⟨E ((i, 0), z), ?_, hbd.ge ?_⟩
    · have hc : Continuous fun s : I => E ((i, s), z) := hEc.comp (by fun_prop)
      exact (isPreconnected_range hc).subset_connectedComponentIn ⟨t, rfl⟩
        (range_subset_iff.2 fun s => mem_range_self _) ⟨0, rfl⟩
    · exact ((hside i z 0 0).2 ⟨le_rfl, zero_le_one⟩).2 (.inl rfl)
  · ext y
    simp only [mem_image, mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q.1.1, (q.2, q.1.2), rfl⟩
    · rintro ⟨i, q, rfl⟩
      exact ⟨_, ⟨((i, q.2), q.1), rfl⟩, rfl⟩

end Manifold3.SeifertIsotopy
