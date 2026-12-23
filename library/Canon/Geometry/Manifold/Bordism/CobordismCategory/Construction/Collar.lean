import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Defs
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
open Set Topology
open Manifold ClosedOrientedManifold
open scoped Manifold ContDiff
universe u
local notation "𝓑" k:max =>
  ModelWithCorners.prod (𝓡 k) (𝓡∂ 1)
local notation "ℍ" k:max =>
  ModelProd (EuclideanSpace ℝ (Fin k)) (EuclideanHalfSpace 1)
namespace BordismConstruction
variable (n : ℕ)

namespace Collaring

/-- If `F` is injective on an open set `U` and a local diffeomorphism at each of its points, then
`F '' U` is open and `F` has a smooth inverse there. -/
theorem exists_inverse {E₁ E₂ H₁ H₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {P Q : Type*} [TopologicalSpace P] [ChartedSpace H₁ P]
    [TopologicalSpace Q] [ChartedSpace H₂ Q] [Nonempty P]
    {F : P → Q} {U : Set P} (hU : IsOpen U) (hFU : InjOn F U)
    (hdiff : ∀ p ∈ U, IsLocalDiffeomorphAt I₁ I₂ ∞ F p) :
    ∃ G : Q → P, IsOpen (F '' U) ∧ ContMDiffOn I₂ I₁ ∞ G (F '' U) ∧
      MapsTo G (F '' U) U ∧ (∀ q ∈ F '' U, F (G q) = q) ∧
      (∀ p ∈ U, G (F p) = p) ∧ ContMDiffOn I₁ I₂ ∞ F U := by
  have himg : IsOpen (F '' U) := by
    have hlh : IsLocalHomeomorphOn F U :=
      IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := I₁) (J := I₂) (n := ∞)
        fun p => hdiff p p.2
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [← hlh.map_nhds_eq hp]
    exact Filter.image_mem_map (hU.mem_nhds hp)
  have hmaps : MapsTo (Function.invFunOn F U) (F '' U) U :=
    fun q hq => Function.invFunOn_mem hq
  have hsec : ∀ q ∈ F '' U, F (Function.invFunOn F U q) = q :=
    fun q hq => Function.invFunOn_eq hq
  have hsmooth : ContMDiffOn I₂ I₁ ∞ (Function.invFunOn F U) (F '' U) := by
    rintro _ ⟨p, hp, rfl⟩
    have hD := hdiff p hp
    have hcont : ContinuousAt hD.localInverse (F p) := hD.localInverse_contMDiffAt.continuousAt
    have hback : hD.localInverse (F p) = p :=
      hD.localInverse_left_inv hD.localInverse_mem_target
    have hnear : ∀ᶠ w in 𝓝 (F p), hD.localInverse w ∈ U := by
      apply hcont.preimage_mem_nhds
      rw [hback]
      exact hU.mem_nhds hp
    have hdom : ∀ᶠ w in 𝓝 (F p), w ∈ hD.localInverse.source :=
      IsOpen.mem_nhds hD.localInverse_open_source hD.localInverse_mem_source
    -- near `F p` the chosen inverse is the local one, by injectivity on `U`
    refine ContMDiffAt.contMDiffWithinAt
      (hD.localInverse_contMDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [hnear, hdom] with w hwU hwS
    have hw : w ∈ F '' U := ⟨_, hwU, hD.localInverse_right_inv hwS⟩
    exact hFU (hmaps hw) hwU ((hsec w hw).trans (hD.localInverse_right_inv hwS).symm)
  exact ⟨Function.invFunOn F U, himg, hsmooth, hmaps, hsec,
    fun p hp => hFU.leftInvOn_invFunOn hp,
    fun p hp => ContMDiffAt.contMDiffWithinAt (hdiff p hp).contMDiffAt⟩

/-- The rescaling `t ↦ ε t / (1 + t)`, which maps `[0, ∞)` diffeomorphically onto `[0, ε)`. -/
def resc (ε : ℝ) (t : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  (𝓡∂ 1).symm ((ε / (1 + t.1 0)) • t.1)

/-- The map `s ↦ s / (ε - s)`, which undoes `resc ε` on `[0, ε)`. -/
def rescInv (ε : ℝ) (t : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  (𝓡∂ 1).symm ((ε - t.1 0)⁻¹ • t.1)

lemma symm_val {y : EuclideanSpace ℝ (Fin 1)} (hy : 0 ≤ y 0) : ((𝓡∂ 1).symm y).1 = y := by
  refine (𝓡∂ 1).right_inv ?_
  rw [range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq]
  exact hy

lemma resc_val {ε : ℝ} (hε : 0 < ε) (t : EuclideanHalfSpace 1) :
    (resc ε t).1 = (ε / (1 + t.1 0)) • t.1 := by
  have ht := t.2
  refine symm_val ?_
  rw [PiLp.smul_apply, smul_eq_mul]
  positivity

lemma rescInv_val {ε : ℝ} (t : EuclideanHalfSpace 1) (hh : t.1 0 < ε) :
    (rescInv ε t).1 = (ε - t.1 0)⁻¹ • t.1 := by
  have ht := t.2
  have hgap : 0 < ε - t.1 0 := sub_pos.2 hh
  refine symm_val ?_
  rw [PiLp.smul_apply, smul_eq_mul]
  positivity

lemma resc_lt {ε : ℝ} (hε : 0 < ε) (t : EuclideanHalfSpace 1) : (resc ε t).1 0 < ε := by
  have ht := t.2
  have hpos : 0 < 1 + t.1 0 := by positivity
  rw [resc_val hε, PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
  nlinarith

lemma resc_zero {ε : ℝ} (hε : 0 < ε) : resc ε 0 = 0 := by
  refine Subtype.ext ?_
  rw [resc_val hε]
  exact smul_zero _

lemma rescInv_resc {ε : ℝ} (hε : 0 < ε) (t : EuclideanHalfSpace 1) :
    rescInv ε (resc ε t) = t := by
  have ht := t.2
  have hne : (1 + t.1 0) ≠ 0 := by positivity
  refine Subtype.ext ?_
  rw [rescInv_val _ (resc_lt hε t), resc_val hε, smul_smul]
  rw [PiLp.smul_apply, smul_eq_mul]
  convert one_smul ℝ t.1 using 2
  field_simp
  ring

lemma resc_rescInv {ε : ℝ} (hε : 0 < ε) (t : EuclideanHalfSpace 1) (hh : t.1 0 < ε) :
    resc ε (rescInv ε t) = t := by
  have ht := t.2
  have hgap : 0 < ε - t.1 0 := by linarith
  refine Subtype.ext ?_
  rw [resc_val hε, rescInv_val t hh, smul_smul, PiLp.smul_apply, smul_eq_mul]
  convert one_smul ℝ t.1 using 2
  field_simp
  ring

lemma contMDiff_resc {r : ℝ} (hr : 0 < r) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (resc r) := by
  have hcoord : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hden : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 1) => 1 + v 0) :=
    contDiff_const.add hcoord
  -- the formula is smooth on the open set `v > -1` of the line
  have hline : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (fun v : EuclideanSpace ℝ (Fin 1) => (r / (1 + v 0)) • v) {v | -1 < v 0} := by
    apply ContDiffOn.contMDiffOn
    refine ContDiffOn.smul (f := fun v : EuclideanSpace ℝ (Fin 1) => r / (1 + v 0)) ?_
      contDiffOn_id
    apply ContDiffOn.div contDiffOn_const hden.contDiffOn
    intro v hv
    have hv' : -1 < v 0 := hv
    have hpos : 0 < 1 + v 0 := by linarith
    exact hpos.ne'
  have hhalf := hline.comp_contMDiff ((𝓡∂ 1).contMDiff (n := ∞)) (fun t => by
    have ht := t.2
    show -1 < t.1 0
    linarith)
  refine (𝓡∂ 1).contMDiffOn_symm.comp_contMDiff hhalf fun t => ?_
  have ht := t.2
  rw [range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq]
  show 0 ≤ ((r / (1 + t.1 0)) • t.1) 0
  rw [PiLp.smul_apply, smul_eq_mul]
  positivity

lemma contMDiffOn_rescInv (r : ℝ) :
    ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ (rescInv r) {t | t.1 0 < r} := by
  have hcoord : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hden : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 1) => r - v 0) :=
    contDiff_const.sub hcoord
  -- the formula is smooth on the open set `v < r` of the line
  have hline : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (fun v : EuclideanSpace ℝ (Fin 1) => (r - v 0)⁻¹ • v) {v | v 0 < r} := by
    apply ContDiffOn.contMDiffOn
    refine ContDiffOn.smul (f := fun v : EuclideanSpace ℝ (Fin 1) => (r - v 0)⁻¹) ?_
      contDiffOn_id
    apply ContDiffOn.inv hden.contDiffOn
    intro v hv
    have hv' : v 0 < r := hv
    have hpos : 0 < r - v 0 := by linarith
    exact hpos.ne'
  have hhalf := hline.comp ((𝓡∂ 1).contMDiff (n := ∞)).contMDiffOn (s := {t | t.1 0 < r})
    (fun t ht => by exact ht)
  refine (𝓡∂ 1).contMDiffOn_symm.comp hhalf fun t ht => ?_
  have ht0 := t.2
  have htr : t.1 0 < r := ht
  have hgap : 0 < r - t.1 0 := by linarith
  rw [mem_preimage, range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq]
  show 0 ≤ ((r - t.1 0)⁻¹ • t.1) 0
  rw [PiLp.smul_apply, smul_eq_mul]
  positivity

/-- Every open set of the half-line containing `0` contains `[0, δ)` for some `δ > 0`. -/
lemma exists_lt_subset {A : Set (EuclideanHalfSpace 1)} (hA : IsOpen A) (hzero : 0 ∈ A) :
    ∃ δ > 0, ∀ t : EuclideanHalfSpace 1, t.1 0 < δ → t ∈ A := by
  obtain ⟨B, hB, rfl⟩ := isOpen_induced_iff.1 hA
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hB 0 hzero
  refine ⟨r, hr, fun t ht => hball ?_⟩
  have ht0 := t.2
  rw [Metric.mem_ball, dist_zero_right]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg ht0]
  exact ht

/-- Being a local diffeomorphism at a point is an open condition on the point. -/
lemma isOpen_setOf_isLocalDiffeomorphAt
    {A : Type*} [TopologicalSpace A] [ChartedSpace (ℍ n) A]
    {B : Type*} [TopologicalSpace B] [ChartedSpace (ℍ n) B] (F : A → B) :
    IsOpen {a | IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ F a} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨Φ, ha, he⟩ =>
    Filter.mem_of_superset (Φ.open_source.mem_nhds ha) fun _ hb => ⟨Φ, hb, he⟩

/-- From a map `F` to `X × [0, ∞)` with `F (i x) = (x, 0)` that is a local diffeomorphism at the
points of the end `i`, one gets a collar of `i` contained in any prescribed neighbourhood `N` of
the end. -/
theorem exists_isCollar_of_map (X : ClosedOrientedManifold.{u} n) [Nonempty X]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    (i : X → M) (hi : Continuous i) (F : M → X × EuclideanHalfSpace 1)
    (hFi : ∀ x, F (i x) = (x, 0))
    (hF : ∀ x, IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ F (i x))
    (N : Set M) (hN : IsOpen N) (hiN : ∀ x, i x ∈ N) :
    ∃ k, IsCollar n i k ∧ k.target ⊆ N := by
  have hM : Nonempty M := Nonempty.map i inferInstance
  have hT2 : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {p : EuclideanSpace ℝ (Fin 1) // 0 ≤ p 0})
  -- `F` is injective on the compact end, hence on a neighbourhood of it
  have hend : InjOn F (range i) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [hFi, hFi] at hab
    exact congrArg i (Prod.mk.inj hab).1
  obtain ⟨A, hA, hiA, hinj⟩ := hend.exists_isOpen_superset (isCompact_range hi)
    (by
      rintro _ ⟨x, rfl⟩
      exact (hF x).contMDiffAt.continuousAt)
    (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨Φ, hx, he⟩ := hF x
      refine ⟨Φ.source, Φ.open_source.mem_nhds hx, fun a ha b hb hab => ?_⟩
      exact Φ.toPartialEquiv.injOn ha hb (by rw [← he ha, ← he hb]; exact hab))
  -- shrink to an open set `D` inside `N` on which `F` has a smooth inverse `G`
  set D : Set M := A ∩ N ∩ {p | IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ F p}
  have hD : IsOpen D :=
    (hA.inter hN).inter (isOpen_setOf_isLocalDiffeomorphAt n F)
  have hiD : ∀ x, i x ∈ D :=
    fun x => ⟨⟨hiA (mem_range_self x), hiN x⟩, hF x⟩
  obtain ⟨G, himg, hGs, hGD, hFG, hGF, hFs⟩ :=
    exists_inverse hD (hinj.mono fun p hp => hp.1.1) (fun p hp => hp.2)
  -- by compactness of `X` the image of `D` contains a whole strip `X × [0, δ)`
  have hcpt : IsCompact (univ : Set X) := isCompact_univ
  have hpt : IsCompact ({0} : Set (EuclideanHalfSpace 1)) := isCompact_singleton
  have hslice : (univ : Set X) ×ˢ ({0} : Set (EuclideanHalfSpace 1)) ⊆ F '' D := by
    rintro ⟨x, _⟩ ⟨-, rfl⟩
    exact ⟨i x, hiD x, hFi x⟩
  obtain ⟨P, Q, -, hQ, hP, hzero, hPQ⟩ := generalized_tube_lemma hcpt hpt himg hslice
  obtain ⟨δ, hδ, hstrip⟩ := exists_lt_subset hQ (hzero rfl)
  have hmem : ∀ q : X × EuclideanHalfSpace 1, (q.1, resc δ q.2) ∈ F '' D :=
    fun q => hPQ ⟨hP (mem_univ q.1), hstrip _ (resc_lt hδ q.2)⟩
  set L : Set (EuclideanHalfSpace 1) := {t | t.1 0 < δ}
  have hL : IsOpen L := isOpen_lt (by fun_prop) continuous_const
  -- the collar is `G` precomposed with the rescaling of the half-line
  refine ⟨{ toFun := fun q => G (q.1, resc δ q.2)
            invFun := fun p => ((F p).1, rescInv δ (F p).2)
            source := univ
            target := D ∩ F ⁻¹' (univ ×ˢ L)
            map_source' := fun q _ => ⟨hGD (hmem q), by
              rw [mem_preimage, hFG _ (hmem q)]
              exact ⟨mem_univ _, resc_lt hδ q.2⟩⟩
            map_target' := fun p _ => mem_univ ((F p).1, rescInv δ (F p).2)
            left_inv' := fun q _ => by
              simp only [hFG _ (hmem q), rescInv_resc hδ]
            right_inv' := fun p hp => by
              simp only
              rw [resc_rescInv hδ _ hp.2.2, Prod.mk.eta]
              exact hGF p hp.1
            open_source := isOpen_univ
            open_target := hFs.continuousOn.isOpen_inter_preimage hD (isOpen_univ.prod hL)
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ },
    ⟨rfl, fun x => ?_⟩, fun p hp => hp.1.1.2⟩
  · exact (hGs.comp_contMDiff
      (contMDiff_fst.prodMk ((contMDiff_resc hδ).comp contMDiff_snd)) hmem).contMDiffOn
  · have hF' : ContMDiffOn (𝓑 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ F (D ∩ F ⁻¹' (univ ×ˢ L)) :=
      hFs.mono inter_subset_left
    exact (contMDiff_fst.comp_contMDiffOn hF').prodMk
      ((contMDiffOn_rescInv δ).comp (contMDiff_snd.comp_contMDiffOn hF') fun p hp => hp.2.2)
  · show G (x, resc δ 0) = i x
    rw [resc_zero hδ, ← hFi x]
    exact hGF (i x) (hiD x)

/-- Disjoint collars of the two ends of a cobordism, both ends being nonempty. The restriction is
needed: for `A` empty and `V` nonempty there is no function `V → A × [0, ∞)` to serve as
`c.invFun`. -/
def Collars' : Prop :=
  ∀ (A B : ClosedOrientedManifold.{u} n) (V : Cobordism A B), Nonempty A → Nonempty B →
    ∃ c d, IsCollar n V.inclIn c ∧ IsCollar n V.inclOut d ∧ Disjoint c.target d.target

/-- Every neighbourhood of a nonempty incoming end contains a collar of that end. -/
def InCollar : Prop :=
  ∀ (A B : ClosedOrientedManifold.{u} n) (V : Cobordism A B), Nonempty A →
    ∀ N : Set V.W, IsOpen N → range V.inclIn ⊆ N →
      ∃ k, IsCollar n V.inclIn k ∧ k.target ⊆ N

/-- Existence of a normal map at a nonempty incoming end: a map from the cobordism to
`A × [0, ∞)` that is `a ↦ (a, 0)` on the end and a local diffeomorphism at each point of it. -/
def InNormal : Prop :=
  ∀ (A B : ClosedOrientedManifold.{u} n) (V : Cobordism A B), Nonempty A →
    ∃ F : V.W → A × EuclideanHalfSpace 1,
      (∀ a, F (V.inclIn a) = (a, 0)) ∧
        ∀ a, IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ F (V.inclIn a)

theorem inCollar_of_inNormal (hnormal : InNormal.{u} n) :
    InCollar.{u} n := by
  intro A B V hne N hN hrange
  have hcont := V.isSmoothEmbedding_inclIn.isEmbedding.continuous
  obtain ⟨F, hF, hdiff⟩ := hnormal A B V hne
  exact exists_isCollar_of_map n A V.inclIn hcont F hF hdiff N hN
    fun a => hrange (mem_range_self a)

theorem collars'_of_inCollar (hcollar : InCollar.{u} n) :
    Collars'.{u} n := by
  intro A B V hneA hneB
  have hcptIn : IsCompact (range V.inclIn) :=
    isCompact_range V.isSmoothEmbedding_inclIn.isEmbedding.continuous
  have hcptOut : IsCompact (range V.inclOut) :=
    isCompact_range V.isSmoothEmbedding_inclOut.isEmbedding.continuous
  -- separate the two compact ends, then collar the outgoing one as the incoming end of the dual
  obtain ⟨P, Q, hP, hQ, hinP, houtQ, hPQ⟩ :=
    SeparatedNhds.of_isCompact_isCompact hcptIn hcptOut V.disjoint_range
  obtain ⟨c, hc, hcP⟩ := hcollar A B V hneA P hP hinP
  obtain ⟨d, hd, hdQ⟩ := hcollar B A V.dual hneB Q hQ houtQ
  exact ⟨c, d, hc, hd, hPQ.mono hcP hdQ⟩

/-- Let `j` embed `S` in `E` as a hyperplane, let `p` be a left inverse of `j`, and let `q ≠ 0`
vanish on the image of `j`. Then the pair `(p, q)` is injective. -/
lemma injective_prod_of_retract {E S G : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup S] [Module ℝ S]
    [AddCommGroup G] [Module ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ S]
    (j : S →ₗ[ℝ] E) (p : E →ₗ[ℝ] S) (q : E →ₗ[ℝ] G)
    (hcodim : Module.finrank ℝ E = Module.finrank ℝ S + 1)
    (hpj : ∀ s, p (j s) = s) (hqj : ∀ s, q (j s) = 0)
    (hqne : q ≠ 0) : Function.Injective (p.prod q) := by
  have hleft : Function.LeftInverse p j := hpj
  have hdimj := LinearMap.finrank_range_of_inj hleft.injective
  have hrank := LinearMap.finrank_range_add_finrank_ker q
  have hrange : 0 < Module.finrank ℝ (LinearMap.range q) := by
    refine Nat.pos_of_ne_zero fun h0 => hqne ?_
    rwa [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
  have hsub : LinearMap.range j ≤ LinearMap.ker q := by
    rintro _ ⟨s, rfl⟩
    exact LinearMap.mem_ker.2 (hqj s)
  -- By counting dimensions, the image of `j` is the whole kernel of `q`.
  have hker : LinearMap.range j = LinearMap.ker q :=
    Submodule.eq_of_le_of_finrank_le hsub (by omega)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hpv : p v = 0 := congrArg Prod.fst hv
  have hqv : q v = 0 := congrArg Prod.snd hv
  have hvj : v ∈ LinearMap.range j := by
    rw [hker]
    exact LinearMap.mem_ker.2 hqv
  obtain ⟨s, rfl⟩ := hvj
  have hs : s = 0 := (hpj s).symm.trans hpv
  rw [hs, map_zero]

/-- A point of the half-line is a boundary point exactly when its coordinate vanishes. -/
lemma mem_boundary_halfSpace (t : EuclideanHalfSpace 1) :
    t ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ↔ t.1 0 = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff]
  rw [extChartAt, chartAt_self_eq, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [eq_comm]

/-- For `t ≥ 0`, the point of the half-line with coordinate `t`. -/
def hq (t : ℝ) : EuclideanHalfSpace 1 :=
  (𝓡∂ 1).symm (t • EuclideanSpace.single 0 1)

lemma hq_val {t : ℝ} (ht : 0 ≤ t) : (hq t).1 = t • EuclideanSpace.single 0 1 := by
  refine symm_val ?_
  simpa using ht

/-- The map `(r, τ)` into `Y × [0, ∞)`, used as the normal map of an end. -/
def nmap {Y W : Type*} (r : W → Y) (τ : W → ℝ) (x : W) : Y × EuclideanHalfSpace 1 :=
  (r x, hq (τ x))

lemma contMDiffOn_hq {M : Type*} [TopologicalSpace M] [ChartedSpace (ℍ n) M]
    {f : M → ℝ} {D : Set M} (hf : ContMDiffOn (𝓑 n) 𝓘(ℝ) ∞ f D)
    (hpos : ∀ p ∈ D, 0 ≤ f p) :
    ContMDiffOn (𝓑 n) (𝓡∂ 1) ∞ (fun p => hq (f p)) D := by
  have hline : ContDiff ℝ ∞
      (fun s : ℝ => s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    contDiff_id.smul contDiff_const
  have hcomp := hline.contMDiff.comp_contMDiffOn hf
  refine (𝓡∂ 1).contMDiffOn_symm.comp hcomp ?_
  intro p hp
  rw [mem_preimage, range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq]
  simpa using hpos p hp

/-- Assuming the inverse function theorem, `(ρ, f)` is a local diffeomorphism at points of the end
when `ρ` is a retraction onto the end and `f ≥ 0` is a function whose zero set is the boundary and
whose derivative does not vanish there. -/
theorem isLocalDiffeomorphAt_nmap (hinv : LocalDiffeo.{u} n)
    (X : ClosedOrientedManifold.{u} n) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
    (i : X → M) (a : X) (hi : MDifferentiableAt (𝓡 n) (𝓑 n) i a)
    (D : Set M) (hD : IsOpen D) (haD : i a ∈ D)
    (ρ : M → X) (hρ : ContMDiffOn (𝓑 n) (𝓡 n) ∞ ρ D) (hρi : ∀ x, ρ (i x) = x)
    (f : M → ℝ) (hf : ContMDiffOn (𝓑 n) 𝓘(ℝ) ∞ f D) (hpos : ∀ p ∈ D, 0 ≤ f p)
    (hbd : ∀ p ∈ D, f p = 0 ↔ p ∈ (𝓑 n).boundary M) (hfi : ∀ x, f (i x) = 0)
    (hdf : mfderiv (𝓑 n) 𝓘(ℝ) f (i a) ≠ 0) :
    IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ (nmap ρ f) (i a) := by
  have hnhds : D ∈ 𝓝 (i a) := hD.mem_nhds haD
  have hsmooth := contMDiffOn_hq n hf hpos
  have hfd : MDifferentiableAt (𝓑 n) (𝓡∂ 1) (fun p => hq (f p)) (i a) :=
    (hsmooth.contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hρd : MDifferentiableAt (𝓑 n) (𝓡 n) ρ (i a) :=
    (hρ.contMDiffAt hnhds).mdifferentiableAt (by simp)
  refine hinv M (X × EuclideanHalfSpace 1) (nmap ρ f) D (i a) hD haD (hρ.prodMk hsmooth) ?_ ?_
  · -- The derivative is injective, by linear algebra.
    have hfinX : FiniteDimensional ℝ (TangentSpace (𝓡 n) a) := inferInstanceAs
      (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    have hfinM : FiniteDimensional ℝ (TangentSpace (𝓑 n) (i a)) := inferInstanceAs
      (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)))
    have hmodel : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
        = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by simp
    have hdim : Module.finrank ℝ (TangentSpace (𝓑 n) (i a)) =
        Module.finrank ℝ (TangentSpace (𝓡 n) a) + 1 := hmodel
    have hretr : ∀ v, mfderiv (𝓑 n) (𝓡 n) ρ (i a) (mfderiv (𝓡 n) (𝓑 n) i a v) = v := by
      intro v
      have hchain := mfderiv_comp a hρd hi
      have hid : ρ ∘ i = id := funext hρi
      rw [hid, mfderiv_id] at hchain
      exact (congrArg (fun A => A v) hchain).symm
    have hkill : ∀ v, mfderiv (𝓑 n) (𝓡∂ 1) (fun p => hq (f p)) (i a)
        (mfderiv (𝓡 n) (𝓑 n) i a v) = 0 := by
      intro v
      have hchain := mfderiv_comp a hfd hi
      have hconst : (fun p => hq (f p)) ∘ i = fun _ => hq 0 := funext fun x => by simp [hfi]
      rw [hconst, mfderiv_const] at hchain
      exact (congrArg (fun A => A v) hchain).symm
    have hne : (mfderiv (𝓑 n) (𝓡∂ 1) (fun p => hq (f p)) (i a)).toLinearMap ≠ 0 := by
      intro hzero
      apply hdf
      -- `f` is the coordinate of `hq ∘ f` near the end, so its derivative would vanish too.
      have hproj : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
      have hval := hproj.contMDiff.comp ((𝓡∂ 1).contMDiff (n := ∞))
      have hcoord : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (fun t : EuclideanHalfSpace 1 => t.1 0)
          (hq (f (i a))) :=
        (hval.mdifferentiableAt (by simp) :)
      have hfac : f =ᶠ[𝓝 (i a)] (fun t : EuclideanHalfSpace 1 => t.1 0) ∘ fun p => hq (f p) := by
        filter_upwards [hnhds] with p hp
        simp [hq_val (hpos p hp)]
      rw [hfac.mfderiv_eq, mfderiv_comp (i a) hcoord hfd]
      refine ContinuousLinearMap.ext ?_
      intro w
      have hw := congrArg (fun A : _ →ₗ[ℝ] _ => A w) hzero
      simp only [ContinuousLinearMap.coe_coe, LinearMap.zero_apply] at hw
      rw [ContinuousLinearMap.comp_apply, hw, map_zero]
      rfl
    show Function.Injective (mfderiv (𝓑 n) (𝓑 n) (fun p => (ρ p, hq (f p))) (i a))
    rw [mfderiv_prodMk hρd hfd]
    exact injective_prod_of_retract (mfderiv (𝓡 n) (𝓑 n) i a).toLinearMap
      (mfderiv (𝓑 n) (𝓡 n) ρ (i a)).toLinearMap
      (mfderiv (𝓑 n) (𝓡∂ 1) (fun p => hq (f p)) (i a)).toLinearMap hdim hretr hkill hne
  · -- Boundary points correspond to boundary points.
    intro p hp
    rw [ModelWithCorners.boundary_of_boundaryless_left, ← hbd p hp]
    show f p = 0 ↔ (ρ p ∈ univ ∧ hq (f p) ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1))
    rw [mem_boundary_halfSpace, hq_val (hpos p hp)]
    simp

/-- Near the incoming end there is a smooth nonnegative function that vanishes exactly on the
boundary and has nonzero derivative at every point of the end. -/
def TauEx : Prop :=
  ∀ (A B : ClosedOrientedManifold.{u} n) (V : Cobordism A B),
    ∃ (D : Set V.W) (f : V.W → ℝ), IsOpen D ∧ range V.inclIn ⊆ D ∧
      ContMDiffOn (𝓑 n) 𝓘(ℝ) ∞ f D ∧ (∀ p ∈ D, 0 ≤ f p) ∧
      (∀ p ∈ D, f p = 0 ↔ p ∈ (𝓑 n).boundary V.W) ∧
      ∀ a, mfderiv (𝓑 n) 𝓘(ℝ) f (V.inclIn a) ≠ 0

/-- A nonempty incoming end is a smooth retract of some open neighbourhood. -/
def RetrEx : Prop :=
  ∀ (A B : ClosedOrientedManifold.{u} n) (V : Cobordism A B), Nonempty A →
    ∃ (D : Set V.W) (ρ : V.W → A), IsOpen D ∧ range V.inclIn ⊆ D ∧
      ContMDiffOn (𝓑 n) (𝓡 n) ∞ ρ D ∧ ∀ a, ρ (V.inclIn a) = a

lemma hq_zero : hq 0 = 0 := by
  apply Subtype.ext
  rw [hq_val le_rfl, zero_smul]
  rfl

theorem inNormal_of (hinv : LocalDiffeo.{u} n) (hfun : TauEx.{u} n)
    (hretr : RetrEx.{u} n) : InNormal.{u} n := by
  intro A B V hne
  obtain ⟨P, ρ, hP, hinP, hρ, hρi⟩ := hretr A B V hne
  obtain ⟨Q, f, hQ, hinQ, hf, hpos, hbd, hdf⟩ := hfun A B V
  have hfi : ∀ a, f (V.inclIn a) = 0 := by
    intro a
    exact (hbd _ (hinQ ⟨a, rfl⟩)).2 (V.range_union ▸ Or.inl ⟨a, rfl⟩)
  refine ⟨nmap ρ f, ?_, ?_⟩
  · intro a
    simp [nmap, hρi, hfi, hq_zero]
  · intro a
    have hi : MDifferentiableAt (𝓡 n) (𝓑 n) V.inclIn a :=
      V.isSmoothEmbedding_inclIn.isImmersion.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    exact isLocalDiffeomorphAt_nmap n hinv A V.inclIn a hi (P ∩ Q) (hP.inter hQ)
      ⟨hinP ⟨a, rfl⟩, hinQ ⟨a, rfl⟩⟩ ρ (hρ.mono inter_subset_left) hρi f
      (hf.mono inter_subset_right) (fun p hp => hpos p hp.2) (fun p hp => hbd p hp.2) hfi (hdf a)

theorem collars'_of (hinv : LocalDiffeo.{u} n) (hfun : TauEx.{u} n)
    (hretr : RetrEx.{u} n) : Collars'.{u} n :=
  collars'_of_inCollar n (inCollar_of_inNormal n (inNormal_of n hinv hfun hretr))

/-- A smooth map `e` on a smoothly embedded end extends smoothly near each point of the end. The
extension composes `e` with a local left inverse of `i`, read off from the charts in which the
immersion `i` is a linear inclusion. -/
lemma exists_local_ext (X : ClosedOrientedManifold.{u} n) {M : Type u}
    [TopologicalSpace M] [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
    {i : X → M} (hi : IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ i)
    {k : ℕ} {e : X → EuclideanSpace ℝ (Fin k)}
    (hsm : ContMDiff (𝓡 n) (𝓡 k) ∞ e) (a : X) :
    ∃ D ∈ 𝓝 (i a), ∃ g : M → EuclideanSpace ℝ (Fin k),
      ContMDiffOn (𝓑 n) (𝓡 k) ∞ g D ∧ ∀ x, i x ∈ D → g (i x) = e x := by
  have him := hi.isImmersion.isImmersionAt a
  have ha : a ∈ him.domChart.source := him.mem_domChart_source
  obtain ⟨G, hG, hGsource⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 him.domChart.open_source
  -- The linear projection inverting the normal form of `i`.
  let pr : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp him.equiv.symm.toContinuousLinearMap
  have hcod := him.codChart.contMDiffOn_extend (n := ∞) him.codChart_mem_maximalAtlas
  have hdom := contMDiffOn_extend_symm (n := ∞) him.domChart_mem_maximalAtlas
  rw [← him.domChart.extend_target'] at hdom
  have hpr : ∀ x ∈ him.domChart.source,
      pr (him.codChart.extend (𝓑 n) (i x)) = him.domChart.extend (𝓡 n) x := by
    intro x hx
    have hform := him.writtenInCharts
      ((him.domChart.extend (𝓡 n)).map_source (by rwa [him.domChart.extend_source]))
    simp only [Function.comp_apply] at hform
    rw [him.domChart.extend_left_inv hx] at hform
    show (him.equiv.symm (him.codChart.extend (𝓑 n) (i x))).1 = _
    rw [hform, ContinuousLinearEquiv.symm_apply_apply]
  set D := G ∩ (him.codChart.source ∩
    him.codChart.extend (𝓑 n) ⁻¹' (pr ⁻¹' (him.domChart.extend (𝓡 n)).target))
  refine ⟨D, ?_,
    fun p => e ((him.domChart.extend (𝓡 n)).symm (pr (him.codChart.extend (𝓑 n) p))), ?_, ?_⟩
  · refine (hG.inter (hcod.continuousOn.isOpen_inter_preimage him.codChart.open_source
      (him.domChart.isOpen_extend_target.preimage pr.continuous))).mem_nhds
      ⟨by rw [← mem_preimage, hGsource]; exact ha, him.mem_codChart_source, ?_⟩
    rw [mem_preimage, mem_preimage, hpr a ha]
    exact (him.domChart.extend (𝓡 n)).map_source (by rwa [him.domChart.extend_source])
  · refine hsm.comp_contMDiffOn (hdom.comp (pr.contDiff.contMDiff.comp_contMDiffOn
      (hcod.mono fun p hp => hp.2.1)) fun p hp => hp.2.2)
  · intro x hx
    have hxs : x ∈ him.domChart.source := by
      rw [← hGsource]
      exact hx.1
    simp only [hpr x hxs, him.domChart.extend_left_inv hxs]

/-- From the hypothesis `Retract`, a neighbourhood of the incoming end retracts smoothly onto it:
extend the Euclidean embedding of the end by a partition of unity, then apply the retraction. -/
theorem retrEx_of_retract (hretract : Retract.{u} n) :
    RetrEx.{u} n := by
  intro A B V hne
  obtain ⟨k, e, D, ρ, he, hD, hmem, hρe, hext⟩ := hretract A
  obtain ⟨σ, hρσ, hσ⟩ := hext (Classical.arbitrary A)
  have hcont : Continuous V.inclIn := V.isSmoothEmbedding_inclIn.isEmbedding.continuous
  have hclosed : IsClosed (range V.inclIn) := (isCompact_range hcont).isClosed
  -- The values allowed at `p`: prescribed by `e` on the end, arbitrary elsewhere.
  let allowed : V.W → Set (EuclideanSpace ℝ (Fin k)) :=
    fun p => {w | ∀ a, V.inclIn a = p → w = e a}
  have hconvex : ∀ p, Convex ℝ (allowed p) := by
    intro p v hv w hw s t hs ht hst a ha
    rw [hv a ha, hw a ha, Convex.combo_self hst]
  have hlocal : ∀ p : V.W, ∃ P ∈ 𝓝 p, ∃ g : V.W → EuclideanSpace ℝ (Fin k),
      ContMDiffOn (𝓑 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (⊤ : ℕ∞) g P ∧
        ∀ p' ∈ P, g p' ∈ allowed p' := by
    intro p
    by_cases hp : p ∈ range V.inclIn
    · obtain ⟨a, rfl⟩ := hp
      obtain ⟨P, hP, g, hg, hge⟩ := exists_local_ext n A V.isSmoothEmbedding_inclIn he a
      refine ⟨P, hP, g, hg, ?_⟩
      intro p' hp' b hb
      subst hb
      exact hge b hp'
    · exact ⟨(range V.inclIn)ᶜ, hclosed.isOpen_compl.mem_nhds hp, fun _ => 0, contMDiffOn_const,
        fun p' hp' b hb => absurd ⟨b, hb⟩ hp'⟩
  obtain ⟨Φ, hΦ⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local (𝓑 n) hconvex hlocal
  have hΦe : ∀ a, Φ (V.inclIn a) = e a := fun a => hΦ (V.inclIn a) a rfl
  refine ⟨Φ ⁻¹' D, fun p => σ (Φ p), hD.preimage Φ.contMDiff.continuous, ?_,
    hσ.comp Φ.contMDiff.contMDiffOn fun p hp => hp, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [mem_preimage, hΦe]
    exact hmem a
  · intro a
    show σ (Φ (V.inclIn a)) = a
    rw [hΦe]
    exact (hρσ ⟨e a, hmem a⟩).trans (hρe a)

/-- The last coordinate of a chart of a manifold with boundary is nonnegative, and it is positive
precisely at the interior points. -/
lemma inward_coord {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
    (b p : M) (hp : p ∈ (chartAt (ℍ n) b).source) :
    0 ≤ (extChartAt (𝓑 n) b p).2 0 ∧
      (p ∈ (𝓑 n).interior M ↔ 0 < (extChartAt (𝓑 n) b p).2 0) := by
  -- the interior of the model half-space
  have hint : interior (range (𝓑 n)) = univ ×ˢ {v : EuclideanSpace ℝ (Fin 1) | 0 < v 0} := by
    have hhalf : interior {v : EuclideanSpace ℝ (Fin 1) | 0 ≤ v 0} = {v | 0 < v 0} := by
      calc interior {v : EuclideanSpace ℝ (Fin 1) | 0 ≤ v 0}
          = interior (range (𝓡∂ 1)) := by rw [range_modelWithCornersEuclideanHalfSpace]
        _ = {v | 0 < v 0} := interior_range_modelWithCornersEuclideanHalfSpace 1
    have hfst : range (𝓡 n) = univ := ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 n)
    rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace, hfst,
      interior_prod_eq, interior_univ, hhalf]
  constructor
  · have hmem : extChartAt (𝓑 n) b p ∈ range (𝓑 n) :=
      extChartAt_target_subset_range b ((extChartAt (𝓑 n) b).map_source (by simpa using hp))
    rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace] at hmem
    exact hmem.2
  · -- being interior may be tested in the chart at `b` instead of the one at `p`
    have hchange := (𝓑 n).mem_interior_range_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (ℍ n) p) (chart_mem_atlas (ℍ n) b) (mem_chart_source (ℍ n) p) hp
    have hsrc : p ∈ ((chartAt (ℍ n) b).extend (𝓑 n)).source := by
      rwa [(chartAt (ℍ n) b).extend_source]
    have hin := ((chartAt (ℍ n) b).extend (𝓑 n)).map_source hsrc
    rw [(chartAt (ℍ n) b).extend_target] at hin
    have htarget : (chartAt (ℍ n) b).extend (𝓑 n) p ∈
          interior ((chartAt (ℍ n) b).extend (𝓑 n)).target ↔
        (chartAt (ℍ n) b).extend (𝓑 n) p ∈ interior (range (𝓑 n)) := by
      have hopen := (chartAt (ℍ n) b).open_target.preimage (𝓑 n).continuous_symm
      rw [(chartAt (ℍ n) b).extend_target, interior_inter, hopen.interior_eq, mem_inter_iff]
      exact ⟨fun h => h.2, fun h => ⟨hin.1, h⟩⟩
    rw [ModelWithCorners.interior, mem_ofPred_eq,
      ModelWithCorners.isInteriorPoint_iff]
    refine hchange.trans (htarget.trans ?_)
    rw [hint]
    simp [extChartAt]

/-- A manifold with boundary carries a smooth function which is zero on the boundary and positive
on the interior. -/
theorem exists_boundary_function {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ℍ n) W] [IsManifold (𝓑 n) ∞ W]
    [T2Space W] [SigmaCompactSpace W] :
    ∃ f : W → ℝ, ContMDiff (𝓑 n) 𝓘(ℝ) ∞ f ∧
      ∀ p, (p ∈ (𝓑 n).boundary W → f p = 0) ∧
        (p ∈ (𝓑 n).interior W → 0 < f p) := by
  -- the admissible values at each point; they form a convex set
  let allowed : W → Set ℝ := fun p => {r | (p ∈ (𝓑 n).boundary W → r = 0) ∧
    (p ∈ (𝓑 n).interior W → 0 < r)}
  have hray : Convex ℝ (Ioi (0 : ℝ)) := convex_Ioi 0
  have hconvex : ∀ p, Convex ℝ (allowed p) := by
    rintro p r ⟨hr0, hr1⟩ r' ⟨hr0', hr1'⟩ s t hs ht hst
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hr0 h, hr0' h]
      simp
    · exact hray (mem_Ioi.2 (hr1 h)) (mem_Ioi.2 (hr1' h)) hs ht hst
  -- locally, the last chart coordinate is admissible
  have hlocal : ∀ b : W, ∃ P ∈ 𝓝 b, ∃ g : W → ℝ,
      ContMDiffOn (𝓑 n) 𝓘(ℝ) (⊤ : ℕ∞) g P ∧ ∀ p ∈ P, g p ∈ allowed p := by
    intro b
    let coord : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ _ _)
    refine ⟨(chartAt (ℍ n) b).source,
      (chartAt (ℍ n) b).open_source.mem_nhds (mem_chart_source _ b),
      fun p => coord (extChartAt (𝓑 n) b p),
      coord.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt, ?_⟩
    intro p hp
    have hinward := inward_coord n b p hp
    refine ⟨fun hbd => ?_, fun hi => hinward.2.1 hi⟩
    change (extChartAt (𝓑 n) b p).2 0 = 0
    refine le_antisymm (not_lt.1 fun hlt => ?_) hinward.1
    exact ((𝓑 n).isInteriorPoint_iff_not_isBoundaryPoint p).1 (hinward.2.2 hlt) hbd
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓑 n) hconvex hlocal
  exact ⟨f, f.contMDiff, hf⟩

/-- At every point of a chart domain, the last coordinate of the chart has nonzero derivative. -/
lemma mfderiv_inward_ne_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
    (b p : M) (hp : p ∈ (chartAt (ℍ n) b).source) :
    mfderiv (𝓑 n) 𝓘(ℝ) (fun q => (extChartAt (𝓑 n) b q).2 0) p ≠ 0 := by
  intro hzero
  let coord : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have hcoord : MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ)
      coord (extChartAt (𝓑 n) b p) :=
    coord.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have hchart : MDifferentiableAt (𝓑 n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) (extChartAt (𝓑 n) b) p :=
    (contMDiffAt_extChartAt' (n := ∞) hp).mdifferentiableAt (by simp)
  change mfderiv (𝓑 n) 𝓘(ℝ) (coord ∘ extChartAt (𝓑 n) b) p = 0 at hzero
  rw [mfderiv_comp p hcoord hchart, mfderiv_eq_fderiv, coord.fderiv] at hzero
  -- the chart has invertible derivative, so some tangent vector maps to the inward normal
  obtain ⟨T, hT⟩ := isInvertible_mfderiv_extChartAt (I := 𝓑 n) (x := b) (y := p)
    (by simpa using hp)
  rw [← hT] at hzero
  let normal : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
      (extChartAt (𝓑 n) b p) := ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)
  have hval := congrArg (fun A => A (T.symm normal)) hzero
  erw [ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hval
  erw [zero_apply] at hval
  change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 at hval
  simp at hval

/-- Where all the functions `gⱼ` vanish, the sum `Σ aⱼ gⱼ` has derivative `Σ aⱼ dgⱼ`. -/
lemma hasMFDerivAt_sum_mul_of_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℍ n) M] {J : Type} (S : Finset J)
    (a g : J → M → ℝ) (x : M)
    (da dg : J → TangentSpace (𝓑 n) x →L[ℝ] ℝ)
    (ha : ∀ j ∈ S, HasMFDerivAt (𝓑 n) 𝓘(ℝ) (a j) x (da j))
    (hg : ∀ j ∈ S, HasMFDerivAt (𝓑 n) 𝓘(ℝ) (g j) x (dg j))
    (hgx : ∀ j ∈ S, g j x = 0) :
    HasMFDerivAt (𝓑 n) 𝓘(ℝ) (∑ j ∈ S, a j * g j : M → ℝ) x
      (∑ j ∈ S, a j x • dg j : TangentSpace (𝓑 n) x →L[ℝ] ℝ) := by
  -- the extra terms of the product rule vanish
  have hdrop : (∑ j ∈ S, a j x • dg j : TangentSpace (𝓑 n) x →L[ℝ] ℝ) =
      ∑ j ∈ S, (a j x • dg j + g j x • da j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hgx j hj, zero_smul, add_zero]
  have hleibniz := HasMFDerivAt.sum (E' := ℝ) (t := S) (f := fun j => a j * g j)
    (f' := fun j => a j x • dg j + g j x • da j) fun j hj => (ha j hj).mul (hg j hj)
  rw [hdrop]
  exact hleibniz

end Collaring

/-- Both ends, when nonempty, have collars. The inputs are the inverse function theorem, the
retraction for closed manifolds, and a boundary defining function whose derivative does not vanish
along the incoming end. -/
theorem collars (hinv : LocalDiffeo.{u} n) (hretract : Retract.{u} n)
    (hfun : Collaring.TauEx.{u} n) :
    Collaring.Collars'.{u} n :=
  Collaring.collars'_of n hinv hfun (Collaring.retrEx_of_retract n hretract)

/-- A vector lies in the model half-space if and only if its last coordinate is nonnegative. -/
lemma tau_mem_range (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    v ∈ range (𝓑 n) ↔ 0 ≤ v.2 0 := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace,
    ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 n)]
  simp

/-- Let `g` be nonnegative near `b` with `g b = 0`. If the derivative of `g` at `b` is nonzero,
then it is positive on the inward normal of the chart at `b`. -/
lemma tau_deriv_pos {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℍ n) M] [IsManifold (𝓑 n) ∞ M]
    {g : M → ℝ} {b : M}
    {A : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ}
    (hg : HasMFDerivAt (𝓑 n) 𝓘(ℝ) g b A) (hgb : g b = 0)
    (hnear : ∀ᶠ p in 𝓝 b, 0 ≤ g p) (hA : A ≠ 0) :
    0 < A ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) := by
  set y := extChartAt (𝓑 n) b b
  have hy : 0 ≤ y.2 0 :=
    (tau_mem_range n y).1 (extChartAt_target_subset_range b (mem_extChartAt_target b))
  have hhalf : Convex ℝ (range (𝓑 n)) := by
    intro v hv w hw s t hs ht _
    rw [tau_mem_range] at hv hw ⊢
    simp only [Prod.snd_add, Prod.smul_snd,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs hv) (mul_nonneg ht hw)
  -- read in the chart, `g` has a local minimum at `y` on the half-space
  have hmin : IsLocalMinOn (writtenInExtChartAt (𝓑 n) 𝓘(ℝ) b g) (range (𝓑 n)) y := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := 𝓑 n) b] at hnear
    filter_upwards [hnear] with q hq
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.comp_apply, id, y, extChartAt_to_inv, hgb]
    exact hq
  -- so `A` is nonnegative on every vector that does not leave the half-space
  have hdir : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
      0 ≤ y.2 0 + w.2 0 → 0 ≤ A w := by
    intro w hw
    refine hmin.hasFDerivWithinAt_nonneg hg.2 ?_
    refine mem_posTangentConeAt_of_segment_subset
      (hhalf.segment_subset ((tau_mem_range n y).2 hy) ?_)
    rw [tau_mem_range]
    simpa using hw
  -- tangential vectors can be reversed, hence lie in the kernel
  have htan : ∀ v : EuclideanSpace ℝ (Fin n), A (v, 0) = 0 := by
    intro v
    have hneg : A (-v, 0) = - A (v, 0) := by
      rw [← map_neg]; congr 1; simp
    have hplus := hdir (v, 0) (by simpa using hy)
    have hminus := hdir (-v, 0) (by simpa using hy)
    linarith
  have hnormal := hdir ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)
    (by simp; linarith)
  -- were `A` zero on the normal as well, it would be zero
  refine lt_of_le_of_ne hnormal fun hz => hA (ContinuousLinearMap.ext fun v => ?_)
  have hsplit : v = (v.1, 0) +
      (v.2 0) • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) := by
    refine Prod.ext (by simp) ?_
    ext i
    fin_cases i
    simp
  rw [hsplit, map_add, map_smul, htan, ← hz]
  simp

/-- If every `gⱼ` is zero at `x`, then `Σ aⱼ dgⱼ` is the derivative of `Σ aⱼ gⱼ` at `x`. Here the
index type may live in any universe. -/
lemma tau_hasMFDerivAt_sum {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℍ n) M] {J : Type*} (S : Finset J)
    (a g : J → M → ℝ) (x : M)
    (da dg : J → TangentSpace (𝓑 n) x →L[ℝ] ℝ)
    (ha : ∀ j ∈ S, HasMFDerivAt (𝓑 n) 𝓘(ℝ) (a j) x (da j))
    (hg : ∀ j ∈ S, HasMFDerivAt (𝓑 n) 𝓘(ℝ) (g j) x (dg j))
    (hgx : ∀ j ∈ S, g j x = 0) :
    HasMFDerivAt (𝓑 n) 𝓘(ℝ) (∑ j ∈ S, a j * g j : M → ℝ) x
      (∑ j ∈ S, a j x • dg j : TangentSpace (𝓑 n) x →L[ℝ] ℝ) := by
  have hdrop : (∑ j ∈ S, a j x • dg j : TangentSpace (𝓑 n) x →L[ℝ] ℝ) =
      ∑ j ∈ S, (a j x • dg j + g j x • da j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hgx j hj, zero_smul, add_zero]
  -- the product rule, summed over subsets of `S` by induction
  have hleibniz : ∀ T ⊆ S, HasMFDerivAt (𝓑 n) 𝓘(ℝ) (∑ j ∈ T, a j * g j : M → ℝ) x
      (∑ j ∈ T, (a j x • dg j + g j x • da j) : TangentSpace (𝓑 n) x →L[ℝ] ℝ) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      iterate 2 rw [Finset.sum_empty]
      exact hasMFDerivAt_const (I := 𝓑 n) (I' := 𝓘(ℝ)) (0 : ℝ) x
    | insert j T hj ih =>
      intro hsub
      have hjS : j ∈ S := hsub (Finset.mem_insert_self _ _)
      have hTS : T ⊆ S := fun i hi => hsub (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact ((ha j hjS).mul (hg j hjS)).add (ih hTS)
  rw [hdrop]
  exact hleibniz S subset_rfl

/-- A defining function for the boundary, built as `Σ λᵢ κᵢ`. Here `κᵢ` is the inward coordinate
in the chart at `i`, and the `λᵢ` form a smooth partition of unity subordinate to the sources of
these charts. -/
theorem tau_tauEx :
    Collaring.TauEx.{u} n := by
  intro Y₀ Y₁ W
  let height : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let κ : W.W → W.W → ℝ := fun a z => (extChartAt (𝓑 n) a z).2 0
  -- Properties of a single inward coordinate on its chart.
  have κ_smooth : ∀ a z, z ∈ (chartAt (ℍ n) a).source →
      ContMDiffAt (𝓑 n) 𝓘(ℝ) ∞ (κ a) z := by
    intro a z hz
    have hon : ContMDiffOn (𝓑 n) 𝓘(ℝ) ∞ (κ a) (chartAt (ℍ n) a).source :=
      height.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
    exact hon.contMDiffAt ((chartAt (ℍ n) a).open_source.mem_nhds hz)
  have κ_nonneg : ∀ a z, z ∈ (chartAt (ℍ n) a).source → 0 ≤ κ a z :=
    fun a z hz => (Collaring.inward_coord n a z hz).1
  have κ_zero : ∀ a z, z ∈ (chartAt (ℍ n) a).source → z ∈ (𝓑 n).boundary W.W →
      κ a z = 0 := by
    intro a z hz hb
    refine le_antisymm (not_lt.1 fun hlt => ?_) (κ_nonneg a z hz)
    exact ((𝓑 n).isInteriorPoint_iff_not_isBoundaryPoint z).1
      ((Collaring.inward_coord n a z hz).2.2 hlt) hb
  -- Glue the coordinates together.
  have hcover : (univ : Set W.W) ⊆ ⋃ a : W.W, (chartAt (ℍ n) a).source := by
    intro z _
    exact mem_iUnion_of_mem z (mem_chart_source (ℍ n) z)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓑 n) isClosed_univ
    (fun a : W.W => (chartAt (ℍ n) a).source) (fun a => (chartAt (ℍ n) a).open_source) hcover
  let τ : W.W → ℝ := fun z => ∑ᶠ a, ρ a z • κ a z
  -- Near each point the sum is finite, and some weight is positive.
  have hloc : ∀ x : W.W, ∃ s : Finset W.W, ∃ N ∈ 𝓝 x,
      (∀ z ∈ N, ∀ a ∈ s, z ∈ (chartAt (ℍ n) a).source) ∧
      (∀ z ∈ N, τ z = ∑ a ∈ s, ρ a z * κ a z) ∧ ∀ z ∈ N, ∃ a ∈ s, 0 < ρ a z := by
    intro x
    obtain ⟨s, N, hN, hsub, hsupp⟩ := ρ.toPartitionOfUnity.exists_finset_nhds_support_subset
      hρ.toPartitionOfUnity (fun a => (chartAt (ℍ n) a).open_source) x
    refine ⟨s, N, hN, fun z hz a ha => mem_iInter₂.1 (hsub hz) a ha, fun z hz => ?_,
      fun z hz => ?_⟩
    · have hweights := hsupp z hz
      refine finsum_eq_sum_of_support_subset _ ?_
      exact (Function.support_smul_subset_left _ _).trans hweights
    · have hone : ∑ a ∈ s, ρ a z = 1 := by
        have hfin : ∑ᶠ a, ρ a z = ∑ a ∈ s, ρ a z :=
          finsum_eq_sum_of_support_subset _ (hsupp z hz)
        exact hfin.symm.trans (ρ.sum_eq_one (mem_univ z))
      by_contra hno
      have hle : ∑ a ∈ s, ρ a z ≤ 0 :=
        Finset.sum_nonpos fun a ha => not_lt.1 fun hlt => hno ⟨a, ha, hlt⟩
      linarith
  have hτ_sign : ∀ z : W.W,
      0 ≤ τ z ∧ (z ∈ (𝓑 n).boundary W.W ↔ τ z = 0) := by
    intro z
    obtain ⟨s, N, hN, hsrc, hτN, hwt⟩ := hloc z
    have hz := mem_of_mem_nhds hN
    have hterm : ∀ a ∈ s, 0 ≤ ρ a z * κ a z :=
      fun a ha => mul_nonneg (ρ.nonneg a z) (κ_nonneg a z (hsrc z hz a ha))
    rw [hτN z hz]
    refine ⟨Finset.sum_nonneg hterm, ⟨fun hb => ?_, fun hsum => ?_⟩⟩
    · refine Finset.sum_eq_zero fun a ha => ?_
      rw [κ_zero a z (hsrc z hz a ha) hb, mul_zero]
    · by_contra hb
      have hint : z ∈ (𝓑 n).interior W.W := by
        rw [← ModelWithCorners.compl_boundary]
        exact hb
      obtain ⟨a, ha, hρa⟩ := hwt z hz
      have hκa : 0 < κ a z := (Collaring.inward_coord n a z (hsrc z hz a ha)).2.1 hint
      have hlt := Finset.sum_pos' hterm ⟨a, ha, mul_pos hρa hκa⟩
      linarith
  refine ⟨univ, τ, isOpen_univ, subset_univ _, ?_, ?_, ?_, fun y => ?_⟩
  · exact (ρ.contMDiff_finsum_smul fun a z hz => κ_smooth a z (hρ a hz)).contMDiffOn
  · intro z _
    exact (hτ_sign z).1
  · intro z _
    exact (hτ_sign z).2.symm
  -- At an incoming boundary point, the derivative is positive on an inward vector.
  set x := W.inclIn y
  have hx_bd : x ∈ (𝓑 n).boundary W.W :=
    W.range_union ▸ mem_union_left _ ⟨y, rfl⟩
  obtain ⟨s, N, hN, hsrc, hτN, hwt⟩ := hloc x
  have hx := mem_of_mem_nhds hN
  have hκ0 : ∀ a ∈ s, κ a x = 0 := fun a ha => κ_zero a x (hsrc x hx a ha) hx_bd
  have hS := tau_hasMFDerivAt_sum n s (fun a => ρ a) κ x (fun a => mfderiv (𝓑 n) 𝓘(ℝ) (ρ a) x)
    (fun a => mfderiv (𝓑 n) 𝓘(ℝ) (κ a) x)
    (fun a _ => ((ρ a).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt)
    (fun a ha => ((κ_smooth a x (hsrc x hx a ha)).mdifferentiableAt (by simp)).hasMFDerivAt) hκ0
  have hT : HasMFDerivAt (𝓑 n) 𝓘(ℝ) τ x _ := hS.congr_of_eventuallyEq (by
    filter_upwards [hN] with z hz
    rw [hτN z hz, Finset.sum_apply]
    rfl)
  rw [hT.mfderiv]
  intro hzero
  let slope (a : W.W) :
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    mfderiv (𝓑 n) 𝓘(ℝ) (κ a) x
  let inward : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1)
  have hslope : ∀ a ∈ s, 0 < slope a inward := by
    intro a ha
    have hxa := hsrc x hx a ha
    refine tau_deriv_pos n ((κ_smooth a x hxa).mdifferentiableAt (by simp)).hasMFDerivAt
      (hκ0 a ha) ?_ (Collaring.mfderiv_inward_ne_zero n a x hxa)
    filter_upwards [(chartAt (ℍ n) a).open_source.mem_nhds hxa] with z hz
    exact κ_nonneg a z hz
  obtain ⟨b, hb, hρb⟩ := hwt x hx
  have hpos := Finset.sum_pos' (s := s) (f := fun a => ρ a x * slope a inward)
    (fun a ha => mul_nonneg (ρ.nonneg a x) (hslope a ha).le)
    ⟨b, hb, mul_pos hρb (hslope b hb)⟩
  have heval : (∑ a ∈ s, ρ a x • slope a) inward = 0 :=
    congrArg (fun L : TangentSpace (𝓑 n) x →L[ℝ] ℝ => L inward) hzero
  rw [sum_apply] at heval
  simp only [smul_apply, smul_eq_mul] at heval
  exact hpos.ne' heval

theorem collar1 (hinv : LocalDiffeo.{u} n) (hretract : Retract.{u} n) :
    Collar1.{u} n := by
  have hnormal := Collaring.inNormal_of n hinv (tau_tauEx n)
    (Collaring.retrEx_of_retract n hretract)
  have hin := Collaring.inCollar_of_inNormal n hnormal
  intro Y₀ Y₁ W O hO
  refine ⟨?_, ?_⟩
  · exact fun hne hsub => hin Y₀ Y₁ W hne O hO hsub
  · -- The outgoing end is the incoming end of the dual bordism.
    exact fun hne hsub => hin Y₁ Y₀ W.dual hne O hO hsub

end BordismConstruction
