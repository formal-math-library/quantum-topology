import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The defect map of a fibrewise submanifold

A fibrewise submanifold `S` of `E × V → V` is the zero set, near itself, of a map `g` into `E`,
smooth along fibres, whose derivative along the fibre at a point of `S` is a projection with
kernel the tangent space of the member: a convex combination of the defects of graphs over
tangent spaces.  By uniqueness of implicit functions the composite of the map with any
reparametrisation along which the family is smooth is jointly smooth.

## Main definitions

* `HigherBord.IsSmoothFamilyOn`: the family has jointly smooth equations over a set of parameters.

## Main results

* `HigherBord.span_tangentConeAt_eq_ker`
* `HigherBord.exists_defectMap`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {n : ℕ} {S : Set (E × V)}

/-- Near each of its points over `U` the family is cut out regularly along the fibres by an
equation which is smooth jointly in the point and the parameter. -/
def IsSmoothFamilyOn (n : ℕ) (S : Set (E × V)) (U : Set V) : Prop :=
  ∀ p ∈ S, p.2 ∈ U → ∃ (c : ℕ) (f : E × V → Fin c → ℝ) (W : Set (E × V)), IsOpen W ∧ p ∈ W ∧
    c + n = Module.finrank ℝ E ∧ ContDiffOn ℝ ∞ f W ∧
    (∀ q ∈ W, Function.Surjective (fibreDeriv f q)) ∧ ∀ q ∈ W, (q ∈ S ↔ f q = 0)

/-- The tangent space of a member is the kernel of the derivative along the fibre of an equation
vanishing on the family, when that kernel is small enough. -/
theorem span_tangentConeAt_eq_ker [FiniteDimensional ℝ E] {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {P : Type*} [TopologicalSpace P] {S : Set (E × P)}
    (hS : IsFibrewiseSubmanifold n S) {q : E × P} (hq : q ∈ S) {f : E × P → G} {A : E →L[ℝ] G}
    (hd : HasFDerivAt (fun e ↦ f (e, q.2)) A q.1) (hf : ∀ᶠ x in 𝓝 q, x ∈ S → f x = 0)
    (hA : Module.finrank ℝ (LinearMap.ker A.toLinearMap) ≤ n) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) = LinearMap.ker A.toLinearMap := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 fun y hy ↦ ?_)
    (hA.trans (hS.finrank_span_tangentConeAt hq).ge)
  set s := {e | (e, q.2) ∈ S}
  have hev : ∀ᶠ e in 𝓝 q.1, e ∈ s → f (e, q.2) = 0 :=
    ((Continuous.prodMk_left q.2).tendsto q.1).eventually hf
  obtain ⟨N, hN, hNf⟩ := hev.exists_mem
  have hy' : y ∈ tangentConeAt ℝ (s ∩ N) q.1 := by
    rwa [tangentConeAt_congr (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hN))]
  have h := hd.hasFDerivWithinAt.mapsTo_tangent_cone hy'
  have hsub : (fun e ↦ f (e, q.2)) '' (s ∩ N) ⊆ {0} := by
    rintro _ ⟨e, ⟨hes, heN⟩, rfl⟩
    exact hNf e heN hes
  have h0 := tangentConeAt_subset_zero (𝕜 := ℝ) (s := (fun e ↦ f (e, q.2)) '' (s ∩ N))
    (x := f (q.1, q.2)) ?_ h
  · exact h0
  intro hacc
  obtain ⟨z, ⟨-, hz⟩, hne⟩ := accPt_iff_nhds.1 hacc univ univ_mem
  refine hne ((hsub hz).trans (Eq.symm ?_))
  exact hNf q.1 (mem_of_mem_nhds hN) hq

/-- A convex combination of projections with one kernel is a projection with that kernel. -/
theorem sum_smul_projection {ι : Type} (t : Finset ι) (w : ι → ℝ) (Pr : ι → E →L[ℝ] E)
    (T : Submodule ℝ E) (hw : ∑ i ∈ t, w i = 1)
    (hP : ∀ i ∈ t, IsIdempotentElem (Pr i) ∧ LinearMap.ker (Pr i).toLinearMap = T) :
    IsIdempotentElem (∑ i ∈ t, w i • Pr i) ∧
      LinearMap.ker (∑ i ∈ t, w i • Pr i).toLinearMap = T := by
  have hij : ∀ i ∈ t, ∀ j ∈ t, Pr i * Pr j = Pr i := by
    intro i hi j hj
    ext x
    have hx : Pr j x - x ∈ LinearMap.ker (Pr j).toLinearMap := by
      show Pr j (Pr j x - x) = 0
      rw [map_sub, ← mul_apply', (hP j hj).1.eq, sub_self]
    rw [(hP j hj).2, ← (hP i hi).2] at hx
    have : Pr i (Pr j x - x) = 0 := hx
    rwa [map_sub, sub_eq_zero] at this
  have hQ : ∀ i ∈ t, Pr i * ∑ j ∈ t, w j • Pr j = Pr i := by
    intro i hi
    rw [Finset.mul_sum]
    calc ∑ j ∈ t, Pr i * w j • Pr j = ∑ j ∈ t, w j • Pr i :=
          Finset.sum_congr rfl fun j hj ↦ by rw [mul_smul_comm, hij i hi j hj]
      _ = Pr i := by rw [← Finset.sum_smul, hw, one_smul]
  refine ⟨?_, le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_⟩
  · show (∑ i ∈ t, w i • Pr i) * ∑ j ∈ t, w j • Pr j = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [smul_mul_assoc, hQ i hi]
  · obtain ⟨i, hi⟩ : t.Nonempty := by
      refine t.eq_empty_or_nonempty.resolve_left fun h ↦ ?_
      simp [h] at hw
    rw [← (hP i hi).2]
    show Pr i x = 0
    have hx' : (∑ j ∈ t, w j • Pr j) x = 0 := hx
    rw [← hQ i hi, mul_apply', hx', map_zero]
  · show (∑ i ∈ t, w i • Pr i) x = 0
    rw [sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have : Pr i x = 0 := by
      rw [← (hP i hi).2] at hx
      exact hx
    simp [this]
where
  mul_apply' {A B : E →L[ℝ] E} {x : E} : (A * B) x = A (B x) := rfl
  sum_apply {κ : Type} {u : Finset κ} {B : κ → E →L[ℝ] E} {x : E} :
      (∑ i ∈ u, B i) x = ∑ i ∈ u, B i x := by simp

variable [FiniteDimensional ℝ E]

/-- At every point a fibrewise submanifold has a defect: near the point a map into the fibre space
which is smooth along fibres, vanishes on the family, has there as derivative a projection with
kernel the tangent space, and becomes jointly smooth along every reparametrisation along which
the family is smooth. -/
theorem exists_localDefect [FiniteDimensional ℝ V] (hS : IsFibrewiseSubmanifold n S) {p : E × V}
    (hp : p ∈ S) :
    ∃ (g : E × V → E) (W : Set (E × V)), IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres g W ∧
      (∀ q ∈ W, q ∈ S → g q = 0 ∧ IsIdempotentElem (fibreDeriv g q) ∧
        LinearMap.ker (fibreDeriv g q).toLinearMap =
          Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) ∧
      ∀ ψ : V → V, ContDiff ℝ ∞ ψ →
        IsSmoothFamilyOn n ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S) univ →
        ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ x.2))
          ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' W) := by
  set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) with hT
  have hTn : Module.finrank ℝ T = n := hS.finrank_span_tangentConeAt hp
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  set π : E →L[ℝ] T := LinearMap.toContinuousLinearMap π₀
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W₀, σ, hO, hW₀, hpW, hσ, hval, huniq⟩ := hS.exists_graph hp hT π hπ
  let W : Set (E × V) := W₀ ∩ {q | (π q.1, q.2) ∈ O}
  have hW : IsOpen W := hW₀.inter (hO.preimage (by fun_prop))
  let g : E × V → E := fun q ↦ q.1 - σ (π q.1, q.2)
  have hg : IsSmoothAlongFibres g W := by
    have h1 : IsSmoothAlongFibres (fun q : E × V ↦ q.1) W :=
      IsSmoothAlongFibres.of_contDiff (g := fun e : E ↦ e) contDiff_id
    have h2 := ((hσ.comp_right hO π).comp_left (-ContinuousLinearMap.id ℝ E)).mono
      (show W ⊆ {q | (π q.1, q.2) ∈ O} from inter_subset_right)
    exact (h1.add h2).congr hW fun q _ ↦ by simp [g, sub_eq_add_neg]
  -- the derivative of the section splits the projection
  have hright : ∀ y ∈ O, ∀ v, π (fibreDeriv σ y v) = v := by
    intro y hy v
    have h : HasFDerivAt (fun z ↦ π (σ (z, y.2))) (π.comp (fibreDeriv σ y)) y.1 :=
      π.hasFDerivAt.comp y.1 (hσ.hasFDerivAt hy)
    have hev : (fun z ↦ π (σ (z, y.2))) =ᶠ[𝓝 y.1] id :=
      eventuallyEq_slice_of_eqOn (f := fun x : T × V ↦ π (σ x)) (f' := fun x ↦ x.1) hO
        (fun x hx ↦ (hval x hx).2) hy
    exact DFunLike.congr_fun ((hev.hasFDerivAt_iff.1 h).unique (hasFDerivAt_id _)) v
  refine ⟨g, W, hW, ⟨hpW, (huniq p hpW hp).1⟩, hg, fun q hq hqS ↦ ?_, fun ψ hψ hsm x hx ↦ ?_⟩
  · obtain ⟨hqO, hσq⟩ := huniq q hq.1 hqS
    set D := fibreDeriv σ (π q.1, q.2)
    have hd : HasFDerivAt (fun e ↦ g (e, q.2)) (ContinuousLinearMap.id ℝ E - D.comp π) q.1 :=
      (hasFDerivAt_id q.1).sub ((hσ.hasFDerivAt hqO).comp q.1 π.hasFDerivAt)
    refine ⟨by simp [g, hσq], ?_, ?_⟩
    · rw [show fibreDeriv g q = _ from hd.fderiv]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      show (v - D (π v)) - D (π (v - D (π v))) = v - D (π v)
      rw [map_sub, hright _ hqO, sub_self, map_zero, sub_zero]
    · rw [show fibreDeriv g q = _ from hd.fderiv]
      symm
      refine span_tangentConeAt_eq_ker hS hqS hd ?_ ?_
      · filter_upwards [hW₀.mem_nhds hq.1] with y hy hyS
        show y.1 - σ (π y.1, y.2) = 0
        rw [(huniq y hy hyS).2, sub_self]
      · refine le_trans (Submodule.finrank_mono (t := LinearMap.range D.toLinearMap) ?_)
          ((LinearMap.finrank_range_le _).trans hTn.le)
        intro v hv
        exact ⟨π v, (sub_eq_zero.1 (show v - D (π v) = 0 from hv)).symm⟩
  · -- the graph is the implicit function of the equation
    refine ContDiffAt.contDiffWithinAt ?_
    set y₀ : T × V := (π x.1, ψ x.2)
    have hy₀ : y₀ ∈ O := hx.2
    set e₀ := σ y₀
    have hπe₀ : π e₀ = π x.1 := (hval y₀ hy₀).2
    obtain ⟨c, f, Wf, hWf, hpWf, hcn, hf, hsurj, hzero⟩ := hsm (e₀, x.2) (hval y₀ hy₀).1 trivial
    have hfat : ContDiffAt ℝ ∞ f (e₀, x.2) := hf.contDiffAt (hWf.mem_nhds hpWf)
    set A := fderiv ℝ f (e₀, x.2)
    have hAd : HasFDerivAt (fun e ↦ f (e, x.2)) (A.comp (ContinuousLinearMap.inl ℝ E V)) e₀ :=
      HasFDerivAt.comp (g := f) e₀ (hfat.differentiableAt (by simp)).hasFDerivAt
        ((hasFDerivAt_id e₀).prodMk (hasFDerivAt_const x.2 e₀))
    have hcont : ContinuousAt (fun z : T × V ↦ σ z) y₀ :=
      hσ.continuousOn.continuousAt (hO.mem_nhds hy₀)
    have hAD : ∀ v, A (fibreDeriv σ y₀ v, 0) = 0 := by
      intro v
      have h : HasFDerivAt (fun z ↦ f (σ (z, ψ x.2), x.2))
          ((A.comp (ContinuousLinearMap.inl ℝ E V)).comp (fibreDeriv σ y₀)) y₀.1 :=
        HasFDerivAt.comp (g := fun e ↦ f (e, x.2)) y₀.1 hAd (hσ.hasFDerivAt hy₀)
      have hev : (fun z ↦ f (σ (z, ψ x.2), x.2)) =ᶠ[𝓝 y₀.1] fun _ ↦ 0 := by
        have h1 : ∀ᶠ z in 𝓝 y₀.1, (z, ψ x.2) ∈ O :=
          (Continuous.prodMk_left (ψ x.2)).continuousAt.eventually_mem (hO.mem_nhds hy₀)
        have h2 : ∀ᶠ z in 𝓝 y₀.1, (σ (z, ψ x.2), x.2) ∈ Wf :=
          ((hcont.comp_of_eq (Continuous.prodMk_left (ψ x.2)).continuousAt rfl).prodMk
            continuousAt_const).eventually_mem (hWf.mem_nhds hpWf)
        filter_upwards [h1, h2] with z hz hz'
        exact (hzero _ hz').1 (hval _ hz).1
      have h0 := (hev.hasFDerivAt_iff.1 h).unique (hasFDerivAt_const (0 : Fin c → ℝ) y₀.1)
      exact DFunLike.congr_fun h0 v
    let L : E × V →L[ℝ] (T × (Fin c → ℝ)) × V :=
      ((π.comp (ContinuousLinearMap.fst ℝ E V)).prod A).prod (ContinuousLinearMap.snd ℝ E V)
    have hLinj : Function.Injective L.toLinearMap := by
      refine (injective_iff_map_eq_zero L.toLinearMap).2 fun w h ↦ ?_
      obtain ⟨a, b⟩ := w
      obtain rfl : b = 0 := congrArg Prod.snd h
      have ha : π a = 0 := congrArg (fun z ↦ z.1.1) h
      have hA : A (a, 0) = 0 := congrArg (fun z ↦ z.1.2) h
      have hle : LinearMap.range (fibreDeriv σ y₀).toLinearMap ≤
          LinearMap.ker (A.comp (ContinuousLinearMap.inl ℝ E V)).toLinearMap := by
        rintro _ ⟨v, rfl⟩
        exact hAD v
      have hsur : Function.Surjective (A.comp (ContinuousLinearMap.inl ℝ E V)) := by
        have := hsurj _ hpWf
        rwa [show fibreDeriv f (e₀, x.2) = _ from hAd.fderiv] at this
      have hr := LinearMap.finrank_range_add_finrank_ker
        (A.comp (ContinuousLinearMap.inl ℝ E V)).toLinearMap
      rw [LinearMap.range_eq_top.2 hsur, finrank_top, Module.finrank_fin_fun] at hr
      have hDinj : Function.Injective (fibreDeriv σ y₀).toLinearMap :=
        Function.LeftInverse.injective (hright y₀ hy₀)
      have heq := Submodule.eq_of_le_of_finrank_le hle
        (le_of_eq (by rw [LinearMap.finrank_range_of_inj hDinj, hTn]; omega))
      obtain ⟨v, hv⟩ : a ∈ LinearMap.range (fibreDeriv σ y₀).toLinearMap := by
        rw [heq]
        exact hA
      have hv0 : v = 0 := by
        rw [← hright y₀ hy₀ v, show fibreDeriv σ y₀ v = a from hv, ha]
      rw [← hv, hv0, map_zero]
      rfl
    let Le : (E × V) ≃L[ℝ] (T × (Fin c → ℝ)) × V :=
      (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hLinj (by
        simp only [Module.finrank_prod, Module.finrank_fin_fun, hTn]
        omega)).toContinuousLinearEquiv
    let Θ : E × V → (T × (Fin c → ℝ)) × V := fun z ↦ ((π z.1, f z), z.2)
    have hΘ : ContDiffAt ℝ ∞ Θ (e₀, x.2) :=
      ((π.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk hfat).prodMk contDiffAt_snd
    have hΘd : HasFDerivAt Θ (Le : E × V →L[ℝ] _) (e₀, x.2) := by
      refine (((π.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk
        (hfat.differentiableAt (by simp)).hasFDerivAt).prodMk hasFDerivAt_snd).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun z ↦ rfl
    let G := hΘ.toOpenPartialHomeomorph Θ hΘd (by simp)
    have hsrc : (e₀, x.2) ∈ G.source := hΘ.mem_toOpenPartialHomeomorph_source hΘd (by simp)
    have hf0 : f (e₀, x.2) = 0 := (hzero _ hpWf).1 (hval y₀ hy₀).1
    have himage : G (e₀, x.2) = ((π x.1, 0), x.2) := by
      show Θ (e₀, x.2) = _
      simp [Θ, hπe₀, hf0]
    have hinv : ContDiffAt ℝ ∞ G.symm ((π x.1, 0), x.2) := by
      rw [← himage]
      refine G.contDiffAt_symm (f₀' := Le) (G.map_source hsrc) ?_ ?_
      · rwa [G.left_inv hsrc]
      · rwa [G.left_inv hsrc]
    have hsmooth : ContDiffAt ℝ ∞
        (fun z : E × V ↦ z.1 - (G.symm ((π z.1, 0), z.2)).1) x := by
      refine contDiffAt_fst.sub (contDiffAt_fst.comp x (ContDiffAt.comp
        (g := fun w ↦ G.symm w) x hinv ?_))
      exact ((π.contDiff.contDiffAt.comp x contDiffAt_fst).prodMk contDiffAt_const).prodMk
        contDiffAt_snd
    refine hsmooth.congr_of_eventuallyEq ?_
    have hc1 : ContinuousAt (fun z : E × V ↦ ((π z.1, ψ z.2) : T × V)) x :=
      ((π.continuous.comp continuous_fst).prodMk (hψ.continuous.comp continuous_snd)).continuousAt
    have h1 : ∀ᶠ z : E × V in 𝓝 x, (π z.1, ψ z.2) ∈ O := hc1.eventually_mem (hO.mem_nhds hy₀)
    have h2 : ∀ᶠ z : E × V in 𝓝 x, (σ (π z.1, ψ z.2), z.2) ∈ G.source ∩ Wf :=
      ((hcont.comp_of_eq hc1 rfl).prodMk continuousAt_snd).eventually_mem
        ((G.open_source.inter hWf).mem_nhds ⟨hsrc, hpWf⟩)
    filter_upwards [h1, h2] with z hz hz'
    show z.1 - σ (π z.1, ψ z.2) = z.1 - _
    have hGz : G (σ (π z.1, ψ z.2), z.2) = ((π z.1, 0), z.2) := by
      show Θ _ = _
      simp [Θ, (hval _ hz).2, (hzero _ hz'.2).1 (hval _ hz).1]
    rw [← hGz, G.left_inv hz'.1]

/-- A fibrewise submanifold is defined near itself by a map into the fibre space, smooth along
fibres, whose derivatives on the family are projections with the tangent spaces as kernels, and
which becomes jointly smooth along every reparametrisation along which the family is smooth. -/
theorem exists_defectMap [FiniteDimensional ℝ V] (hS : IsFibrewiseSubmanifold n S) :
    ∃ (g : E × V → E) (W : Set (E × V)), IsOpen W ∧ S ⊆ W ∧ IsSmoothAlongFibres g W ∧
      (∀ q ∈ S, g q = 0 ∧ IsIdempotentElem (fibreDeriv g q) ∧
        LinearMap.ker (fibreDeriv g q).toLinearMap =
          Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) ∧
      ∀ ψ : V → V, ContDiff ℝ ∞ ψ →
        IsSmoothFamilyOn n ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S) univ →
        ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ x.2))
          ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' W) := by
  classical
  choose g W hW hpW hg hgq hgψ using fun p : S ↦ exists_localDefect hS p.2
  let M : Set (E × V) := ⋃ p : S, W p
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition (isOpen_iUnion hW) W hW Subset.rfl
  refine ⟨fun y ↦ ∑ᶠ i, ρ i y • g i y, M, isOpen_iUnion hW,
    fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hpW _⟩, hρ.isSmoothAlongFibres_glue hg, fun q hq ↦ ?_,
    fun ψ hψ hsm x hx ↦ ?_⟩
  · have hqM : q ∈ M := mem_iUnion.2 ⟨⟨q, hq⟩, hpW _⟩
    obtain ⟨t, N, hN, hqN, hNM, hNW, hsum, heq⟩ := hρ.exists_eqOn_sum g hqM
    have hzero : ∀ i ∈ t, g i q = 0 := fun i hi ↦ (hgq i q (hNW i hi hqN) hq).1
    have hd : HasFDerivAt (fun e ↦ ∑ᶠ i, ρ i (e, q.2) • g i (e, q.2))
        (∑ i ∈ t, ρ i q • fibreDeriv (g i) q) q.1 := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ (eventuallyEq_slice_of_eqOn hN heq hqN)
      refine HasFDerivAt.fun_sum fun i hi ↦ ?_
      have hρd := (isSmoothAlongFibres_of_contDiffOn hN
        ((hρ.contDiffOn i).mono hNM)).hasFDerivAt hqN
      refine (hρd.smul ((hg i).hasFDerivAt (hNW i hi hqN))).congr_fderiv ?_
      ext v
      simp [hzero i hi]
    rw [show fibreDeriv (fun y ↦ ∑ᶠ i, ρ i y • g i y) q = _ from hd.fderiv]
    refine ⟨?_, sum_smul_projection t _ _ _ (hsum q hqN) fun i hi ↦
      (hgq i q (hNW i hi hqN) hq).2⟩
    show (∑ᶠ i, ρ i q • g i q) = 0
    rw [show (∑ᶠ i, ρ i q • g i q) = _ from heq hqN]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
  · obtain ⟨t, N, hN, hxN, hNM, hNW, -, heq⟩ := hρ.exists_eqOn_sum g hx
    let Ψ : E × V → E × V := fun z ↦ (z.1, ψ z.2)
    have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk (hψ.comp contDiff_snd)
    refine (ContDiffAt.congr_of_eventuallyEq
      (f := fun z ↦ ∑ i ∈ t, ρ i (Ψ z) • g i (Ψ z)) ?_ ?_).contDiffWithinAt
    · refine ContDiffAt.sum fun i hi ↦ ContDiffAt.smul ?_ ?_
      · exact ((((hρ.contDiffOn i).mono hNM).contDiffAt (hN.mem_nhds hxN))).comp x hΨ.contDiffAt
      · exact (hgψ i ψ hψ hsm).contDiffAt
          (((hW i).preimage hΨ.continuous).mem_nhds (hNW i hi hxN))
    · exact eventually_of_mem ((hN.preimage hΨ.continuous).mem_nhds hxN) fun z hz ↦ heq hz

end HigherBord
