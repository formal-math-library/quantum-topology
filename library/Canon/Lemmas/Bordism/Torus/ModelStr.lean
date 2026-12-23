import Canon.Lemmas.Bordism.Torus.ModelSimplex
import Canon.Bordism.Higher.Structured

/-!
# The structured simplices of a model

The family of tangential structures of a model is carried to the vertical tangent spaces of the
simplices of the model by the derivatives of its maps; the map so obtained to the total space of
the bundle is continuous, because on the compact part over the boxes the map of the model is an
embedding.

## Main definitions

* `HigherBord.Model.strSimplex`: the structured simplex of a model.
* `HigherBord.Model.graph`: its graph in `ℝ^∞`.

## Main results

* `HigherBord.Model.graphInf_strSimplex`: the description of the graph.
-/

open Bundle Set Function Filter
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n r d l : ℕ} {k : Fin d → ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Model

/-- The graph in `ℝ^∞` of the bordisms of a model over a family of boxes, along the parameter
`μ`. -/
def graph (m : Model F E n r d V) (I : ∀ i : Fin d, IntSimplex (k i) l)
    (μ : (Fin (l + 1) → ℝ) → ℝ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) : Set (GraphInf F E d l) :=
  {z | ∃ (v : m.M) (s : ExtSimplex l) (u : tangentSpace m.M (v : V)),
    ((m.map ((v : V), μ s.1)).2, s) ∈ boxFamily I ∧
    z = (((extendZero r (m.map ((v : V), μ s.1)).1, (m.map ((v : V), μ s.1)).2, s),
      (extendZero r (fderiv ℝ (fun w => m.map (w, μ s.1)) (v : V) u).1,
        (fderiv ℝ (fun w => m.map (w, μ s.1)) (v : V) u).2)),
      TotalSpace.mk' F (m.base (v, ⟨μ s.1, hμI _⟩)) (m.triv (v, ⟨μ s.1, hμI _⟩) u))}

variable [FiniteDimensional ℝ V] (m : Model F E n r d V)
  {I : ∀ i : Fin d, IntSimplex (k i) l} {μ : (Fin (l + 1) → ℝ) → ℝ}

/-- The point of the manifold of a model over a point of its simplex. -/
noncomputable def preimage (x : m.totalSpace I μ) : m.M :=
  ⟨x.2.2.choose, x.2.2.choose_spec.1⟩

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ V] in
theorem map_preimage (x : m.totalSpace I μ) :
    m.map ((m.preimage x : V), μ x.1.2.2.1) = (x.1.1, x.1.2.1) :=
  x.2.2.choose_spec.2

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ V] in
theorem preimage_eq (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) {x : m.totalSpace I μ} {v : V}
    (hv : v ∈ m.M) (h : m.map (v, μ x.1.2.2.1) = (x.1.1, x.1.2.1)) : (m.preimage x : V) = v :=
  m.injOn _ (hμI _) (m.preimage x).2 hv ((m.map_preimage x).trans h.symm)

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ V] in
theorem continuous_preimage (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hfit : m.Fits I μ) : Continuous fun x : m.totalSpace I μ => m.preimage x := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
  change Tendsto (fun y : m.totalSpace I μ => (m.preimage y : V)) _ (𝓝 (m.preimage x : V))
  intro U hU
  have h := m.eventually_mem_image_totalMap hμ hμI hfit (m.preimage x).2 (m.map_preimage x)
    (U ×ˢ univ) (prod_mem_nhds hU univ_mem)
  rw [← m.toAmbient_eq_totalMap (m.map_preimage x)] at h
  have hc : Continuous fun y : m.totalSpace I μ => y.1.toAmbient :=
    Total.continuous_toAmbient.comp continuous_subtype_val
  rw [Filter.mem_map]
  filter_upwards [hc.continuousAt.preimage_mem_nhds h] with y hy
  obtain ⟨⟨w, t⟩, ⟨⟨hw, -⟩, hwU, -⟩, hwt⟩ := hy ⟨y.1, y.2, rfl⟩
  have ht : t = y.1.2.2.1 := congrArg (fun a : Ambient r d l => a.2.2) hwt
  subst ht
  change (m.preimage y : V) ∈ U
  rw [m.preimage_eq hμI hw (Prod.ext (congrArg (fun a : Ambient r d l => a.1) hwt :)
    (congrArg (fun a : Ambient r d l => a.2.1) hwt :))]
  exact hwU

/-- The parameter at a point of the simplex of a model, as a point of `[0, 1]`. -/
def param (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (x : Total r d l) : Icc (0 : ℝ) 1 :=
  ⟨μ x.2.2.1, hμI _⟩

/-- The derivative of the map of a model as an isomorphism from a tangent space of its manifold
onto a vertical tangent space of its simplex. -/
noncomputable def verticalEquiv (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hfit : m.Fits I μ) (x : m.totalSpace I μ) :
    tangentSpace m.M (m.preimage x : V) ≃ₗ[ℝ] verticalSpace (m.totalSpace I μ) x.1 :=
  (Submodule.equivMapOfInjective
    (fderiv ℝ (fun w => m.map (w, μ x.1.2.2.1)) (m.preimage x : V) :
      V →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ))
    (m.immersive _ (m.preimage x).2 _ (hμI _)) _).trans
    (LinearEquiv.ofEq _ _
      (m.verticalSpace_totalSpace hμ hμI hfit x.2 (m.preimage x).2 (m.map_preimage x)).symm)

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
theorem fderiv_verticalEquiv_symm (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hfit : m.Fits I μ) (x : m.totalSpace I μ) (w : verticalSpace (m.totalSpace I μ) x.1) :
    fderiv ℝ (fun z => m.map (z, μ x.1.2.2.1)) (m.preimage x : V)
        ((m.verticalEquiv hμ hμI hfit x).symm w : V) = (w : (Fin r → ℝ) × (Fin d → ℝ)) := by
  conv_rhs => rw [← (m.verticalEquiv hμ hμI hfit x).apply_symm_apply w]
  rfl

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
theorem continuous_verticalEquiv_symm (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hfit : m.Fits I μ) : Continuous fun q : verticalBundle (m.totalSpace I μ) =>
      ((m.verticalEquiv hμ hμI hfit ⟨q.1.1, q.2.1⟩).symm ⟨q.1.2, q.2.2⟩ : V) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let x₀ : m.totalSpace I μ := ⟨q₀.1.1, q₀.2.1⟩
  let D : V × ℝ → V →L[ℝ] (Fin r → ℝ) × (Fin d → ℝ) := fun z =>
    fderiv ℝ (fun w => m.map (w, z.2)) z.1
  have hD : Continuous D := by
    have h : ContDiff ℝ 0 D :=
      (m.contDiff.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))).fderiv
        (f := fun (z : V × ℝ) (w : V) => m.map (w, z.2)) (g := fun z => z.1) contDiff_fst
        (by simp)
    exact h.continuous
  obtain ⟨ρl, hρl⟩ := (D ((m.preimage x₀ : V), μ x₀.1.2.2.1) :
    V →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (m.immersive _ (m.preimage x₀).2 _ (hμI _)))
  let ρ : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap ρl
  have hunit : ρ.comp (D ((m.preimage x₀ : V), μ x₀.1.2.2.1)) = 1 :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hρl v
  let x : verticalBundle (m.totalSpace I μ) → m.totalSpace I μ := fun q => ⟨q.1.1, q.2.1⟩
  let A : verticalBundle (m.totalSpace I μ) → V →L[ℝ] V := fun q =>
    ρ.comp (D ((m.preimage (x q) : V), μ (x q).1.2.2.1))
  have hA : Continuous A := by
    have hx : Continuous x := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have h1 : Continuous fun q : verticalBundle (m.totalSpace I μ) =>
        ((m.preimage (x q) : V), μ (x q).1.2.2.1) :=
      (continuous_subtype_val.comp ((m.continuous_preimage hμ hμI hfit).comp hx)).prodMk
        (hμ.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_subtype_val.comp hx)))))
    exact continuous_const.clm_comp (hD.comp h1)
  have hA₀ : A q₀ = 1 := hunit
  have hu : ∀ᶠ q in 𝓝 q₀, IsUnit (A q) :=
    hA.continuousAt.preimage_mem_nhds
      (Units.isOpen.mem_nhds (show IsUnit (A q₀) from hA₀ ▸ isUnit_one))
  have hinv : ContinuousAt (fun q => Ring.inverse (A q) (ρ q.1.2)) q₀ := by
    obtain ⟨a, ha⟩ : IsUnit (A q₀) := hA₀ ▸ isUnit_one
    have h1 : ContinuousAt Ring.inverse (A q₀) := ha ▸ NormedRing.inverse_continuousAt a
    exact (h1.comp hA.continuousAt).clm_apply
      (ρ.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
  refine hinv.congr ?_
  filter_upwards [hu] with q hq
  set u : V := ((m.verticalEquiv hμ hμI hfit (x q)).symm ⟨q.1.2, q.2.2⟩ : V)
  have h1 : A q u = ρ q.1.2 :=
    congrArg ρ (m.fderiv_verticalEquiv_symm hμ hμI hfit (x q) ⟨q.1.2, q.2.2⟩)
  rw [← h1, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hq]
  rfl

/-- The structured simplex of a model. -/
noncomputable def strSimplex (I : ∀ i : Fin d, IntSimplex (k i) l)
    (μ : (Fin (l + 1) → ℝ) → ℝ) (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hfit : m.Fits I μ) : StrSimplex F E r n d k l :=
  StrSimplex.ofContinuous (m.pBordSimplex I μ hμ hμI hfit)
    (fun x => m.base (m.preimage x, param hμI x.1))
    (m.continuous_base.comp ((m.continuous_preimage hμ hμI hfit).prodMk
      ((hμ.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
        continuous_subtype_val)))).subtype_mk _)))
    (fun x => (m.verticalEquiv hμ hμI hfit x).symm.trans (m.triv (m.preimage x, param hμI x.1)))
    (by
      let ψ : verticalBundle (m.totalSpace I μ) →
          {w : V × V // w.1 ∈ m.M ∧ w.2 ∈ tangentSpace m.M w.1} × Icc (0 : ℝ) 1 := fun q =>
        (⟨((m.preimage ⟨q.1.1, q.2.1⟩ : V),
          ((m.verticalEquiv hμ hμI hfit ⟨q.1.1, q.2.1⟩).symm ⟨q.1.2, q.2.2⟩ : V)),
          (m.preimage _).2, ((m.verticalEquiv hμ hμI hfit ⟨q.1.1, q.2.1⟩).symm _).2⟩,
          param hμI q.1.1)
      have hx : Continuous fun q : verticalBundle (m.totalSpace I μ) =>
          (⟨q.1.1, q.2.1⟩ : m.totalSpace I μ) :=
        (continuous_fst.comp continuous_subtype_val).subtype_mk _
      have hψ : Continuous ψ :=
        (((continuous_subtype_val.comp ((m.continuous_preimage hμ hμI hfit).comp hx)).prodMk
          (m.continuous_verticalEquiv_symm hμ hμI hfit)).subtype_mk _).prodMk
          ((hμ.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp
            (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))))).subtype_mk _)
      exact m.continuous_triv.comp hψ)

/-- The graph of the structured simplex of a model. -/
theorem graphInf_strSimplex (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hfit : m.Fits I μ) :
    (m.strSimplex I μ hμ hμI hfit).graphInf = m.graph I μ hμI := by
  ext z
  constructor
  · rintro ⟨⟨⟨x, w⟩, hx, hw⟩, rfl⟩
    refine ⟨m.preimage ⟨x, hx⟩, x.2.2, (m.verticalEquiv hμ hμI hfit ⟨x, hx⟩).symm ⟨w, hw⟩, ?_, ?_⟩
    · rw [m.map_preimage ⟨x, hx⟩]
      exact hx.1
    · rw [m.map_preimage ⟨x, hx⟩, m.fderiv_verticalEquiv_symm hμ hμI hfit ⟨x, hx⟩ ⟨w, hw⟩]
      rfl
  · rintro ⟨v, s, u, hbox, rfl⟩
    let x : m.totalSpace I μ :=
      ⟨((m.map ((v : V), μ s.1)).1, (m.map ((v : V), μ s.1)).2, s), m.mem_totalSpace_mk v.2 hbox⟩
    have hv : (m.preimage x : V) = v := m.preimage_eq hμI v.2 rfl
    have hw : fderiv ℝ (fun w => m.map (w, μ s.1)) (v : V) u ∈
        verticalSpace (m.totalSpace I μ) x.1 := by
      rw [m.verticalSpace_totalSpace hμ hμI hfit x.2 v.2 rfl]
      exact ⟨u, u.2, rfl⟩
    have hu : ((m.verticalEquiv hμ hμI hfit x).symm ⟨_, hw⟩ : V) = u := by
      refine m.immersive v v.2 _ (hμI s.1) ?_
      refine Eq.trans ?_ (m.fderiv_verticalEquiv_symm hμ hμI hfit x ⟨_, hw⟩)
      exact congrArg (fun z => fderiv ℝ (fun w => m.map (w, μ s.1)) z
        ((m.verticalEquiv hμ hμI hfit x).symm ⟨_, hw⟩ : V)) hv.symm
    have key : ∀ (v' : m.M) (u' : tangentSpace m.M (v' : V)) (q : Icc (0 : ℝ) 1),
        (v' : V) = v → (u' : V) = u → TotalSpace.mk' F (m.base (v', q)) (m.triv (v', q) u') =
          TotalSpace.mk' F (m.base (v, q)) (m.triv (v, q) u) := by
      rintro ⟨v', hv'⟩ ⟨u', hu'⟩ q h₁ h₂
      obtain ⟨v, hv''⟩ := v
      obtain ⟨u, hu''⟩ := u
      subst h₁ h₂
      rfl
    exact ⟨⟨(x.1, fderiv ℝ (fun w => m.map (w, μ s.1)) (v : V) u), x.2, hw⟩,
      Prod.ext rfl (key _ _ _ hv hu)⟩

end Model

end HigherBord
