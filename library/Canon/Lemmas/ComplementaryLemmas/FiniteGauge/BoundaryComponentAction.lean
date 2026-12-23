/-
A topological action that is zero on all closed three-manifolds and not on those with boundary.
-/
import Canon.FiniteGauge.TopologicalGaugeAction
import Canon.Lemmas.FundamentalGroup.OuterAut
import Canon.Lemmas.Knot.TrefoilLongitude
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain

/-!
# One half for each component with boundary and nontrivial field

The rule that gives a field one half for each component that has boundary and on which the field is
not trivial is zero on all closed manifolds.  For the group with two elements, on the product of a
torus with one hole and a circle there is a field that is trivial on the boundary and is not
trivial.
-/

open scoped Manifold ContDiff
open FiniteGauge BasedThreeManifold

noncomputable section

namespace ComplementaryLemmas.BoundaryComponentAction

/-! ### The action -/

section Action

variable {G : Type} [Group G]

/-- A compact three-manifold has finitely many components. -/
theorem finite_connectedComponents (D : BasedThreeManifold) :
    Finite (ConnectedComponents D.carrier) := by
  have : LocallyConnectedSpace D.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) _
  infer_instance

/-- The component `c` has boundary and the field is not trivial on it. -/
def IsCounted {D : BasedThreeManifold} (fld : D.Field G) (c : ConnectedComponents D.carrier) :
    Prop :=
  (∃ x ∈ (𝓡∂ 3).boundary D.carrier, ConnectedComponents.mk x = c) ∧ fld c ≠ 1

/-- Half the number of the components with boundary on which the field is not trivial, modulo
one. -/
def value {D : BasedThreeManifold} (fld : D.Field G) : AddCircle (1 : ℝ) :=
  (Set.ncard {c | IsCounted fld c}) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

section Embedding

variable {D D₁ D₂ : BasedThreeManifold} (e : D.Embedding D₁)

/-- An embedding is continuous. -/
theorem continuous_toFun : Continuous e.toFun :=
  e.isLocalDiffeomorph.contMDiff.continuous

/-- An embedding is a closed topological embedding. -/
theorem isClosedEmbedding_toFun : Topology.IsClosedEmbedding e.toFun :=
  (continuous_toFun e).isClosedEmbedding e.injective

/-- The image of an embedding is open and closed. -/
theorem isClopen_range_toFun : IsClopen (Set.range e.toFun) :=
  ⟨(isClosedEmbedding_toFun e).isClosed_range,
    e.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range⟩

/-- The map of components that an embedding induces. -/
def componentMap : ConnectedComponents D₁.carrier → ConnectedComponents D.carrier :=
  (continuous_toFun e).connectedComponentsMap

/-- The component of a point goes to the component of its image. -/
theorem componentMap_mk (x : D₁.carrier) :
    componentMap e (ConnectedComponents.mk x) = ConnectedComponents.mk (e.toFun x) :=
  rfl

/-- Different components have images in different components. -/
theorem componentMap_injective : Function.Injective (componentMap e) := by
  intro a b h
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  have h' : connectedComponent (e.toFun x) = connectedComponent (e.toFun y) :=
    ConnectedComponents.coe_eq_coe.1 h
  have hs : connectedComponent (e.toFun x) ⊆ Set.range e.toFun :=
    (isClopen_range_toFun e).connectedComponent_subset ⟨x, rfl⟩
  have hp := isPreconnected_connectedComponent.preimage_of_isClosedMap e.injective
    (isClosedEmbedding_toFun e).isClosedMap hs
  refine ConnectedComponents.coe_eq_coe'.2 (hp.subset_connectedComponent (x := y) ?_ ?_)
  · change e.toFun y ∈ connectedComponent (e.toFun x)
    rw [h']
    exact mem_connectedComponent
  · exact mem_connectedComponent (x := e.toFun x)

/-- The points of the component of an embedded point lie in the image. -/
theorem mem_range_of_mk_eq {z : D.carrier} {a : ConnectedComponents D₁.carrier}
    (h : ConnectedComponents.mk z = componentMap e a) : z ∈ Set.range e.toFun := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  exact (isClopen_range_toFun e).connectedComponent_subset ⟨x, rfl⟩
    (ConnectedComponents.coe_eq_coe'.1 h)

/-- An embedding induces surjections of fundamental groups. -/
theorem mapOfEq_surjective {x : D₁.carrier} {y : D.carrier} (h : e.toFun x = y) :
    Function.Surjective (FundamentalGroup.mapOfEq ⟨e.toFun, continuous_toFun e⟩ h) := by
  subst h
  intro q
  obtain ⟨p, hp⟩ := Quotient.exists_rep q
  have hr : ∀ t, p t ∈ Set.range e.toFun := fun t =>
    (isClopen_range_toFun e).connectedComponent_subset ⟨x, rfl⟩
      ((isPreconnected_range p.continuous).subset_connectedComponent ⟨0, p.source⟩ ⟨t, rfl⟩)
  choose r hr using hr
  have hc : Continuous r := by
    rw [(isClosedEmbedding_toFun e).isEmbedding.continuous_iff]
    exact (show e.toFun ∘ r = p from funext hr) ▸ p.continuous
  let p' : Path x x := ⟨⟨r, hc⟩, e.injective ((hr 0).trans p.source),
    e.injective ((hr 1).trans p.target)⟩
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p'), ?_⟩
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans (Eq.trans ?_ hp)
  refine congrArg (Quotient.mk _) ?_
  ext t
  exact hr t

/-- A homomorphism is trivial if it is after composition with a surjection. -/
theorem comp_eq_one_iff {A B : Type*} [Group A] [Group B] (g : B →* G) (f : A →* B)
    (hf : Function.Surjective f) : g.comp f = 1 ↔ g = 1 := by
  constructor
  · intro h
    ext b
    obtain ⟨a, rfl⟩ := hf b
    exact DFunLike.congr_fun h a
  · rintro rfl
    rfl

/-- A component of an embedded part counts for the restricted field as its image does for the
field. -/
theorem isCounted_pull_iff (fld : D.Field G) (c : ConnectedComponents D₁.carrier) :
    IsCounted (e.pull fld) c ↔ IsCounted fld (componentMap e c) := by
  refine and_congr ?_ (not_congr ?_)
  · have hb := IsLocalDiffeomorph.preimage_boundary (by simp) e.isLocalDiffeomorph
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e.toFun x, by rw [← hb] at hx; exact hx, rfl⟩
    · rintro ⟨z, hz, h⟩
      obtain ⟨x, rfl⟩ := mem_range_of_mk_eq e h
      exact ⟨x, by rw [← hb]; exact hz, componentMap_injective e h⟩
  · have h1 : e.pull fld c = 1 ↔ fld (ConnectedComponents.mk (e.toFun (D₁.base c))) = 1 :=
      comp_eq_one_iff _ _ (mapOfEq_surjective e _)
    rw [h1, ← componentMap_mk, D₁.mk_base]

/-- The value of a disjoint union is the sum of the values of the parts. -/
theorem value_eq_add (e₁ : D.Embedding D₁) (e₂ : D.Embedding D₂)
    (h : IsCompl (Set.range e₁.toFun) (Set.range e₂.toFun)) (fld : D.Field G) :
    value fld = value (e₁.pull fld) + value (e₂.pull fld) := by
  have := finite_connectedComponents D
  have hu : {c | IsCounted fld c} = componentMap e₁ '' {c | IsCounted (e₁.pull fld) c} ∪
      componentMap e₂ '' {c | IsCounted (e₂.pull fld) c} := by
    ext c
    constructor
    · intro hc
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      have hz : z ∈ Set.range e₁.toFun ∪ Set.range e₂.toFun :=
        (show Set.range e₁.toFun ∪ Set.range e₂.toFun = Set.univ from h.sup_eq_top) ▸
          Set.mem_univ z
      rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨ConnectedComponents.mk x, (isCounted_pull_iff e₁ fld _).2 hc, rfl⟩
      · exact Or.inr ⟨ConnectedComponents.mk x, (isCounted_pull_iff e₂ fld _).2 hc, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact (isCounted_pull_iff e₁ fld _).1 ha
      · exact (isCounted_pull_iff e₂ fld _).1 ha
  have hd : Disjoint (componentMap e₁ '' {c | IsCounted (e₁.pull fld) c})
      (componentMap e₂ '' {c | IsCounted (e₂.pull fld) c}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact Set.disjoint_left.1 h.disjoint (mem_range_of_mk_eq e₁ (z := e₂.toFun y) hb) ⟨y, rfl⟩
  rw [value, value, value, hu, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (componentMap_injective e₁),
    Set.ncard_image_of_injective _ (componentMap_injective e₂), add_smul]

end Embedding

/-- The value of a manifold without boundary is zero. -/
theorem value_eq_zero {D : BasedThreeManifold} (h : (𝓡∂ 3).boundary D.carrier = ∅)
    (fld : D.Field G) : value fld = 0 := by
  have : {c | IsCounted fld c} = ∅ := by
    ext c
    simp [IsCounted, h]
  simp [value, this]

/-- The value depends on the number of the counted components alone. -/
theorem value_congr {D D' : BasedThreeManifold} (fld : D.Field G) (fld' : D'.Field G)
    (h : Set.ncard {c | IsCounted fld c} = Set.ncard {c | IsCounted fld' c}) :
    value fld = value fld' := by
  simp only [value, h]

end Action

/-! ### A torus with one hole times a circle -/

section Model

open Manifold

/-- The `i`-th coordinate of a point of the three-dimensional torus, in the unit circle. -/
def coordinate (i : Fin 3) (q : FlatTorus 3) : Circle :=
  AddCircle.toCircle (T := (1 : ℝ)) (q i)

/-- The coordinates are continuous. -/
theorem continuous_coordinate (i : Fin 3) : Continuous (coordinate i) :=
  AddCircle.continuous_toCircle.comp (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) i)

/-- The coordinates of the image of a vector. -/
theorem coordinate_proj (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    coordinate i (FlatTorus.proj z) = Circle.exp (2 * Real.pi * z i) := by
  change Circle.exp (2 * Real.pi / 1 * z i) = _
  rw [div_one]

/-- The function `1 - cos - cos` of the first two coordinates. -/
def height (q : FlatTorus 3) : ℝ :=
  1 - (coordinate 0 q : ℂ).re - (coordinate 1 q : ℂ).re

/-- The height at the image of a vector. -/
theorem height_proj (z : EuclideanSpace ℝ (Fin 3)) :
    height (FlatTorus.proj z) =
      1 - Real.cos (2 * Real.pi * z 0) - Real.cos (2 * Real.pi * z 1) := by
  unfold height
  rw [coordinate_proj, coordinate_proj, Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re]

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ height := by
  rw [← (FlatTorus.isLocalDiffeomorph_proj (d := 3) ∞).contMDiff_comp_iff FlatTorus.proj_surjective]
  have : height ∘ FlatTorus.proj = fun z : EuclideanSpace ℝ (Fin 3) =>
      1 - Real.cos (2 * Real.pi * z 0) - Real.cos (2 * Real.pi * z 1) := funext height_proj
  rw [this]
  refine ContDiff.contMDiff ?_
  fun_prop

/-- At a critical point of the height both sines vanish. -/
theorem sin_eq_zero_of_mfderiv_height_eq_zero (z : EuclideanSpace ℝ (Fin 3))
    (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height (FlatTorus.proj z) = 0) :
    Real.sin (2 * Real.pi * z 0) = 0 ∧ Real.sin (2 * Real.pi * z 1) = 0 := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (height ∘ FlatTorus.proj) z
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height (FlatTorus.proj z)).comp
        (mfderiv (𝓡 3) (𝓡 3) FlatTorus.proj z)) :=
    HasMFDerivAt.comp z ((contMDiff_height.mdifferentiable (by simp)) _).hasMFDerivAt
      (((FlatTorus.contMDiff_proj (d := 3) ∞).mdifferentiable (by simp)) z).hasMFDerivAt
  rw [h, ContinuousLinearMap.zero_comp] at h1
  have h2 : HasFDerivAt (height ∘ FlatTorus.proj) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 h1
  have key : ∀ v : EuclideanSpace ℝ (Fin 3),
      Real.sin (2 * Real.pi * z 0) * (2 * Real.pi * v 0) +
        Real.sin (2 * Real.pi * z 1) * (2 * Real.pi * v 1) = 0 := by
    intro v
    have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h3 : HasDerivAt (fun t : ℝ => (height ∘ FlatTorus.proj) (z + t • v)) 0 0 := by
      have h2' : HasFDerivAt (height ∘ FlatTorus.proj) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (z + (0 : ℝ) • v) := by simpa using h2
      exact h2'.comp_hasDerivAt (0 : ℝ) hl
    have hi : ∀ i, HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * (z i + t * v i)))
        (-Real.sin (2 * Real.pi * z i) * (2 * Real.pi * v i)) 0 := by
      intro i
      have h5 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (z i + t * v i)) (2 * Real.pi * v i) 0 := by
        simpa using
          (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (z i)).const_mul (2 * Real.pi)
      simpa using h5.cos
    have h4 := ((hi 0).const_sub 1).sub (hi 1)
    have h6 : (fun t : ℝ => (height ∘ FlatTorus.proj) (z + t • v)) =
        (fun t => 1 - Real.cos (2 * Real.pi * (z 0 + t * v 0))) -
          fun t => Real.cos (2 * Real.pi * (z 1 + t * v 1)) := by
      funext t
      simp [height_proj]
    rw [h6] at h3
    have := h3.unique h4
    linarith
  have a := key (EuclideanSpace.single 0 1)
  have b := key (EuclideanSpace.single 1 1)
  simp [Real.pi_ne_zero] at a b
  exact ⟨a, b⟩

/-- Zero is a regular value of the height. -/
theorem mfderiv_height_surjective (q : FlatTorus 3) (hq : height q = 0) :
    Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height q) := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  have hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height (FlatTorus.proj z) ≠ 0 := by
    intro h
    obtain ⟨h0, h1⟩ := sin_eq_zero_of_mfderiv_height_eq_zero z h
    rw [height_proj] at hq
    rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with a | a <;>
      rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with b | b <;> rw [a, b] at hq <;> norm_num at hq
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height (FlatTorus.proj z) v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (ContinuousLinearMap.ext hc)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) height (FlatTorus.proj z)
  have hv' : L v ≠ 0 := hv
  have hL : ∀ r : ℝ, ∃ a, L a = r := fun r => ⟨(r / L v) • (v : EuclideanSpace ℝ (Fin 3)),
    (L.map_smul (r / L v) v).trans (div_mul_cancel₀ r hv')⟩
  exact hL

/-- The product of a torus with one hole and a circle: the points of non-negative height. -/
def holed : Set (FlatTorus 3) :=
  {q | 0 ≤ height q}

instance : CompactSpace holed :=
  isCompact_iff_compactSpace.1
    (isClosed_le continuous_const contMDiff_height.continuous).isCompact

/-- The points of non-negative height are a compact oriented three-manifold, whose boundary is the
set of the points of height zero; base points and paths can be chosen. -/
theorem exists_basedThreeManifold : ∃ (D : BasedThreeManifold) (φ : D.carrier ≃ₜ holed),
    ∀ x, x ∈ (𝓡∂ 3).boundary D.carrier ↔ height (φ x) = 0 := by
  obtain ⟨i1, i2, hv, hvb, hbd, -⟩ := exists_manifold_superlevel (m := 2) (K := holed)
    contMDiff_height (fun _ => Iff.rfl) mfderiv_height_surjective
  have : LocallyPathConnectedSpace holed :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) holed
  let base : ConnectedComponents holed → holed :=
    fun c => (ConnectedComponents.surjective_coe c).choose
  have hbase : ∀ c, ConnectedComponents.mk (base c) = c :=
    fun c => (ConnectedComponents.surjective_coe c).choose_spec
  have hj : ∀ x : holed, Joined x (base (ConnectedComponents.mk x)) := fun x => by
    have h : x ∈ connectedComponent (base (ConnectedComponents.mk x)) :=
      ConnectedComponents.coe_eq_coe'.1 (hbase _).symm
    rw [← pathComponent_eq_connectedComponent] at h
    exact Joined.symm h
  exact ⟨{ carrier := holed
           orientation := (FlatTorus.orientation 3).comap Subtype.val (hv.of_le (by simp)) hvb
           base := base
           mk_base := hbase
           boundaryPoint := fun j => (ConnectedComponents.surjective_coe j).choose
           mk_boundaryPoint := fun j => (ConnectedComponents.surjective_coe j).choose_spec
           boundaryPath := fun j => (hj _).somePath }, Homeomorph.refl holed, fun x => by
    exact Set.ext_iff.1 hbd x⟩

/-- Reduction modulo two. -/
def mod2 : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

end Model

end ComplementaryLemmas.BoundaryComponentAction

end
