import Canon.Geometry.GX.DevelopingMap
import Canon.Lemmas.Geometry.GX.Circle
import Canon.Lemmas.Geometry.GX.Continuation
import Canon.Lemmas.Geometry.GX.Developing
import Canon.Lemmas.Geometry.GX.AnalyticRigidity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Contractible

/-!
# Tests for the developing map of a `(G, X)`-manifold

Properties: the developing map that continues a given chart from a given base point exists and
is unique; two developing maps differ by exactly one element of `G`, and a developing map
followed by an element of `G` is the developing map that continues the chart followed by this
element; near each point a developing map is a chart of the structure after the covering
projection, so it is a local homeomorphism; along a path from the base point it continues the
chart through charts followed by elements of `G`; the universal cover may be replaced by a
homeomorphic one; for the trivial group it is the covering projection followed by the local
homeomorphism of `M` into `X` that all charts restrict. For a group of real analytic
diffeomorphisms of a connected real analytic manifold the rigidity clause holds, and the
developing map that continues a chart exists and is unique.

Examples: the structure that an equivariant local homeomorphism `D` defines on an orbit space has
developing map `D`; the structure pulled back by a local homeomorphism `f` has developing map
`f ∘ p`; the circle `ℝ/ℤ` with its translation structure has developing map the identity of the
line, and with a dilation structure the map `t ↦ exp (c * t)`, which is not onto; for the
trivial group, the circle as a finite-sheeted cover `x ↦ n • x` of itself has developing map
`t ↦ n • ↑t`, the covering projection after the projection of the line. Non-examples: the
doubling map is not a developing map of the translation structure of the circle, and the
translation by one is not the developing map that continues the chart which the identity
continues.
-/

namespace GX

open Topology Set Filter

section Properties

variable {G X M E : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace E] [SimplyConnectedSpace E] {S : Structure G X M} {p : E → M}
  {φ₁ : OpenPartialHomeomorph M X} {e₀ : E} {D : E → X}

/-- The developing map that continues a given chart from a given base point is unique. -/
theorem Structure.IsDevelopingMap.eq {D' : E → X} (hD : S.IsDevelopingMap p φ₁ e₀ D)
    (hD' : S.IsDevelopingMap p φ₁ e₀ D') : D = D' := by
  obtain ⟨g, hg⟩ := S.exists_forall_eq_smul_of_continuation hD.rigid hD.isCoveringMap.continuous
    hD.isCoveringMap.isOpenMap hD.exists_eventually_eq_smul hD'.exists_eventually_eq_smul
  have h1 : g = 1 := by
    refine S.eq_of_eventually_smul_eq_smul_continuation hD.rigid hD.isCoveringMap.continuous
      hD.isCoveringMap.isOpenMap hD.exists_eventually_eq_smul (e := e₀) ?_
    filter_upwards [hD.eventually_eq, hD'.eventually_eq] with e he he'
    rw [← hg, he', one_smul, he]
  funext e
  rw [hg e, h1, one_smul]

/-- Over a simply connected, locally path connected covering space of `M` there is exactly one
developing map that continues a given chart from a given base point, when an element of `G` is
determined by its action on a nonempty open set. -/
theorem Structure.existsUnique_isDevelopingMap [LocallyPathConnectedSpace E]
    (S : Structure G X M)
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    (hp : IsCoveringMap p) (hp' : Function.Surjective p) (hφ₁ : φ₁ ∈ S.atlas)
    (he₀ : p e₀ ∈ φ₁.source) : ∃! D : E → X, S.IsDevelopingMap p φ₁ e₀ D := by
  obtain ⟨D, ⟨hD1, hD2⟩, hD3⟩ := S.existsUnique_continuation hG hp hφ₁ he₀
  exact ⟨D, ⟨hG, hp, hp', hφ₁, he₀, hD2, hD1⟩, fun D' hD' =>
    hD3 D' ⟨hD'.exists_eventually_eq_smul, hD'.eventually_eq⟩⟩

/-- Two developing maps, which may continue different charts from different base points, differ
by exactly one element of `G`. -/
theorem Structure.IsDevelopingMap.existsUnique_forall_eq_smul {φ₂ : OpenPartialHomeomorph M X}
    {e₁ : E} {D' : E → X} (hD : S.IsDevelopingMap p φ₁ e₀ D)
    (hD' : S.IsDevelopingMap p φ₂ e₁ D') : ∃! g : G, ∀ e, D' e = g • D e := by
  obtain ⟨g, hg⟩ := S.exists_forall_eq_smul_of_continuation hD.rigid hD.isCoveringMap.continuous
    hD.isCoveringMap.isOpenMap hD.exists_eventually_eq_smul hD'.exists_eventually_eq_smul
  refine ⟨g, hg, fun g' hg' => ?_⟩
  refine S.eq_of_eventually_smul_eq_smul_continuation hD.rigid hD.isCoveringMap.continuous
    hD.isCoveringMap.isOpenMap hD.exists_eventually_eq_smul (e := e₀)
    (Eventually.of_forall fun e => ?_)
  rw [← hg, ← hg']

/-- A developing map followed by the action of an element `g` of `G` is the developing map that
continues the chart followed by `g`. -/
theorem Structure.IsDevelopingMap.smul [ContinuousConstSMul G X]
    (hD : S.IsDevelopingMap p φ₁ e₀ D) (g : G) :
    S.IsDevelopingMap p (φ₁.trans (Homeomorph.smul g).toOpenPartialHomeomorph) e₀
      fun e => g • D e where
  rigid := hD.rigid
  isCoveringMap := hD.isCoveringMap
  surjective := hD.surjective
  mem_atlas := S.trans_homeomorphSMul_mem_atlas g hD.mem_atlas
  mem_source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hD.mem_source, mem_univ _⟩
  eventually_eq := hD.eventually_eq.mono fun e he => by
    rw [he]
    rfl
  exists_eventually_eq_smul e φ hφ he := by
    obtain ⟨k, hk⟩ := hD.exists_eventually_eq_smul e φ hφ he
    exact ⟨g * k, hk.mono fun e' he' => by rw [he', mul_smul]⟩

/-- A developing map also continues any other chart `φ₂` from any other base point `e₁` near
which it is `φ₂ ∘ p`. -/
theorem Structure.IsDevelopingMap.of_eventually_eq {φ₂ : OpenPartialHomeomorph M X} {e₁ : E}
    (hD : S.IsDevelopingMap p φ₁ e₀ D) (hφ₂ : φ₂ ∈ S.atlas) (he₁ : p e₁ ∈ φ₂.source)
    (h : ∀ᶠ e in 𝓝 e₁, D e = φ₂ (p e)) : S.IsDevelopingMap p φ₂ e₁ D :=
  ⟨hD.rigid, hD.isCoveringMap, hD.surjective, hφ₂, he₁, h, hD.exists_eventually_eq_smul⟩

/-- At the base point the developing map takes the value of the chart that it continues, a point
of the image of this chart. -/
theorem Structure.IsDevelopingMap.apply_base (hD : S.IsDevelopingMap p φ₁ e₀ D) :
    D e₀ = φ₁ (p e₀) ∧ D e₀ ∈ φ₁.target := by
  have h := hD.eventually_eq.self_of_nhds
  exact ⟨h, h ▸ φ₁.map_source hD.mem_source⟩

/-- Near each point, a developing map is a chart of the structure after the covering projection:
the structure of the universal cover lifted from `M` is the one pulled back by the developing
map. -/
theorem Structure.IsDevelopingMap.exists_mem_atlas_eventually_eq [ContinuousConstSMul G X]
    (hD : S.IsDevelopingMap p φ₁ e₀ D) (e : E) :
    ∃ ψ ∈ S.atlas, p e ∈ ψ.source ∧ ∀ᶠ e' in 𝓝 e, D e' = ψ (p e') := by
  obtain ⟨φ, hφ, he⟩ := S.exists_mem_atlas (p e)
  obtain ⟨g, hg⟩ := hD.exists_eventually_eq_smul e φ hφ he
  refine ⟨_, S.trans_homeomorphSMul_mem_atlas g hφ, ?_, hg⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨he, mem_univ _⟩

/-- A developing map is a local homeomorphism. -/
theorem Structure.IsDevelopingMap.isLocalHomeomorph [ContinuousConstSMul G X]
    (hD : S.IsDevelopingMap p φ₁ e₀ D) : IsLocalHomeomorph D := by
  refine IsLocalHomeomorph.mk D fun e => ?_
  obtain ⟨ψ, -, he, hψ⟩ := hD.exists_mem_atlas_eventually_eq e
  obtain ⟨f, hef, rfl⟩ := hD.isCoveringMap.isLocalHomeomorph e
  obtain ⟨W, hW, hWo, heW⟩ := eventually_nhds_iff.1 hψ
  refine ⟨(f.trans ψ).restrOpen W hWo, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨hef, he⟩, heW⟩
  · intro e' he'
    rw [OpenPartialHomeomorph.restrOpen_source] at he'
    exact hW e' he'.2

/-- Along a path `a` of the universal cover from the base point, the developing map continues
the chart `φ₁`: at the start of the path it is `φ₁`, and near each time `t`, for each chart `φ`
whose domain contains the point `p (a t)` of the path `p ∘ a` of `M`, it is `φ` followed by an
element of `G`. Its value at the end of the path is the value of the developing map at the end
point. -/
theorem Structure.IsDevelopingMap.eventually_eq_smul_comp_path
    (hD : S.IsDevelopingMap p φ₁ e₀ D) {e : E} (a : Path e₀ e) :
    (∀ᶠ t in 𝓝 (0 : unitInterval), D (a t) = φ₁ (p (a t))) ∧
      (∀ t : unitInterval, ∀ φ ∈ S.atlas, p (a t) ∈ φ.source →
        ∃ g : G, ∀ᶠ s in 𝓝 t, D (a s) = g • φ (p (a s))) ∧ D (a 1) = D e := by
  refine ⟨?_, fun t φ hφ ht => ?_, by rw [a.target]⟩
  · have h := hD.eventually_eq
    rw [← a.source] at h
    exact a.continuous.continuousAt.eventually h
  · obtain ⟨g, hg⟩ := hD.exists_eventually_eq_smul (a t) φ hφ ht
    exact ⟨g, a.continuous.continuousAt.eventually hg⟩

/-- The universal cover may be replaced by a homeomorphic one: a developing map composed with a
homeomorphism `h` onto the universal cover is the developing map for the covering projection
composed with `h`. -/
theorem Structure.IsDevelopingMap.comp_homeomorph {E' : Type*} [TopologicalSpace E']
    [SimplyConnectedSpace E'] (hD : S.IsDevelopingMap p φ₁ e₀ D) (h : E' ≃ₜ E) :
    S.IsDevelopingMap (p ∘ h) φ₁ (h.symm e₀) (D ∘ h) where
  rigid := hD.rigid
  isCoveringMap := hD.isCoveringMap.comp_homeomorph h
  surjective := hD.surjective.comp h.surjective
  mem_atlas := hD.mem_atlas
  mem_source := by
    rw [Function.comp_apply, h.apply_symm_apply]
    exact hD.mem_source
  eventually_eq := by
    have h1 := hD.eventually_eq
    rw [← h.apply_symm_apply e₀] at h1
    exact h.continuous.continuousAt.eventually h1
  exists_eventually_eq_smul e φ hφ he := by
    obtain ⟨g, hg⟩ := hD.exists_eventually_eq_smul (h e) φ hφ he
    exact ⟨g, h.continuous.continuousAt.eventually hg⟩

/-- A space with a developing map is connected. -/
theorem Structure.IsDevelopingMap.connectedSpace (hD : S.IsDevelopingMap p φ₁ e₀ D) :
    ConnectedSpace M :=
  hD.surjective.connectedSpace hD.isCoveringMap.continuous

/-- For the trivial group, the charts of the structure are the restrictions of one local
homeomorphism `f : M → X`, and the developing map is the covering projection followed by `f`. -/
theorem Structure.IsDevelopingMap.exists_eq_comp_of_subsingleton [Subsingleton G]
    (hD : S.IsDevelopingMap p φ₁ e₀ D) :
    ∃ f : M → X, IsLocalHomeomorph f ∧ (∀ φ ∈ S.atlas, EqOn φ f φ.source) ∧ D = f ∘ p := by
  have key : ∀ e : E, ∀ φ ∈ S.atlas, p e ∈ φ.source → D e = φ (p e) := fun e φ hφ he => by
    obtain ⟨g, hg⟩ := hD.exists_eventually_eq_smul e φ hφ he
    rw [hg.self_of_nhds, Subsingleton.elim g 1, one_smul]
  have hf : ∀ φ ∈ S.atlas, EqOn φ (fun y => D (Function.surjInv hD.surjective y)) φ.source :=
    fun φ hφ y hy => by
      change φ y = D (Function.surjInv hD.surjective y)
      rw [key _ φ hφ (by rwa [Function.surjInv_eq hD.surjective y]),
        Function.surjInv_eq hD.surjective y]
  refine ⟨fun y => D (Function.surjInv hD.surjective y), IsLocalHomeomorph.mk _ fun y => ?_, hf,
    funext fun e => ?_⟩
  · obtain ⟨φ, hφ, hy⟩ := S.exists_mem_atlas y
    exact ⟨φ, hy, (hf φ hφ).symm⟩
  · obtain ⟨φ, hφ, he⟩ := S.exists_mem_atlas (p e)
    rw [key e φ hφ he]
    exact hf φ hφ he

end Properties

section Analytic

open scoped Manifold ContDiff

variable {G V X M E : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ω X] [ConnectedSpace X] [T2Space X]
  [MulAction G X] [FaithfulSMul G X] [TopologicalSpace M] [TopologicalSpace E]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → M}
  {φ₁ : OpenPartialHomeomorph M X} {e₀ : E}

/-- In the setting of the source, a group `G` of real analytic diffeomorphisms of a connected
real analytic manifold `X`, the rigidity clause holds, so that a chart of a `(G, X)`-structure
has exactly one developing map that continues it from a given base point of the universal
cover. -/
theorem Structure.existsUnique_isDevelopingMap_of_contMDiff (S : Structure G X M)
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ω fun x : X => g • x) (hp : IsCoveringMap p)
    (hp' : Function.Surjective p) (hφ₁ : φ₁ ∈ S.atlas) (he₀ : p e₀ ∈ φ₁.source) :
    ∃! D : E → X, S.IsDevelopingMap p φ₁ e₀ D :=
  S.existsUnique_isDevelopingMap (eq_of_forall_smul_eq_smul_of_contMDiff hG) hp hp' hφ₁ he₀

end Analytic

section Examples

variable {G X M E Γ : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace E] [SimplyConnectedSpace E] [Group Γ] [MulAction Γ E] {p : E → M}
  {φ₁ : OpenPartialHomeomorph M X} {e₀ : E} {D : E → X}

/-- The structure that a local homeomorphism `D : E → X`, equivariant for a homomorphism
`ρ : Γ →* G`, defines on the orbit space `M` of a simply connected space `E` by a group `Γ` of
covering transformations has developing map `D`: it continues each chart that is a local
inverse of the projection followed by `D`. -/
theorem Structure.isDevelopingMap_ofDeveloping
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    (hp : IsQuotientCoveringMap p Γ) (hD : IsLocalHomeomorph D) (ρ : Γ →* G)
    (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e) (hφ₁ : φ₁ ∈ developingCharts p D)
    (he₀ : p e₀ ∈ φ₁.source) (h : ∀ᶠ e in 𝓝 e₀, D e = φ₁ (p e)) :
    (Structure.ofDeveloping hp hD ρ hρ).IsDevelopingMap p φ₁ e₀ D :=
  ⟨hG, hp.isCoveringMap, hp.surjective,
    Structure.developingCharts_subset_atlas_ofDeveloping hp hD ρ hρ hφ₁, he₀, h,
    fun e _ hφ he => Structure.eventually_eq_smul_of_mem_atlas_ofDeveloping hp hD ρ hρ e hφ he⟩

/-- The structure that an equivariant local homeomorphism `D` defines on an orbit space has
developing map `D`, for any base point. -/
theorem Structure.exists_isDevelopingMap_ofDeveloping
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    (hp : IsQuotientCoveringMap p Γ) (hD : IsLocalHomeomorph D) (ρ : Γ →* G)
    (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e) (e₀ : E) :
    ∃ φ₁, (Structure.ofDeveloping hp hD ρ hρ).IsDevelopingMap p φ₁ e₀ D := by
  obtain ⟨φ₁, hφ₁, he₀, h⟩ :=
    exists_mem_developingCharts_eventually_eq hp.isCoveringMap.isLocalHomeomorph hD e₀
  exact ⟨φ₁, Structure.isDevelopingMap_ofDeveloping hG hp hD ρ hρ hφ₁ he₀ h⟩

/-- The structure pulled back by a local homeomorphism `f : M → X` has developing map `f ∘ p`,
for every universal cover `p` of `M`. For the trivial group and a covering map `f` this is the
structure of a cover of `X`, whose developing map is a covering projection onto `X`. -/
theorem Structure.exists_isDevelopingMap_comp_ofLocalHomeomorph {f : M → X}
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    (hf : IsLocalHomeomorph f) (hp : IsCoveringMap p) (hp' : Function.Surjective p) (e₀ : E) :
    ∃ φ₁, (Structure.ofLocalHomeomorph G hf).IsDevelopingMap p φ₁ e₀ (f ∘ p) := by
  obtain ⟨φ₁, he₀, rfl⟩ := hf (p e₀)
  refine ⟨φ₁, hG, hp, hp', Structure.mem_atlas_ofLocalHomeomorph hf fun _ _ => rfl, he₀,
    Eventually.of_forall fun _ => rfl, fun e φ hφ he => ?_⟩
  obtain ⟨g, hg⟩ := Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hf hφ he
  exact ⟨g, hp.continuous.continuousAt.eventually hg⟩

/-- The model space `X`, with the structure pulled back by its identity, has the identity as
developing map when it is simply connected. -/
theorem Structure.exists_isDevelopingMap_id [SimplyConnectedSpace X]
    (hG : ∀ g h : G, ∀ U : Set X, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h)
    (x₀ : X) :
    ∃ φ₁, (Structure.ofLocalHomeomorph G (Homeomorph.refl X).isLocalHomeomorph).IsDevelopingMap
      (id : X → X) φ₁ x₀ id :=
  Structure.exists_isDevelopingMap_comp_ofLocalHomeomorph hG (Homeomorph.refl X).isLocalHomeomorph
    isQuotientCoveringMap_id_bot.isCoveringMap Function.surjective_id x₀

end Examples

section Circle

/-- The circle `ℝ/ℤ` with its translation structure has the identity of the line as developing
map. -/
theorem exists_isDevelopingMap_circleTranslation :
    ∃ φ₁, circleTranslation.IsDevelopingMap ((↑) : ℝ → AddCircle (1 : ℝ)) φ₁ 0 id :=
  Structure.exists_isDevelopingMap_ofDeveloping rigid_translation _ _ _ _ 0

/-- The circle `ℝ/ℤ` with the dilation structure of parameter `c ≠ 0` has the developing map
`t ↦ exp (c * t)`. -/
theorem exists_isDevelopingMap_circleDilation {c : ℝ} (hc : c ≠ 0) :
    ∃ φ₁, (circleDilation hc).IsDevelopingMap ((↑) : ℝ → AddCircle (1 : ℝ)) φ₁ 0
      fun t => Real.exp (c * t) :=
  Structure.exists_isDevelopingMap_ofDeveloping rigid_dilation _ _ _ _ 0

/-- The developing map `t ↦ exp (c * t)` of the dilation structure of the circle is not onto:
its image is the open half-line of the positive numbers. -/
theorem range_exp_mul {c : ℝ} (hc : c ≠ 0) : range (fun t : ℝ => Real.exp (c * t)) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact Real.exp_pos _
  · intro hy
    refine ⟨Real.log y / c, ?_⟩
    change Real.exp (c * (Real.log y / c)) = y
    rw [mul_div_cancel₀ _ hc, Real.exp_log hy]

/-- The doubling map of the line is not a developing map of the translation structure of the
circle, whatever the chart and the base point: it does not differ from the identity by a
translation. -/
theorem not_isDevelopingMap_circleTranslation_two_mul :
    ¬∃ φ₁ e₀, circleTranslation.IsDevelopingMap ((↑) : ℝ → AddCircle (1 : ℝ)) φ₁ e₀
      fun t => 2 * t := by
  rintro ⟨φ₁, e₀, h⟩
  obtain ⟨φ₂, h'⟩ := exists_isDevelopingMap_circleTranslation
  obtain ⟨g, hg, -⟩ := h'.existsUnique_forall_eq_smul h
  have h0 : (2 : ℝ) * 0 = g.toAdd + 0 := hg 0
  have h1 : (2 : ℝ) * 1 = g.toAdd + 1 := hg 1
  linarith

/-- The translation by one is not the developing map that continues, from the base point `0`,
the chart which the identity continues. -/
theorem not_isDevelopingMap_circleTranslation_add_one
    {φ₁ : OpenPartialHomeomorph (AddCircle (1 : ℝ)) ℝ}
    (h : circleTranslation.IsDevelopingMap ((↑) : ℝ → AddCircle (1 : ℝ)) φ₁ 0 id) :
    ¬circleTranslation.IsDevelopingMap ((↑) : ℝ → AddCircle (1 : ℝ)) φ₁ 0 fun t => t + 1 :=
  fun h' => by
    have := congrFun (h.eq h') 0
    norm_num at this

/-- The circle `ℝ/ℤ` covers itself by the map `x ↦ n • x`, for `n ≠ 0`. -/
theorem isCoveringMap_nsmul_addCircle (n : ℕ) [NeZero n] :
    IsCoveringMap fun x : AddCircle (1 : ℝ) => n • x :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isCoveringMap

/-- The fibres of the cover `x ↦ n • x` of the circle `ℝ/ℤ` by itself are finite, for `n ≠ 0`. -/
theorem finite_preimage_nsmul_addCircle (n : ℕ) [NeZero n] (y : AddCircle (1 : ℝ)) :
    ((fun x : AddCircle (1 : ℝ) => n • x) ⁻¹' {y}).Finite := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h0 : n • ((t / n : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn]
  refine ((AddCircle.finite_torsion (1 : ℝ) (NeZero.pos n)).image
    fun u => ((t / n : ℝ) : AddCircle (1 : ℝ)) + u).subset fun x hx => ?_
  refine ⟨x - ((t / n : ℝ) : AddCircle (1 : ℝ)), ?_, add_sub_cancel _ _⟩
  change n • (x - ((t / n : ℝ) : AddCircle (1 : ℝ))) = 0
  rw [smul_sub, h0, sub_eq_zero]
  exact hx

/-- The example of the source for the trivial group and the closed manifold `X = ℝ/ℤ`. The map
`x ↦ n • x` makes the circle `M = ℝ/ℤ` a finite-sheeted cover of `X`: a covering map with finite
fibres. For the structure of `M` pulled back by it, the developing map on the universal cover
`ℝ` of `M` is `t ↦ n • ↑t`, the covering projection of `M` onto `X` after the projection of `ℝ`
onto `M`; it is a covering map of `ℝ` onto `X`. -/
theorem exists_isDevelopingMap_circleCover {G : Type*} [Group G] [Subsingleton G]
    [MulAction G (AddCircle (1 : ℝ))] (n : ℕ) [NeZero n] :
    ((IsCoveringMap fun x : AddCircle (1 : ℝ) => n • x) ∧
        ∀ y : AddCircle (1 : ℝ), ((fun x : AddCircle (1 : ℝ) => n • x) ⁻¹' {y}).Finite) ∧
      (∃ φ₁, (Structure.ofLocalHomeomorph G
        (isCoveringMap_nsmul_addCircle n).isLocalHomeomorph).IsDevelopingMap
          ((↑) : ℝ → AddCircle (1 : ℝ)) φ₁ 0 fun t => n • (t : AddCircle (1 : ℝ))) ∧
      (IsCoveringMap fun t : ℝ => n • (t : AddCircle (1 : ℝ))) ∧
      Function.Surjective fun t : ℝ => n • (t : AddCircle (1 : ℝ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hD : (fun t : ℝ => n • (t : AddCircle (1 : ℝ))) =
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ Homeomorph.mulLeft₀ (n : ℝ) hn := by
    funext t
    rw [Function.comp_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    rfl
  refine ⟨⟨isCoveringMap_nsmul_addCircle n, finite_preimage_nsmul_addCircle n⟩, ?_, ?_, ?_⟩
  · exact Structure.exists_isDevelopingMap_comp_ofLocalHomeomorph
      (fun g h _ _ _ _ => Subsingleton.elim g h) _ (AddCircle.isCoveringMap_coe (1 : ℝ))
      QuotientAddGroup.mk_surjective 0
  · rw [hD]
    exact (AddCircle.isCoveringMap_coe (1 : ℝ)).comp_homeomorph _
  · rw [hD]
    exact QuotientAddGroup.mk_surjective.comp (Homeomorph.mulLeft₀ (n : ℝ) hn).surjective

end Circle

end GX
