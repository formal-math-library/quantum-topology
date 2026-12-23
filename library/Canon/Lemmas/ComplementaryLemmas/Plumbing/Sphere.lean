import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.FourPoints
import Canon.Lemmas.ComplementaryLemmas.Plumbing.Unique
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.HalfPlaneCovering
import Canon.Lemmas.Vertex.MovingPoints

/-!
# Four points of the Riemann sphere

Four points of the sphere can be moved by an automorphism to `0`, `x`, `1` and `∞` for one number
`x`, their cross ratio. A permutation of the points changes it to one of the six numbers `y`,
`1 - y` and `1 / y` for `y = x` or `y = x / (x - 1)`.
-/

open Set Filter OnePoint
open scoped Manifold Topology
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.Plumbing

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A continuous map of the sphere that is holomorphic off a finite set is holomorphic. -/
theorem mdifferentiable_of_finite {e : OnePoint ℂ → OnePoint ℂ} (he : Continuous e) {S : Set ℂ}
    (hS : S.Finite) {g : ℂ → ℂ} (hg : ∀ z ∉ S, DifferentiableAt ℂ g z ∧ e z = g z) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := by
  have h1 (z : ℂ) (hz : z ∉ S) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (z : OnePoint ℂ) := by
    refine mdifferentiableAt_of_comp (F := fun z : ℂ => (z : OnePoint ℂ))
      (G := fun z => (g z : OnePoint ℂ)) hS.isClosed.isOpen_compl
      CFT.mdifferentiable_coe_onePoint.mdifferentiableOn OnePoint.coe_injective.injOn
      (fun w hw => ?_) (fun w hw => (hg w hw).2) hz
    exact ((CFT.mdifferentiable_coe_onePoint _).comp w
      (hg w hw).1.mdifferentiableAt).mdifferentiableWithinAt
  intro x
  set φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  have hT : (insert ∞ ((↑) '' S) : Set (OnePoint ℂ)).Finite := (hS.image _).insert _
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ φ.symm) (φ x) := by
    refine mdifferentiableAt_of_punctured (he.continuousAt.comp
      (φ.continuousAt_symm (φ.map_source hx))) ?_
    have h3 : ((insert ∞ ((↑) '' S) : Set (OnePoint ℂ)) \ {x})ᶜ ∈ 𝓝 (φ.symm (φ x)) := by
      rw [φ.left_inv hx]
      exact (hT.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds ((φ.continuousAt_symm
      (φ.map_source hx)).preimage_mem_nhds h3), self_mem_nhdsWithin, nhdsWithin_le_nhds
      (φ.open_target.mem_nhds (φ.map_source hx))] with w hw hne hwt
    have hwx : φ.symm w ≠ x := fun h => hne (by rw [← h, φ.right_inv hwt]; rfl)
    refine MDifferentiableAt.comp w ?_ (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hwt)
    have hw' : φ.symm w ∉ (insert ∞ ((↑) '' S) : Set (OnePoint ℂ)) := fun h => hw ⟨h, hwx⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hw' (Or.inl h)
    rw [← hz] at hw' ⊢
    exact h1 z fun h => hw' (Or.inr (mem_image_of_mem _ h))
  refine (h2.comp x (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hx)).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hx] with y hy
  exact congrArg e (φ.left_inv hy).symm

/-- A holomorphic homeomorphism of the sphere as an automorphism. -/
def toBiholomorph (e : OnePoint ℂ ≃ₜ OnePoint ℂ) (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) :
    RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ) where
  toEquiv := e.toEquiv
  mdifferentiable_toFun := h
  mdifferentiable_invFun := mdifferentiableOn_univ.1
    (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_univ isOpen_univ
      h.mdifferentiableOn (bijOn_univ.2 e.bijective)
      ⟨fun x _ => e.left_inv x, fun x _ => e.right_inv x⟩ e.symm.continuous.continuousOn)

/-- Two tuples of points of the sphere are congruent if an automorphism carries one to the other. -/
def Congruent {n : ℕ} (m m' : Fin n → OnePoint ℂ) : Prop :=
  ∃ e : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ), ∀ k, e.toEquiv (m k) = m' k

variable {n : ℕ} {m m' m'' : Fin n → OnePoint ℂ}

/-- Congruence is symmetric. -/
theorem Congruent.symm (h : Congruent m m') : Congruent m' m := by
  obtain ⟨e, he⟩ := h
  exact ⟨{ toEquiv := e.toEquiv.symm
           mdifferentiable_toFun := e.mdifferentiable_invFun
           mdifferentiable_invFun := e.mdifferentiable_toFun },
    fun k => (Equiv.symm_apply_eq e.toEquiv).2 (he k).symm⟩

/-- Congruence is transitive. -/
theorem Congruent.trans (h : Congruent m m') (h' : Congruent m' m'') : Congruent m m'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨{ toEquiv := e.toEquiv.trans e'.toEquiv
           mdifferentiable_toFun := e'.mdifferentiable_toFun.comp e.mdifferentiable_toFun
           mdifferentiable_invFun := e.mdifferentiable_invFun.comp e'.mdifferentiable_invFun },
    fun k => (congrArg e'.toEquiv (he k)).trans (he' k)⟩

/-- Congruence does not depend on the order of the points. -/
theorem Congruent.comp (h : Congruent m m') (σ : Fin n → Fin n) : Congruent (m ∘ σ) (m' ∘ σ) :=
  h.imp fun _ he k => he (σ k)

/-- An affine map of the plane, as a map of the sphere. -/
def affine (a : ℂ) (ha : a ≠ 0) (b : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Homeomorph.onePointCongr ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b))

/-- The image of a tuple under an affine map is congruent to it. -/
theorem congruent_affine {a : ℂ} (ha : a ≠ 0) {b : ℂ} (h : ∀ k, affine a ha b (m k) = m' k) :
    Congruent m m' :=
  ⟨toBiholomorph (affine a ha b) (mdifferentiable_of_finite (affine a ha b).continuous
    finite_empty (g := fun z => a * z + b) fun z _ => ⟨by fun_prop, rfl⟩), h⟩

/-- The inverse of a tuple is congruent to it. -/
theorem congruent_inv (h : ∀ k, sphereInv (m k) = m' k) : Congruent m m' :=
  ⟨toBiholomorph sphereInvHomeomorph (mdifferentiable_of_finite sphereInvHomeomorph.continuous
    (finite_singleton 0) (g := fun z => z⁻¹) fun _ hz =>
      ⟨differentiableAt_inv hz, sphereInv_coe_of_ne hz⟩), h⟩

/-- **The cross ratio** of four points does not depend on their position. -/
theorem eq_of_congruent_standard {x y : ℂ} (h : Congruent (standard x) (standard y)) : x = y := by
  obtain ⟨e, he⟩ := h
  have hf (z : ℂ) : ∃ w : ℂ, (w : OnePoint ℂ) = e.toEquiv z := OnePoint.ne_infty_iff_exists.1
    fun h => OnePoint.coe_ne_infty z (e.toEquiv.injective (h.trans (he 3).symm))
  choose f hf using hf
  have hd : Differentiable ℂ f := fun z => by
    have h1 := (e.mdifferentiable_toFun (z : OnePoint ℂ)).comp z
      (CFT.mdifferentiable_coe_onePoint z)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) chartZero (e.toEquiv (z : OnePoint ℂ)) :=
      mdifferentiableAt_atlas chartZero_mem_atlas (by rw [chartZero_source, ← hf]; exact ⟨_, rfl⟩)
    have h3 : chartZero ∘ e.toEquiv ∘ (fun z : ℂ => (z : OnePoint ℂ)) = f :=
      funext fun w => (congrArg chartZero (hf w).symm).trans (chartZero_coe _)
    exact h3 ▸ (h2.comp z h1).differentiableAt
  have hi : Function.Injective f := fun z w h => OnePoint.coe_injective (e.toEquiv.injective
    (by rw [← hf, ← hf, h]))
  obtain ⟨a, ha⟩ := StatementNotions.OpenModuli.exists_affine_of_injective hd hi
  have h0 : f 0 = 0 := OnePoint.coe_injective ((hf 0).trans (he 0))
  have h1 : f 1 = 1 := OnePoint.coe_injective ((hf 1).trans (he 2))
  have hx : f x = y := OnePoint.coe_injective ((hf x).trans (he 1))
  have ha1 : a = 1 := by rw [← h1, ha 1, h0, mul_one, add_zero]
  rw [← hx, ha x, h0, ha1, one_mul, add_zero]

/-- The exchange of the first two points. -/
theorem congruent_swap_zero_one {x : ℂ} (h1 : x ≠ 1) :
    Congruent (standard x ∘ Equiv.swap 0 1) (standard (x / (x - 1))) := by
  have h : (1 - x) ≠ 0 := sub_ne_zero.2 h1.symm
  have h' : x - 1 ≠ 0 := sub_ne_zero.2 h1
  refine congruent_affine (inv_ne_zero h) (b := -x / (1 - x)) fun k => ?_
  fin_cases k
  · refine congrArg OnePoint.some (?_ : (1 - x)⁻¹ * x + -x / (1 - x) = 0)
    field_simp
    ring
  · refine congrArg OnePoint.some (?_ : (1 - x)⁻¹ * 0 + -x / (1 - x) = x / (x - 1))
    rw [mul_zero, zero_add, ← neg_sub x 1, neg_div_neg_eq]
  · refine congrArg OnePoint.some (?_ : (1 - x)⁻¹ * 1 + -x / (1 - x) = 1)
    field_simp
    ring
  · rfl

/-- The exchange of the second and the third point. -/
theorem congruent_swap_one_two {x : ℂ} (h0 : x ≠ 0) :
    Congruent (standard x ∘ Equiv.swap 1 2) (standard x⁻¹) := by
  refine congruent_affine (inv_ne_zero h0) (b := 0) fun k => ?_
  fin_cases k
  · exact congrArg OnePoint.some (by simp : x⁻¹ * 0 + 0 = 0)
  · exact congrArg OnePoint.some (by simp : x⁻¹ * 1 + 0 = x⁻¹)
  · exact congrArg OnePoint.some (by simp [h0] : x⁻¹ * x + 0 = 1)
  · rfl

/-- The exchange of the last two points. -/
theorem congruent_swap_two_three {x : ℂ} (h1 : x ≠ 1) :
    Congruent (standard x ∘ Equiv.swap 2 3) (standard (x / (x - 1))) := by
  have h' : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have c1 : Congruent (standard x ∘ Equiv.swap 2 3)
      ![((-1 : ℂ) : OnePoint ℂ), ((x - 1 : ℂ) : OnePoint ℂ), ∞, ((0 : ℂ) : OnePoint ℂ)] := by
    refine congruent_affine one_ne_zero (b := -1) fun k => ?_
    fin_cases k
    · exact congrArg OnePoint.some (by simp : (1 : ℂ) * 0 + -1 = -1)
    · exact congrArg OnePoint.some (by ring : 1 * x + -1 = x - 1)
    · rfl
    · exact congrArg OnePoint.some (by simp : (1 : ℂ) * 1 + -1 = 0)
  have c2 : Congruent
      ![((-1 : ℂ) : OnePoint ℂ), ((x - 1 : ℂ) : OnePoint ℂ), ∞, ((0 : ℂ) : OnePoint ℂ)]
      ![((-1 : ℂ) : OnePoint ℂ), (((x - 1)⁻¹ : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞] := by
    refine congruent_inv fun k => ?_
    fin_cases k
    · exact (sphereInv_coe_of_ne (by simp)).trans (congrArg OnePoint.some (by norm_num))
    · exact sphereInv_coe_of_ne h'
    · exact sphereInv_infty
    · exact sphereInv_zero
  refine (c1.trans c2).trans (congruent_affine one_ne_zero (b := 1) fun k => ?_)
  fin_cases k
  · exact congrArg OnePoint.some (by simp : (1 : ℂ) * -1 + 1 = 0)
  · refine congrArg OnePoint.some (?_ : 1 * (x - 1)⁻¹ + 1 = x / (x - 1))
    field_simp
    ring
  · exact congrArg OnePoint.some (by simp : (1 : ℂ) * 0 + 1 = 1)
  · rfl

/-- The coordinates of a cross ratio near `0`, `1` and `∞`. -/
def channelCoord : Fin 3 → ℂ → ℂ := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

/-- The number `x` itself and the cross ratio of the points in the order `x`, `0`, `1`, `∞`. -/
def turned : Fin 2 → ℂ → ℂ := ![fun x => x, fun x => x / (x - 1)]

/-- The six cross ratios of four points go into each other if two points are exchanged. -/
theorem exists_channelCoord_inv (k : Fin 3) (d : Fin 2) : ∃ k' d', ∀ x : ℂ, x ≠ 0 → x ≠ 1 →
    channelCoord k (turned d x⁻¹) = channelCoord k' (turned d' x) := by
  have h1 (x : ℂ) (h0 : x ≠ 0) (h1 : x ≠ 1) : x⁻¹ / (x⁻¹ - 1) = 1 - x / (x - 1) := by
    have h2 : x - 1 ≠ 0 := sub_ne_zero.2 h1
    have h3 : 1 - x ≠ 0 := sub_ne_zero.2 h1.symm
    rw [← mul_div_mul_right _ _ h0, sub_mul, inv_mul_cancel₀ h0, one_mul]
    field_simp
    ring
  have h2 (x : ℂ) (h1 : x ≠ 1) : (1 - x / (x - 1))⁻¹ = 1 - x := by
    have h2 : x - 1 ≠ 0 := sub_ne_zero.2 h1
    rw [one_sub_div h2, inv_div]
    ring
  fin_cases k <;> fin_cases d
  · exact ⟨2, 0, fun x _ _ => rfl⟩
  · exact ⟨1, 1, h1⟩
  · refine ⟨2, 1, fun x h0 _ => (?_ : 1 - x⁻¹ = (x / (x - 1))⁻¹)⟩
    rw [inv_div, sub_div, div_self h0, one_div]
  · refine ⟨0, 1, fun x h0 h => (?_ : 1 - x⁻¹ / (x⁻¹ - 1) = x / (x - 1))⟩
    rw [h1 x h0 h, sub_sub_cancel]
  · exact ⟨0, 0, fun x _ _ => inv_inv x⟩
  · refine ⟨1, 0, fun x h0 h => (?_ : (x⁻¹ / (x⁻¹ - 1))⁻¹ = 1 - x)⟩
    rw [h1 x h0 h, h2 x h]

/-- The number `x / (x - 1)` is neither `0` nor `1`. -/
theorem div_sub_one_ne {x : ℂ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    x / (x - 1) ≠ 0 ∧ x / (x - 1) ≠ 1 := by
  have h2 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  refine ⟨div_ne_zero h0 h2, fun h => ?_⟩
  rw [div_eq_one_iff_eq h2] at h
  exact one_ne_zero (α := ℂ) (by linear_combination h)

/-- The map `x ↦ x / (x - 1)` is an involution. -/
theorem turned_turned (d : Fin 2) {x : ℂ} (h1 : x ≠ 1) :
    turned d (x / (x - 1)) = turned (d + 1) x := by
  have h2 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  fin_cases d
  · rfl
  · show x / (x - 1) / (x / (x - 1) - 1) = x
    field_simp
    ring

/-- **The cross ratio of permuted points** is one of six functions of the cross ratio. -/
theorem exists_congruent_permuted (π : Equiv.Perm (Fin 4)) : ∃ k d, ∀ x : ℂ, x ≠ 0 → x ≠ 1 →
    Congruent (standard x ∘ π) (standard (channelCoord k (turned d x))) := by
  have hπ : π ∈ Submonoid.closure (range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hπ using Submonoid.closure_induction_left with
  | one => exact ⟨0, 0, fun x _ _ => ⟨toBiholomorph (.refl _) mdifferentiable_id, fun k => rfl⟩⟩
  | mul_left σ hσ π _ ih =>
    obtain ⟨i, rfl⟩ := hσ
    obtain ⟨k, d, h⟩ := ih
    fin_cases i
    · refine ⟨k, d + 1, fun x h0 h1 => ?_⟩
      have h2 := div_sub_one_ne h0 h1
      rw [← turned_turned d h1]
      exact ((congruent_swap_zero_one h1).comp π).trans (h _ h2.1 h2.2)
    · obtain ⟨k', d', hk⟩ := exists_channelCoord_inv k d
      refine ⟨k', d', fun x h0 h1 => ?_⟩
      rw [← hk x h0 h1]
      exact ((congruent_swap_one_two h0).comp π).trans (h _ (inv_ne_zero h0)
        (inv_eq_one.not.2 h1))
    · refine ⟨k, d + 1, fun x h0 h1 => ?_⟩
      have h2 := div_sub_one_ne h0 h1
      rw [← turned_turned d h1]
      exact ((congruent_swap_two_three h1).comp π).trans (h _ h2.1 h2.2)

end ComplementaryLemmas.Plumbing
