/-
Affine spaces of connections and the gradients of the functions on them.
-/
import Canon.Lemmas.ComplementaryLemmas.GelfandDickey.PolynomialField
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Affine spaces of connections and gradients of functions

The space of opers on the punctured disc consists of the connections `∇ = d/dt + η`, where `η` runs
over an affine space `p + 𝔟((t))` in a loop algebra, modulo the gauge action of `𝔫((t))`. This file
has the abstract form of this situation, with a Lie algebra `V` in the place of the loop algebra,
and studies the functions on it: on connections with bounded poles they are polynomial, and they
have a gradient at every point.

* `ComplementaryLemmas.GelfandDickey.ConnectionSpace`: the data.
* `ComplementaryLemmas.GelfandDickey.ConnectionSpace.IsGradient`: the gradients of a function at a point.
* `ComplementaryLemmas.GelfandDickey.ConnectionSpace.IsRegular`: the functions of the space.
* `ComplementaryLemmas.GelfandDickey.ConnectionSpace.exists_hessian`: their second derivative.
-/

namespace ComplementaryLemmas.GelfandDickey

/-- An affine space `points` of connections `∇ = deriv + η`, `η ∈ V`, in a Lie algebra `V` with an
invariant form: a translate of the subspace `b`, on which the subspace `n` acts by infinitesimal
gauge transformations, where `b` is the orthogonal complement of `n`. The subspaces `pole N` bound
the pole of an element; the form makes `V` its own continuous dual. -/
structure ConnectionSpace (k V : Type*) [Field k] [LieRing V] [LieAlgebra k V] where
  /-- The invariant form. -/
  form : LinearMap.BilinForm k V
  form_symm (x y : V) : form x y = form y x
  form_lie (x y z : V) : form ⁅x, y⁆ z = form x ⁅y, z⁆
  /-- The derivation `d/dt`. -/
  deriv : V →ₗ[k] V
  deriv_lie (x y : V) : deriv ⁅x, y⁆ = ⁅deriv x, y⁆ + ⁅x, deriv y⁆
  form_deriv (x y : V) : form (deriv x) y = -form x (deriv y)
  /-- The infinitesimal gauge transformations. -/
  n : Submodule k V
  /-- The tangent vectors. -/
  b : Submodule k V
  mem_b (y : V) : y ∈ b ↔ ∀ x ∈ n, form x y = 0
  /-- A projection along `n`. -/
  proj : V →ₗ[k] V
  sub_proj_mem (x : V) : x - proj x ∈ n
  /-- The adjoint of the projection, with values in `b`. -/
  adjoint : V →ₗ[k] V
  adjoint_mem (y : V) : adjoint y ∈ b
  form_proj (x y : V) : form (proj x) y = form x (adjoint y)
  /-- The elements with a pole of order at most `N`. -/
  pole : ℕ → Submodule k V
  pole_mono : Monotone pole
  exists_mem_pole (x : V) : ∃ N, x ∈ pole N
  adjoint_mem_pole {N : ℕ} {y : V} : y ∈ pole N → adjoint y ∈ pole N
  exists_deriv_mem (N : ℕ) : ∃ K, ∀ x ∈ pole N, deriv x ∈ pole K
  exists_lie_mem (N : ℕ) : ∃ K, ∀ x ∈ pole N, ∀ y ∈ pole N, ⁅x, y⁆ ∈ pole K
  exists_orthogonal_le : ∃ N, ∀ x, (∀ y ∈ pole N, form x y = 0) → x ∈ pole N
  exists_form_eq (f : V →ₗ[k] k) (N : ℕ) :
    (∀ x, (∀ y ∈ pole N, form x y = 0) → f x = 0) → ∃ u, ∀ x, f x = form u x
  /-- The connections. -/
  points : Set V
  add_mem_points {η v : V} : η ∈ points → v ∈ b → η + v ∈ points
  deriv_add_lie_mem {η x : V} : η ∈ points → x ∈ n → deriv x + ⁅η, x⁆ ∈ b

namespace ConnectionSpace

variable {k V : Type*} [Field k] [LieRing V] [LieAlgebra k V] (S : ConnectionSpace k V)

/-- The connection `∇ = d/dt + [η, ·]` on `V`. -/
def nabla (η : V) : V →ₗ[k] V := S.deriv + LieAlgebra.ad k V η

@[simp]
theorem nabla_apply (η x : V) : S.nabla η x = S.deriv x + ⁅η, x⁆ := rfl

theorem nabla_add_smul (η v x : V) (s : k) :
    S.nabla (η + s • v) x = S.nabla η x + s • ⁅v, x⁆ := by
  simp [add_assoc]

theorem form_nabla (η x y : V) : S.form (S.nabla η x) y = -S.form x (S.nabla η y) := by
  rw [nabla_apply, nabla_apply, map_add, map_add, LinearMap.add_apply, S.form_deriv, ← lie_skew,
    map_neg, LinearMap.neg_apply, S.form_lie, neg_add]

theorem nabla_lie (η x y : V) : S.nabla η ⁅x, y⁆ = ⁅S.nabla η x, y⁆ + ⁅x, S.nabla η y⁆ := by
  simp only [nabla_apply, S.deriv_lie, add_lie, lie_add, leibniz_lie η x y]
  abel

variable {S}

theorem form_proj_of_mem {v : V} (hv : v ∈ S.b) (x : V) : S.form (S.proj x) v = S.form x v := by
  have h := (S.mem_b v).1 hv _ (S.sub_proj_mem x)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  exact h.symm

theorem add_smul_mem {η v : V} (hη : η ∈ S.points) (hv : v ∈ S.b) (s : k) :
    η + s • v ∈ S.points := S.add_mem_points hη (S.b.smul_mem s hv)

variable (S) in
/-- The vector `u` is a gradient of the function `φ` at the connection `η`: the derivative of `φ`
along `v ∈ b` is the pairing of `u` and `v`, and `∇ u` lies in `b`. -/
structure IsGradient (φ : V → k) (η u : V) : Prop where
  nabla_mem : S.nabla η u ∈ S.b
  hasLinearTerm {v : V} (hv : v ∈ S.b) : HasLinearTerm (fun s : k => φ (η + s • v)) (S.form u v)

/-- The projection along `n` of a gradient is a gradient. -/
theorem IsGradient.proj {φ : V → k} {η u : V} (hη : η ∈ S.points) (h : S.IsGradient φ η u) :
    S.IsGradient φ η (S.proj u) := by
  refine ⟨?_, fun hv => (form_proj_of_mem hv u).symm ▸ h.hasLinearTerm hv⟩
  have := S.b.sub_mem h.nabla_mem (S.deriv_add_lie_mem hη (S.sub_proj_mem u))
  rwa [← nabla_apply, ← map_sub, sub_sub_cancel] at this

variable (S) in
/-- The functions on the space of connections: on the connections with poles of order at most `N`
the function is a polynomial in the functions `η ↦ form u η`, and it has a gradient everywhere. -/
structure IsRegular (φ : V → k) : Prop where
  exists_polynomial (N : ℕ) : ∃ f ∈ polynomialFunctions S.form,
    ∀ η ∈ S.points, η ∈ S.pole N → φ η = f η
  exists_isGradient {η : V} (hη : η ∈ S.points) : ∃ u, S.IsGradient φ η u

variable (S) in
/-- The field `g` consists of gradients of `φ`, and on the connections with bounded poles it is a
polynomial field, up to elements orthogonal to a subspace `pole N`. -/
structure IsGradientField (φ : V → k) (g : V → V) : Prop where
  isGradient {η : V} (hη : η ∈ S.points) : S.IsGradient φ η (g η)
  exists_field (N : ℕ) : ∃ G ∈ polynomialFields S.form, ∃ H : V → V → V,
    (∀ η v, HasLinearTerm (fun s : k => G (η + s • v)) (H η v)) ∧
    (∀ η, ∀ v ∈ S.b, ∀ w ∈ S.b, S.form (H η v) w = S.form (H η w) v) ∧
    ∀ η ∈ S.points, η ∈ S.pole N → ∀ y ∈ S.pole N, S.form (G η) y = S.form (g η) y

/-- Every function of the space has a field of gradients. -/
theorem IsRegular.exists_isGradientField [Infinite k] {φ : V → k} (hφ : S.IsRegular φ) :
    ∃ g, S.IsGradientField φ g := by
  classical
  refine ⟨fun η => if h : η ∈ S.points then S.proj (hφ.exists_isGradient h).choose else 0,
    fun {η} hη => ?_, fun N => ?_⟩
  · rw [dif_pos hη]
    exact (hφ.exists_isGradient hη).choose_spec.proj hη
  · obtain ⟨f, hf, hφf⟩ := hφ.exists_polynomial N
    obtain ⟨G, hG, H, hfG, hGH, hH⟩ := exists_gradient hf
    refine ⟨_, map_mem_polynomialFields S.proj hG, fun η v => S.proj (H η v),
      fun η v => (hGH η v).map S.proj, fun η v hv w hw => ?_, fun η hη hN y hy => ?_⟩
    · rw [form_proj_of_mem hw, form_proj_of_mem hv, hH]
    · rw [dif_pos hη, S.form_proj, S.form_proj]
      refine (hfG η _).unique (((hφ.exists_isGradient hη).choose_spec.hasLinearTerm
        (S.adjoint_mem y)).congr (fun s => ?_) rfl)
      exact (hφf _ (add_smul_mem hη (S.adjoint_mem y) s)
        (add_mem hN ((S.pole N).smul_mem s (S.adjoint_mem_pole hy)))).symm

variable (S) in
/-- A subspace of finite dimension has bounded poles. -/
theorem exists_le_pole {W : Submodule k V} (hW : W.FG) : ∃ N, W ≤ S.pole N := by
  classical
  obtain ⟨t, rfl⟩ := hW
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x t hx ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := S.exists_mem_pole x
    refine ⟨max M N, Submodule.span_le.2 ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨S.pole_mono (le_max_left M N) hM, fun y hy =>
      S.pole_mono (le_max_right M N) (hN (Submodule.subset_span hy))⟩

/-- On the connections with poles of order at most `M` the gradient has bounded poles, and so have
the polynomial fields that approximate it, with a bound `R` that does not depend on the precision
`N`. -/
theorem IsGradientField.exists_bound {φ : V → k} {g : V → V} (hg : S.IsGradientField φ g) (M : ℕ) :
    ∃ R₀, ∀ R ≥ R₀, ∀ N, ∃ G ∈ polynomialFields S.form, ∃ H : V → V → V,
      (∀ η v, HasLinearTerm (fun s : k => G (η + s • v)) (H η v)) ∧
      (∀ η, ∀ v ∈ S.b, ∀ w ∈ S.b, S.form (H η v) w = S.form (H η w) v) ∧
      ∀ η ∈ S.points, η ∈ S.pole M → G η ∈ S.pole R ∧ g η ∈ S.pole R ∧
        ∀ y ∈ S.pole N, S.form (G η) y = S.form (g η) y := by
  obtain ⟨N₀, hN₀⟩ := S.exists_orthogonal_le
  have key {N R : ℕ} (hN : N₀ ≤ N) (hR : N₀ ≤ R) {x y : V} (hx : x ∈ S.pole R)
      (h : ∀ z ∈ S.pole N, S.form x z = S.form y z) : y ∈ S.pole R := by
    rw [← sub_sub_cancel x y]
    refine sub_mem hx (S.pole_mono hR (hN₀ _ fun z hz => ?_))
    rw [map_sub, LinearMap.sub_apply, h z (S.pole_mono hN hz), sub_self]
  obtain ⟨G₁, hG₁, -, -, -, h₁⟩ := hg.exists_field (max M N₀)
  obtain ⟨W, hW, hGW⟩ := exists_fg_forall_mem hG₁
  obtain ⟨R₁, hR₁⟩ := S.exists_le_pole hW
  have hb {R : ℕ} (hR : max R₁ N₀ ≤ R) {η : V} (hη : η ∈ S.points) (hM : η ∈ S.pole M) :
      g η ∈ S.pole R :=
    key (le_max_right M N₀) ((le_max_right _ _).trans hR)
      (S.pole_mono ((le_max_left _ _).trans hR) (hR₁ (hGW η)))
      (h₁ η hη (S.pole_mono (le_max_left _ _) hM))
  refine ⟨max R₁ N₀, fun R hR N => ?_⟩
  obtain ⟨G, hG, H, hGH, hH, h⟩ := hg.exists_field (max N (max M N₀))
  refine ⟨G, hG, H, hGH, hH, fun η hη hM => ?_⟩
  have h' := h η hη (S.pole_mono ((le_max_left M N₀).trans (le_max_right _ _)) hM)
  exact ⟨key ((le_max_right M N₀).trans (le_max_right N _)) ((le_max_right _ _).trans hR)
    (hb hR hη hM) fun z hz => (h' z hz).symm, hb hR hη hM, fun y hy =>
    h' y (S.pole_mono (le_max_left _ _) hy)⟩

/-- **The second derivative.** The gradient field of a function is differentiable along every
tangent vector `w` at a connection `η`, when it is paired with vectors of `V`, and the derivative
`U w` is symmetric. -/
theorem IsGradientField.exists_hessian [Infinite k] {φ : V → k} {g : V → V}
    (hg : S.IsGradientField φ g) {η : V} (hη : η ∈ S.points) :
    ∃ U : V → V, (∀ w ∈ S.b, ∀ y, HasLinearTerm (fun s : k => S.form (g (η + s • w)) y)
      (S.form (U w) y)) ∧ ∀ v ∈ S.b, ∀ w ∈ S.b, S.form (U w) v = S.form (U v) w := by
  have hb {M : ℕ} {w : V} (hM : η ∈ S.pole M) (hw : w ∈ S.pole M) (s : k) : η + s • w ∈ S.pole M :=
    add_mem hM ((S.pole M).smul_mem s hw)
  have key (w : V) (hw : w ∈ S.b) : ∃ u, ∀ y, HasLinearTerm (fun s : k =>
      S.form (g (η + s • w)) y) (S.form u y) := by
    obtain ⟨M₁, hM₁⟩ := S.exists_mem_pole η
    obtain ⟨M₂, hM₂⟩ := S.exists_mem_pole w
    have hM := hb (S.pole_mono (le_max_left M₁ M₂) hM₁) (S.pole_mono (le_max_right M₁ M₂) hM₂)
    obtain ⟨R, hR⟩ := hg.exists_bound (max M₁ M₂)
    have hex (y : V) : ∃ c, HasLinearTerm (fun s : k => S.form (g (η + s • w)) y) c := by
      obtain ⟨N, hN⟩ := S.exists_mem_pole y
      obtain ⟨G, -, H, hGH, -, h⟩ := hR R le_rfl N
      exact ⟨_, ((hGH η w).map (S.form.flip y)).congr (fun s =>
        ((h _ (add_smul_mem hη hw s) (hM s)).2.2 y hN).symm) rfl⟩
    choose f hf using hex
    obtain ⟨u, hu⟩ := S.exists_form_eq
      { toFun := f
        map_add' := fun y z => (hf (y + z)).unique
          (((hf y).add (hf z)).congr (fun s => map_add _ _ _) rfl)
        map_smul' := fun c y => (hf (c • y)).unique
          (((hf y).map (c • LinearMap.id)).congr (fun s => map_smul _ _ _) rfl) } R fun y hy => by
      refine (hf y).unique ((HasLinearTerm.const 0).congr (fun s => ?_) rfl)
      obtain ⟨G, -, H, -, -, h⟩ := hR R le_rfl 0
      rw [S.form_symm, hy _ (h _ (add_smul_mem hη hw s) (hM s)).2.1]
    exact ⟨u, fun y => (hu y) ▸ hf y⟩
  choose! U hU using key
  refine ⟨U, hU, fun v hv w hw => ?_⟩
  obtain ⟨M₁, hM₁⟩ := S.exists_mem_pole η
  obtain ⟨M₂, hM₂⟩ := S.exists_mem_pole v
  obtain ⟨M₃, hM₃⟩ := S.exists_mem_pole w
  obtain ⟨G, -, H, hGH, hH, h⟩ := hg.exists_field (max M₁ (max M₂ M₃))
  replace hM₁ := S.pole_mono (le_max_left M₁ (max M₂ M₃)) hM₁
  replace hM₂ := S.pole_mono ((le_max_left M₂ M₃).trans (le_max_right M₁ _)) hM₂
  replace hM₃ := S.pole_mono ((le_max_right M₂ M₃).trans (le_max_right M₁ _)) hM₃
  have h₁ : S.form (U w) v = S.form (H η w) v := (hU w hw v).unique
    (((hGH η w).map (S.form.flip v)).congr (fun s =>
      (h _ (add_smul_mem hη hw s) (hb hM₁ hM₃ s) v hM₂).symm) rfl)
  have h₂ : S.form (U v) w = S.form (H η v) w := (hU v hv w).unique
    (((hGH η v).map (S.form.flip w)).congr (fun s =>
      (h _ (add_smul_mem hη hv s) (hb hM₁ hM₂ s) w hM₃).symm) rfl)
  rw [h₁, h₂, hH η v hv w hw]

end ConnectionSpace

end ComplementaryLemmas.GelfandDickey
