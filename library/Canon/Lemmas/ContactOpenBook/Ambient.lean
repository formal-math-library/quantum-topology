/-
A compact contact submanifold of a Euclidean space, described by a retraction and a one-form.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Contact submanifolds of Euclidean space in coordinates of the ambient space

A closed contact three-manifold embedded in `ℝ^N` is described by the retraction `Φ` of a
neighbourhood and by a one-form `a` on it.  The differential `T y` of `Φ` at a point of the
manifold projects onto the tangent space.  Formulas in the ambient coordinates give smooth
extensions of the Reeb field, of the projection to the contact planes and of the two quadratic
forms on covectors of the planes that a conformal frame `(e₁, e₂)` turns into
`Im (conj (l e₁) * l e₂)` and `|l e₁|² + |l e₂|²`.

## Main results

* `ContactOpenBook.Ambient.exists_frame`: every point has such a frame.
* `ContactOpenBook.Ambient.contDiffOn_reeb` and the lemmas after it: smoothness near the manifold.
-/

open scoped ContDiff InnerProductSpace ComplexConjugate
open Set Finset

noncomputable section

namespace ContactOpenBook

/-- The ambient Euclidean space. -/
abbrev Space (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- A compact set `carrier` fixed by a map `Φ` of a neighbourhood onto it, with a one-form `a`
that is a contact form on the image of the differential of `Φ` at each point of `carrier`. -/
structure Ambient (N : ℕ) where
  /-- The points of the manifold. -/
  carrier : Set (EuclideanSpace ℝ (Fin N))
  /-- The neighbourhood. -/
  dom : Set (EuclideanSpace ℝ (Fin N))
  /-- The retraction. -/
  Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- The one-form. -/
  a : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ
  /-- The manifold is compact. -/
  isCompact : IsCompact carrier
  /-- There is a point. -/
  nonempty : carrier.Nonempty
  /-- The neighbourhood is open. -/
  isOpen_dom : IsOpen dom
  /-- The neighbourhood contains the manifold. -/
  subset_dom : carrier ⊆ dom
  /-- The retraction is smooth. -/
  contDiffOn_Φ : ContDiffOn ℝ ∞ Φ dom
  /-- The one-form is smooth. -/
  contDiffOn_a : ContDiffOn ℝ ∞ a dom
  /-- The retraction maps the neighbourhood to the manifold. -/
  mapsTo_Φ : MapsTo Φ dom carrier
  /-- The retraction fixes the manifold. -/
  Φ_eq : ∀ y ∈ carrier, Φ y = y
  /-- The tangent spaces are at most three-dimensional and `a ∧ da` is not zero on them. -/
  contact : ∀ y ∈ carrier, ∃ b : Fin 3 → EuclideanSpace ℝ (Fin N),
    (∀ i, fderiv ℝ Φ y (b i) = b i) ∧ (∀ u, fderiv ℝ Φ y u ∈ Submodule.span ℝ (range b)) ∧
      a y (b 0) * (fderiv ℝ a y (b 1) (b 2) - fderiv ℝ a y (b 2) (b 1)) -
        a y (b 1) * (fderiv ℝ a y (b 0) (b 2) - fderiv ℝ a y (b 2) (b 0)) +
        a y (b 2) * (fderiv ℝ a y (b 0) (b 1) - fderiv ℝ a y (b 1) (b 0)) ≠ 0

namespace Ambient

variable {N : ℕ} (A : Ambient N)

/-- The projection to the tangent space at a point of the manifold. -/
def T (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  fderiv ℝ A.Φ y

/-- The differential of the one-form. -/
def form (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  fderiv ℝ A.a y - (fderiv ℝ A.a y).flip

/-- Twice the value of the differential of the one-form with the value of the form as a
coefficient, summed cyclically: it is a multiple of the Reeb vector. -/
def reebMultiple (y : EuclideanSpace ℝ (Fin N)) (t : Fin N × Fin N × Fin N) :
    EuclideanSpace ℝ (Fin N) :=
  let v := fun i => A.T y (EuclideanSpace.single i 1)
  A.form y (v t.1) (v t.2.1) • v t.2.2 + A.form y (v t.2.1) (v t.2.2) • v t.1 +
    A.form y (v t.2.2) (v t.1) • v t.2.1

/-- The Reeb field, extended to the ambient space. -/
def reeb (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (∑ t, A.a y (A.reebMultiple y t) ^ 2)⁻¹ • ∑ t, A.a y (A.reebMultiple y t) • A.reebMultiple y t

/-- The projection to the contact plane along the Reeb field and the normal space. -/
def proj (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  A.T y - ((A.a y).comp (A.T y)).smulRight (A.reeb y)

/-- The projection to the contact plane of a vector of the standard basis. -/
def spanning (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  A.proj y (EuclideanSpace.single i 1)

/-- Twice the squared area of the spanning vectors of the contact plane. -/
def areaSq (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i, ∑ j, A.form y (A.spanning y i) (A.spanning y j) ^ 2

/-- For a covector `l` with complex values, the area form of its real and imaginary parts on the
contact plane. -/
def pairing (y : EuclideanSpace ℝ (Fin N)) (l : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) : ℝ :=
  (∑ i, ∑ j, A.form y (A.spanning y i) (A.spanning y j) *
    (conj (l (A.spanning y i)) * l (A.spanning y j)).im) / A.areaSq y

/-- The squared length of a covector with complex values on the contact plane, for the metric
that makes a conformal frame orthonormal. -/
def energy (y : EuclideanSpace ℝ (Fin N)) (l : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) : ℝ :=
  (∑ i, ‖l (A.spanning y i)‖ ^ 2) / √(A.areaSq y / 2)

/-- The vectors `e₁`, `e₂` form a conformal frame of the contact plane at `y`. -/
structure IsFrame (y e₁ e₂ : EuclideanSpace ℝ (Fin N)) : Prop where
  /-- The first vector is in the contact plane. -/
  a_left : A.a y e₁ = 0
  /-- The second vector is in the contact plane. -/
  a_right : A.a y e₂ = 0
  /-- The first vector is tangent. -/
  T_left : A.T y e₁ = e₁
  /-- The second vector is tangent. -/
  T_right : A.T y e₂ = e₂
  /-- The area of the frame is one. -/
  form_eq : A.form y e₁ e₂ = 1
  /-- The frame and the Reeb vector span the tangent space. -/
  expand : ∀ u, A.T y u = A.a y (A.T y u) • A.reeb y + A.form y (A.T y u) e₂ • e₁ +
    A.form y e₁ (A.T y u) • e₂
  /-- The area form of covectors in the frame. -/
  pairing_eq : ∀ l, A.pairing y l = (conj (l e₁) * l e₂).im
  /-- The length of covectors in the frame. -/
  energy_eq : ∀ l, A.energy y l = ‖l e₁‖ ^ 2 + ‖l e₂‖ ^ 2

/-- A tangent vector is fixed by the projection. -/
theorem T_T {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ A.carrier) (u : EuclideanSpace ℝ (Fin N)) :
    A.T y (A.T y u) = A.T y u := by
  obtain ⟨b, hb, hspan, -⟩ := A.contact y hy
  exact LinearMap.eqOn_span (f := (A.T y : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] _)) (g := LinearMap.id)
    (by rintro _ ⟨i, rfl⟩; exact hb i) (hspan u)

/-- The differential of the one-form is alternating. -/
theorem form_swap (y u v : EuclideanSpace ℝ (Fin N)) : A.form y v u = -A.form y u v := by
  simp [form]

/-- The differential of the one-form vanishes on equal vectors. -/
theorem form_self (y u : EuclideanSpace ℝ (Fin N)) : A.form y u u = 0 := by simp [form]

/-- A linear function that vanishes at the standard basis vectors vanishes. -/
theorem eq_zero_of_forall_single {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    (ψ : EuclideanSpace ℝ (Fin N) →L[ℝ] G) (h : ∀ i, ψ (EuclideanSpace.single i 1) = 0) :
    ψ = 0 :=
  ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext fun i => by simpa using h i)

/-- The tangent space has a symplectic basis of its contact plane and a Reeb vector. -/
theorem exists_coordinates {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ A.carrier) :
    ∃ r f₁ f₂, A.T y r = r ∧ A.T y f₁ = f₁ ∧ A.T y f₂ = f₂ ∧ A.a y r = 1 ∧ A.a y f₁ = 0 ∧
      A.a y f₂ = 0 ∧ A.form y f₁ f₂ = 1 ∧ (∀ u, A.form y r (A.T y u) = 0) ∧
      ∀ u, A.T y u = A.a y (A.T y u) • r + A.form y (A.T y u) f₂ • f₁ +
        A.form y f₁ (A.T y u) • f₂ := by
  obtain ⟨b, hb, hspan, hvol⟩ := A.contact y hy
  have hvol' : A.a y (b 0) * A.form y (b 1) (b 2) - A.a y (b 1) * A.form y (b 0) (b 2) +
      A.a y (b 2) * A.form y (b 0) (b 1) ≠ 0 := by simpa [form] using hvol
  set u := A.form y (b 1) (b 2) • b 0 - A.form y (b 0) (b 2) • b 1 + A.form y (b 0) (b 1) • b 2
    with hu
  have hau : A.a y u ≠ 0 := by
    convert hvol' using 1
    simp only [hu, map_add, map_sub, map_smul, smul_eq_mul]
    ring
  set r := (A.a y u)⁻¹ • u with hr
  have hker : ∀ w ∈ Submodule.span ℝ (range b), A.form y r w = 0 := by
    have hb' : ∀ j, A.form y u (b j) = 0 := fun j => by
      simp only [hu, map_add, map_sub, map_smul, add_apply,
        sub_apply, smul_apply, smul_eq_mul]
      fin_cases j <;>
        simp [form_self, A.form_swap y (b 0) (b 1), A.form_swap y (b 1) (b 2),
          A.form_swap y (b 0) (b 2)] <;> ring
    intro w hw
    refine LinearMap.eqOn_span (f := (A.form y r : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ)) (g := 0)
      ?_ hw
    rintro _ ⟨j, rfl⟩
    simp [hr, hb']
  have har : A.a y r = 1 := by simp [hr, hau]
  obtain ⟨i, j, hij⟩ : ∃ i j, A.form y (b i) (b j) ≠ 0 := by
    by_contra! h
    exact hvol' (by simp [h])
  set f₁ := (A.form y (b i) (b j))⁻¹ • (b i - A.a y (b i) • r) with hf₁
  set f₂ := b j - A.a y (b j) • r with hf₂
  have hW : ∀ i, b i ∈ Submodule.span ℝ (range b) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hrW : r ∈ Submodule.span ℝ (range b) :=
    Submodule.smul_mem _ _ (add_mem (sub_mem (Submodule.smul_mem _ _ (hW 0))
      (Submodule.smul_mem _ _ (hW 1))) (Submodule.smul_mem _ _ (hW 2)))
  have hf₁W : f₁ ∈ Submodule.span ℝ (range b) :=
    Submodule.smul_mem _ _ (sub_mem (hW i) (Submodule.smul_mem _ _ hrW))
  have hf₂W : f₂ ∈ Submodule.span ℝ (range b) := sub_mem (hW j) (Submodule.smul_mem _ _ hrW)
  have hTW : ∀ w ∈ Submodule.span ℝ (range b), A.T y w = w := fun w hw =>
    LinearMap.eqOn_span (f := (A.T y : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] _)) (g := LinearMap.id)
      (by rintro _ ⟨i, rfl⟩; exact hb i) hw
  have ha₁ : A.a y f₁ = 0 := by simp [hf₁, har]
  have ha₂ : A.a y f₂ = 0 := by simp [hf₂, har]
  have h12 : A.form y f₁ f₂ = 1 := by
    have h1 := hker _ (hW i)
    have h2 := hker _ (hW j)
    have h3 : A.form y (b i) r = 0 := by rw [A.form_swap, h1, neg_zero]
    simp [hf₁, hf₂, h2, h3, A.form_self, hij]
  have hr1 : A.form y r f₁ = 0 := hker _ hf₁W
  have hr2 : A.form y r f₂ = 0 := hker _ hf₂W
  have h1r : A.form y f₁ r = 0 := by rw [A.form_swap, hr1, neg_zero]
  have hind : LinearIndependent ℝ ![r, f₁, f₂] := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hc
    have e0 : c 0 = 0 := by simpa [har, ha₁, ha₂] using congrArg (A.a y) hc
    have e1 : c 1 = 0 := by
      simpa [hr2, h12, A.form_self] using congrArg (fun w => A.form y w f₂) hc
    have e2 : c 2 = 0 := by
      simpa [h1r, h12, A.form_self] using congrArg (A.form y f₁) hc
    intro k
    fin_cases k <;> assumption
  have hspan' : Submodule.span ℝ (range ![r, f₁, f₂]) = Submodule.span ℝ (range b) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨k, rfl⟩
      fin_cases k <;> assumption
    · rw [finrank_span_eq_card hind]
      exact finrank_range_le_card b
  refine ⟨r, f₁, f₂, hTW r hrW, hTW f₁ hf₁W, hTW f₂ hf₂W, har, ha₁, ha₂, h12,
    fun u => hker _ (hspan u), fun u => ?_⟩
  have hu' : A.T y u ∈ Submodule.span ℝ (range ![r, f₁, f₂]) := hspan' ▸ hspan u
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu'
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hc
  have e0 : A.a y (A.T y u) = c 0 := by simp [← hc, har, ha₁, ha₂]
  have e1 : A.form y (A.T y u) f₂ = c 1 := by simp [← hc, hr2, h12, A.form_self]
  have e2 : A.form y f₁ (A.T y u) = c 2 := by simp [← hc, h1r, h12, A.form_self]
  rw [e0, e1, e2, hc]

section Coordinates

variable {A} {y r f₁ f₂ : EuclideanSpace ℝ (Fin N)}

/-- The differential of the one-form in the coordinates of a basis of the tangent space. -/
theorem form_eq_of_expand (hr : ∀ u, A.form y r (A.T y u) = 0)
    (hexp : ∀ u, A.T y u = A.a y (A.T y u) • r + A.form y (A.T y u) f₂ • f₁ +
      A.form y f₁ (A.T y u) • f₂) {v w : EuclideanSpace ℝ (Fin N)} (hv : A.T y v = v)
    (hw : A.T y w = w) :
    A.form y v w =
      A.form y v f₂ * A.form y f₁ w - A.form y f₁ v * A.form y w f₂ := by
  have h1 := hexp v
  rw [hv] at h1
  conv_lhs => rw [h1]
  have hr' : A.form y r w = 0 := by rw [← hw]; exact hr w
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, hr', A.form_swap y w f₂]
  ring

/-- The Reeb field on the manifold is the Reeb vector. -/
theorem reeb_eq_of_expand (hy : y ∈ A.carrier) (hTr : A.T y r = r) (har : A.a y r = 1)
    (hr : ∀ u, A.form y r (A.T y u) = 0) (h12 : A.form y f₁ f₂ = 1) (hf₁ : A.T y f₁ = f₁)
    (hf₂ : A.T y f₂ = f₂) 
    (hexp : ∀ u, A.T y u = A.a y (A.T y u) • r + A.form y (A.T y u) f₂ • f₁ +
      A.form y f₁ (A.T y u) • f₂) :
    A.reeb y = r ∧ 0 < ∑ t, A.a y (A.reebMultiple y t) ^ 2 := by
  let v := fun i : Fin N => A.T y (EuclideanSpace.single i 1)
  have hv : ∀ i, A.T y (v i) = v i := fun i => A.T_T hy _
  have hW : ∀ t, A.reebMultiple y t = A.a y (A.reebMultiple y t) • r := by
    intro t
    set W := A.reebMultiple y t with hWt
    have hTW : A.T y W = W := by simp [hWt, reebMultiple, A.T_T hy]
    have e := hexp W
    rw [hTW] at e
    have hF := fun {v w} => form_eq_of_expand hr hexp (v := v) (w := w)
    have e1 : A.form y W f₂ = 0 := by
      simp only [hWt, reebMultiple, map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul]
      rw [hF (hv t.1) (hv t.2.1), hF (hv t.2.1) (hv t.2.2), hF (hv t.2.2) (hv t.1)]
      ring
    have e2 : A.form y f₁ W = 0 := by
      simp only [hWt, reebMultiple, map_add, map_smul, smul_eq_mul]
      rw [hF (hv t.1) (hv t.2.1), hF (hv t.2.1) (hv t.2.2), hF (hv t.2.2) (hv t.1)]
      ring
    rwa [e1, e2, zero_smul, zero_smul, add_zero, add_zero] at e
  have hpos : 0 < ∑ t, A.a y (A.reebMultiple y t) ^ 2 := by
    rcases (Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) =>
      sq_nonneg (A.a y (A.reebMultiple y t))).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 : ∀ i j l, A.a y (A.reebMultiple y (i, j, l)) = 0 := fun i j l =>
      pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        sq_nonneg (A.a y (A.reebMultiple y t))).1 h.symm (i, j, l) (Finset.mem_univ _))
    have h1 : ∀ i j, A.form y (v i) (v j) = 0 := fun i j => by
      have hψ := congrArg (fun F : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => F r)
        (eq_zero_of_forall_single (A.form y (v i) (v j) • (A.a y).comp (A.T y) +
          A.a y (v i) • (A.form y (v j)).comp (A.T y) +
          A.a y (v j) • ((A.form y).flip (v i)).comp (A.T y)) fun l => by
            have := h0 i j l
            simp [reebMultiple, v] at this ⊢
            linear_combination this)
      simpa [hTr, har, hr, v, A.form_swap y r] using hψ
    have h2 : ∀ i, A.form y (v i) f₂ = 0 := fun i => by
      simpa [hf₂] using congrArg (fun F : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => F f₂)
        (eq_zero_of_forall_single ((A.form y (v i)).comp (A.T y)) fun j => by
          simpa [v] using h1 i j)
    have := congrArg (fun F : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => F f₁)
      (eq_zero_of_forall_single (((A.form y).flip f₂).comp (A.T y)) fun i => by
        simpa [v] using h2 i)
    simp [hf₁, h12] at this
  refine ⟨?_, hpos⟩
  unfold reeb
  rw [Finset.sum_congr rfl (fun t (_ : t ∈ Finset.univ) =>
    show A.a y (A.reebMultiple y t) • A.reebMultiple y t = A.a y (A.reebMultiple y t) ^ 2 • r by
      conv_lhs => rw [hW t, smul_smul]
      rw [sq, hW t, map_smul, har, smul_eq_mul, mul_one]), ← Finset.sum_smul, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

end Coordinates

/-- The Reeb field is the Reeb vector. -/
theorem reeb_spec {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ A.carrier) :
    A.T y (A.reeb y) = A.reeb y ∧ A.a y (A.reeb y) = 1 ∧
      (∀ u, A.form y (A.reeb y) (A.T y u) = 0) ∧
      0 < ∑ t, A.a y (A.reebMultiple y t) ^ 2 := by
  obtain ⟨r, f₁, f₂, hTr, hf₁, hf₂, har, ha₁, -, h12, hr, hexp⟩ := A.exists_coordinates hy
  obtain ⟨h, hpos⟩ := reeb_eq_of_expand hy hTr har hr h12 hf₁ hf₂ hexp
  rw [h]
  exact ⟨hTr, har, hr, hpos⟩

/-- Every point has a conformal frame, and the spanning vectors have positive area. -/
theorem exists_frame {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ A.carrier) :
    (∃ e₁ e₂, A.IsFrame y e₁ e₂) ∧ 0 < A.areaSq y := by
  obtain ⟨r, f₁, f₂, hTr, hf₁, hf₂, har, ha₁, ha₂, h12, hr, hexp⟩ := A.exists_coordinates hy
  obtain ⟨hreeb, -⟩ := reeb_eq_of_expand hy hTr har hr h12 hf₁ hf₂ hexp
  have hproj : ∀ u, A.proj y u =
      A.form y (A.T y u) f₂ • f₁ + A.form y f₁ (A.T y u) • f₂ := fun u => by
    simp only [proj, hreeb, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply]
    conv_lhs => arg 1; rw [hexp u]
    abel
  let p : Fin N → ℝ := fun i => A.form y (A.T y (EuclideanSpace.single i 1)) f₂
  let q : Fin N → ℝ := fun i => A.form y f₁ (A.T y (EuclideanSpace.single i 1))
  have hw : ∀ i, A.spanning y i = p i • f₁ + q i • f₂ := fun i => hproj _
  have hform : ∀ i j, A.form y (A.spanning y i) (A.spanning y j) = p i * q j - q i * p j := by
    intro i j
    simp [hw, A.form_self, h12, A.form_swap y f₁ f₂]
    ring
  set S := ∑ i, p i * p i with hS
  set R := ∑ i, p i * q i with hR
  set Q := ∑ i, q i * q i with hQ
  have hdet : A.areaSq y = 2 * (S * Q - R * R) := by
    simp only [areaSq, hform]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      show (p i * q j - q i * p j) ^ 2 =
        p i * p i * (q j * q j) + q i * q i * (p j * p j) - 2 * (p i * q i * (p j * q j)) by ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  have hpos : 0 < A.areaSq y := by
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg
      fun j (_ : j ∈ Finset.univ) =>
        sq_nonneg (A.form y (A.spanning y i) (A.spanning y j))).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 : ∀ i j, p i * q j - q i * p j = 0 := fun i j => by
      rw [← hform]
      refine pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sq_nonneg (A.form y (A.spanning y i) (A.spanning y j))).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1
          h.symm i (Finset.mem_univ _)) j (Finset.mem_univ _))
    have h1 : ∀ i, q i = 0 := fun i => by
      have := congrArg (fun F : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => F f₁)
        (eq_zero_of_forall_single (q i • ((A.form y).flip f₂).comp (A.T y) -
          p i • (A.form y f₁).comp (A.T y)) fun j => by
            have := h0 j i
            simp [p, q] at this ⊢
            linear_combination this)
      simpa [hf₁, h12, A.form_self] using this
    have := congrArg (fun F : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => F f₂)
      (eq_zero_of_forall_single ((A.form y f₁).comp (A.T y)) fun i => by simpa [q] using h1 i)
    simp [hf₂, h12] at this
  have hc : 0 < √(A.areaSq y / 2) := Real.sqrt_pos.2 (by linarith)
  set c := √(A.areaSq y / 2) with hcdef
  have hc2 : c * c = S * Q - R * R := by
    rw [hcdef, Real.mul_self_sqrt (by linarith), hdet]; ring
  have hS0 : 0 < S := by
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      mul_self_nonneg (p i)).lt_or_eq with h | h
    · exact h
    · rw [← hS] at h; rw [← h] at hc2; nlinarith [mul_self_nonneg R, mul_pos hc hc]
  set s := √(S / c) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos hS0 hc)
  have hs2 : s * s = S / c := Real.mul_self_sqrt (div_pos hS0 hc).le
  have hfE : A.form y (s • f₁ + (R / c / s) • f₂) (s⁻¹ • f₂) = 1 := by
    simp [A.form_self, h12, hs.ne']
  refine ⟨⟨s • f₁ + (R / c / s) • f₂, s⁻¹ • f₂, by simp [ha₁, ha₂], by simp [ha₂],
    by simp [hf₁, hf₂], by simp [hf₂], hfE, fun u => ?_, fun l => ?_, fun l => ?_⟩, hpos⟩
  · conv_lhs => rw [hexp u]
    rw [hreeb]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, A.form_swap y (A.T y u) f₂, smul_add, smul_smul]
    match_scalars <;> field_simp <;> ring
  · have hterm : ∀ i j, (conj (l (A.spanning y i)) * l (A.spanning y j)).im =
        (p i * q j - q i * p j) * (conj (l f₁) * l f₂).im := fun i j => by
      simp [hw, Complex.mul_im]
      ring
    simp only [pairing, hterm, hform, ← mul_assoc, ← pow_two, ← Finset.sum_mul]
    rw [show (∑ i, ∑ j, (p i * q j - q i * p j) ^ 2) = A.areaSq y by simp [areaSq, hform],
      mul_div_cancel_left₀ _ hpos.ne']
    simp [Complex.mul_im]
    field_simp
    ring
  · have hsum : ∑ i, ‖l (A.spanning y i)‖ ^ 2 = S * ‖l f₁‖ ^ 2 +
        2 * R * (conj (l f₁) * l f₂).re + Q * ‖l f₂‖ ^ 2 := by
      simp only [hS, hR, hQ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hw, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [energy, ← hcdef, hsum]
    simp only [map_add, map_smul, Complex.real_smul, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    have hcS : c = S / (s * s) := by rw [hs2]; field_simp
    rw [hcS] at hc2 ⊢
    field_simp at hc2 ⊢
    linear_combination ((l f₂).re ^ 2 + (l f₂).im ^ 2) * (-hc2)

/-- A neighbourhood on which the formulas are smooth. -/
def nhd : Set (EuclideanSpace ℝ (Fin N)) :=
  A.dom ∩ {y | 0 < ∑ t, A.a y (A.reebMultiple y t) ^ 2 ∧ 0 < A.areaSq y}

/-- The neighbourhood contains the manifold. -/
theorem subset_nhd : A.carrier ⊆ A.nhd := fun _ hy =>
  ⟨A.subset_dom hy, (A.reeb_spec hy).2.2.2, (A.exists_frame hy).2⟩

/-- The projection to the tangent space is smooth. -/
theorem contDiffOn_T : ContDiffOn ℝ ∞ A.T A.dom :=
  A.contDiffOn_Φ.fderiv_of_isOpen A.isOpen_dom (by simp)

/-- The differential of the one-form is smooth. -/
theorem contDiffOn_form : ContDiffOn ℝ ∞ A.form A.dom :=
  have h : ContDiffOn ℝ ∞ (fderiv ℝ A.a) A.dom :=
    A.contDiffOn_a.fderiv_of_isOpen A.isOpen_dom (by simp)
  have hflip : IsBoundedLinearMap ℝ fun L : EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => L.flip :=
    ⟨⟨fun L L' => rfl, fun c L => rfl⟩, 1, one_pos, fun L => by
      rw [ContinuousLinearMap.opNorm_flip, one_mul]⟩
  have hflip' : ContDiff ℝ ∞ fun L : EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => L.flip := IsBoundedLinearMap.contDiff hflip
  h.sub (hflip'.comp_contDiffOn h)

/-- The multiples of the Reeb vector are smooth. -/
theorem contDiffOn_reebMultiple (t : Fin N × Fin N × Fin N) :
    ContDiffOn ℝ ∞ (A.reebMultiple · t) A.dom := by
  have hv : ∀ i, ContDiffOn ℝ ∞ (fun y => A.T y (EuclideanSpace.single i 1)) A.dom := fun i =>
    A.contDiffOn_T.clm_apply contDiffOn_const
  exact ((((A.contDiffOn_form.clm_apply (hv _)).clm_apply (hv _)).smul (hv _)).add
    (((A.contDiffOn_form.clm_apply (hv _)).clm_apply (hv _)).smul (hv _))).add
    (((A.contDiffOn_form.clm_apply (hv _)).clm_apply (hv _)).smul (hv _))

/-- The sum of the squares that normalises the Reeb field is smooth. -/
theorem contDiffOn_norm_reebMultiple :
    ContDiffOn ℝ ∞ (fun y => ∑ t, A.a y (A.reebMultiple y t) ^ 2) A.dom :=
  ContDiffOn.sum fun t _ => (A.contDiffOn_a.clm_apply (A.contDiffOn_reebMultiple t)).pow 2

/-- The Reeb field is smooth near the manifold. -/
theorem contDiffOn_reeb : ContDiffOn ℝ ∞ A.reeb A.nhd :=
  ((A.contDiffOn_norm_reebMultiple.mono inter_subset_left).inv fun _ hy => hy.2.1.ne').smul
    ((ContDiffOn.sum fun t _ => (A.contDiffOn_a.clm_apply (A.contDiffOn_reebMultiple t)).smul
      (A.contDiffOn_reebMultiple t)).mono inter_subset_left)

/-- The projection to the contact planes is smooth near the manifold. -/
theorem contDiffOn_proj : ContDiffOn ℝ ∞ A.proj A.nhd :=
  (A.contDiffOn_T.mono inter_subset_left).sub
    (((A.contDiffOn_a.clm_comp A.contDiffOn_T).mono inter_subset_left).smulRight A.contDiffOn_reeb)

/-- The spanning vectors are smooth near the manifold. -/
theorem contDiffOn_spanning (i : Fin N) : ContDiffOn ℝ ∞ (A.spanning · i) A.nhd :=
  A.contDiffOn_proj.clm_apply contDiffOn_const

/-- The area of the spanning vectors is smooth near the manifold. -/
theorem contDiffOn_areaSq : ContDiffOn ℝ ∞ A.areaSq A.nhd :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (((A.contDiffOn_form.mono inter_subset_left).clm_apply (A.contDiffOn_spanning i)).clm_apply
      (A.contDiffOn_spanning j)).pow 2

/-- The area form of covectors is smooth in the point and the covector near the manifold. -/
theorem contDiffOn_pairing :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) × (EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) =>
      A.pairing x.1 x.2) (A.nhd ×ˢ univ) := by
  have h1 : MapsTo Prod.fst (A.nhd ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ))) A.nhd :=
    fun _ hx => hx.1
  refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).div
    (A.contDiffOn_areaSq.comp contDiffOn_fst h1) fun x hx => hx.1.2.2.ne'
  have hs := fun i => (A.contDiffOn_spanning i).comp contDiffOn_fst h1
  have hf := (A.contDiffOn_form.mono inter_subset_left).comp contDiffOn_fst h1
  exact ((hf.clm_apply (hs i)).clm_apply (hs j)).mul (Complex.imCLM.contDiff.comp_contDiffOn
    ((Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_snd.clm_apply (hs i))).mul
      (contDiffOn_snd.clm_apply (hs j))))

/-- The length of covectors is smooth in the point and the covector near the manifold. -/
theorem contDiffOn_energy :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) × (EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) =>
      A.energy x.1 x.2) (A.nhd ×ˢ univ) := by
  have h1 : MapsTo Prod.fst (A.nhd ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ))) A.nhd :=
    fun _ hx => hx.1
  have hpos : ∀ x ∈ A.nhd ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ)),
      0 < A.areaSq x.1 / 2 := fun x hx => half_pos hx.1.2.2
  refine (ContDiffOn.sum fun i _ => ContDiffOn.norm_sq ℝ (contDiffOn_snd.clm_apply
    ((A.contDiffOn_spanning i).comp contDiffOn_fst h1))).div ?_ fun x hx =>
      (Real.sqrt_pos.2 (hpos x hx)).ne'
  exact ((A.contDiffOn_areaSq.comp contDiffOn_fst h1).div_const 2).sqrt fun x hx => (hpos x hx).ne'

end Ambient

end ContactOpenBook
