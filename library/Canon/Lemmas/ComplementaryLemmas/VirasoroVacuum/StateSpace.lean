import Canon.Algebra.Vertex.Rational.Fusion
import Canon.Lemmas.ComplementaryLemmas.RationalCFT.Energy
import Canon.Lemmas.ComplementaryLemmas.SectorSum
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Conjugation
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Transpose
import Canon.Lemmas.LinearAlgebra.DualTensor

/-!
# The state space with one sector

Two copies of a vacuum representation, for the left and for the right movers, make up the state
space of a conformal field theory with the identity as its only primary field. The product of the
three-point vertices of the two copies is invariant.
-/

open VertexOperator VertexOperator.Local
open scoped DirectSum TensorProduct

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V}

variable (V) in
/-- The state space, with one sector. -/
abbrev StateSpace : Type _ := ⨁ _ : Unit, V ⊗[ℂ] V

/-- The state of a left mover and a right mover. -/
def state (x y : V) : StateSpace V := DirectSum.lof ℂ Unit (fun _ => V ⊗[ℂ] V) () (x ⊗ₜ y)

theorem state_induction {P : StateSpace V → Prop} (h : ∀ x y, P (state x y))
    (hadd : ∀ x y, P x → P y → P (x + y)) (x : StateSpace V) : P x := by
  have h0 : P 0 := by simpa [state] using h 0 0
  induction x using DirectSum.induction_on with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | of i x =>
    induction x using TensorProduct.induction_on with
    | zero => simpa using h0
    | add x y hx hy => simpa using hadd _ _ hx hy
    | tmul x y => exact h x y

variable (V) in
/-- The state space is the tensor product of two copies of the representation. -/
def toTensor : StateSpace V ≃ₗ[ℂ] V ⊗[ℂ] V := DirectSum.lid ℂ (V ⊗[ℂ] V) Unit

theorem toTensor_state (x y : V) : toTensor V (state x y) = x ⊗ₜ y := by
  rw [toTensor, DirectSum.lid_apply]
  exact DirectSum.lof_apply (M := fun _ : Unit => V ⊗[ℂ] V) ℂ () _

/-- The product of two trilinear forms, antilinear in the first variable. -/
def productVertex (t : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (θ : V →ₗ⋆[ℂ] V) :
    StateSpace V →ₗ⋆[ℂ] StateSpace V →ₗ[ℂ] StateSpace V →ₗ[ℂ] ℂ :=
  ((((TensorProduct.map₂ t t).compr₂ (TensorProduct.dualDistrib ℂ V V)).compl₂
    (toTensor V).toLinearMap).compr₂ (toTensor V).toLinearMap.dualMap).comp
      ((TensorProduct.map θ θ).comp (toTensor V).toLinearMap)

theorem productVertex_apply (t : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (θ : V →ₗ⋆[ℂ] V)
    (x y z : StateSpace V) : productVertex t θ x y z = TensorProduct.dualDistrib ℂ V V
      (TensorProduct.map₂ t t (TensorProduct.map θ θ (toTensor V x)) (toTensor V y))
        (toTensor V z) := rfl

theorem productVertex_state (t : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (θ : V →ₗ⋆[ℂ] V) (x x' y y' z z' : V) :
    productVertex t θ (state x x') (state y y') (state z z') =
      t (θ x) y z * t (θ x') y' z' := by
  rw [productVertex_apply, toTensor_state, toTensor_state, toTensor_state]
  rfl

section Nondegenerate

variable {t : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {θ : V →ₗ⋆[ℂ] V} (hθ : ∀ v, θ (θ v) = v)
  {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hB : ∀ v, B v = 0 → v = 0) (ht : ∀ u, t u Ω = B u)

include ht in
theorem map₂_vacuum (u : V ⊗[ℂ] V) :
    TensorProduct.map₂ t t u (Ω ⊗ₜ Ω) = TensorProduct.map B B u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, LinearMap.add_apply, hu, hv]
  | tmul u v =>
    rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, ht, ht]

include hθ in
theorem map_map_conjugation (u : V ⊗[ℂ] V) :
    TensorProduct.map θ θ (TensorProduct.map θ θ u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul u v => rw [TensorProduct.map_tmul, TensorProduct.map_tmul, hθ, hθ]

include hB in
theorem eq_zero_of_dualDistrib {u : V ⊗[ℂ] V}
    (h : ∀ w, TensorProduct.dualDistrib ℂ V V (TensorProduct.map B B u) w = 0) : u = 0 := by
  have hinj : Function.Injective B := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hB)
  exact TensorProduct.dualDistrib_map_injective hinj hinj
    ((LinearMap.ext h).trans (map_zero _).symm)

include hθ hB ht

/-- The two-point function of the product is nondegenerate. -/
theorem eq_zero_of_productVertex_left {x : StateSpace V}
    (hx : ∀ w, productVertex t θ x (state Ω Ω) w = 0) : x = 0 := by
  have h : TensorProduct.map θ θ (toTensor V x) = 0 := eq_zero_of_dualDistrib hB fun w => by
    have h := hx ((toTensor V).symm w)
    rwa [productVertex_apply, toTensor_state, map₂_vacuum ht, LinearEquiv.apply_symm_apply] at h
  have h' := map_map_conjugation hθ (toTensor V x)
  rw [h, map_zero] at h'
  exact (toTensor V).map_eq_zero_iff.1 h'.symm

theorem eq_zero_of_productVertex_right (hsymm : ∀ u v, B u v = B v u) {x : StateSpace V}
    (hx : ∀ w, productVertex t θ w (state Ω Ω) x = 0) : x = 0 := by
  have hs (u v : V ⊗[ℂ] V) : TensorProduct.dualDistrib ℂ V V (TensorProduct.map B B u) v =
      TensorProduct.dualDistrib ℂ V V (TensorProduct.map B B v) u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
    | tmul u u' =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
      | tmul v v' => rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.dualDistrib_apply, TensorProduct.dualDistrib_apply, hsymm, hsymm u']
  refine (toTensor V).map_eq_zero_iff.1 (eq_zero_of_dualDistrib hB fun w => ?_)
  have h := hx ((toTensor V).symm (TensorProduct.map θ θ w))
  rwa [productVertex_apply, toTensor_state, map₂_vacuum ht, LinearEquiv.apply_symm_apply,
    map_map_conjugation hθ, hs] at h

end Nondegenerate

/-- A tensor that an endomorphism kills in both factors is a sum of products of vectors that it
kills. -/
theorem exists_map_subtype {f : Module.End ℂ V} {x : V ⊗[ℂ] V} (hl : f.rTensor V x = 0)
    (hr : f.lTensor V x = 0) : ∃ y : LinearMap.ker f ⊗[ℂ] LinearMap.ker f,
      TensorProduct.map (LinearMap.ker f).subtype (LinearMap.ker f).subtype y = x := by
  obtain ⟨y, rfl⟩ := (Module.Flat.rTensor_exact V (LinearMap.exact_subtype_ker_map f) x).1 hl
  have hy : f.lTensor (LinearMap.ker f) y = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := V) _ (LinearMap.ker f).injective_subtype
      (by rw [map_zero, ← hr, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor])
  obtain ⟨z, rfl⟩ := (Module.Flat.lTensor_exact _ (LinearMap.exact_subtype_ker_map f) y).1 hy
  exact ⟨z, by rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]⟩

/-- A Ward identity has to be checked on products only. -/
theorem ward_of_state {T : StateSpace V →ₗ⋆[ℂ] StateSpace V →ₗ[ℂ] StateSpace V →ₗ[ℂ] ℂ}
    {Z : VertexOperator ℂ (StateSpace V)} {Z' : Module.End ℂ (StateSpace V)} {m : ℤ} {s : ℂ}
    (h : ∀ x x' y y' z z', T (state x x') (state y y') (ncoeff Z m (state z z')) +
      ∑ᶠ i : ℕ, Ring.choose (m : ℂ) i * T (state x x') (ncoeff Z i (state y y')) (state z z') =
        s * T (Z' (state x x')) (state y y') (state z z')) (x y z : StateSpace V) :
    T x y (ncoeff Z m z) + ∑ᶠ i : ℕ, Ring.choose (m : ℂ) i * T x (ncoeff Z i y) z =
      s * T (Z' x) y z := by
  have hfin (x y z : StateSpace V) : Function.HasFiniteSupport fun i : ℕ =>
      Ring.choose (m : ℂ) i * T x (ncoeff Z i y) z := by
    obtain ⟨K, hK⟩ := exists_ncoeff_eq_zero Z y
    refine (Set.finite_lt_nat K.toNat).subset fun i hi => ?_
    by_contra hi'
    refine hi ?_
    dsimp only
    rw [hK i (by simp at hi'; omega), map_zero, LinearMap.zero_apply, mul_zero]
  induction x using state_induction with
  | hadd x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, mul_add]
    rw [finsum_add_distrib (hfin x y z) (hfin x' y z), ← hx, ← hx']
    ring
  | h x x' =>
    induction y using state_induction with
    | hadd y y' hy hy' =>
      simp only [map_add, LinearMap.add_apply, mul_add]
      rw [finsum_add_distrib (hfin _ y z) (hfin _ y' z), ← hy, ← hy']
      ring
    | h y y' =>
      induction z using state_induction with
      | hadd z z' hz hz' =>
        simp only [map_add, mul_add]
        rw [finsum_add_distrib (hfin _ _ z) (hfin _ _ z'), ← hz, ← hz']
        ring
      | h z z' => exact h x x' y y' z z'

section Model

variable (H : IsVacuum L c Ω) {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hB : IsContravariant L Ω B)

/-- The action on the left movers. -/
def actionLeft : V →ₗ[ℂ] VertexOperator ℂ (StateSpace V) :=
  leftField (M := fun _ : Unit => V) (N := fun _ : Unit => V) fun _ => H.stateField

/-- The action on the right movers. -/
def actionRight : V →ₗ[ℂ] VertexOperator ℂ (StateSpace V) :=
  rightField (M := fun _ : Unit => V) (N := fun _ : Unit => V) fun _ => H.stateField

theorem ncoeff_actionLeft (a : V) (n : ℤ) (x y : V) :
    ncoeff (actionLeft H a) n (state x y) = state (ncoeff (H.stateField a) n x) y :=
  ncoeff_leftField (M := fun _ : Unit => V) (N := fun _ : Unit => V) (fun _ => H.stateField) a n ()
    x y

theorem ncoeff_actionRight (a : V) (n : ℤ) (x y : V) :
    ncoeff (actionRight H a) n (state x y) = state x (ncoeff (H.stateField a) n y) :=
  ncoeff_rightField (M := fun _ : Unit => V) (N := fun _ : Unit => V) (fun _ => H.stateField) a n ()
    x y

/-- **The invariance of the vertex.** -/
theorem isInvariantVertex {θ : V →ₗ⋆[ℂ] V} (hθ : ∀ v, θ (θ v) = v) (hΩ : θ Ω = Ω)
    (hL : ∀ n v, θ (L n v) = L n (θ v)) : H.chiralAlgebra.IsInvariantVertex (actionLeft H)
      (actionRight H) (productVertex (H.vertex hB) θ) := by
  refine ⟨θ, hθ, hΩ, (hL _ _).trans (by rw [hΩ]; rfl), H.conj_ncoeff hΩ hL, ?_⟩
  rintro Z hZ a h h0 h1 m x y z
  change ncoeff (H.stateField (L (-2) Ω)) 1 a = _ at h0
  change ncoeff (H.stateField (L (-2) Ω)) 2 a = _ at h1
  rw [H.ncoeff_stateField_conformal, sub_self] at h0
  rw [H.ncoeff_stateField_conformal, show (2 : ℤ) - 1 = 1 by norm_num] at h1
  have hconj (x : V) : θ (ncoeff (H.stateField (θ a)) (2 * h - 2 - m) x) =
      ncoeff (H.stateField a) (2 * h - 2 - m) (θ x) := by rw [H.conj_ncoeff hΩ hL, hθ]
  refine ward_of_state (Z' := ncoeff (Z (θ a)) (2 * h - 2 - m)) (fun x x' y y' z z' => ?_) x y z
  rcases hZ with rfl | rfl
  · simp only [ncoeff_actionLeft, productVertex_state, hconj]
    have h := H.vertex_ncoeff hB h0 h1 m (θ x) y z
    simp only [← mul_assoc, ← finsum_mul]
    rw [← add_mul, h]
  · simp only [ncoeff_actionRight, productVertex_state, hconj]
    have h := H.vertex_ncoeff hB h0 h1 m (θ x') y' z'
    simp only [mul_left_comm _ (H.vertex hB (θ x) y z), ← mul_finsum]
    rw [← mul_add, h]

theorem toTensor_ncoeff_actionLeft (a : V) (n : ℤ) (x : StateSpace V) :
    toTensor V (ncoeff (actionLeft H a) n x) =
      (ncoeff (H.stateField a) n).rTensor V (toTensor V x) := by
  induction x using state_induction with
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | h x y => rw [ncoeff_actionLeft, toTensor_state, toTensor_state, LinearMap.rTensor_tmul]

theorem toTensor_ncoeff_actionRight (a : V) (n : ℤ) (x : StateSpace V) :
    toTensor V (ncoeff (actionRight H a) n x) =
      (ncoeff (H.stateField a) n).lTensor V (toTensor V x) := by
  induction x using state_induction with
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | h x y => rw [ncoeff_actionRight, toTensor_state, toTensor_state, LinearMap.lTensor_tmul]

/-- The vacuum is the only state which the modes of nonnegative index kill. -/
theorem mem_span_vacuum_iff (x : StateSpace V) : x ∈ Submodule.span ℂ {state Ω Ω} ↔
    ∀ (a : V) (n : ℤ), 0 ≤ n → ncoeff (actionLeft H a) n x = 0 ∧
      ncoeff (actionRight H a) n x = 0 := by
  refine ⟨fun hx a n hn => ?_, fun hx => ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, map_smul, ncoeff_actionLeft, ncoeff_actionRight,
      (H.stateField_mem_localFields a).1 n hn, state, state, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero, smul_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := hx (L (-2) Ω) 1 zero_le_one
    have h0 (x : V) (hx : L 0 x = 0) : ∃ r : ℂ, x = r • Ω := by
      have h : x ∈ Module.End.eigenspace (L 0) 0 :=
        Module.End.mem_eigenspace_iff.2 (by rw [hx, zero_smul])
      rw [H.eigenspace_zero] at h
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
      exact ⟨r, hr.symm⟩
    have h1' := toTensor_ncoeff_actionLeft H (L (-2) Ω) 1 x
    have h2' := toTensor_ncoeff_actionRight H (L (-2) Ω) 1 x
    rw [h1, map_zero, H.ncoeff_stateField_conformal, sub_self, eq_comm] at h1'
    rw [h2, map_zero, H.ncoeff_stateField_conformal, sub_self, eq_comm] at h2'
    obtain ⟨r, hr⟩ := RationalCFT.eq_smul_tmul h0 h0 h1' h2'
    refine Submodule.mem_span_singleton.2 ⟨r, (toTensor V).injective ?_⟩
    rw [map_smul, toTensor_state, hr]

/-- The fields of the state space create their states from the vacuum, up to descendants. -/
theorem productVertex_vacuum_right {θ : V →ₗ⋆[ℂ] V} (hL : ∀ n v, θ (L n v) = L n (θ v))
    {x : StateSpace V} (hx : ncoeff (actionLeft H (L (-2) Ω)) 2 x = 0)
    (hx' : ncoeff (actionRight H (L (-2) Ω)) 2 x = 0) (y : StateSpace V) :
    productVertex (H.vertex hB) θ x y (state Ω Ω) =
      productVertex (H.vertex hB) θ x (state Ω Ω) y := by
  have hl := toTensor_ncoeff_actionLeft H (L (-2) Ω) 2 x
  have hr := toTensor_ncoeff_actionRight H (L (-2) Ω) 2 x
  have h2 : ncoeff (H.stateField (L (-2) Ω)) 2 = L 1 := H.ncoeff_stateField_conformal 2
  rw [hx, map_zero, h2, eq_comm] at hl
  rw [hx', map_zero, h2, eq_comm] at hr
  obtain ⟨z, hz⟩ := exists_map_subtype hl hr
  obtain rfl := (toTensor V).eq_symm_apply.2 hz.symm
  clear hx hx' hl hr hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul u v =>
    have hu : L 1 (θ u) = 0 := by rw [← hL, LinearMap.mem_ker.1 u.2, map_zero]
    have hv : L 1 (θ v) = 0 := by rw [← hL, LinearMap.mem_ker.1 v.2, map_zero]
    induction y using state_induction with
    | hadd y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | h y y' =>
      have h : (toTensor V).symm (TensorProduct.map (LinearMap.ker (L 1)).subtype
          (LinearMap.ker (L 1)).subtype (u ⊗ₜ v)) = state (u : V) (v : V) := by
        rw [LinearEquiv.symm_apply_eq, toTensor_state]
        rfl
      rw [h, productVertex_state, productVertex_state, H.vertex_vacuum_right hB hu,
        H.vertex_vacuum_right hB hv, H.vertex_vacuum, H.vertex_vacuum]

end Model

end ComplementaryLemmas.VirasoroVacuum
