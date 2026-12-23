import Canon.FusionTheory.VacuumSector
import Canon.Lemmas.FusionTheory.PointedSplitting
import Mathlib.Data.ZMod.Basic

namespace VacuumSectorSanity

open scoped DirectSum TensorProduct

section General

variable {M : Type*} [DecidableEq M] {V : M → M → M → Type*}
  [∀ a b c, NormedAddCommGroup (V a b c)] [∀ a b c, InnerProductSpace ℂ (V a b c)]
  [∀ a b c, FiniteDimensional ℂ (V a b c)]
  {F : ∀ a b c u : M, (⨁ e, V a b e ⊗[ℂ] V e c u) ≃ₗ[ℂ] ⨁ f, V a f u ⊗[ℂ] V b c f}

/-- The space of splittings of `a` into `a` and the vacuum is one-dimensional. -/
theorem finrank_right (v : VacuumSector V F) (a : M) : Module.finrank ℂ (V a v.one a) = 1 :=
  (v.rightUnit a).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)

/-- The space of splittings of `a` into the vacuum and `a` is one-dimensional. -/
theorem finrank_left (v : VacuumSector V F) (a : M) : Module.finrank ℂ (V v.one a a) = 1 :=
  (v.leftUnit a).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)

/-- The identification singles out a unit vector of `V_a^{a1}`, and every vector of that space is
a multiple of it, with coefficient its image in `ℂ`. -/
theorem rightUnit_symm_one (v : VacuumSector V F) (a : M) :
    ‖(v.rightUnit a).symm 1‖ = 1 ∧
      ∀ x : V a v.one a, x = v.rightUnit a x • (v.rightUnit a).symm 1 := by
  refine ⟨by rw [LinearIsometryEquiv.norm_map, norm_one], fun x => ?_⟩
  apply (v.rightUnit a).injective
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- The same for `V_a^{1a}`. -/
theorem leftUnit_symm_one (v : VacuumSector V F) (a : M) :
    ‖(v.leftUnit a).symm 1‖ = 1 ∧
      ∀ x : V v.one a a, x = v.leftUnit a x • (v.leftUnit a).symm 1 := by
  refine ⟨by rw [LinearIsometryEquiv.norm_map, norm_one], fun x => ?_⟩
  apply (v.leftUnit a).injective
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- The isomorphism from `ℂ` onto `V_a^{a1}` sends `z` to `z` times the distinguished unit
vector, as in Kitaev's formula (178). -/
theorem rightUnit_symm_apply (v : VacuumSector V F) (a : M) (z : ℂ) :
    (v.rightUnit a).symm z = z • (v.rightUnit a).symm 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The isomorphism from `ℂ` onto `V_a^{1a}` sends `z` to `z` times the distinguished unit
vector. -/
theorem leftUnit_symm_apply (v : VacuumSector V F) (a : M) (z : ℂ) :
    (v.leftUnit a).symm z = z • (v.leftUnit a).symm 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The identifications preserve the inner product. -/
theorem inner_rightUnit (v : VacuumSector V F) (a : M) (x y : V a v.one a) :
    inner ℂ (v.rightUnit a x) (v.rightUnit a y) = inner ℂ x y :=
  (v.rightUnit a).inner_map_map x y

/-- The identification of `V_a^{a1}` with `ℂ` is the inner product with the distinguished unit
vector, `x ↦ ⟨α_a | x⟩`. -/
theorem rightUnit_eq_inner (v : VacuumSector V F) (a : M) (x : V a v.one a) :
    v.rightUnit a x = inner ℂ (LinearIsometryEquiv.symm (v.rightUnit a) 1) x := by
  rw [← (v.rightUnit a).inner_map_map, LinearIsometryEquiv.apply_symm_apply, RCLike.inner_apply,
    map_one, mul_one]

/-- The identification of `V_a^{1a}` with `ℂ` is the inner product with the distinguished unit
vector, `x ↦ ⟨β_a | x⟩`. -/
theorem leftUnit_eq_inner (v : VacuumSector V F) (a : M) (x : V v.one a a) :
    v.leftUnit a x = inner ℂ (LinearIsometryEquiv.symm (v.leftUnit a) 1) x := by
  rw [← (v.leftUnit a).inner_map_map, LinearIsometryEquiv.apply_symm_apply, RCLike.inner_apply,
    map_one, mul_one]

/-- A pure tensor whose first factor is the unit vector of an identification with `ℂ` vanishes
only if its second factor does. -/
theorem eq_of_symm_one_tmul_eq {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] ℂ) {ψ ψ' : Y}
    (h : e.symm 1 ⊗ₜ[ℂ] ψ = e.symm 1 ⊗ₜ[ℂ] ψ') : ψ = ψ' := by
  have h' := congrArg
    ((TensorProduct.lid ℂ Y).toLinearMap ∘ₗ
      TensorProduct.map e.toLinearEquiv.toLinearMap LinearMap.id) h
  simpa using h'

/-- The same with the unit vector as second factor. -/
theorem eq_of_tmul_symm_one_eq {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] ℂ) {ψ ψ' : Y}
    (h : ψ ⊗ₜ[ℂ] e.symm 1 = ψ' ⊗ₜ[ℂ] e.symm 1) : ψ = ψ' := by
  have h' := congrArg
    ((TensorProduct.rid ℂ Y).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id e.toLinearEquiv.toLinearMap) h
  simpa using h'

/-- Kitaev's Lemma E.1: the two distinguished unit vectors of `V_1^{11}` coincide,
`α_1 = β_1`. -/
theorem rightUnit_one_symm_one (v : VacuumSector V F) :
    (v.rightUnit v.one).symm 1 = (v.leftUnit v.one).symm 1 := by
  have h₁ := v.triangle v.one v.one v.one ((v.rightUnit v.one).symm 1)
  have h₃ := v.triangle_right v.one v.one v.one ((v.rightUnit v.one).symm 1)
  exact (eq_of_symm_one_tmul_eq (v.rightUnit v.one)
    (DirectSum.of_injective (β := fun f => V v.one f v.one ⊗[ℂ] V v.one v.one f) v.one
      (h₁.symm.trans h₃))).symm

/-- So the two identifications of `V_1^{11}` with `ℂ` are the same. -/
theorem rightUnit_one (v : VacuumSector V F) : v.rightUnit v.one = v.leftUnit v.one := by
  apply LinearIsometryEquiv.symm_bijective.injective
  ext
  rw [rightUnit_symm_apply, leftUnit_symm_apply, rightUnit_one_symm_one]

/-- Nothing but `u` splits into the vacuum followed by `u`: the space `V_u^{1w}` is zero for
`w ≠ u`. This uses the first and the second triangle equation. -/
theorem eq_zero_of_ne (v : VacuumSector V F) {w u : M} (h : w ≠ u) (ψ : V v.one w u) : ψ = 0 := by
  have h₁ := v.triangle v.one w u ψ
  have h₂ := v.triangle_left v.one w u ψ
  rw [rightUnit_one_symm_one] at h₁
  have h₃ := congrArg (DirectSum.component ℂ M (fun f => V v.one f u ⊗[ℂ] V v.one w f) w)
    (h₁.symm.trans h₂)
  rw [DirectSum.component.lof_self, DirectSum.component.of, dif_neg (Ne.symm h)] at h₃
  exact eq_of_tmul_symm_one_eq (v.leftUnit w) (h₃.trans (TensorProduct.zero_tmul _ _).symm)

/-- Nothing but `a` splits into `a` followed by the vacuum: the space `V_b^{a1}` is zero for
`b ≠ a`, since the isomorphism `F_b^{a11}` sends the vectors `α_a ⊗ ψ` and `ψ ⊗ α_b` to the same
one. -/
theorem eq_zero_right (v : VacuumSector V F) {a b : M} (h : a ≠ b) (ψ : V a v.one b) : ψ = 0 := by
  have h₁ := v.triangle a v.one b ψ
  rw [← rightUnit_one_symm_one] at h₁
  have h₂ := (F a v.one v.one b).injective (h₁.trans (v.triangle_right a v.one b ψ).symm)
  have h₃ := congrArg (DirectSum.component ℂ M (fun e => V a v.one e ⊗[ℂ] V e v.one b) a) h₂
  rw [DirectSum.component.lof_self, DirectSum.component.of, dif_neg (Ne.symm h)] at h₃
  exact eq_of_symm_one_tmul_eq (v.rightUnit a) (h₃.trans (TensorProduct.tmul_zero _ _).symm)

/-- The fusion multiplicities with the vacuum are `N_{a1}^b = δ_{ab}` and `N_{1a}^b = δ_{ab}`. -/
theorem finrank_one_eq_delta (v : VacuumSector V F) (a b : M) :
    Module.finrank ℂ (V a v.one b) = (if a = b then 1 else 0) ∧
      Module.finrank ℂ (V v.one a b) = (if a = b then 1 else 0) := by
  split_ifs with h
  · subst h
    exact ⟨finrank_right v a, finrank_left v a⟩
  · have : Subsingleton (V a v.one b) :=
      ⟨fun x y => (eq_zero_right v h x).trans (eq_zero_right v h y).symm⟩
    have : Subsingleton (V v.one a b) :=
      ⟨fun x y => (eq_zero_of_ne v h x).trans (eq_zero_of_ne v h y).symm⟩
    exact ⟨Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton⟩

/-- The vacuum sector given by a label `u` and unit vectors `α a` of `V_a^{au}` and `β a` of
`V_a^{ua}`, when these spaces are one-dimensional and the vectors satisfy the three triangle
equations: the data in the form of the source. -/
noncomputable def ofUnitVectors (u : M) (α : ∀ a, V a u a) (β : ∀ a, V u a a)
    (hα : ∀ a, ‖α a‖ = 1) (hβ : ∀ a, ‖β a‖ = 1) (h₁ : ∀ a, Module.finrank ℂ (V a u a) = 1)
    (h₂ : ∀ a, Module.finrank ℂ (V u a a) = 1)
    (ht : ∀ (x w c : M) (ψ : V x w c),
      F x u w c (DirectSum.lof ℂ M (fun e => V x u e ⊗[ℂ] V e w c) x (α x ⊗ₜ[ℂ] ψ)) =
        DirectSum.lof ℂ M (fun f => V x f c ⊗[ℂ] V u w f) w (ψ ⊗ₜ[ℂ] β w))
    (hl : ∀ (x w c : M) (ψ : V x w c),
      F u x w c (DirectSum.lof ℂ M (fun e => V u x e ⊗[ℂ] V e w c) x (β x ⊗ₜ[ℂ] ψ)) =
        DirectSum.lof ℂ M (fun f => V u f c ⊗[ℂ] V x w f) c (β c ⊗ₜ[ℂ] ψ))
    (hr : ∀ (x w c : M) (ψ : V x w c),
      F x w u c (DirectSum.lof ℂ M (fun e => V x w e ⊗[ℂ] V e u c) c (ψ ⊗ₜ[ℂ] α c)) =
        DirectSum.lof ℂ M (fun f => V x f c ⊗[ℂ] V w u f) w (ψ ⊗ₜ[ℂ] α w)) :
    VacuumSector V F where
  one := u
  rightUnit a := ((LinearIsometry.toSpanSingleton ℂ (V a u a) (hα a)).toLinearIsometryEquiv
    ((Module.finrank_self ℂ).trans (h₁ a).symm)).symm
  leftUnit a := ((LinearIsometry.toSpanSingleton ℂ (V u a a) (hβ a)).toLinearIsometryEquiv
    ((Module.finrank_self ℂ).trans (h₂ a).symm)).symm
  triangle x w c ψ := by
    have h := ht x w c ψ
    rw [← one_smul ℂ (α x), ← one_smul ℂ (β w)] at h
    exact h
  triangle_left x w c ψ := by
    have h := hl x w c ψ
    rw [← one_smul ℂ (β x), ← one_smul ℂ (β c)] at h
    exact h
  triangle_right x w c ψ := by
    have h := hr x w c ψ
    rw [← one_smul ℂ (α c), ← one_smul ℂ (α w)] at h
    exact h

/-- The vacuum sector built from unit vectors has the isomorphisms `z ↦ z • α a` and
`z ↦ z • β a` of the source. -/
theorem ofUnitVectors_symm_apply (u : M) (α : ∀ a, V a u a) (β : ∀ a, V u a a)
    (hα : ∀ a, ‖α a‖ = 1) (hβ : ∀ a, ‖β a‖ = 1) (h₁ : ∀ a, Module.finrank ℂ (V a u a) = 1)
    (h₂ : ∀ a, Module.finrank ℂ (V u a a) = 1)
    (ht : ∀ (x w c : M) (ψ : V x w c),
      F x u w c (DirectSum.lof ℂ M (fun e => V x u e ⊗[ℂ] V e w c) x (α x ⊗ₜ[ℂ] ψ)) =
        DirectSum.lof ℂ M (fun f => V x f c ⊗[ℂ] V u w f) w (ψ ⊗ₜ[ℂ] β w))
    (hl : ∀ (x w c : M) (ψ : V x w c),
      F u x w c (DirectSum.lof ℂ M (fun e => V u x e ⊗[ℂ] V e w c) x (β x ⊗ₜ[ℂ] ψ)) =
        DirectSum.lof ℂ M (fun f => V u f c ⊗[ℂ] V x w f) c (β c ⊗ₜ[ℂ] ψ))
    (hr : ∀ (x w c : M) (ψ : V x w c),
      F x w u c (DirectSum.lof ℂ M (fun e => V x w e ⊗[ℂ] V e u c) c (ψ ⊗ₜ[ℂ] α c)) =
        DirectSum.lof ℂ M (fun f => V x f c ⊗[ℂ] V w u f) w (ψ ⊗ₜ[ℂ] α w))
    (a : M) (z : ℂ) :
    ((ofUnitVectors u α β hα hβ h₁ h₂ ht hl hr).rightUnit a).symm z = z • α a ∧
      ((ofUnitVectors u α β hα hβ h₁ h₂ ht hl hr).leftUnit a).symm z = z • β a :=
  ⟨rfl, rfl⟩

/-- Every vacuum sector arises in this way from its label and its two families of unit
vectors; so the notion is the source's: a label with fixed unit vectors in one-dimensional
spaces, subject to the triangle equations. -/
theorem eq_ofUnitVectors (v : VacuumSector V F) :
    v = ofUnitVectors v.one (fun a => (v.rightUnit a).symm 1) (fun a => (v.leftUnit a).symm 1)
      (fun a => (rightUnit_symm_one v a).1) (fun a => (leftUnit_symm_one v a).1)
      (finrank_right v) (finrank_left v) v.triangle v.triangle_left v.triangle_right := by
  obtain ⟨u, r, l, t, tl, tr⟩ := v
  dsimp only [ofUnitVectors]
  congr 1 <;> funext a <;> apply LinearIsometryEquiv.symm_bijective.injective <;>
    ext z <;> simp <;> rw [← map_smul, smul_eq_mul, mul_one]

end General

section Examples

open PointedSplitting

/-- In `ℂ ⊗ ℂ` the pure tensors `1 ⊗ z` and `z ⊗ 1` agree. -/
theorem one_tmul_eq (z : ℂ) : (1 : ℂ) ⊗ₜ[ℂ] z = z ⊗ₜ[ℂ] (1 : ℂ) := by
  rw [← mul_one z, ← smul_eq_mul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- The trivial fusion rules, with one label and `V_1^{11} = ℂ`, and the associativity map `c`
times the identity: there is a vacuum sector exactly when `c = 1`. So the associativity map
matters: the triangle equations fail for every other scalar, although the splitting spaces are
one-dimensional. -/
theorem nonempty_vacuumSector_trivial_iff (c : ℂˣ) :
    Nonempty (VacuumSector (fun _ _ _ : Unit => ℂ) fun _ _ _ _ => LinearEquiv.smulOfUnit c) ↔
      c = 1 := by
  constructor
  · rintro ⟨v⟩
    have h := v.triangle_left () () () 1
    by_contra hc
    have h' : ((c : ℂ) - 1) • DirectSum.lof ℂ Unit (fun _ => ℂ ⊗[ℂ] ℂ) ()
        ((v.leftUnit ()).symm 1 ⊗ₜ[ℂ] (1 : ℂ)) = 0 := by
      rw [sub_smul (M := ⨁ _ : Unit, ℂ ⊗[ℂ] ℂ), one_smul, sub_eq_zero]
      exact h
    rcases smul_eq_zero.1 h' with h0 | h0
    · exact hc (Units.ext (sub_eq_zero.1 h0))
    · have h1 := DirectSum.of_injective (β := fun _ : Unit => ℂ ⊗[ℂ] ℂ) ()
        (h0.trans (map_zero _).symm)
      have h2 := congrArg (TensorProduct.rid ℂ ℂ) h1
      rw [TensorProduct.rid_tmul, one_smul, map_zero] at h2
      have h3 := (leftUnit_symm_one v ()).1
      rw [h2, norm_zero] at h3
      exact zero_ne_one h3
  · rintro rfl
    exact ⟨{ one := ()
             rightUnit := fun _ => LinearIsometryEquiv.refl ℂ ℂ
             leftUnit := fun _ => LinearIsometryEquiv.refl ℂ ℂ
             triangle := fun _ _ _ ψ =>
               (one_smul ℂ _).trans (congrArg _ (one_tmul_eq ψ))
             triangle_left := fun _ _ _ ψ => one_smul ℂ _
             triangle_right := fun _ _ _ ψ => one_smul ℂ _ }⟩

/-- The pointed fusion rules of a finite additive monoid `G`: `V_c^{ab}` is `ℂ` when `c = a + b`
and `0` otherwise, so a space of trees is spanned by the tensor product of the two vectors with
coordinates `1`, and the associativity maps carry this vector of a left tree to that of the right
tree with the same labels. For these maps the label `0` is a vacuum sector. -/
theorem exists_vacuumSector_pointed (G : Type) [AddMonoid G] [Fintype G] [DecidableEq G] :
    ∃ F : ∀ x y z u : G,
        (⨁ e, EuclideanSpace ℂ (Fin (if x + y = e then 1 else 0)) ⊗[ℂ]
          EuclideanSpace ℂ (Fin (if e + z = u then 1 else 0))) ≃ₗ[ℂ]
        ⨁ f, EuclideanSpace ℂ (Fin (if x + f = u then 1 else 0)) ⊗[ℂ]
          EuclideanSpace ℂ (Fin (if y + z = f then 1 else 0)),
      (∀ (x y z u e : G) (ξ : EuclideanSpace ℂ (Fin (if x + y = e then 1 else 0)))
          (η : EuclideanSpace ℂ (Fin (if e + z = u then 1 else 0))),
        F x y z u (DirectSum.lof ℂ G _ e (ξ ⊗ₜ[ℂ] η)) =
          ∑ f, DirectSum.lof ℂ G _ f (((∑ i, ξ i) * ∑ j, η j) •
            (WithLp.toLp 2 (fun _ => 1) ⊗ₜ[ℂ] WithLp.toLp 2 fun _ => 1))) ∧
      ∃ v : VacuumSector (fun a b c : G => EuclideanSpace ℂ (Fin (if a + b = c then 1 else 0))) F,
        v.one = 0 := by
  refine ⟨assocEquiv fun _ _ _ => 1, fun x y z u e ξ η => ?_,
    { one := 0
      rightUnit := fun a => euclideanOfEqOne (if_pos (add_zero a))
      leftUnit := fun a => euclideanOfEqOne (if_pos (zero_add a))
      triangle := fun x w u ψ => assoc_triangle (fun _ _ _ => ((1 : ℂˣ) : ℂ)) x w u Units.val_one ψ
      triangle_left := fun x w u ψ => assoc_triangle_left (fun _ _ _ => ((1 : ℂˣ) : ℂ)) x w u Units.val_one ψ
      triangle_right := fun x w u ψ => assoc_triangle_right (fun _ _ _ => ((1 : ℂˣ) : ℂ)) x w u Units.val_one ψ }, rfl⟩
  rw [assocEquiv_apply, assoc_lof_tmul, Units.val_one, one_mul, coordSum_apply, coordSum_apply]
  rfl

/-- For the fusion rules of the cyclic group of order three the vacuum sector is the label `0`,
whatever the associativity maps: no other label qualifies. -/
theorem one_eq_zero_of_cyclic {F} (v : VacuumSector (fun a b c : ZMod 3 =>
    EuclideanSpace ℂ (Fin (if a + b = c then 1 else 0))) F) : v.one = 0 := by
  have h := finrank_right v 0
  rw [finrank_euclideanSpace_fin] at h
  by_contra hne
  rw [if_neg (by rwa [zero_add])] at h
  exact zero_ne_one h

/-- In the Fibonacci fusion rules on the labels `false` (trivial) and `true` (the anyon `τ`),
with `τ × τ = 1 + τ`, the anyon `τ` is not a vacuum sector: the trivial label does not split
into itself and `τ`. -/
theorem one_eq_false_of_fibonacci {F} (v : VacuumSector (fun a b c : Bool => EuclideanSpace ℂ
    (Fin (if (a = false ∧ b = c) ∨ (b = false ∧ a = c) ∨ (a = true ∧ b = true) then 1 else 0)))
    F) : v.one = false := by
  have h := finrank_right v false
  rw [finrank_euclideanSpace_fin] at h
  by_contra hne
  rw [if_neg (by simpa using hne)] at h
  exact zero_ne_one h

/-- Fusion rules all of whose splitting spaces are zero have no vacuum sector. -/
theorem isEmpty_vacuumSector_zero {F} :
    IsEmpty (VacuumSector (fun _ _ _ : Unit => EuclideanSpace ℂ (Fin 0)) F) :=
  ⟨fun v => by
    have h := finrank_right v ()
    rw [finrank_euclideanSpace_fin] at h
    exact zero_ne_one h⟩

/-- Fusion rules all of whose splitting spaces are two-dimensional have no vacuum sector. -/
theorem isEmpty_vacuumSector_two {F} :
    IsEmpty (VacuumSector (fun _ _ _ : Unit => EuclideanSpace ℂ (Fin 2)) F) :=
  ⟨fun v => by
    have h := finrank_right v ()
    rw [finrank_euclideanSpace_fin] at h
    exact absurd h (by decide)⟩

/-- A label that splits off trivially on the right only is not a vacuum sector: for the rules
with `V_c^{ab} = ℂ` when `b = 0` and `a = c`, and `0` otherwise, there is none. -/
theorem isEmpty_vacuumSector_right_only {F} :
    IsEmpty (VacuumSector (fun a b c : ZMod 2 =>
      EuclideanSpace ℂ (Fin (if b = 0 ∧ a = c then 1 else 0))) F) :=
  ⟨fun v => by
    have h := finrank_left v 1
    rw [finrank_euclideanSpace_fin, if_neg fun h => absurd h.1 (by decide)] at h
    exact zero_ne_one h⟩

/-- A sign in one triangle destroys the vacuum: for the rules of the
group of order two with the associativity `-1` at `(0, 1, 1)`, or at `(1, 1, 0)`, and `1`
elsewhere, there is no vacuum sector, although the maps are isomorphisms. -/
theorem isEmpty_vacuumSector_sign (p : ZMod 2 × ZMod 2 × ZMod 2)
    (hp : p = (0, 1, 1) ∨ p = (1, 1, 0)) :
    IsEmpty (VacuumSector (Space (G := ZMod 2))
      (assocEquiv fun x y z => if (x, y, z) = p then -1 else 1)) := by
  refine ⟨fun v => ?_⟩
  obtain ⟨o, r, l, t, tl, tr⟩ := v
  obtain rfl : o = 0 := by
    by_contra hne
    have h : Module.finrank ℂ (Space 0 o (0 : ZMod 2)) = 1 :=
      (r 0).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)
    rw [finrank_euclideanSpace_fin, if_neg (by rwa [zero_add])] at h
    exact zero_ne_one h
  set ω : ZMod 2 → ZMod 2 → ZMod 2 → ℂˣ := fun x y z => if (x, y, z) = p then -1 else 1
  set c : ZMod 2 → ℂ := fun a => coordSum _ ((r a).symm 1)
  set d : ZMod 2 → ℂ := fun a => coordSum _ ((l a).symm 1)
  have hne : ∀ a, c a ≠ 0 ∧ d a ≠ 0 := by
    refine fun a => ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have h1 : ‖(r a).symm 1‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_one]
      rw [← coordSum_smul_ones (ite_le_one _) ((r a).symm 1), show coordSum _ ((r a).symm 1) = 0
        from h0, zero_smul, norm_zero] at h1
      exact zero_ne_one h1
    · have h1 : ‖(l a).symm 1‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_one]
      rw [← coordSum_smul_ones (ite_le_one _) ((l a).symm 1), show coordSum _ ((l a).symm 1) = 0
        from h0, zero_smul, norm_zero] at h1
      exact zero_ne_one h1
  have hm : ∀ x w : ZMod 2, (ω x 0 w : ℂ) * c x = d w := fun x w => by
    have h := congrArg (DirectSum.toModule ℂ _ ℂ fun _ => (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
      TensorProduct.map (coordSum _) (coordSum _)) (t x w (x + w) (ones _))
    simp only [assocEquiv_apply, assoc_lof_tmul, map_sum, DirectSum.toModule_lof,
      LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      smul_eq_mul, map_smul] at h
    rw [Finset.sum_eq_single w (fun f _ hf => by
      rw [coordSum_apply (if (0 : ZMod 2) + w = f then 1 else 0), ones_eq_zero (if_neg fun e =>
        hf ((zero_add w).symm.trans e).symm)]; simp) (by simp)] at h
    rw [coordSum_ones (if_pos rfl), coordSum_ones (if_pos (zero_add w))] at h
    simpa [mul_assoc] using h
  have hl : ∀ x w : ZMod 2, (ω 0 x w : ℂ) * d x = d (x + w) := fun x w => by
    have h := congrArg (DirectSum.toModule ℂ _ ℂ fun _ => (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
      TensorProduct.map (coordSum _) (coordSum _)) (tl x w (x + w) (ones _))
    simp only [assocEquiv_apply, assoc_lof_tmul, map_sum, DirectSum.toModule_lof,
      LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      smul_eq_mul, map_smul] at h
    rw [Finset.sum_eq_single (x + w) (fun f _ hf => by
      rw [ones_eq_zero (n := if x + w = f then 1 else 0) (if_neg hf.symm)]; simp) (by simp)] at h
    rw [coordSum_ones (if_pos (zero_add (x + w))), coordSum_ones (if_pos rfl)] at h
    simpa [mul_assoc] using h
  have hr : ∀ x w : ZMod 2, (ω x w 0 : ℂ) * c (x + w) = c w := fun x w => by
    have h := congrArg (DirectSum.toModule ℂ _ ℂ fun _ => (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
      TensorProduct.map (coordSum _) (coordSum _)) (tr x w (x + w) (ones _))
    simp only [assocEquiv_apply, assoc_lof_tmul, map_sum, DirectSum.toModule_lof,
      LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, TensorProduct.lid_tmul,
      smul_eq_mul, map_smul] at h
    rw [Finset.sum_eq_single w (fun f _ hf => by
      rw [ones_eq_zero (n := if w + 0 = f then 1 else 0) (if_neg fun e =>
        hf ((add_zero w).symm.trans e).symm)]; simp) (by simp)] at h
    rw [coordSum_ones (if_pos rfl), coordSum_ones (if_pos (add_zero w))] at h
    simpa [mul_assoc] using h
  rcases hp with rfl | rfl
  · have h1 := hl 1 1
    have h2 := hm 0 1
    have h3 := hm 0 0
    norm_num [ω] at h1 h2 h3
    rw [show (2 : ZMod 2) = 0 from rfl] at h1
    exact (hne 1).2 (by linear_combination (h3 - h2 - h1) / 2)
  · have h1 := hr 1 1
    have h2 := hm 1 0
    have h3 := hm 0 0
    norm_num [ω] at h1 h2 h3
    rw [show (2 : ZMod 2) = 0 from rfl] at h1
    exact (hne 1).1 (by linear_combination (h2 - h3 - h1) / 2)

end Examples

end VacuumSectorSanity
