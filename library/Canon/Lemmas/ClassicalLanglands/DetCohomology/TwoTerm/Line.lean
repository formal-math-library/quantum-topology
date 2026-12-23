import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Resolution

/-!
# The determinant line of a map of modules

For `d : M₀ → M₁`, a complex in degrees `0` and `1`, the determinant line consists of the
functions on free resolutions that are multiplied by the determinants of the lifts along them: the
coordinate of an element in the standard generator of each resolution. If a
resolution exists the value at it identifies the line with `R`. Maps of complexes that are
bijective on cohomology act on the lines, homotopic ones equally.

## Main statements

* `DetCohomology.detLineEquiv`: evaluation at a resolution.
* `DetCohomology.detLineMap`, `DetCohomology.detLineMap_eq_of_homotopy`.
-/

open Matrix

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R]
  {M₀ M₁ N₀ N₁ P₀ P₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] [Module R M₀] [Module R M₁]
  [Module R N₀] [Module R N₁] [Module R P₀] [Module R P₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {d'' : P₀ →ₗ[R] P₁}

/-- The free resolutions of a map of modules. -/
abbrev Res (d : M₀ →ₗ[R] M₁) : Type _ := { a : Approx d // a.IsQuis }

/-- The determinant line of a map of modules: the functions on resolutions that transform by the
determinants of lifts. -/
def detLine (d : M₀ →ₗ[R] M₁) : Submodule R (Res d → R) where
  carrier := {ω | ∀ a b : Res d, ∀ f h, Approx.IsLift a.1 b.1 f h → ω b = f.det * ω a}
  add_mem' {ω η} hω hη a b f h hf := by
    simp only [Pi.add_apply, hω a b f h hf, hη a b f h hf, mul_add]
  zero_mem' a b f h _ := by simp
  smul_mem' r ω hω a b f h hf := by
    simp only [Pi.smul_apply, smul_eq_mul, hω a b f h hf, mul_left_comm]

/-- The determinant common to the lifts from `a` to `b`. -/
noncomputable def transition (a b : Res d) : R :=
  (Approx.exists_unique_transition a.2 b.2).choose

/-- Every lift computes the transition scalar. -/
theorem det_eq_transition {a b : Res d} {f : TwoTerm.Hom a.1.cx b.1.cx}
    {h : (Fin a.1.cx.rk₁ → R) →ₗ[R] M₀} (hf : Approx.IsLift a.1 b.1 f h) :
    f.det = transition a b :=
  (Approx.exists_unique_transition a.2 b.2).choose_spec.1 f h hf

/-- Transition scalars compose. -/
theorem transition_mul (a b c : Res d) :
    transition a b * transition b c = transition a c := by
  obtain ⟨f, h, hf⟩ := Approx.exists_lift a.1 b.1 b.2
  obtain ⟨g, k, hg⟩ := Approx.exists_lift b.1 c.1 c.2
  rw [← det_eq_transition hf, ← det_eq_transition hg, ← det_eq_transition (hf.comp hg),
    TwoTerm.Hom.det_comp (Approx.isQuis_of_isLift a.2 b.2 hf)
      (Approx.isQuis_of_isLift b.2 c.2 hg)]

/-- The transition scalar of a resolution to itself is `1`. -/
theorem transition_self (a : Res d) : transition a a = 1 := by
  rw [← det_eq_transition (Approx.isLift_id a.1), TwoTerm.Hom.det_id]

/-- Transition scalars are units. -/
theorem isUnit_transition (a b : Res d) : IsUnit (transition a b) :=
  IsUnit.of_mul_eq_one (transition b a) (by rw [transition_mul, transition_self])

/-- The elements of the determinant line transform by transition scalars. -/
theorem detLine_apply (ω : detLine d) (a b : Res d) : ω.1 b = transition a b * ω.1 a := by
  obtain ⟨f, h, hf⟩ := Approx.exists_lift a.1 b.1 b.2
  rw [← det_eq_transition hf]
  exact ω.2 a b f h hf

/-- Evaluation at a resolution identifies the determinant line with the ring. -/
noncomputable def detLineEquiv (b : Res d) : detLine d ≃ₗ[R] R where
  toFun ω := ω.1 b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨fun a => transition b a * r, fun a a' f h hf => by
    simp only
    rw [det_eq_transition hf, ← mul_assoc, mul_comm (transition a a'), transition_mul]⟩
  left_inv ω := Subtype.ext (funext fun a => (detLine_apply ω b a).symm)
  right_inv r := by simp [transition_self]

/-- A map of complexes `d → d'`. -/
structure Square (d : M₀ →ₗ[R] M₁) (d' : N₀ →ₗ[R] N₁) where
  /-- The component in degree `0`. -/
  φ₀ : M₀ →ₗ[R] N₀
  /-- The component in degree `1`. -/
  φ₁ : M₁ →ₗ[R] N₁
  comm : ∀ m, d' (φ₀ m) = φ₁ (d m)

/-- The map is bijective on cohomology in both degrees. -/
structure Square.IsQuis (φ : Square d d') : Prop where
  inj₀ : ∀ m, d m = 0 → φ.φ₀ m = 0 → m = 0
  surj₀ : ∀ n, d' n = 0 → ∃ m, d m = 0 ∧ φ.φ₀ m = n
  inj₁ : ∀ y n, φ.φ₁ y = d' n → ∃ m, d m = y
  surj₁ : ∀ n, ∃ y m, n = φ.φ₁ y + d' m

/-- The composite of two maps of complexes, the first one first. -/
def Square.comp (φ : Square d d') (χ : Square d' d'') : Square d d'' :=
  ⟨χ.φ₀.comp φ.φ₀, χ.φ₁.comp φ.φ₁, fun m => by simp [χ.comm, φ.comm]⟩

/-- The identity map of a complex. -/
def Square.id (d : M₀ →ₗ[R] M₁) : Square d d :=
  ⟨LinearMap.id, LinearMap.id, fun _ => rfl⟩

/-- The identity is bijective on cohomology. -/
theorem Square.isQuis_id (d : M₀ →ₗ[R] M₁) : (Square.id d).IsQuis :=
  ⟨fun _ _ h => h, fun n h => ⟨n, h, rfl⟩, fun _ n h => ⟨n, h.symm⟩,
    fun n => ⟨n, 0, by simp [Square.id]⟩⟩

/-- Composites of maps bijective on cohomology are so. -/
theorem Square.IsQuis.comp {φ : Square d d'} {χ : Square d' d''} (hφ : φ.IsQuis)
    (hχ : χ.IsQuis) : (φ.comp χ).IsQuis := by
  refine ⟨fun m hm h => hφ.inj₀ m hm (hχ.inj₀ _ (by rw [φ.comm, hm, map_zero]) h),
    fun n hn => ?_, fun y n h => ?_, fun n => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hχ.surj₀ n hn
    obtain ⟨m, hm, rfl⟩ := hφ.surj₀ x hx
    exact ⟨m, hm, rfl⟩
  · obtain ⟨x, hx⟩ := hχ.inj₁ _ _ h
    exact hφ.inj₁ y x hx.symm
  · obtain ⟨x, m, rfl⟩ := hχ.surj₁ n
    obtain ⟨y, m', rfl⟩ := hφ.surj₁ x
    refine ⟨y, χ.φ₀ m' + m, ?_⟩
    rw [map_add, map_add, χ.comm, ← add_assoc]
    rfl

/-- An approximation of the source pushed to the target. -/
abbrev Approx.push (φ : Square d d') (a : Approx d) : Approx d' where
  cx := a.cx
  ψ₀ := φ.φ₀.comp a.ψ₀
  ψ₁ := φ.φ₁.comp a.ψ₁
  comm x := by simp [φ.comm, a.comm]

/-- Pushing preserves resolutions. -/
theorem Approx.IsQuis.push {φ : Square d d'} (hφ : φ.IsQuis) {a : Approx d} (ha : a.IsQuis) :
    (a.push φ).IsQuis := by
  refine ⟨fun x hx h => ha.inj₀ x hx (hφ.inj₀ _ (by rw [a.comm, hx, map_zero]) h),
    fun n hn => ?_, fun y n h => ?_, fun n => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hφ.surj₀ n hn
    obtain ⟨x, hx, rfl⟩ := ha.surj₀ m hm
    exact ⟨x, hx, rfl⟩
  · obtain ⟨m, hm⟩ := hφ.inj₁ _ _ h
    exact ha.inj₁ y m hm.symm
  · obtain ⟨z, m, rfl⟩ := hφ.surj₁ n
    obtain ⟨y, m', rfl⟩ := ha.surj₁ z
    refine ⟨y, φ.φ₀ m' + m, ?_⟩
    rw [map_add, map_add, φ.comm, ← add_assoc]
    rfl

/-- A resolution of the source as one of the target. -/
abbrev Res.push {φ : Square d d'} (hφ : φ.IsQuis) (a : Res d) : Res d' :=
  ⟨a.1.push φ, a.2.push hφ⟩

/-- The action of a map of complexes on determinant lines, from the target to the source. -/
def detLineMap (φ : Square d d') (hφ : φ.IsQuis) : detLine d' →ₗ[R] detLine d where
  toFun ω := ⟨fun a => ω.1 (a.push hφ), fun a b f h hf =>
    ω.2 (a.push hφ) (b.push hφ) f (φ.φ₀.comp h)
      ⟨fun x => by simp [hf.1], fun y => by simp [hf.2, φ.comm]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The identity acts as the identity. -/
theorem detLineMap_id (d : M₀ →ₗ[R] M₁) :
    detLineMap (Square.id d) (Square.isQuis_id d) = LinearMap.id :=
  rfl

/-- The action of a composite is the composite of the actions. -/
theorem detLineMap_comp {φ : Square d d'} {χ : Square d' d''} (hφ : φ.IsQuis) (hχ : χ.IsQuis) :
    detLineMap (φ.comp χ) (hφ.comp hχ) = (detLineMap φ hφ).comp (detLineMap χ hχ) :=
  rfl

/-- Homotopic maps act equally. -/
theorem detLineMap_eq_of_homotopy {φ χ : Square d d'} (hφ : φ.IsQuis) (hχ : χ.IsQuis)
    (k : M₁ →ₗ[R] N₀) (h₀ : ∀ m, χ.φ₀ m = φ.φ₀ m + k (d m))
    (h₁ : ∀ m, χ.φ₁ m = φ.φ₁ m + d' (k m)) : detLineMap φ hφ = detLineMap χ hχ := by
  refine LinearMap.ext fun ω => Subtype.ext (funext fun a => ?_)
  show ω.1 (a.push hφ) = ω.1 (a.push hχ)
  have hl : Approx.IsLift (a.push hφ).1 (a.push hχ).1 (TwoTerm.Hom.id a.1.cx)
      (k.comp a.1.ψ₁) :=
    ⟨fun x => by simp [TwoTerm.Hom.id, h₀, a.1.comm], fun y => by simp [TwoTerm.Hom.id, h₁]⟩
  exact ((ω.2 _ _ _ _ hl).trans (by rw [TwoTerm.Hom.det_id, one_mul])).symm

/-- A map bijective on cohomology gives a bijection of lines, if the source has a resolution. -/
theorem detLineMap_bijective (φ : Square d d') (hφ : φ.IsQuis) (a : Res d) :
    Function.Bijective (detLineMap φ hφ) := by
  exact ((detLineEquiv a).bijective.of_comp_iff' _).mp
    ((detLineEquiv (a.push hφ)).bijective : Function.Bijective
      (fun ω : detLine d' => detLineEquiv a (detLineMap φ hφ ω)))

end DetCohomology
