import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.BaseChange
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# Approximations along base change maps and quasi-isomorphisms

The image of an approximation along base change maps that commute with the differentials is
again an approximation, a resolution if the original is one and degree `1` is projective, and
transition scalars go to their images. An approximation whose push along a map bijective on
cohomology is a resolution is one, and every resolution of the target is, up to homotopy, such a
push.

## Main statements

* `DetCohomology.Approx.isQuis_mapAlong`, `DetCohomology.transition_mapAlong`.
* `DetCohomology.Approx.IsQuis.of_push`, `DetCohomology.exists_push_eq`.
-/

open Matrix

namespace DetCohomology

universe u v

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
  {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [Module R M₀] [Module R M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module S N₀] [Module S N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[S] N₁} {u₀ : M₀ →+ N₀} {u₁ : M₁ →+ N₁}

/-- The image of an approximation along semilinear maps commuting with the differentials. -/
noncomputable abbrev Approx.mapAlong (h₀ : φ.IsBaseChangeMap u₀) (h₁ : φ.IsBaseChangeMap u₁)
    (hj : ∀ m, d' (u₀ m) = u₁ (d m)) (a : Approx d) : Approx d' where
  cx := a.cx.map φ
  ψ₀ := ofColumns fun i => u₀ (a.ψ₀ (Pi.single i 1))
  ψ₁ := ofColumns fun i => u₁ (a.ψ₁ (Pi.single i 1))
  comm x := by
    algebraize [φ]
    let : Module R N₀ := Module.compHom N₀ φ
    let : Module R N₁ := Module.compHom N₁ φ
    have : IsScalarTower R S N₀ := .of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower R S N₁ := .of_algebraMap_smul fun _ _ => rfl
    exact (Approx.baseChange (S := S) (d' := d')
      (j₀ := { toFun := u₀, map_add' := map_add u₀, map_smul' := h₀.map_smul })
      (j₁ := { toFun := u₁, map_add' := map_add u₁, map_smul' := h₁.map_smul }) hj a).comm x

variable {φ}

/-- The image of a resolution along base change maps is a resolution. -/
theorem Approx.isQuis_mapAlong [Module.Projective R M₁] (h₀ : φ.IsBaseChangeMap u₀)
    (h₁ : φ.IsBaseChangeMap u₁) (hj : ∀ m, d' (u₀ m) = u₁ (d m)) {a : Approx d}
    (ha : a.IsQuis) : (a.mapAlong φ h₀ h₁ hj).IsQuis := by
  algebraize [φ]
  let : Module R N₀ := Module.compHom N₀ φ
  let : Module R N₁ := Module.compHom N₁ φ
  have : IsScalarTower R S N₀ := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S N₁ := .of_algebraMap_smul fun _ _ => rfl
  let j₀ : M₀ →ₗ[R] N₀ := { toFun := u₀, map_add' := map_add u₀, map_smul' := h₀.map_smul }
  let j₁ : M₁ →ₗ[R] N₁ := { toFun := u₁, map_add' := map_add u₁, map_smul' := h₁.map_smul }
  obtain ⟨s⟩ := Approx.exists_splitting ha
  obtain ⟨t⟩ := s.baseChange (S := S) (d' := d') (j₀ := j₀) (j₁ := j₁) hj
    (h₀.isBaseChange rfl j₀ fun _ => rfl) (h₁.isBaseChange rfl j₁ fun _ => rfl)
  exact t.isQuis

/-- Transition scalars go to their images along base change maps. -/
theorem transition_mapAlong [Module.Projective R M₁] (h₀ : φ.IsBaseChangeMap u₀)
    (h₁ : φ.IsBaseChangeMap u₁) (hj : ∀ m, d' (u₀ m) = u₁ (d m)) (a b : Res d) :
    transition (d := d') ⟨_, Approx.isQuis_mapAlong h₀ h₁ hj a.2⟩
        ⟨_, Approx.isQuis_mapAlong h₀ h₁ hj b.2⟩ = φ (transition a b) := by
  algebraize [φ]
  let : Module R N₀ := Module.compHom N₀ φ
  let : Module R N₁ := Module.compHom N₁ φ
  have : IsScalarTower R S N₀ := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S N₁ := .of_algebraMap_smul fun _ _ => rfl
  let j₀ : M₀ →ₗ[R] N₀ := { toFun := u₀, map_add' := map_add u₀, map_smul' := h₀.map_smul }
  let j₁ : M₁ →ₗ[R] N₁ := { toFun := u₁, map_add' := map_add u₁, map_smul' := h₁.map_smul }
  exact transition_baseChange (S := S) (d' := d') (j₀ := j₀) (j₁ := j₁) hj
    (h₀.isBaseChange rfl j₀ fun _ => rfl) (h₁.isBaseChange rfl j₁ fun _ => rfl) a b

variable {P₀ P₁ Q₀ Q₁ : Type v} [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup Q₀]
  [AddCommGroup Q₁] [Module R P₀] [Module R P₁] [Module R Q₀] [Module R Q₁]
  {e : P₀ →ₗ[R] P₁} {e' : Q₀ →ₗ[R] Q₁} {χ : Square e e'}

/-- An approximation whose push is a resolution is a resolution. -/
theorem Approx.IsQuis.of_push (hχ : χ.IsQuis) {a : Approx e} (h : (a.push χ).IsQuis) :
    a.IsQuis := by
  refine ⟨fun x hx hx' => h.inj₀ x hx (by simp [hx']), fun m hm => ?_, fun y m hy => ?_,
    fun m => ?_⟩
  · obtain ⟨x, hx, hxm⟩ := h.surj₀ (χ.φ₀ m) (by rw [χ.comm, hm, map_zero])
    change χ.φ₀ (a.ψ₀ x) = χ.φ₀ m at hxm
    refine ⟨x, hx, sub_eq_zero.1 (hχ.inj₀ _ ?_ ?_)⟩
    · rw [map_sub, a.comm, hx, map_zero, hm, sub_zero]
    · rw [map_sub, hxm, sub_self]
  · exact h.inj₁ y (χ.φ₀ m) (by rw [χ.comm, ← hy]; rfl)
  · obtain ⟨y, n, hyn⟩ := h.surj₁ (χ.φ₁ m)
    change χ.φ₁ m = χ.φ₁ (a.ψ₁ y) + e' n at hyn
    obtain ⟨p, hp⟩ := hχ.inj₁ (m - a.ψ₁ y) n (by rw [map_sub, hyn, add_sub_cancel_left])
    exact ⟨y, p, by rw [hp, add_sub_cancel]⟩

/-- Every resolution of the target is homotopic to the push of one of the source with the same
free complex. -/
theorem exists_push_eq (hχ : χ.IsQuis) (b : Res e') :
    ∃ (a : Res e) (f : TwoTerm.Hom a.1.cx b.1.cx) (h : (Fin a.1.cx.rk₁ → R) →ₗ[R] Q₀),
      Approx.IsLift (a.push hχ).1 b.1 f h ∧ f.det = 1 := by
  choose z n hzn using fun i => hχ.surj₁ (b.1.ψ₁ (Pi.single i 1))
  let Z : (Fin b.1.cx.rk₁ → R) →ₗ[R] P₁ := ofColumns z
  let H : (Fin b.1.cx.rk₁ → R) →ₗ[R] Q₀ := ofColumns n
  have hZ : b.1.ψ₁ = χ.φ₁.comp Z + e'.comp H := ext_single fun i => by
    simp [Z, H, ofColumns_single, ← hzn i]
  have hZ' : ∀ y, b.1.ψ₁ y = χ.φ₁ (Z y) + e' (H y) := fun y => LinearMap.congr_fun hZ y
  have key : ∀ x, ∃ p, e p = Z (b.1.cx.d *ᵥ x) ∧
      χ.φ₀ p = b.1.ψ₀ x - H (b.1.cx.d *ᵥ x) := by
    intro x
    have hx : χ.φ₁ (Z (b.1.cx.d *ᵥ x)) = e' (b.1.ψ₀ x - H (b.1.cx.d *ᵥ x)) := by
      rw [map_sub, b.1.comm, hZ', add_sub_cancel_right]
    obtain ⟨p, hp⟩ := hχ.inj₁ _ _ hx
    obtain ⟨q, hq, hq'⟩ := hχ.surj₀ (b.1.ψ₀ x - H (b.1.cx.d *ᵥ x) - χ.φ₀ p) (by
      rw [map_sub, χ.comm, hp, ← hx, sub_self])
    exact ⟨p + q, by rw [map_add, hp, hq, add_zero], by rw [map_add, hq', add_sub_cancel]⟩
  choose p hp hp' using fun i => key (Pi.single i 1)
  let P : (Fin b.1.cx.rk₀ → R) →ₗ[R] P₀ := ofColumns p
  have hP : ∀ x, e (P x) = Z (b.1.cx.d *ᵥ x) := LinearMap.congr_fun (ext_single (f := e.comp P)
    (g := Z.comp (toLin' b.1.cx.d)) fun i => by
      simp only [LinearMap.comp_apply, toLin'_apply, P, ofColumns_single, hp i])
  have hP' : ∀ x, χ.φ₀ (P x) = b.1.ψ₀ x - H (b.1.cx.d *ᵥ x) :=
    LinearMap.congr_fun (ext_single (f := χ.φ₀.comp P)
      (g := b.1.ψ₀ - H.comp (toLin' b.1.cx.d)) fun i => by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, toLin'_apply, P, ofColumns_single,
          hp' i])
  let a : Approx e := ⟨b.1.cx, P, Z, hP⟩
  refine ⟨⟨a, Approx.IsQuis.of_push hχ ⟨fun x hx hx' => b.2.inj₀ x hx ?_, fun m hm => ?_,
    fun y m hy => b.2.inj₁ y (m + H y) ?_, fun m => ?_⟩⟩, TwoTerm.Hom.id _, H,
    ⟨fun x => ?_, fun y => ?_⟩, TwoTerm.Hom.det_id _⟩
  · change χ.φ₀ (P x) = 0 at hx'
    rw [hP', hx, map_zero, sub_zero] at hx'
    exact hx'
  · obtain ⟨x, hx, hxm⟩ := b.2.surj₀ m hm
    exact ⟨x, hx, show χ.φ₀ (P x) = m by rw [hP', hx, map_zero, sub_zero, hxm]⟩
  · change χ.φ₁ (Z y) = e' m at hy
    rw [map_add, hZ', hy]
  · obtain ⟨y, q, hm⟩ := b.2.surj₁ m
    exact ⟨y, q + H y, show m = χ.φ₁ (Z y) + _ by rw [map_add, hm, hZ']; abel⟩
  · simp [TwoTerm.Hom.id, a, hP']
  · simp [TwoTerm.Hom.id, a, hZ']

end DetCohomology
