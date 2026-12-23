/-
The pregluing and the agreement of the two level equations on the neck.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Ends
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Equation

/-!
# Pregluing

Near the middle generator each level is, in the coordinates of the neck, a section `c₁`, `c₂` of
the neck, and its equation is read there as one local equation `E` of the neck at the sum of this
section and the increment.  Cutting each coordinate off before the overlap of the two weights
gives the pregluing, as an increment on each level.  On the overlap both levels then read the
same section, so their equations agree and a zero of the glued equation is a zero of both.

## Main definitions

* `BorderedFloer.Strips.Gluing.pregluing`: the increments.

## Main results

* `BorderedFloer.Strips.Gluing.cut_overlap_eq`: the common section on the overlap.
* `BorderedFloer.Strips.Gluing.agree_of_local`: agreement on the overlap.
* `BorderedFloer.Strips.Gluing.glue_apply_eq_zero_iff`: zeros solve both level equations.
-/

noncomputable section

namespace BorderedFloer.Strips.Gluing

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {W V X Z X₁ X₂ Z₁ Z₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
  [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
  {ρ : A →ₐ[ℝ] W →L[ℝ] W} {σ : A →ₐ[ℝ] V →L[ℝ] V} {U U₁ U₂ : Ideal A} {φ χ₁ χ₂ : A}

/-- The equation `N` of a level is, where the functions of `U` live, the equation `E` of the neck
at the coordinate `c` of the level plus the increment read there, for increments in `O` read into
`D`. -/
def IsLevelEquation (e : End ρ U X) (f : End σ U Z) (E : W → V) (D : Set W) (O : Set X)
    (N : X → Z) (c : W) : Prop :=
  ∀ a ∈ U, ∀ x ∈ O, c + e.out x ∈ D → σ a (f.out (N x)) = σ a (E (c + e.out x))

/-- An equation of the neck that is local on `D`. -/
def IsLocalEquation (ρ : A →ₐ[ℝ] W →L[ℝ] W) (σ : A →ₐ[ℝ] V →L[ℝ] V) (E : W → V) (D : Set W) :
    Prop :=
  ∀ a, ∀ w ∈ D, ∀ w' ∈ D, ρ a w = ρ a w' → σ a (E w) = σ a (E w')

variable (χ₁ χ₂) in
/-- The pregluing of levels with end coordinates `c₁`, `c₂`: each is cut off before the
overlap. -/
def pregluing (e₁ : End ρ U₁ X₁) (e₂ : End ρ U₂ X₂) (c₁ c₂ : W) : X₁ × X₂ :=
  (-e₁.inn (ρ χ₂ c₁), -e₂.inn (ρ χ₁ c₂))

omit [Algebra ℝ A] in
/-- The weights of both levels are positive only where both cut-offs are one. -/
theorem IsSplit.overlap (h : IsSplit U₁ U₂ φ χ₁ χ₂) :
    φ * (1 - φ) ∈ U₁ ∧ φ * (1 - φ) ∈ U₂ ∧ φ * (1 - φ) * χ₁ = φ * (1 - φ) ∧
      φ * (1 - φ) * χ₂ = φ * (1 - φ) :=
  ⟨U₁.mul_mem_left _ h.compl_mem, U₂.mul_mem_right _ h.mem,
    by linear_combination (1 - φ) * h.left_mul, by linear_combination φ * h.right_mul⟩

variable (e₁ : End ρ U₁ X₁) (e₂ : End ρ U₂ X₂) (f₁ : End σ U₁ Z₁) (f₂ : End σ U₂ Z₂)

/-- On the overlap the first level at the pregluing plus a glued increment reads the increment. -/
theorem cut_fst_pregluing (h : IsSplit U₁ U₂ φ χ₁ χ₂) (c₁ c₂ : W) (x : X₁ × X₂) :
    ρ (φ * (1 - φ)) (c₁ + e₁.out ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).1 + x.1)) =
      ρ (φ * (1 - φ)) (e₁.out x.1) := by
  obtain ⟨h₁, -, -, h₂⟩ := h.overlap
  rw [pregluing, map_add, map_add, map_add, map_neg, map_neg, e₁.cut_out_inn _ h₁ _ h.right_mem,
    h₂]
  abel

/-- On the overlap both levels at the pregluing plus a glued increment read one section. -/
theorem cut_overlap_eq (h : IsSplit U₁ U₂ φ χ₁ χ₂) {g : X₁ × X₂}
    (hg : g ∈ gluedSpace φ χ₁ χ₂ e₁ e₂) (c₁ c₂ : W) :
    ρ (φ * (1 - φ)) (c₁ + e₁.out ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).1 + g.1)) =
      ρ (φ * (1 - φ)) (c₂ + e₂.out ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).2 + g.2)) := by
  obtain ⟨-, -, k₁, k₂⟩ := h.overlap
  have hswap := cut_fst_pregluing e₂ e₁ h.symm c₂ c₁ g.swap
  rw [show (1 - φ) * (1 - (1 - φ)) = φ * (1 - φ) by ring] at hswap
  refine (cut_fst_pregluing e₁ e₂ h c₁ c₂ g).trans (Eq.trans ?_ hswap.symm)
  have := cut_out_fst_eq e₁ e₂ h hg (φ * (1 - φ))
  rwa [k₂, k₁] at this

/-- **Agreement.**  At the pregluing plus an increment of the glued surface the two level
equations agree where both weights are positive. -/
theorem agree_of_local (h : IsSplit U₁ U₂ φ χ₁ χ₂) {E : W → V} {D : Set W} {N₁ : X₁ → Z₁}
    {N₂ : X₂ → Z₂} {O₁ : Set X₁} {O₂ : Set X₂} {c₁ c₂ : W}
    (hE : IsLocalEquation ρ σ E D)
    (hN₁ : IsLevelEquation e₁ f₁ E D O₁ N₁ c₁) (hN₂ : IsLevelEquation e₂ f₂ E D O₂ N₂ c₂)
    {g : X₁ × X₂} (hg : g ∈ gluedSpace φ χ₁ χ₂ e₁ e₂)
    (hO₁ : (pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).1 + g.1 ∈ O₁)
    (hO₂ : (pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).2 + g.2 ∈ O₂)
    (hD₁ : c₁ + e₁.out ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).1 + g.1) ∈ D)
    (hD₂ : c₂ + e₂.out ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).2 + g.2) ∈ D) :
    σ (φ * (1 - φ)) (f₁.out (N₁ ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).1 + g.1))) =
      σ (φ * (1 - φ)) (f₂.out (N₂ ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).2 + g.2))) := by
  obtain ⟨h₁, h₂, -, -⟩ := h.overlap
  rw [hN₁ _ h₁ _ hO₁ hD₁, hN₂ _ h₂ _ hO₂ hD₂]
  exact hE _ _ hD₁ _ hD₂ (cut_overlap_eq e₁ e₂ h hg c₁ c₂)

/-- **Zeros of the glued equation.**  At the pregluing plus an increment of the glued surface,
the glued equation holds exactly when each level equation holds where its weight is positive. -/
theorem glue_apply_eq_zero_iff (h : IsSplit U₁ U₂ φ χ₁ χ₂) {E : W → V} {D : Set W}
    {N₁ : X₁ → Z₁} {N₂ : X₂ → Z₂} {O₁ : Set X₁} {O₂ : Set X₂} {c₁ c₂ : W}
    (hE : IsLocalEquation ρ σ E D)
    (hN₁ : IsLevelEquation e₁ f₁ E D O₁ N₁ c₁) (hN₂ : IsLevelEquation e₂ f₂ E D O₂ N₂ c₂)
    {g : X₁ × X₂} (hg : g ∈ gluedSpace φ χ₁ χ₂ e₁ e₂)
    (hO₁ : (pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).1 + g.1 ∈ O₁)
    (hO₂ : (pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).2 + g.2 ∈ O₂)
    (hD₁ : c₁ + e₁.out ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).1 + g.1) ∈ D)
    (hD₂ : c₂ + e₂.out ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).2 + g.2) ∈ D) :
    glue φ χ₁ χ₂ f₁ f₂ (Prod.map N₁ N₂ (pregluing χ₁ χ₂ e₁ e₂ c₁ c₂ + g)) = 0 ↔
      f₁.mul φ (N₁ ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).1 + g.1)) = 0 ∧
        f₂.mul (1 - φ) (N₂ ((pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).2 + g.2)) = 0 :=
  glue_eq_zero_iff f₁ f₂ h (agree_of_local e₁ e₂ f₁ f₂ h hE hN₁ hN₂ hg hO₁ hO₂ hD₁ hD₂)

/-- Moving an end keeps the level equation, for an equation of the neck that commutes with the
translations. -/
theorem IsLevelEquation.moved {e : End ρ U X} {f : End σ U Z} {E : W → V} {D : Set W} {O : Set X}
    {N : X → Z} {c : W} (hN : IsLevelEquation e f E D O N c) {U' : Ideal A} {θ : A →ₐ[ℝ] A}
    {S : W ≃ₗᵢ[ℝ] W}
    {Sv : V ≃ₗᵢ[ℝ] V} {hS : ∀ a w, ρ a (S w) = S (ρ (θ a) w)}
    {hSv : ∀ a v, σ a (Sv v) = Sv (σ (θ a) v)} {hU : ∀ a ∈ U', θ a ∈ U}
    (hE : ∀ w ∈ D, S w ∈ D ∧ E (S w) = Sv (E w)) (hD : ∀ w, S w ∈ D → w ∈ D) :
    IsLevelEquation (e.moved θ S hS hU) (f.moved θ Sv hSv hU) E D O N (S c) := by
  intro a ha x hxO hx
  simp only [End.moved, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hx ⊢
  rw [← map_add] at hx ⊢
  rw [(hE _ (hD _ hx)).2, hSv, hSv, hN _ (hU a ha) x hxO (hD _ hx)]

end BorderedFloer.Strips.Gluing
