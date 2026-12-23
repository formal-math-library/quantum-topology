import Canon.AlgebraicGeometry.Perverse.WeilGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open FiniteField

namespace MonoidHom

variable (K : Type*) [Field K] [Fintype K] (Ω : Type*) [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- For `X₀ = Spec F_q`, the arithmetic Frobenius lies in the Weil group `W(F̄/F_q)`. -/
theorem frobenius_mem_weilGroup_id :
    frobeniusAlgEquivOfAlgebraic K Ω ∈ (MonoidHom.id Gal(Ω/K)).weilGroup :=
  ⟨Multiplicative.ofAdd (-1), by simp [geomFrobenius]⟩

/-- If the projection to `Gal(F̄/F_q)` is trivial, the Weil group is the whole group. -/
theorem weilGroup_one {G : Type*} [Group G] : (1 : G →* Gal(Ω/K)).weilGroup = ⊤ :=
  eq_top_iff.mpr fun _ _ => ⟨1, by simp⟩

variable {K Ω} in
/-- The preimage description: `σ ∈ W(X₀, x)` iff `ρ σ = Fⁿ` for some `n : ℤ`. -/
theorem mem_weilGroup_iff {G : Type*} [Group G] (ρ : G →* Gal(Ω/K)) (σ : G) :
    σ ∈ ρ.weilGroup ↔ ∃ n : ℤ, ρ σ = geomFrobenius K Ω ^ n := by
  unfold MonoidHom.weilGroup
  simp [eq_comm]

/-- For `X₀ = Spec F_q` (`ρ = id`), the Weil group is `W(F̄/F_q) = ⟨F⟩`. -/
theorem weilGroup_id :
    (MonoidHom.id Gal(Ω/K)).weilGroup = Subgroup.zpowers (geomFrobenius K Ω) := by
  ext σ
  rw [Subgroup.mem_zpowers_iff]
  unfold MonoidHom.weilGroup
  simp [eq_comm]

variable [IsAlgClosed Ω]

/-- The square of (1.1.13.1) commutes: `ρ σ = F ^ deg σ` for `σ` in the Weil group. -/
theorem weilDegree_spec {G : Type*} [Group G] (ρ : G →* Gal(Ω/K))
    (σ : (zpowersHom Gal(Ω/K) (geomFrobenius K Ω)).range.comap ρ) :
    ρ σ = geomFrobenius K Ω ^ Multiplicative.toAdd (ρ.weilDegree σ) := by
  have key : ∀ (f : Multiplicative ℤ →* Gal(Ω/K)) (hf : Function.Injective f) (y : f.range),
      (y : Gal(Ω/K)) = f ((MonoidHom.ofInjective hf).symm y) := fun f hf y => by
    rw [← MonoidHom.ofInjective_apply hf, MulEquiv.apply_symm_apply]
  simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← zpowersHom_apply]
  exact key _ _ (ρ.subgroupComap _ σ)

/-- Deligne's normalisation: the geometric Frobenius has degree `1`. -/
theorem weilDegree_geomFrobenius :
    (MonoidHom.id Gal(Ω/K)).weilDegree ⟨geomFrobenius K Ω, ⟨Multiplicative.ofAdd 1, by simp⟩⟩ =
      Multiplicative.ofAdd 1 := by
  simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_eq]
  apply Subtype.ext
  change geomFrobenius K Ω = zpowersHom Gal(Ω/K) (geomFrobenius K Ω) (Multiplicative.ofAdd 1)
  simp

/-- The arithmetic Frobenius `x ↦ x^q` has degree `-1`. -/
theorem weilDegree_frobenius :
    (MonoidHom.id Gal(Ω/K)).weilDegree ⟨frobeniusAlgEquivOfAlgebraic K Ω,
      frobenius_mem_weilGroup_id K Ω⟩ = Multiplicative.ofAdd (-1) := by
  simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_eq]
  apply Subtype.ext
  change frobeniusAlgEquivOfAlgebraic K Ω =
    zpowersHom Gal(Ω/K) (geomFrobenius K Ω) (Multiplicative.ofAdd (-1))
  simp [geomFrobenius]

/-- If the projection to `Gal(F̄/F_q)` is trivial, every (Weil) element has degree `0`. -/
theorem weilDegree_one {G : Type*} [Group G] : (1 : G →* Gal(Ω/K)).weilDegree = 1 := by
  refine MonoidHom.ext fun σ => ?_
  simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.one_apply, MulEquiv.symm_apply_eq, map_one]
  exact Subtype.ext rfl

/-- For `K = F₂` and `Ω = F̄₂`, the arithmetic Frobenius `x ↦ x²` lies in `W(F̄₂/F₂)`. Catches a
Weil group that is the kernel of `ρ` (the geometric `π₁(X, x)`) or trivial: `x ↦ x²` is not the
identity of the infinite field `F̄₂`. Catalogue: rt-def-weil-group-4. -/
theorem frobenius_mem_weilGroup_id_zmod_two :
    frobeniusAlgEquivOfAlgebraic (ZMod 2) (AlgebraicClosure (ZMod 2)) ∈
      (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilGroup :=
  frobenius_mem_weilGroup_id _ _

/-- For `K = F₂` and `Ω = F̄₂`, `W(F̄₂/F₂) = ⟨F⟩`. Catches a Weil group that is all of `π₁(X₀, x)`:
`⟨F⟩` is countable, while the compact Hausdorff group `Gal(F̄₂/F₂)` is infinite.
Catalogue: rt-def-weil-group-4. -/
theorem weilGroup_id_zmod_two :
    (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilGroup =
      Subgroup.zpowers (geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2))) :=
  weilGroup_id _ _

/-- On `F̄₂` the geometric Frobenius is not the arithmetic Frobenius `x ↦ x²` (they have degrees `1`
and `-1`). Catches the arithmetic Frobenius taken as `F` (the sign of the degree flipped).
Catalogue: rt-def-weil-group-4. -/
theorem geomFrobenius_ne_frobenius_zmod_two :
    geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) ≠
      frobeniusAlgEquivOfAlgebraic (ZMod 2) (AlgebraicClosure (ZMod 2)) := by
  have hF : geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) ∈
      (zpowersHom _ (geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)))).range.comap
        (MonoidHom.id _) := ⟨Multiplicative.ofAdd 1, by simp⟩
  intro h
  have key := congrArg (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilDegree
    (Subtype.ext h : (⟨_, hF⟩ : (zpowersHom _ _).range.comap _) =
      ⟨_, frobenius_mem_weilGroup_id _ _⟩)
  rw [weilDegree_geomFrobenius, weilDegree_frobenius] at key
  exact absurd (Multiplicative.ofAdd.injective key) (by decide)

/-- On `F̄₂` the geometric Frobenius has degree `1`, whatever the membership proof. Catches a
trivial degree (every Weil element of degree `0`) and the degree with the opposite sign.
Catalogue: rt-not-degree-map. -/
theorem weilDegree_geomFrobenius_zmod_two
    (h : geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) ∈
      (zpowersHom Gal(AlgebraicClosure (ZMod 2)/ZMod 2)
        (geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)))).range.comap
          (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2))) :
    (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilDegree
      ⟨geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)), h⟩ = Multiplicative.ofAdd 1 :=
  weilDegree_geomFrobenius _ _

end MonoidHom
