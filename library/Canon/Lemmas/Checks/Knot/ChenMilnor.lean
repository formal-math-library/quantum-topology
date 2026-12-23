import Canon.Lemmas.Knot.MilnorLinkGroup

/-!
# The Chen–Milnor presentation

The nilpotent quotients of the group of a link have a presentation whose generators are a meridian
of every component and whose relations say that the meridian commutes with the preferred longitude
of its component. Meilhan states this theorem of Chen and Milnor right after the choice of the
meridians and longitudes, and it rules out every other choice: without the second homology of the
complement, which the tubes of the peripheral system carry, there would be more relations.

Loops are multiplied as in the source, the left one first; this is the opposite of Mathlib's
fundamental group.
-/

open Metric MulOpposite

open scoped commutatorElement

namespace Checks.ChenMilnor

variable {m : ℕ} {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {x : ↥(⋃ j, Set.range (L j))ᶜ}
  {mer lon : Fin m → FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x}

/-- The meridian and the longitude of a component lie on one torus, so they commute. -/
theorem commute (h : Knot.IsPeripheralSystem L mer lon) (i : Fin m) :
    Commute (mer i) (lon i) := by
  obtain ⟨ν, hν, hd, θ, γ, -, -, -, hm, hl⟩ := h i
  rw [← hm, ← hl]
  refine Commute.map ?_ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)
  exact (FundamentalGroup.torus_commute (f := hν.isTube.linkTorus hd)
    (hν.isTube.linkTorus hd).continuous 1 1
    ((Knot.torusParallelLoop (1, 1)).map (hν.isTube.linkTorus hd).continuous)
    ((Knot.torusMeridianLoop (1, 1)).map (hν.isTube.linkTorus hd).continuous)
    (fun _ => rfl) (fun _ => rfl)).symm

/-- The group of the link, in which a product of loops runs along its left factor first. -/
abbrev LinkGroup (L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x : ↥(⋃ j, Set.range (L j))ᶜ) : Type :=
  (FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x)ᵐᵒᵖ

/-- The term `Γ_{n + 1}` of the lower central series of the group of the link. -/
noncomputable abbrev term (L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x : ↥(⋃ j, Set.range (L j))ᶜ) (n : ℕ) : Subgroup (LinkGroup L x) :=
  (⊤ : Subgroup (LinkGroup L x)).lowerCentralSeries n

/-- The homomorphism from the free group that takes the generators to the meridians. -/
noncomputable def meridianHom (mer : Fin m → FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x) :
    FreeGroup (Fin m) →* LinkGroup L x :=
  FreeGroup.lift fun i => op (mer i)

/-- The words `w` represent the longitudes modulo the term `Γ_{n + 1}`. -/
def IsLongitudeWords (mer lon : Fin m → FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x) (n : ℕ)
    (w : Fin m → FreeGroup (Fin m)) : Prop :=
  ∀ i, (meridianHom mer (w i) : LinkGroup L x ⧸ term L x n) = op (lon i)

/-- The homomorphism to the group of the link, through Mathlib's product of loops. -/
theorem meridianHom_eq (mer : Fin m → FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x) :
    meridianHom mer = (MulEquiv.inv' _).toMonoidHom.comp (FreeGroup.lift fun i => (mer i)⁻¹) := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  simp [meridianHom]

/-- The terms of the lower central series correspond under inversion. -/
theorem comap_term (n : ℕ) :
    (term L x n).comap (MulEquiv.inv' _).toMonoidHom =
      (⊤ : Subgroup (FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x)).lowerCentralSeries n := by
  have h := Subgroup.map_lowerCentralSeries
    (⊤ : Subgroup (FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x))
    (MulEquiv.inv' (FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x)).toMonoidHom n
  rw [Subgroup.map_top_of_surjective _ (MulEquiv.inv' _).surjective] at h
  exact (congrArg (Subgroup.comap (MulEquiv.inv' _).toMonoidHom) h.symm).trans
    (Subgroup.comap_map_eq_self_of_injective (MulEquiv.inv' _).injective _)

/-- Inversion as an isomorphism to the opposite group, on a quotient of inverses. -/
theorem inv'_inv_mul_inv {G : Type*} [Group G] (a b : G) :
    MulEquiv.inv' G (a⁻¹ * b⁻¹) = (MulEquiv.inv' G a)⁻¹ * op b := by
  rw [_root_.map_mul, _root_.map_inv]
  simp

/-- Every family of meridians of a peripheral system generates the nilpotent quotients. -/
theorem surjective_mk_meridianHom (h : Knot.IsPeripheralSystem L mer lon) (n : ℕ) :
    Function.Surjective ((QuotientGroup.mk' (term L x n)).comp (meridianHom mer)) := by
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨v, hv⟩ := FreeGroup.exists_mk_map_eq_mk_of_bijective h.bijective_abelianization n
    (unop g)⁻¹
  refine ⟨v, ?_⟩
  rw [meridianHom_eq]
  refine QuotientGroup.eq.2 ?_
  have h1 := QuotientGroup.eq.1 hv
  rw [← comap_term, Subgroup.mem_comap] at h1
  exact (congrArg (· ∈ term L x n) (inv'_inv_mul_inv (FreeGroup.lift (fun i => (mer i)⁻¹) v)
    (unop g))).mp h1

/-- The longitudes of a peripheral system are words in the meridians modulo every term. -/
theorem exists_isLongitudeWords (h : Knot.IsPeripheralSystem L mer lon) (n : ℕ) :
    ∃ w, IsLongitudeWords mer lon n w := by
  choose w hw using fun i => surjective_mk_meridianHom h n (op (lon i))
  exact ⟨w, hw⟩

/-- **The relations of Chen and Milnor**: a word in the meridians is trivial in the nilpotent
quotient exactly if it lies in the normal subgroup of the commutators of the meridians with their
longitudes and of the term of the free group. -/
theorem ker_eq (h : Knot.IsPeripheralSystem L mer lon) {n : ℕ} {w : Fin m → FreeGroup (Fin m)}
    (hw : IsLongitudeWords mer lon n w) :
    ((QuotientGroup.mk' (term L x n)).comp (meridianHom mer)).ker =
      FreeGroup.milnorRelations w n := by
  refine le_antisymm (fun v hv => ?_) (sup_le ?_ ?_)
  · refine FreeGroup.comap_lowerCentralSeries_le_milnorRelations h.bijective_abelianization
      h.hasTorusLifting (fun i => ?_) ?_
    · have h1 := QuotientGroup.eq.1 (hw i)
      rw [meridianHom_eq] at h1
      rw [← comap_term, Subgroup.mem_comap]
      exact (congrArg (· ∈ term L x n) (inv'_inv_mul_inv
        (FreeGroup.lift (fun i => (mer i)⁻¹) (w i)) (lon i))).mpr h1
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, meridianHom_eq] at hv
      rw [Subgroup.mem_comap, ← comap_term, Subgroup.mem_comap]
      exact hv
  · refine Subgroup.normalClosure_le_normal ?_
    rintro - ⟨i, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_commute]
    have h1 : ((QuotientGroup.mk' (term L x n)).comp (meridianHom mer)) (w i) =
        QuotientGroup.mk' (term L x n) (op (lon i)) := hw i
    have h2 : ((QuotientGroup.mk' (term L x n)).comp (meridianHom mer)) (FreeGroup.of i) =
        QuotientGroup.mk' (term L x n) (op (mer i)) := by
      rw [MonoidHom.comp_apply, meridianHom, FreeGroup.lift_apply_of]
    rw [h1, h2]
    exact (commute h i).op.map _
  · intro v hv
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have h1 := Subgroup.mem_map_of_mem (meridianHom mer) hv
    rw [Subgroup.map_lowerCentralSeries] at h1
    exact Subgroup.lowerCentralSeries_mono n le_top h1

/-- **The theorem of Chen and Milnor.** Let words in the meridians represent the longitudes of a
peripheral system modulo the term `Γ_k` of the lower central series. Then the quotient of the
group of the link by `Γ_k` is presented by the meridians, with the relations that every meridian
commutes with the word of its longitude and that all elements of `Γ_k` of the free group are
trivial. Here `k = n + 1`. -/
theorem exists_mulEquiv (h : Knot.IsPeripheralSystem L mer lon) {n : ℕ}
    {w : Fin m → FreeGroup (Fin m)} (hw : IsLongitudeWords mer lon n w) :
    ∃ e : FreeGroup (Fin m) ⧸ (Subgroup.normalClosure (Set.range fun i => ⁅FreeGroup.of i, w i⁆) ⊔
        (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries n) ≃* LinkGroup L x ⧸ term L x n,
      ∀ i, e (FreeGroup.of i) = op (mer i) := by
  refine ⟨(QuotientGroup.quotientMulEquivOfEq (ker_eq h hw).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (surjective_mk_meridianHom h n)), fun i => ?_⟩
  change QuotientGroup.mk (meridianHom mer (FreeGroup.of i)) = _
  rw [meridianHom, FreeGroup.lift_apply_of]

end Checks.ChenMilnor
