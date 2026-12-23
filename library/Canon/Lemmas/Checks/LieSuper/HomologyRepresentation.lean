/-
Representations of Lie superalgebras on the homology of a complex.
-/
import Canon.Lemmas.Checks.EndSuperalgebra

/-!
# The action on homology

An odd endomorphism `D` of a super vector space has a homology, which is again a super vector
space.  The operators of a representation that supercommute with `D` descend to it, and the
descended operators form a representation.
-/

noncomputable section

open LieSuperalgebraB Submodule Checks.EndSuperalgebra

namespace Checks.SuperHomology

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {P : ZMod 2 → Submodule R V}

/-- The homology of a differential: its kernel modulo the elements of its range. -/
abbrev Homology (D : Module.End R V) : Type _ :=
  LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype

/-- The classes of the cycles of one degree. -/
def homologyPart (P : ZMod 2 → Submodule R V) (D : Module.End R V) (a : ZMod 2) :
    Submodule R (Homology D) :=
  ((P a).comap (LinearMap.ker D).subtype).map (mkQ _)

/-- The homology of an odd differential is a super vector space. -/
theorem isCompl_homologyPart (h : IsCompl (P 0) (P 1)) {D : Module.End R V}
    (hD : D ∈ endPart P 1) : IsCompl (homologyPart P D 0) (homologyPart P D 1) := by
  have key : ∀ v ∈ P 0, ∀ w ∈ P 1, v + w = 0 → v = 0 := fun v hv w hw hvw =>
    disjoint_def.mp h.disjoint v hv (eq_neg_of_add_eq_zero_left hvw ▸ neg_mem hw)
  refine IsCompl.of_eq (eq_bot_iff.mpr ?_) (eq_top_iff.mpr ?_)
  · rintro _ ⟨⟨v, hv, rfl⟩, w, hw, hvw⟩
    obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).mp hvw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (h.sup_eq_top ▸ mem_top : u ∈ P 0 ⊔ P 1)
    rw [map_add, subtype_apply, AddSubgroupClass.coe_sub] at hu
    have h₀ := key (v + D b) (add_mem hv (hD 1 b hb)) (D a - w) (sub_mem (hD 0 a ha) hw) (by
      rw [← sub_eq_zero.mpr hu]
      abel)
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨-b, ?_⟩
    rw [map_neg, subtype_apply, eq_neg_of_add_eq_zero_left h₀]
  · rintro ⟨v, hv⟩ -
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (h.sup_eq_top ▸ mem_top : v ∈ P 0 ⊔ P 1)
    have h₀ : D b + D a = 0 := by rw [add_comm, ← map_add, hv]
    have h₁ := key _ (hD 1 b hb) _ (hD 0 a ha) h₀
    rw [h₁, zero_add] at h₀
    exact mem_sup.mpr ⟨_, ⟨⟨a, h₀⟩, ha, rfl⟩, _, ⟨⟨b, h₁⟩, hb, rfl⟩, rfl⟩

variable {L : Type*} [AddCommGroup L] [Module R L]

/-- A representation whose operators supercommute with the differential acts on the homology. -/
theorem exists_isModuleRepresentation_homology {G : LieSuperalgebraB R L}
    {ρ : L →ₗ[R] Module.End R V} (hρ : G.IsModuleRepresentation P ρ) {D : Module.End R V}
    (hD : D ∈ endPart P 1) (hDρ : ∀ x, (endSuperalgebra hρ.1).bracket D (ρ x) = 0) :
    ∃ σ : L →ₗ[R] Module.End R (Homology D),
      (∀ x v, ∃ h : ρ x v.1 ∈ LinearMap.ker D, σ x (mkQ _ v) = mkQ _ ⟨ρ x v.1, h⟩) ∧
        G.IsModuleRepresentation (homologyPart P D) σ := by
  have h₀ := ((isModuleRepresentation_iff_hom hρ.1 G ρ).mp hρ).1
  have h₁ : ∀ i, ∀ x ∈ G.part i, ∀ v, D (ρ x v) = (-1 : R) ^ i.val • ρ x (D v) := by
    intro i x hx v
    have h := (superCommutator_of_mem hρ.1 1 i D (ρ x) hD (h₀ i x hx)).symm.trans (hDρ x)
    rw [ZMod.val_one, one_mul] at h
    exact congrArg (fun f => f v) (sub_eq_zero.mp h)
  have h₂ : ∀ x, ∀ v ∈ LinearMap.ker D, ρ x v ∈ LinearMap.ker D := by
    intro x v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (G.isCompl.sup_eq_top ▸ mem_top : x ∈ _)
    rw [LinearMap.mem_ker] at hv ⊢
    rw [map_add, LinearMap.add_apply, map_add, h₁ 0 a ha, h₁ 1 b hb, hv, map_zero, map_zero,
      smul_zero, smul_zero, add_zero]
  have h₃ : ∀ x, ∀ v ∈ LinearMap.range D, ρ x v ∈ LinearMap.range D := by
    rintro x _ ⟨v, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp (G.isCompl.sup_eq_top ▸ mem_top : x ∈ _)
    refine ⟨ρ a v - ρ b v, ?_⟩
    rw [map_sub, h₁ 0 a ha, h₁ 1 b hb, map_add, LinearMap.add_apply, ZMod.val_zero, ZMod.val_one]
    simp
  let r : L →ₗ[R] Module.End R (LinearMap.ker D) :=
    { toFun := fun x => (ρ x).restrict (h₂ x)
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  let σ : L →ₗ[R] Module.End R (Homology D) :=
    (mapQLinear _ _).comp (r.codRestrict (compatibleMaps _ _) fun x v hv => h₃ x _ hv)
  refine ⟨σ, fun x v => ⟨h₂ x v.1 v.2, rfl⟩, isCompl_homologyPart hρ.1 hD, ?_, ?_⟩
  · rintro i a x hx _ ⟨v, hv, rfl⟩
    exact ⟨_, h₀ i x hx a v hv, rfl⟩
  · intro i j x y hx hy
    refine LinearMap.ext ?_
    rintro ⟨v⟩
    exact congrArg (mkQ _) (Subtype.ext (congrArg (fun f => f v.1) (hρ.2.2 i j x y hx hy)))

end Checks.SuperHomology

end
