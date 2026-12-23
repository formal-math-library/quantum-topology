/-
Representations of Lie superalgebras as homomorphisms to the endomorphisms of a super space.
-/
import Canon.LieSuper.ExteriorCurrent
import Canon.Lemmas.LieSuper.SuperBracket
import Mathlib.LinearAlgebra.Projection

/-!
# The Lie superalgebra of endomorphisms

The endomorphisms of a module that is the direct sum of an even and an odd part form a Lie
superalgebra with the bracket `f g - (-1)^(i j) g f`.  A representation on the module is the same
as a homomorphism of Lie superalgebras to it, and its identity is the representation that the
module always has.

## Main results

* `Checks.EndSuperalgebra.endSuperalgebra`: the Lie superalgebra of endomorphisms.
* `Checks.EndSuperalgebra.isModuleRepresentation_iff_hom`: representations as homomorphisms.
* `Checks.EndSuperalgebra.isModuleRepresentation_id`: the endomorphisms act on the module.
-/

noncomputable section

namespace Checks.EndSuperalgebra

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
  {P : ZMod 2 → Submodule R V}

/-- The endomorphisms of parity `i`: those that change the parity by `i`. -/
def endPart (P : ZMod 2 → Submodule R V) (i : ZMod 2) : Submodule R (Module.End R V) where
  carrier := {f | ∀ a, ∀ v ∈ P a, f v ∈ P (a + i)}
  zero_mem' _ _ _ := zero_mem _
  add_mem' hf hg a v hv := add_mem (hf a v hv) (hg a v hv)
  smul_mem' r _ hf a v hv := Submodule.smul_mem _ r (hf a v hv)

/-- The projection to the even part. -/
def evenProj (h : IsCompl (P 0) (P 1)) : Module.End R V :=
  (P 0).subtype ∘ₗ (P 0).projectionOnto (P 1) h

/-- The projection fixes the even vectors. -/
theorem evenProj_even (h : IsCompl (P 0) (P 1)) {v : V} (hv : v ∈ P 0) : evenProj h v = v :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨v, hv⟩)

/-- The projection kills the odd vectors. -/
theorem evenProj_odd (h : IsCompl (P 0) (P 1)) {v : V} (hv : v ∈ P 1) : evenProj h v = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right h ⟨v, hv⟩)

/-- Two endomorphisms that agree on the even and on the odd part are equal. -/
theorem end_ext (h : IsCompl (P 0) (P 1)) {f g : Module.End R V}
    (hfg : ∀ a, ∀ v ∈ P a, f v = g v) : f = g := by
  ext v
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top : v ∈ P 0 ⊔ P 1)
  rw [map_add, map_add, hfg 0 x hx, hfg 1 y hy]

/-- The odd part of an endomorphism. -/
def oddPart (h : IsCompl (P 0) (P 1)) : Module.End R V →ₗ[R] Module.End R V :=
  LinearMap.mulLeft R (evenProj h) ∘ₗ LinearMap.mulRight R (1 - evenProj h) +
    LinearMap.mulLeft R (1 - evenProj h) ∘ₗ LinearMap.mulRight R (evenProj h)

/-- The odd part of an endomorphism at a vector. -/
theorem oddPart_apply (h : IsCompl (P 0) (P 1)) (f : Module.End R V) (v : V) :
    oddPart h f v = evenProj h (f (v - evenProj h v)) +
      (f (evenProj h v) - evenProj h (f (evenProj h v))) :=
  rfl

/-- The odd part of an even endomorphism is zero, and an odd endomorphism is its own odd part. -/
theorem oddPart_of_mem (h : IsCompl (P 0) (P 1)) {i : ZMod 2} {f : Module.End R V}
    (hf : f ∈ endPart P i) : oddPart h f = i.val • f := by
  refine end_ext h fun a v hv => ?_
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hfv := hf a v hv
  rw [oddPart_apply]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one a with rfl | rfl
  · rw [evenProj_even h hv, evenProj_even h hfv]
    simp
  · rw [evenProj_odd h hv, sub_zero, evenProj_odd h hfv]
    simp
  · rw [evenProj_even h hv, evenProj_odd h hfv]
    simp [ZMod.val_one]
  · rw [h11] at hfv
    rw [evenProj_odd h hv, sub_zero, evenProj_even h hfv]
    simp [ZMod.val_one]

/-- The endomorphisms are the direct sum of the even and the odd ones. -/
theorem isCompl_endPart (h : IsCompl (P 0) (P 1)) : IsCompl (endPart P 0) (endPart P 1) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hp : ∀ v, evenProj h v ∈ P 0 := fun v => Subtype.property _
  have hq : ∀ v, v - evenProj h v ∈ P 1 := fun v => by
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top : v ∈ P 0 ⊔ P 1)
    rwa [map_add, evenProj_even h hx, evenProj_odd h hy, add_zero, add_sub_cancel_left]
  refine IsCompl.of_eq ((Submodule.eq_bot_iff _).2 fun f hf => ?_) (eq_top_iff.2 fun f _ => ?_)
  · have h0 := oddPart_of_mem h hf.1
    rw [oddPart_of_mem h hf.2] at h0
    simpa [ZMod.val_one] using h0
  · refine Submodule.mem_sup.2 ⟨f - oddPart h f, fun a v hv => ?_, oddPart h f, fun a v hv => ?_,
      sub_add_cancel _ _⟩
    · rw [LinearMap.sub_apply, oddPart_apply, add_zero]
      rcases ZMod.two_eq_zero_or_one a with rfl | rfl
      · rw [evenProj_even h hv, sub_self, map_zero, map_zero, zero_add, sub_sub_cancel]
        exact hp _
      · rw [evenProj_odd h hv, map_zero, map_zero, sub_zero, sub_zero, add_zero]
        exact hq _
    · rw [oddPart_apply]
      rcases ZMod.two_eq_zero_or_one a with rfl | rfl
      · rw [evenProj_even h hv, sub_self, map_zero, map_zero, zero_add, zero_add]
        exact hq _
      · rw [evenProj_odd h hv, map_zero, map_zero, sub_zero, sub_zero, add_zero, h11]
        exact hp _

/-- The supercommutator of endomorphisms. -/
def superCommutator (h : IsCompl (P 0) (P 1)) :
    Module.End R V →ₗ[R] Module.End R V →ₗ[R] Module.End R V :=
  LinearMap.mul R _ - (LinearMap.mul R _).flip +
    (2 : R) • (LinearMap.mul R _).flip.compl₁₂ (oddPart h) (oddPart h)

/-- The supercommutator of homogeneous endomorphisms is `f g - (-1) ^ (i j) g f`. -/
theorem superCommutator_of_mem (h : IsCompl (P 0) (P 1)) (i j : ZMod 2) (f g : Module.End R V)
    (hf : f ∈ endPart P i) (hg : g ∈ endPart P j) :
    superCommutator h f g = f * g - (-1 : R) ^ (i.val * j.val) • (g * f) := by
  simp only [superCommutator, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.mul_apply', LinearMap.flip_apply, LinearMap.compl₁₂_apply, oddPart_of_mem h hf,
    oddPart_of_mem h hg]
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    simp [ZMod.val_one, two_smul]

/-- The product of endomorphisms of parity `i` and `j` has parity `i + j`. -/
theorem mul_mem_endPart (i j : ZMod 2) (f g : Module.End R V) (hf : f ∈ endPart P i)
    (hg : g ∈ endPart P j) : f * g ∈ endPart P (i + j) := fun a v hv => by
  have := hf _ _ (hg a v hv)
  rwa [add_assoc, add_comm j i] at this

/-- **The Lie superalgebra of endomorphisms** of a super space, with the supercommutator. -/
def endSuperalgebra (h : IsCompl (P 0) (P 1)) : LieSuperalgebraB R (Module.End R V) where
  part := endPart P
  isCompl := isCompl_endPart h
  bracket := superCommutator h
  bracket_mem _ _ _ _ := superBracket_mem mul_mem_endPart (superCommutator_of_mem h)
  bracket_skew _ _ _ _ := superBracket_skew (superCommutator_of_mem h)
  jacobi _ _ _ _ _ _ := superBracket_jacobi mul_mem_endPart (superCommutator_of_mem h)

/-- **Representations are homomorphisms to the endomorphisms**: a linear map is a representation
exactly when it keeps the parity and takes brackets to supercommutators. -/
theorem isModuleRepresentation_iff_hom (h : IsCompl (P 0) (P 1)) (G : LieSuperalgebraB R L)
    (ρ : L →ₗ[R] Module.End R V) :
    G.IsModuleRepresentation P ρ ↔
      (∀ i, ∀ x ∈ G.part i, ρ x ∈ (endSuperalgebra h).part i) ∧
        ∀ x y, ρ (G.bracket x y) = (endSuperalgebra h).bracket (ρ x) (ρ y) := by
  constructor
  · rintro ⟨-, h1, h2⟩
    have h1' : ∀ i, ∀ x ∈ G.part i, ρ x ∈ endPart P i := fun i x hx a v hv => h1 i a x hx v hv
    refine ⟨h1', fun x y => ?_⟩
    have hom : ∀ i j, ∀ x ∈ G.part i, ∀ y ∈ G.part j,
        ρ (G.bracket x y) = superCommutator h (ρ x) (ρ y) := fun i j x hx y hy => by
      rw [h2 i j x y hx hy, superCommutator_of_mem h i j _ _ (h1' i x hx) (h1' j y hy)]
    have split : ∀ z : L, ∃ a ∈ G.part 0, ∃ b ∈ G.part 1, a + b = z := fun z =>
      Submodule.mem_sup.1 (G.isCompl.sup_eq_top ▸ Submodule.mem_top : z ∈ G.part 0 ⊔ G.part 1)
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := split x
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := split y
    change _ = superCommutator h (ρ (x₀ + x₁)) (ρ (y₀ + y₁))
    simp only [map_add, LinearMap.add_apply, hom 0 0 x₀ hx₀ y₀ hy₀, hom 0 1 x₀ hx₀ y₁ hy₁,
      hom 1 0 x₁ hx₁ y₀ hy₀, hom 1 1 x₁ hx₁ y₁ hy₁]
  · rintro ⟨h1, h2⟩
    refine ⟨h, fun i a x hx v hv => h1 i x hx a v hv, fun i j x y hx hy => ?_⟩
    rw [h2, ← superCommutator_of_mem h i j _ _ (h1 i x hx) (h1 j y hy)]
    rfl

/-- The endomorphisms of a super space act on it. -/
theorem isModuleRepresentation_id (h : IsCompl (P 0) (P 1)) :
    (endSuperalgebra h).IsModuleRepresentation P LinearMap.id :=
  (isModuleRepresentation_iff_hom h _ _).2 ⟨fun _ _ hx => hx, fun _ _ => rfl⟩

end Checks.EndSuperalgebra
