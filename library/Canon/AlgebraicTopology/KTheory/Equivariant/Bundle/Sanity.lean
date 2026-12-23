import Canon.AlgebraicTopology.KTheory.Equivariant.Bundle
import Mathlib.Analysis.Complex.Circle

noncomputable section

open CategoryTheory Limits

variable {G : Type} [Group G] [TopologicalSpace G]

/-- `[V ⊕ W] = [V] + [W]` in `R(G)`. -/
theorem RepresentationRing.mk_biprod (V W : ContinuousFDRep G) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of (V ⊞ W)) : RepresentationRing G) =
      QuotientAddGroup.mk (.of V) + QuotientAddGroup.mk (.of W) := by
  have hm : FreeAbelianGroup.of (V ⊞ W) - .of V - .of W ∈ AddSubgroup.closure {a |
      ∃ V V₁ V₂ : ContinuousFDRep G, Nonempty (V ≅ V₁ ⊞ V₂) ∧ a = .of V - .of V₁ - .of V₂} :=
    AddSubgroup.subset_closure ⟨V ⊞ W, V, W, ⟨Iso.refl _⟩, rfl⟩
  have h2 := (QuotientAddGroup.eq_zero_iff _).2 hm
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h2
  exact h2

namespace RepresentationRing

open MonoidalCategory

variable (G) in
/-- The zero representation `ℂ⁰`. -/
def zeroRep : ContinuousFDRep G :=
  ⟨FDRep.of (Representation.trivial ℂ G (Fin 0 → ℂ)),
    fun v φ => (continuous_const : Continuous fun _ : G => φ v)⟩

theorem isZero_zeroRep : IsZero (zeroRep G) :=
  (IsZero.iff_id_eq_zero _).2 (by ext v; exact Subsingleton.elim (α := Fin 0 → ℂ) _ _)

/-- A split `V ≅ W ⊕ W'` gives `[V] = [W] + [W']`. -/
theorem mk_eq_add_of_iso {V W W' : ContinuousFDRep G} (e : V ≅ W ⊞ W') :
    (QuotientAddGroup.mk (FreeAbelianGroup.of V) : RepresentationRing G) =
      QuotientAddGroup.mk (.of W) + QuotientAddGroup.mk (.of W') := by
  have hm : FreeAbelianGroup.of V - .of W - .of W' ∈ AddSubgroup.closure {a |
      ∃ V V₁ V₂ : ContinuousFDRep G, Nonempty (V ≅ V₁ ⊞ V₂) ∧ a = .of V - .of V₁ - .of V₂} :=
    AddSubgroup.subset_closure ⟨V, W, W', ⟨e⟩, rfl⟩
  have h2 := (QuotientAddGroup.eq_zero_iff _).2 hm
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h2
  exact h2

/-- Isomorphic representations have the same class in `R(G)`. -/
theorem mk_eq_of_iso {V W : ContinuousFDRep G} (e : V ≅ W) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of V) : RepresentationRing G) =
      QuotientAddGroup.mk (.of W) := by
  have h0 := mk_eq_add_of_iso (isoBiprodZero (X := zeroRep G) isZero_zeroRep)
  rw [left_eq_add] at h0
  rw [mk_eq_add_of_iso (e ≪≫ isoBiprodZero isZero_zeroRep), h0, add_zero]

/-- `[V]·[W] = [V ⊗ W]`. -/
theorem mul_mk (V W : ContinuousFDRep G) :
    mul (QuotientAddGroup.mk (FreeAbelianGroup.of V) : RepresentationRing G)
      (QuotientAddGroup.mk (.of W)) = QuotientAddGroup.mk (.of (V ⊗ W)) := by
  simp only [mul, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of, mulLeft]

/-- The trivial representation `𝟙` is a unit: `[V]·[𝟙] = [V]`. -/
theorem mul_mk_unit (V : ContinuousFDRep G) :
    mul (QuotientAddGroup.mk (FreeAbelianGroup.of V) : RepresentationRing G)
      (QuotientAddGroup.mk (.of (𝟙_ (ContinuousFDRep G)))) = QuotientAddGroup.mk (.of V) := by
  rw [mul_mk, mk_eq_of_iso (ρ_ V)]

/-- Agreement: the product of the ring `R(G)` is `RepresentationRing.mul`, `[V]·[W] = [V ⊗ W]`. -/
theorem mk_mul_mk (V W : ContinuousFDRep G) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of V) : RepresentationRing G) *
      QuotientAddGroup.mk (.of W) = QuotientAddGroup.mk (.of (V ⊗ W)) :=
  mul_mk V W

/-- The unit of the ring `R(G)` is the class of the trivial one-dimensional representation. -/
theorem one_eq_mk_unit :
    (1 : RepresentationRing G) =
      QuotientAddGroup.mk (FreeAbelianGroup.of (𝟙_ (ContinuousFDRep G))) :=
  rfl

/-- Commutativity of the ring `R(G)` on classes: `[V ⊗ W] = [W ⊗ V]`. -/
theorem mk_tensor_comm (V W : ContinuousFDRep G) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of (V ⊗ W)) : RepresentationRing G) =
      QuotientAddGroup.mk (.of (W ⊗ V)) := by
  rw [← mk_mul_mk, mul_comm, mk_mul_mk]

end RepresentationRing

namespace RepresentationRing

/-- Degenerate case: the zero representation `ℂ⁰` has class `0` in `R(G)`. -/
theorem mk_zeroRep :
    (QuotientAddGroup.mk (FreeAbelianGroup.of (zeroRep G)) : RepresentationRing G) = 0 := by
  have h0 := mk_eq_add_of_iso (isoBiprodZero (X := zeroRep G) isZero_zeroRep)
  rwa [left_eq_add] at h0

end RepresentationRing

namespace InducedSpace

variable (K : Subgroup G) (Z : Type) [MulAction K Z]

omit [TopologicalSpace G] in
/-- Every point of `G ×_H Z` is `g · [1, z]`. -/
theorem exists_smul_incl (p : InducedSpace G K Z) : ∃ (g : G) (z : Z), p = g • incl K Z z :=
  Quot.ind (β := fun p => ∃ (g : G) (z : Z), p = g • incl K Z z)
    (fun q => ⟨q.1, q.2, congrArg (Quot.mk _) (Prod.ext (mul_one q.1).symm rfl)⟩) p

omit [TopologicalSpace G] in
/-- In `G ×_H Z`, `[h, z] = [1, h z]`: `h · incl z = incl (h z)`. -/
theorem incl_smul (k : K) (z : Z) : (k : G) • incl K Z z = incl K Z (k • z) := by
  show Quot.mk _ ((k : G) * 1, z) = Quot.mk _ (1, k • z)
  exact Quot.sound ⟨k, Prod.ext (by simp only [mul_one, mul_inv_cancel]) rfl⟩

end InducedSpace

omit [TopologicalSpace G] in
/-- Degenerate case: `G ×_K ∅ = ∅`. -/
theorem InducedSpace.isEmpty_of_isEmpty (K : Subgroup G) (Z : Type) [MulAction K Z]
    [IsEmpty Z] : IsEmpty (InducedSpace G K Z) :=
  ⟨fun p => Quot.ind (β := fun _ => False) (fun q => isEmptyElim q.2) p⟩

namespace BasedGSpace

/-- The complex plane, based at `0`, with the unit circle acting by rotation. -/
def rotationPlane : BasedGSpace Circle where
  carrier := ℂ
  base := 0
  smul_base := smul_zero

/-- The basepoint of `rotationPlane` is its only fixed point. -/
theorem rotationPlane_smul_eq_self_iff : ∀ z : rotationPlane.carrier,
    (∀ g : Circle, g • z = z) ↔ z = rotationPlane.base := fun (z : ℂ) =>
  ⟨fun h => self_eq_neg.1 ((neg_one_mul z).symm.trans (h (-1))).symm,
    fun h g => h ▸ rotationPlane.smul_base g⟩

/-- A connected group fixes every point of a based `G`-space whose topology is discrete. -/
theorem smul_eq_self_of_discreteTopology [PreconnectedSpace G] (X : BasedGSpace G)
    [DiscreteTopology X.carrier] (g : G) (x : X.carrier) : g • x = x :=
  (PreconnectedSpace.constant ‹_› (continuous_id.smul continuous_const) (x := g) (y := 1)).trans
    (one_smul G x)

/-- A based `G`-space on which `G` acts transitively is a point. -/
theorem subsingleton_of_isPretransitive (X : BasedGSpace G) [MulAction.IsPretransitive G X.carrier] :
    Subsingleton X.carrier :=
  subsingleton_of_forall_eq X.base fun x =>
    (MulAction.exists_smul_eq G X.base x).elim fun g hg => hg.symm.trans (X.smul_base g)

end BasedGSpace

end
