import Canon.Other.Proofs.Lemmas.StateSum.DouglasReutter
import Canon.Other.Proofs.Lemmas.StateSum.LocalMoves

/-!
# Frames of spaces of morphisms

A frame of `X ⟶ Y` is a finite family with a family of morphisms the other way such that every
morphism is expanded in the family with coefficients the traces against the second one. Unlike a
basis it may be padded with zeros to a prescribed size, so that all spaces of a state sum get the
same index type. Contractions do not depend on the frame, and frames are moved by linear
equivalences that respect the trace pairing.

## Main definitions

* `CraneYetter.Bridge.Frame`: frames.
* `CraneYetter.Bridge.Frame.padded`: a frame of any size at least the dimension.

## Main results

* `CraneYetter.Bridge.Frame.contract_eq`: contractions of bilinear functions in two frames agree.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] {X Y X' Y' : C} {κ κ' : Type*} [Fintype κ]
  [Fintype κ']

variable (k X Y κ) in
/-- A frame of `X ⟶ Y`: a family of morphisms and a dual family expanding every morphism. -/
structure Frame where
  /-- The vectors. -/
  vec : κ → (X ⟶ Y)
  /-- The dual vectors. -/
  dual : κ → (Y ⟶ X)
  /-- A morphism is the sum of the vectors times its traces against the dual vectors. -/
  expand : ∀ h : X ⟶ Y, ∑ i, traceScalar k X (h ≫ dual i) • vec i = h

namespace Frame

/-- A morphism the other way is the sum of the dual vectors times its traces against the
vectors. -/
theorem expand_dual (F : Frame k X Y κ) (u : Y ⟶ X) :
    ∑ i, traceScalar k X (F.vec i ≫ u) • F.dual i = u := by
  refine hom_ext_traceScalar (k := k) fun h => ?_
  rw [traceScalar_comp_comm, traceScalar_comp_comm u]
  conv_rhs => rw [← F.expand h]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    map_sum, map_smul, smul_eq_mul, mul_comm]

/-- A linear function of a morphism, read on the vectors against the traces. -/
theorem sum_trace_mul (F : Frame k X Y κ) (f : (X ⟶ Y) →ₗ[k] k) (h : X ⟶ Y) :
    ∑ i, traceScalar k X (h ≫ F.dual i) * f (F.vec i) = f h := by
  conv_rhs => rw [← F.expand h, map_sum]
  simp

/-- A linear function of a morphism the other way, read on the dual vectors against the
traces. -/
theorem sum_trace_mul_dual (F : Frame k X Y κ) (f : (Y ⟶ X) →ₗ[k] k) (u : Y ⟶ X) :
    ∑ i, traceScalar k X (F.vec i ≫ u) * f (F.dual i) = f u := by
  conv_rhs => rw [← F.expand_dual u, map_sum]
  simp

/-- The contraction of a bilinear function does not depend on the frame. -/
theorem contract_eq (F : Frame k X Y κ) (G : Frame k X Y κ')
    (B : (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k) :
    ∑ i, B (F.vec i) (F.dual i) = ∑ l, B (G.vec l) (G.dual l) := by
  calc ∑ i, B (F.vec i) (F.dual i)
      = ∑ i, ∑ l, traceScalar k X (F.vec i ≫ G.dual l) * B (G.vec l) (F.dual i) :=
        Finset.sum_congr rfl fun i _ => (G.sum_trace_mul (B.flip (F.dual i)) (F.vec i)).symm
    _ = ∑ l, ∑ i, traceScalar k X (F.vec i ≫ G.dual l) * B (G.vec l) (F.dual i) :=
        Finset.sum_comm
    _ = ∑ l, B (G.vec l) (G.dual l) :=
        Finset.sum_congr rfl fun l _ => F.sum_trace_mul_dual (B (G.vec l)) (G.dual l)

/-- The frame of a basis and its dual basis. -/
noncomputable def ofBasis [DecidableEq κ] (b : Basis κ k (X ⟶ Y)) : Frame k X Y κ where
  vec := b
  dual := traceDual b
  expand := sum_traceScalar_smul b

/-- A frame of any size at least the dimension: a basis padded with zeros. -/
noncomputable def padded {M : ℕ} (hM : finrank k (X ⟶ Y) ≤ M) : Frame k X Y (Fin M) where
  vec i := if h : (i : ℕ) < finrank k (X ⟶ Y) then finBasis k (X ⟶ Y) ⟨i, h⟩ else 0
  dual i := if h : (i : ℕ) < finrank k (X ⟶ Y) then
    traceDual (finBasis k (X ⟶ Y)) ⟨i, h⟩ else 0
  expand h := by
    classical
    conv_rhs => rw [← sum_traceScalar_smul (finBasis k (X ⟶ Y)) h]
    symm
    refine Fintype.sum_of_injective (Fin.castLE hM) (Fin.castLE_injective hM) _ _
      (fun i hi => ?_) fun i => by simp
    have hi' : ¬ (i : ℕ) < finrank k (X ⟶ Y) := fun hlt => hi ⟨⟨i, hlt⟩, Fin.ext rfl⟩
    simp [hi']

/-- The frame moved by a linear equivalence and one the other way which respect the trace
pairing. -/
noncomputable def map (F : Frame k X Y κ) (T : (X ⟶ Y) ≃ₗ[k] (X' ⟶ Y'))
    (T' : (Y ⟶ X) →ₗ[k] (Y' ⟶ X'))
    (h : ∀ a b, traceScalar k X' (T a ≫ T' b) = traceScalar k X (a ≫ b)) :
    Frame k X' Y' κ where
  vec i := T (F.vec i)
  dual i := T' (F.dual i)
  expand a := by
    conv_rhs => rw [← T.apply_symm_apply a, ← F.expand (T.symm a), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    conv_lhs => rw [← T.apply_symm_apply a, h]

/-- The frame with the two directions exchanged. -/
noncomputable def symm (F : Frame k X Y κ) : Frame k Y X κ where
  vec := F.dual
  dual := F.vec
  expand u := by
    conv_rhs => rw [← F.expand_dual u]
    exact Finset.sum_congr rfl fun i _ => by rw [traceScalar_comp_comm]

end Frame

end CraneYetter.Bridge
