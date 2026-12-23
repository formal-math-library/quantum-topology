/-
Tests for the classical character variety of a closed surface.
-/
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.CharacterStack.Points.Sanity
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.CharacterVariety.Character
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the character variety

* the framed ring and the representation ring are characterised by their points, in genus zero the
  framed ring is the constants, and the complex
  points of the latter are the homomorphisms of the surface group;
* the moment map in genus one and two, in the group of points;
* invariant functions are constant on orbits; for a commutative group all functions are
  invariant; for a finite group there is a function that is not;
* for an abelian group all representations are good; in genus at most one, none is good
  otherwise; in genus two the symmetric group on three letters and `SL₂` have good
  representations, the trivial representation is not good, and `SL₂` has a representation with
  centre as stabiliser whose orbit is not closed;
* the values of the invariant functions of a single loop at the class of a representation;
* representations in `SL₂` with the same character have the same traces;
* the class of a reducible representation in `SL₂` whose stabiliser is the centre is not good.
-/

noncomputable section

open TensorProduct AffineGroup
open scoped commutatorElement

universe u

namespace ChainFactorization.ClassicalCharacterVariety

variable {H : Type u} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- The tensor product of `2 g` copies of `O(G)` has the tuples of `2 g` points as points. -/
theorem existsUnique_framedPoint {A : Type*} [CommRing A] [Algebra ℂ A]
    (ρ : Fin g ⊕ Fin g → Points ℂ H A) :
    ∃! φ : FramedRing H g →ₐ[ℂ] A, ∀ i, Points.map φ (universalPoint H g i) = ρ i :=
  ⟨framedLift ρ, map_framedLift_universalPoint ρ, fun φ h => PiTensorProduct.algHom_ext fun i => by
    have h' := congrArg Points.hom ((h i).trans (map_framedLift_universalPoint ρ i).symm)
    simpa [universalPoint] using h'⟩

/-- In genus zero the surface with one disk removed is a disc, whose framed character variety is
a point: there are no loops. -/
theorem framedRing_zero : Nonempty (FramedRing H 0 ≃ₐ[ℂ] ℂ) :=
  ⟨AlgEquiv.ofAlgHom (framedLift fun i => isEmptyElim i) (Algebra.ofId ℂ _)
    (Subsingleton.elim _ _) (PiTensorProduct.algHom_ext fun i => isEmptyElim i)⟩

/-- In genus zero the sphere has one representation, the trivial one. -/
theorem representation_zero : Subsingleton (Representation H 0) :=
  ⟨fun _ _ => Subtype.ext (funext fun i => isEmptyElim i)⟩

/-- In genus one the moment map sends a pair to `x y x⁻¹ y⁻¹`. -/
theorem momentMap_one {A : Type*} [CommRing A] [Algebra ℂ A]
    (ρ : Fin 1 ⊕ Fin 1 → Points ℂ H A) :
    (framedLift ρ).comp (momentMap H 1) =
      (ρ (.inl 0) * ρ (.inr 0) * (ρ (.inl 0))⁻¹ * (ρ (.inr 0))⁻¹).hom := by
  rw [framedLift_comp_momentMap]
  simp [commutatorProduct, commutatorElement_def]

/-- In genus two the moment map is the product of the first commutator and the second, in this
order. -/
theorem momentMap_two {A : Type*} [CommRing A] [Algebra ℂ A]
    (ρ : Fin 2 ⊕ Fin 2 → Points ℂ H A) :
    (framedLift ρ).comp (momentMap H 2) =
      (ρ (.inl 0) * ρ (.inr 0) * (ρ (.inl 0))⁻¹ * (ρ (.inr 0))⁻¹ *
        (ρ (.inl 1) * ρ (.inr 1) * (ρ (.inl 1))⁻¹ * (ρ (.inr 1))⁻¹)).hom := by
  rw [framedLift_comp_momentMap]
  simp [commutatorProduct, List.ofFn_succ, commutatorElement_def]

/-- The product of commutators of the transpositions `(0 1), (1 2)` and `(1 2), (2 3)`: the
first commutator comes first, and each is `x y x⁻¹ y⁻¹`. -/
theorem commutatorProduct_transpositions :
    commutatorProduct (g := 2) (Γ := Equiv.Perm (Fin 4))
      (Sum.elim ![Equiv.swap 0 1, Equiv.swap 1 2] ![Equiv.swap 1 2, Equiv.swap 2 3]) =
    (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2) *
      (Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 2 3) := by
  simp [commutatorProduct, List.ofFn_succ, commutatorElement_def, mul_assoc]

theorem map_repPoint_repLift {A : Type*} [CommRing A] [Algebra ℂ A]
    (ρ : Fin g ⊕ Fin g → Points ℂ H A) (hρ : commutatorProduct ρ = 1) (i : Fin g ⊕ Fin g) :
    Points.map (repLift ρ hρ) (repPoint H g i) = ρ i := by
  refine Eq.trans ?_ (map_framedLift_universalPoint ρ i)
  exact Points.ext fun x => rfl

theorem repRing_algHom_ext {A : Type*} [CommRing A] [Algebra ℂ A] {φ ψ : RepRing H g →ₐ[ℂ] A}
    (h : ∀ i, Points.map φ (repPoint H g i) = Points.map ψ (repPoint H g i)) : φ = ψ :=
  (AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective ℂ (relationIdeal H g) :
      Function.Surjective (RepRing.mk H g))).1 (PiTensorProduct.algHom_ext fun i =>
    AlgHom.ext fun x => congrArg (fun p : Points ℂ H A => p.hom x) (h i))

/-- The representation ring has as points exactly the tuples whose product of commutators is
the identity. -/
theorem exists_repPoint_iff {A : Type*} [CommRing A] [Algebra ℂ A]
    (ρ : Fin g ⊕ Fin g → Points ℂ H A) :
    (∃! φ : RepRing H g →ₐ[ℂ] A, ∀ i, Points.map φ (repPoint H g i) = ρ i) ↔
      commutatorProduct ρ = 1 := by
  constructor
  · rintro ⟨φ, h, -⟩
    rw [← (funext h : (fun i => Points.map φ (repPoint H g i)) = ρ), ← map_commutatorProduct,
      commutatorProduct_repPoint, map_one]
  · exact fun hρ => ⟨repLift ρ hρ, map_repPoint_repLift ρ hρ, fun φ h =>
      repRing_algHom_ext fun i => (h i).trans (map_repPoint_repLift ρ hρ i).symm⟩

theorem commutatorProduct_of_eq_relator {Γ : Type*} [Group Γ] (ρ : Fin g ⊕ Fin g → Γ) :
    FreeGroup.lift ρ (SurfaceGroup.relator g) = commutatorProduct ρ := by
  simp [SurfaceGroup.relator, commutatorProduct, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement]

theorem map_comp_of_eq {A B C : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C] (φ : B →ₐ[ℂ] C) {c : A →ₐ[ℂ] B} {p : Points ℂ H A}
    {q : Points ℂ H B} (h : Points.map c p = q) : Points.map (φ.comp c) p = Points.map φ q := by
  subst h
  exact Points.map_comp c φ p

theorem map_conjAction_repPoint (i : Fin g ⊕ Fin g) :
    Points.map (conjAction H g) (repPoint H g i) = conjugatePoint H g i :=
  map_repPoint_repLift (conjugatePoint H g) _ i

/-- A map out of `O(Hom) ⊗ O(G)` carries the conjugated tautological representation to the
conjugate of the image representation by the image element. -/
theorem map_conjugatePoint {A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : RepRing H g ⊗[ℂ] H →ₐ[ℂ] A) (i : Fin g ⊕ Fin g) :
    Points.map (φ.comp (conjAction H g)) (repPoint H g i) =
      Points.map φ (conjugator H g) *
        Points.map (φ.comp Algebra.TensorProduct.includeLeft) (repPoint H g i) *
        (Points.map φ (conjugator H g))⁻¹ := by
  rw [map_comp_of_eq φ (map_conjAction_repPoint i), conjugatePoint, MulAut.conj_apply, map_mul,
    map_mul, map_inv, ← map_comp_of_eq φ (rfl : Points.map Algebra.TensorProduct.includeLeft
      (repPoint H g i) = _)]

/-- The complex points of the representation ring are the homomorphisms from the fundamental
group of the closed surface to the complex points of the group. -/
def representationEquivHom :
    Representation H g ≃ (SurfaceGroup g →* Points ℂ H ℂ) where
  toFun ρ := PresentedGroup.toGroup (f := ρ.1) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, commutatorProduct_of_eq_relator, ρ.2]
  invFun f := ⟨fun i => f (PresentedGroup.of i), by
    rw [← map_commutatorProduct, ← commutatorProduct_of_eq_relator]
    refine Eq.trans (congrArg f ?_) f.map_one
    have hl : FreeGroup.lift (PresentedGroup.of (rels := {SurfaceGroup.relator g})) =
        PresentedGroup.mk {SurfaceGroup.relator g} := FreeGroup.ext_hom _ _ fun i => by
      rw [FreeGroup.lift_apply_of]; rfl
    rw [hl]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)⟩
  left_inv ρ := Subtype.ext (funext fun i => PresentedGroup.toGroup.of _)
  right_inv f := PresentedGroup.ext fun i => PresentedGroup.toGroup.of _

namespace Representation

theorem map_eval_repPoint (ρ : Representation H g) (i : Fin g ⊕ Fin g) :
    Points.map ρ.eval (repPoint H g i) = ρ.1 i :=
  map_repPoint_repLift _ _ i

theorem eval_injective : Function.Injective (eval : Representation H g → _) := fun ρ σ h =>
  Subtype.ext (funext fun i => by rw [← map_eval_repPoint ρ i, h, map_eval_repPoint])

/-- Evaluating the comorphism of the action at a pair gives the conjugated representation. -/
theorem lift_eval_comp_conjAction (h : Points ℂ H ℂ) (ρ : Representation H g) :
    (Algebra.TensorProduct.lift ρ.eval h.hom fun _ _ => Commute.all _ _).comp (conjAction H g) =
      (conj h ρ).eval := by
  refine repRing_algHom_ext fun i => ?_
  rw [map_eval_repPoint, map_conjugatePoint]
  have h1 : Points.map (Algebra.TensorProduct.lift ρ.eval h.hom fun _ _ => Commute.all _ _)
      (conjugator H g) = h := Points.ext fun x => by
    simp [conjugator]
  rw [h1, Algebra.TensorProduct.lift_comp_includeLeft, map_eval_repPoint]
  rfl

/-- An invariant function takes the same value at conjugate representations. -/
theorem eval_conj_of_mem {f : RepRing H g} (hf : f ∈ CoordinateRing H g) (h : Points ℂ H ℂ)
    (ρ : Representation H g) : (conj h ρ).eval f = ρ.eval f := by
  rw [← lift_eval_comp_conjAction, AlgHom.comp_apply, (hf : conjAction H g f = _)]
  simp

/-- Conjugate representations have the same character. -/
theorem character_conj (h : Points ℂ H ℂ) (ρ : Representation H g) :
    (conj h ρ).character = ρ.character := by
  refine MaximalSpectrum.ext (Ideal.ext fun f => ?_)
  simp only [character, RingHom.mem_ker, AlgHom.comp_apply, Subalgebra.coe_val,
    eval_conj_of_mem f.2]

theorem range_conj_eq_singleton (ρ : Representation H g)
    (hfix : ∀ h, conj h ρ = ρ) : Set.range (fun h => conj h ρ) = {ρ} := by
  ext σ
  exact ⟨by rintro ⟨h, rfl⟩; exact hfix h, fun hσ => ⟨1, (hfix 1).trans (Set.mem_singleton_iff.1 hσ).symm⟩⟩

theorem eq_of_ker_le {ρ σ : Representation H g}
    (h : RingHom.ker ρ.eval ≤ RingHom.ker σ.eval) : σ = ρ := by
  refine eval_injective (AlgHom.ext fun f => ?_)
  have h0 : f - algebraMap ℂ _ (ρ.eval f) ∈ RingHom.ker ρ.eval := by
    simp [RingHom.mem_ker]
  simpa [RingHom.mem_ker, sub_eq_zero] using h h0

/-- A finite orbit is closed. -/
theorem hasClosedOrbit_of_finite (ρ : Representation H g)
    (hfin : (Set.range fun h => conj h ρ).Finite) : ρ.HasClosedOrbit := by
  refine ⟨{f | ∀ σ ∈ Set.range (fun h => conj h ρ), σ.eval f = 0},
    Set.ext fun σ => ⟨fun hσ f hf => hf σ hσ, fun hσ => ?_⟩⟩
  classical
  have hle : hfin.toFinset.inf (fun τ => RingHom.ker τ.eval) ≤ RingHom.ker σ.eval := by
    intro f hf
    refine hσ f fun τ hτ => ?_
    exact Finset.inf_le (f := fun τ : Representation H g => RingHom.ker τ.eval)
      (hfin.mem_toFinset.2 hτ) hf
  obtain ⟨τ, hτ, h⟩ := (Ideal.IsPrime.inf_le' (RingHom.ker_isPrime _)).1 hle
  rw [eq_of_ker_le h]
  exact hfin.mem_toFinset.1 hτ

/-- For an abelian group every representation is good. -/
theorem isGood_of_commutative (hc : ∀ a b : Points ℂ H ℂ, a * b = b * a) (ρ : Representation H g) :
    ρ.IsGood := by
  have hfix : ∀ h, conj h ρ = ρ := fun h => Subtype.ext (funext fun i => by
    simp [conj, hc h (ρ.1 i)])
  refine ⟨hasClosedOrbit_of_finite ρ ?_, fun h => iff_of_true (hfix h) ?_⟩
  · rw [range_conj_eq_singleton ρ hfix]
    exact Set.finite_singleton _
  · exact Subgroup.mem_center_iff.2 fun a => hc a h

theorem conj_eq_self_iff (h : Points ℂ H ℂ) (ρ : Representation H g) :
    conj h ρ = ρ ↔ ∀ i, h * ρ.1 i = ρ.1 i * h := by
  rw [Subtype.ext_iff, funext_iff]
  exact forall_congr' fun i => mul_inv_eq_iff_eq_mul

/-- In genus one only abelian groups have good representations. -/
theorem commutative_of_isGood_one {ρ : Representation H 1} (hρ : ρ.IsGood) :
    ∀ a b : Points ℂ H ℂ, a * b = b * a := by
  have hxy : ρ.1 (.inl 0) * ρ.1 (.inr 0) = ρ.1 (.inr 0) * ρ.1 (.inl 0) := by
    have h := ρ.2
    simp only [commutatorProduct, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one] at h
    exact commutatorElement_eq_one_iff_mul_comm.1 h
  have hcen : ∀ i, ρ.1 i ∈ Subgroup.center (Points ℂ H ℂ) := fun i =>
    (hρ.2 (ρ.1 i)).1 ((conj_eq_self_iff _ _).2 fun j => by
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        first | rfl | exact hxy | exact hxy.symm)
  intro a b
  have ha := (hρ.2 a).1 ((conj_eq_self_iff _ _).2 fun j =>
    Subgroup.mem_center_iff.1 (hcen j) a)
  exact (Subgroup.mem_center_iff.1 ha b).symm

/-- In genus zero only abelian groups have good representations. -/
theorem commutative_of_isGood_zero {ρ : Representation H 0} (hρ : ρ.IsGood) :
    ∀ a b : Points ℂ H ℂ, a * b = b * a := fun a b =>
  (Subgroup.mem_center_iff.1 ((hρ.2 a).1 ((conj_eq_self_iff _ _).2 fun j =>
    (j.elim Fin.elim0 Fin.elim0))) b).symm

/-- If the function `x` of the loop `i` is invariant, then its value at the class of a
representation `ρ` is the value of `x` at the element `ρ i`. -/
theorem loop_sub_mem_character (ρ : Representation H g) (i : Fin g ⊕ Fin g) (x : H)
    (hx : (repPoint H g i).hom x ∈ CoordinateRing H g) :
    (⟨_, hx⟩ - algebraMap ℂ (CoordinateRing H g) ((ρ.1 i).hom x)) ∈ ρ.character.asIdeal := by
  have h : ρ.eval ((repPoint H g i).hom x) = (ρ.1 i).hom x := by
    rw [← map_eval_repPoint ρ i]
    rfl
  simp [character, RingHom.mem_ker, h]

end Representation

/-- For a group scheme with commutative groups of points all functions are invariant. -/
theorem coordinateRing_eq_top
    (hc : ∀ a b : Points ℂ H (RepRing H g ⊗[ℂ] H), a * b = b * a) :
    CoordinateRing H g = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  suffices he : conjAction H g =
      (Algebra.TensorProduct.includeLeft : RepRing H g →ₐ[ℂ] RepRing H g ⊗[ℂ] H) from
    DFunLike.congr_fun he f
  refine repRing_algHom_ext (A := RepRing H g ⊗[ℂ] H) fun i => ?_
  rw [map_conjAction_repPoint]
  simp only [conjugatePoint, MulAut.conj_apply]
  rw [hc (conjugator H g), mul_inv_cancel_right]

section Torus

/-- The multiplicative group has all functions invariant and all representations good, so its
good locus is the image of all representations. -/
theorem torus_coordinateRing_and_goodLocus :
    CoordinateRing (MonoidAlgebra ℂ (Multiplicative ℤ)) g = ⊤ ∧
      (goodLocus (MonoidAlgebra ℂ (Multiplicative ℤ)) g).Nonempty := by
  refine ⟨coordinateRing_eq_top fun a b => Points.unitsEquiv.injective (Units.ext ?_), ?_⟩
  · rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    exact mul_comm _ _
  · have h1 : commutatorProduct (fun _ : Fin g ⊕ Fin g =>
        (1 : Points ℂ (MonoidAlgebra ℂ (Multiplicative ℤ)) ℂ)) = 1 := by
      simp [commutatorProduct]
    refine ⟨_, ⟨⟨_, h1⟩, Representation.isGood_of_commutative (fun a b => ?_) _, rfl⟩⟩
    exact Points.unitsEquiv.injective
      ((map_mul _ a b).trans ((mul_comm _ _).trans (map_mul _ b a).symm))

end Torus

section Finite

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- The symmetric group on three letters. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The point of the constant group scheme of `S3` at a permutation. -/
abbrev pt (a : S3) : Points ℂ (S3 → ℂ) ℂ := Points.evalPoint a

theorem pt_one : pt 1 = 1 := Points.ext fun _ => rfl

theorem pt_mul (a b : S3) : pt a * pt b = pt (a * b) := Points.evalPoint_mul a b

theorem pt_inv (a : S3) : (pt a)⁻¹ = pt a⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [pt_mul, mul_inv_cancel, pt_one])

theorem exists_pt (p : Points ℂ (S3 → ℂ) ℂ) : ∃ a, pt a = p :=
  Points.evalPoint_surjective p

theorem finite_range_conj (ρ : Representation (S3 → ℂ) g) :
    (Set.range fun h => Representation.conj h ρ).Finite :=
  (Set.finite_range fun a => Representation.conj (pt a) ρ).subset (by
    rintro _ ⟨h, rfl⟩
    obtain ⟨a, rfl⟩ := exists_pt h
    exact ⟨a, rfl⟩)

/-- The pair of transpositions `(0 1), (1 2), (1 2), (0 1)` as a representation in genus two. -/
def transpositions : Representation (S3 → ℂ) 2 :=
  ⟨Sum.elim (fun i => if i = 0 then pt (Equiv.swap 0 1) else pt (Equiv.swap 1 2))
    (fun i => if i = 0 then pt (Equiv.swap 1 2) else pt (Equiv.swap 0 1)), by
    simp [commutatorProduct, List.ofFn_succ, commutatorElement_def, mul_assoc]⟩

/-- In genus two the symmetric group on three letters has a good representation, so its good
locus is not empty. -/
theorem isGood_transpositions : transpositions.IsGood ∧ (goodLocus (S3 → ℂ) 2).Nonempty := by
  suffices h : transpositions.IsGood from ⟨h, ⟨_, ⟨_, h, rfl⟩⟩⟩
  refine ⟨Representation.hasClosedOrbit_of_finite _ (finite_range_conj _), fun h => ?_⟩
  obtain ⟨a, rfl⟩ := exists_pt h
  rw [Representation.conj_eq_self_iff]
  constructor
  · intro hfix
    have h1 := hfix (.inl 0)
    have h2 := hfix (.inl 1)
    simp only [transpositions, Sum.elim_inl, if_true, Fin.reduceEq, if_false, pt_mul] at h1 h2
    have ha : a = 1 := by
      have key : ∀ b : S3, b * Equiv.swap 0 1 = Equiv.swap 0 1 * b →
          b * Equiv.swap 1 2 = Equiv.swap 1 2 * b → b = 1 := by decide
      exact key a (Points.evalPoint_injective h1) (Points.evalPoint_injective h2)
    rw [ha, pt_one]
    exact one_mem _
  · intro hc i
    exact (Subgroup.mem_center_iff.1 hc _).symm

/-- In genus two the trivial representation is not good. -/
theorem not_isGood_trivial :
    ¬ Representation.IsGood
      (⟨fun _ => 1, by simp [commutatorProduct]⟩ : Representation (S3 → ℂ) 2) := by
  intro h
  have hc := (h.2 (pt (Equiv.swap 0 1))).1 ((Representation.conj_eq_self_iff _ _).2
    fun i => by simp)
  have h' := Subgroup.mem_center_iff.1 hc (pt (Equiv.swap 1 2))
  rw [pt_mul, pt_mul] at h'
  exact absurd (Points.evalPoint_injective h') (by decide)

/-- In genus at most one the good locus of a non-abelian group is empty. -/
theorem goodLocus_eq_empty :
    goodLocus (Equiv.Perm (Fin 3) → ℂ) 1 = ∅ ∧ goodLocus (Equiv.Perm (Fin 3) → ℂ) 0 = ∅ := by
  have key : ¬ ∀ a b : Points ℂ (S3 → ℂ) ℂ, a * b = b * a := fun h => by
    have h' := h (pt (Equiv.swap 0 1)) (pt (Equiv.swap 1 2))
    rw [pt_mul, pt_mul] at h'
    exact absurd (Points.evalPoint_injective h') (by decide)
  constructor <;>
    refine Set.eq_empty_iff_forall_notMem.2 ?_ <;> rintro _ ⟨ρ, hρ, -⟩
  · exact key (Representation.commutative_of_isGood_one hρ)
  · exact key (Representation.commutative_of_isGood_zero hρ)

/-- The function that is `1` where the first loop goes to a given transposition is not
invariant. -/
theorem coordinateRing_ne_top : CoordinateRing (Equiv.Perm (Fin 3) → ℂ) 2 ≠ ⊤ := by
  intro h
  let f : RepRing (S3 → ℂ) 2 := (repPoint (S3 → ℂ) 2 (.inl 0)).hom (Pi.single (Equiv.swap 0 1) 1)
  have hval : ∀ ρ : Representation (S3 → ℂ) 2,
      ρ.eval f = (ρ.1 (.inl 0)).hom (Pi.single (Equiv.swap 0 1) 1) := fun ρ => by
    rw [← Representation.map_eval_repPoint ρ (.inl 0)]; rfl
  have hf := Representation.eval_conj_of_mem (f := f) (h ▸ Algebra.mem_top)
    (pt (Equiv.swap 1 2)) transpositions
  rw [hval, hval] at hf
  simp only [Representation.conj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, transpositions,
    Sum.elim_inl, if_true, pt_inv, pt_mul, Points.evalPoint_hom_apply] at hf
  rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_same] at hf
  exact zero_ne_one hf

/-- The function that is `1` where the first loop goes to the identity is invariant and is not
a constant, so the invariant functions are more than the constants. -/
theorem exists_separating_invariant :
    ∃ f ∈ CoordinateRing (S3 → ℂ) 2, ∃ ρ σ : Representation (S3 → ℂ) 2,
      ρ.eval f = 0 ∧ σ.eval f = 1 := by
  let δ : S3 → ℂ := Pi.single 1 1
  let R := RepRing (S3 → ℂ) 2
  let f : R := (repPoint (S3 → ℂ) 2 (.inl 0)).hom δ
  refine ⟨f, ?_, ?_⟩
  · change conjAction (S3 → ℂ) 2 f = Algebra.TensorProduct.includeLeft f
    refine (TensorProduct.piScalarRight ℂ ℂ R S3).injective (funext fun a => ?_)
    let e : R ⊗[ℂ] (S3 → ℂ) →ₐ[ℂ] R := Algebra.TensorProduct.lift (AlgHom.id ℂ R)
      ((Algebra.ofId ℂ R).comp (Pi.evalAlgHom ℂ (fun _ : S3 => ℂ) a)) fun _ _ => Commute.all _ _
    have he : ∀ t : R ⊗[ℂ] (S3 → ℂ), TensorProduct.piScalarRight ℂ ℂ R S3 t a = e t := by
      intro t
      induction t with
      | zero => simp
      | tmul r v =>
        rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
        simp [e, Algebra.smul_def, Algebra.ofId_apply]
        exact Algebra.commutes (v a) r
      | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy]
    rw [he, he]
    have hconj : e (conjAction (S3 → ℂ) 2 f) =
        ((Points.evalPoint a : Points ℂ (S3 → ℂ) R) * repPoint (S3 → ℂ) 2 (.inl 0) *
          (Points.evalPoint a)⁻¹).hom δ := by
      have h1 : Points.map (e.comp (conjAction (S3 → ℂ) 2)) (repPoint (S3 → ℂ) 2 (.inl 0)) =
          (Points.evalPoint a : Points ℂ (S3 → ℂ) R) * repPoint (S3 → ℂ) 2 (.inl 0) *
            (Points.evalPoint a)⁻¹ := by
        have hγ : Points.map e (conjugator (S3 → ℂ) 2) = Points.evalPoint a :=
          Points.ext fun x => by simp [e, conjugator, Points.evalPoint_hom_apply,
            Algebra.ofId_apply]
        rw [map_conjugatePoint, hγ, Algebra.TensorProduct.lift_comp_includeLeft]
        rfl
      exact congrArg (fun p : Points ℂ (S3 → ℂ) R => p.hom δ) h1
    have hleft : e ((Algebra.TensorProduct.includeLeft : R →ₐ[ℂ] R ⊗[ℂ] (S3 → ℂ)) f) = f := by
      simp [e]
    rw [hconj, hleft]
    -- conjugation by a constant point fixes the function supported at the identity
    have key : ∀ (p : Points ℂ (S3 → ℂ) R) (b : S3),
        ((Points.evalPoint b : Points ℂ (S3 → ℂ) R) * p).hom (Pi.single b 1) =
          p.hom (Pi.single 1 1) ∧
        (p * (Points.evalPoint b : Points ℂ (S3 → ℂ) R)⁻¹).hom (Pi.single 1 1) =
          p.hom (Pi.single b 1) := by
      intro p b
      have hb : (Points.evalPoint b : Points ℂ (S3 → ℂ) R)⁻¹ = Points.evalPoint b⁻¹ :=
        inv_eq_of_mul_eq_one_right (by
          rw [Points.evalPoint_mul, mul_inv_cancel]; exact Points.ext fun _ => rfl)
      have hcom : ∀ v : S3 → ℂ, Bialgebra.comulAlgHom ℂ (S3 → ℂ) v =
          Hadic.FunctionMonoid.comul ℂ S3 v := fun _ => rfl
      constructor
      · rw [Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, hcom,
          Hadic.FunctionMonoid.comul_apply]
        simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, Points.evalPoint_hom_apply, Pi.single_apply]
        rw [Finset.sum_eq_single b, Finset.sum_eq_single 1]
        · simp
        · intro y _ hy; simp [hy]
        · simp
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hx]
        · simp
      · rw [hb, Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, hcom,
          Hadic.FunctionMonoid.comul_apply]
        simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, Points.evalPoint_hom_apply, Pi.single_apply]
        rw [Finset.sum_eq_single b, Finset.sum_eq_single b⁻¹]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · simp
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hy : y = b⁻¹
          · subst hy; simp [mul_inv_eq_one, hx]
          · simp [Ne.symm hy]
        · simp
    rw [(key (Points.evalPoint a * repPoint (S3 → ℂ) 2 (.inl 0)) a).2,
      (key (repPoint (S3 → ℂ) 2 (.inl 0)) a).1]
  · have h0 : commutatorProduct (fun _ : Fin 2 ⊕ Fin 2 => pt 1) = 1 := by
      simp [pt_one, commutatorProduct]
    refine ⟨transpositions, ⟨_, h0⟩, ?_, ?_⟩ <;>
      rw [show ∀ ρ : Representation (S3 → ℂ) 2, ρ.eval f = (ρ.1 (.inl 0)).hom δ from fun ρ => by
        rw [← Representation.map_eval_repPoint ρ (.inl 0)]; rfl]
    · simp only [transpositions, Sum.elim_inl, if_true, Points.evalPoint_hom_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      exact Pi.single_eq_of_ne (by decide) _
    · simp only [Points.evalPoint_hom_apply, Algebra.algebraMap_self, RingHom.id_apply]
      exact Pi.single_eq_same _ _

/-- The invariant functions are more than the constants. -/
theorem exists_nonconstant_invariant :
    ∃ f ∈ CoordinateRing (S3 → ℂ) 2, ∀ c : ℂ, f ≠ algebraMap ℂ _ c := by
  obtain ⟨f, hf, ρ, σ, h0, h1⟩ := exists_separating_invariant
  refine ⟨f, hf, fun c hc => ?_⟩
  rw [hc, AlgHom.commutes] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

/-- Representations that an invariant function separates have different characters, and there
are such. -/
theorem exists_character_ne :
    ∃ ρ σ : Representation (Equiv.Perm (Fin 3) → ℂ) 2, ρ.character ≠ σ.character := by
  obtain ⟨f, hf, ρ, σ, h0, h1⟩ := exists_separating_invariant
  refine ⟨ρ, σ, fun h => ?_⟩
  have hρ : (⟨f, hf⟩ : CoordinateRing (S3 → ℂ) 2) ∈ ρ.character.asIdeal := h0
  rw [h] at hρ
  exact zero_ne_one ((show σ.eval f = 0 from hρ).symm.trans h1)

end Finite

section SpecialLinear

open Matrix HopfAlgebra.SpecialLinearFunctions

/-- The coordinate ring of `SL₂` over `ℂ`. -/
abbrev SL2 : Type := HopfAlgebra.SpecialLinearFunctions ℂ 2

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The matrix of a point of `SL₂`. -/
def mat (p : Points ℂ SL2 A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j => p.hom (entry ℂ 2 i j)

theorem mat_injective : Function.Injective (mat : Points ℂ SL2 A → _) := fun p q h =>
  Points.ext fun x => DFunLike.congr_fun
    (algHom_ext fun i j => congrFun (congrFun h i) j : p.hom = q.hom) x

theorem mat_mul (p q : Points ℂ SL2 A) : mat (p * q) = mat p * mat q := by
  ext i j
  have h : Bialgebra.comulAlgHom ℂ SL2 (entry ℂ 2 i j) = comulAlg ℂ 2 (entry ℂ 2 i j) := rfl
  rw [mat, Matrix.of_apply, Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, h,
    comulAlg_entry]
  simp [mat, Matrix.mul_apply]

theorem mat_one : mat (1 : Points ℂ SL2 A) = 1 := by
  ext i j
  have h : Coalgebra.counit (R := ℂ) (entry ℂ 2 i j) = counitAlg ℂ 2 (entry ℂ 2 i j) := rfl
  rw [mat, Matrix.of_apply, Points.one_hom_apply, h, counitAlg_entry, Matrix.one_apply,
    Matrix.one_apply, apply_ite (algebraMap ℂ A), map_one, map_zero]

theorem det_mat (p : Points ℂ SL2 A) : (mat p).det = 1 := by
  have h : mat p = p.hom.mapMatrix (generic ℂ 2) := rfl
  rw [h, ← AlgHom.map_det, det_generic, map_one]

/-- The point of `SL₂` of a matrix of determinant one. -/
def mkPt (N : Matrix (Fin 2) (Fin 2) A) (hN : N.det = 1) : Points ℂ SL2 A :=
  Points.of (lift N hN)

theorem mat_mkPt (N : Matrix (Fin 2) (Fin 2) A) (hN : N.det = 1) : mat (mkPt N hN) = N := by
  ext i j
  simp [mat, mkPt]

theorem eq_mul_iff {a b c d : Points ℂ SL2 A} :
    a * b = c * d ↔ mat a * mat b = mat c * mat d := by
  rw [← mat_mul, ← mat_mul]
  exact mat_injective.eq_iff.symm

theorem mem_center_iff_scalar (h : Points ℂ SL2 ℂ) :
    h ∈ Subgroup.center (Points ℂ SL2 ℂ) ↔ ∃ c : ℂ, mat h = !![c, 0; 0, c] := by
  constructor
  · intro hh
    let u := mkPt !![(1 : ℂ), 1; 0, 1] (by simp [det_fin_two])
    let l := mkPt !![(1 : ℂ), 0; 1, 1] (by simp [det_fin_two])
    have h1 := eq_mul_iff.1 (Subgroup.mem_center_iff.1 hh u)
    have h2 := eq_mul_iff.1 (Subgroup.mem_center_iff.1 hh l)
    rw [mat_mkPt] at h1 h2
    have e1 := congrFun (congrFun h1 0) 0
    have e2 := congrFun (congrFun h1 0) 1
    have e3 := congrFun (congrFun h2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
    refine ⟨mat h 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e1, e3]
    linear_combination e2
  · rintro ⟨c, hc⟩
    refine Subgroup.mem_center_iff.2 fun a => eq_mul_iff.2 ?_
    rw [hc, eta_fin_two (mat a)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- The quaternion matrices. -/
abbrev qi : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- The second quaternion matrix. -/
abbrev qj : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem det_qi : qi.det = 1 := by simp [det_fin_two, Complex.I_mul_I]

theorem det_qj : qj.det = 1 := by simp [det_fin_two]

/-- The quaternions `i, j, j, i` as a representation of the genus two surface in `SL₂`. -/
def quaternions : Representation SL2 2 :=
  ⟨Sum.elim (fun n => if n = 0 then mkPt qi det_qi else mkPt qj det_qj)
    (fun n => if n = 0 then mkPt qj det_qj else mkPt qi det_qi), by
    simp [commutatorProduct, List.ofFn_succ, commutatorElement_def, mul_assoc]⟩

theorem eval_repPoint (σ : Representation SL2 2) (i : Fin 2 ⊕ Fin 2) (a b : Fin 2) :
    σ.eval ((repPoint SL2 2 i).hom (entry ℂ 2 a b)) = mat (σ.1 i) a b :=
  (congrArg (fun p : Points ℂ SL2 ℂ => p.hom (entry ℂ 2 a b))
    (Representation.map_eval_repPoint σ i) :)

/-- The matrix of functions of a loop. -/
def funMat (i : Fin 2 ⊕ Fin 2) : Matrix (Fin 2) (Fin 2) (RepRing SL2 2) :=
  Matrix.of fun a b => (repPoint SL2 2 i).hom (entry ℂ 2 a b)

theorem map_funMat (σ : Representation SL2 2) (i : Fin 2 ⊕ Fin 2) :
    (funMat i).map σ.eval = mat (σ.1 i) := by
  ext a b
  exact eval_repPoint σ i a b

/-- Two anticommuting square roots of `-1` in `SL₂` are simultaneously conjugate to the
quaternion matrices. -/
theorem exists_conj_quaternion {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X * X = -1)
    (hY : Y * Y = -1) (hXY : X * Y = -(Y * X)) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det = 1 ∧ P * qi = X * P ∧ P * qj = Y * P := by
  obtain ⟨v, hv0, hv⟩ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ X *ᵥ v = Complex.I • v := by
    by_contra h
    simp only [not_exists, not_and] at h
    -- every image of `X + I` is an eigenvector, so `X` would be `-I`, which does not anticommute
    have hall : ∀ u : Fin 2 → ℂ, X *ᵥ u + Complex.I • u = 0 := by
      intro u
      by_contra hu
      refine h _ hu ?_
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hX, Matrix.mulVec_smul, Matrix.neg_mulVec,
        Matrix.one_mulVec, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]
    have hX' : X = -(Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      Matrix.ext_of_mulVec_single fun j => by
        rw [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact eq_neg_of_add_eq_zero_left (hall _)
    rw [hX'] at hXY
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, neg_neg] at hXY
    have hY0 : (2 * Complex.I) • Y = 0 := by
      rw [mul_smul, two_smul]
      nth_rewrite 1 [← hXY]
      exact neg_add_cancel _
    have : Y = 0 := (smul_eq_zero.1 hY0).resolve_left (by simp [Complex.I_ne_zero])
    rw [this, Matrix.mul_zero] at hY
    exact absurd (congrFun (congrFun hY 0) 0) (by simp)
  let w : Fin 2 → ℂ := -(Y *ᵥ v)
  have hw : X *ᵥ w = -(Complex.I • w) := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hXY, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      hv, Matrix.mulVec_smul, smul_neg, neg_neg]
  have hYw : Y *ᵥ w = v := by
    simp only [w, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hY, Matrix.neg_mulVec,
      Matrix.one_mulVec, neg_neg]
  have hYv : Y *ᵥ v = -w := by simp [w]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![v 0, w 0; v 1, w 1]
  have hQ : Q.det ≠ 0 := by
    intro hdet
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have hu' : u 0 • v + u 1 • w = 0 := by
      ext i
      have := congrFun hu i
      fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this ⊢ <;>
        linear_combination this
    have h2 : u 0 • v - u 1 • w = 0 := by
      have := congrArg (fun z => (-Complex.I) • (X *ᵥ z)) hu'
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv, hw, Matrix.mulVec_zero, smul_zero,
        smul_add, smul_neg, smul_smul] at this
      rw [show -Complex.I * (u 0 * Complex.I) = u 0 by linear_combination -u 0 * Complex.I_mul_I,
        show -Complex.I * (u 1 * Complex.I) = u 1 by linear_combination -u 1 * Complex.I_mul_I,
        ← sub_eq_add_neg] at this
      exact this
    have h3 : (2 * u 0) • v = 0 := by
      have := congrArg₂ (· + ·) hu' h2
      rw [mul_smul, two_smul, ← this.trans (add_zero _)]
      abel
    have h4 : u 0 = 0 := by
      simpa [hv0] using h3
    rw [h4, zero_smul, zero_add] at hu'
    have hw0 : w ≠ 0 := fun h => hv0 (by rw [← hYw, h, Matrix.mulVec_zero])
    have h5 : u 1 = 0 := by simpa [hw0] using hu'
    exact hu0 (funext fun i => by fin_cases i <;> simp [h4, h5])
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = Q.det⁻¹ := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have ev := fun i => congrFun hv i
  have ew := fun i => congrFun hw i
  have ey := fun i => congrFun hYw i
  have ez := fun i => congrFun hYv i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul] at ev ew ey ez
  refine ⟨s • Q, by rw [Matrix.det_smul, Fintype.card_fin, hs, inv_mul_cancel₀ hQ], ?_, ?_⟩
  · ext i j
    fin_cases j <;> simp [Q, qi, Matrix.mul_apply, Fin.sum_univ_two] <;>
      fin_cases i <;> simp
    · linear_combination -s * ev 0
    · linear_combination -s * ev 1
    · linear_combination -s * ew 0
    · linear_combination -s * ew 1
  · ext i j
    fin_cases j <;> simp [Q, qj, Matrix.mul_apply, Fin.sum_univ_two] <;>
      fin_cases i <;> simp
    · linear_combination -s * ez 0
    · linear_combination -s * ez 1
    · linear_combination -s * ey 0
    · linear_combination -s * ey 1

/-- The quaternion representation of the genus two surface in `SL₂` is good: its stabiliser is
the centre and its orbit, cut out by `X² = Y² = -1` and `X Y = - Y X`, is closed. -/
theorem isGood_quaternions : quaternions.IsGood ∧ (goodLocus SL2 2).Nonempty := by
  suffices h : quaternions.IsGood from ⟨h, ⟨_, ⟨_, h, rfl⟩⟩⟩
  refine ⟨?_, fun h => ?_⟩
  · refine ⟨{f | ∀ σ ∈ Set.range (fun h => Representation.conj h quaternions), σ.eval f = 0},
      Set.ext fun σ => ⟨fun hσ f hf => hf σ hσ, fun hσ => ?_⟩⟩
    let X := funMat (Sum.inl 0)
    let Y := funMat (Sum.inr 0)
    -- matrix identities that hold on the orbit hold at `σ`
    have hid : ∀ F : Matrix (Fin 2) (Fin 2) (RepRing SL2 2),
        (∀ h, F.map (Representation.conj h quaternions).eval = 0) → F.map σ.eval = 0 :=
      fun F hF => Matrix.ext fun a b => hσ (F a b) (by
        rintro _ ⟨h, rfl⟩
        exact congrFun (congrFun (hF h) a) b)
    have horb : ∀ h i, mat ((Representation.conj h quaternions).1 i) =
        mat h * mat (quaternions.1 i) * mat h⁻¹ := fun h i => by
      simp [Representation.conj, mat_mul]
    have hinv : ∀ h : Points ℂ SL2 ℂ, mat h⁻¹ * mat h = 1 := fun h => by
      rw [← mat_mul, inv_mul_cancel, mat_one]
    have hinv' : ∀ h : Points ℂ SL2 ℂ, mat h * mat h⁻¹ = 1 := fun h => by
      rw [← mat_mul, mul_inv_cancel, mat_one]
    have hq : qi * qi = -1 ∧ qj * qj = -1 ∧ qi * qj = -(qj * qi) := by
      refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Complex.I_mul_I]
    have hcc : ∀ (h : Points ℂ SL2 ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ),
        mat h * M * mat h⁻¹ * (mat h * N * mat h⁻¹) = mat h * (M * N) * mat h⁻¹ := by
      intro h M N
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (mat h⁻¹) (mat h), hinv, Matrix.one_mul]
    have e1 : mat (σ.1 (.inl 0)) * mat (σ.1 (.inl 0)) = -1 := by
      have := hid (X * X + 1) fun h => by
        rw [Matrix.map_add _ (map_add _), Matrix.map_mul, map_funMat, horb,
          Matrix.map_one _ (map_zero _) (map_one _)]
        simp only [quaternions, Sum.elim_inl, if_true, mat_mkPt, hcc, hq.1]
        simp [hinv']
      rw [Matrix.map_add _ (map_add _), Matrix.map_mul, map_funMat,
        Matrix.map_one _ (map_zero _) (map_one _)] at this
      exact eq_neg_of_add_eq_zero_left this
    have e2 : mat (σ.1 (.inr 0)) * mat (σ.1 (.inr 0)) = -1 := by
      have := hid (Y * Y + 1) fun h => by
        rw [Matrix.map_add _ (map_add _), Matrix.map_mul, map_funMat, horb,
          Matrix.map_one _ (map_zero _) (map_one _)]
        simp only [quaternions, Sum.elim_inr, if_true, mat_mkPt, hcc, hq.2.1]
        simp [hinv']
      rw [Matrix.map_add _ (map_add _), Matrix.map_mul, map_funMat,
        Matrix.map_one _ (map_zero _) (map_one _)] at this
      exact eq_neg_of_add_eq_zero_left this
    have e3 : mat (σ.1 (.inl 0)) * mat (σ.1 (.inr 0)) =
        -(mat (σ.1 (.inr 0)) * mat (σ.1 (.inl 0))) := by
      have := hid (X * Y + Y * X) fun h => by
        rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_funMat, map_funMat,
          horb, horb]
        simp only [quaternions, Sum.elim_inr, Sum.elim_inl, if_true, mat_mkPt, hcc, hq.2.2]
        rw [← Matrix.add_mul, ← Matrix.mul_add, neg_add_cancel, Matrix.mul_zero, Matrix.zero_mul]
      rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_funMat,
        map_funMat] at this
      exact eq_neg_of_add_eq_zero_left this
    have e4 : mat (σ.1 (.inl 1)) = mat (σ.1 (.inr 0)) := by
      have := hid (funMat (.inl 1) - Y) fun h => by
        rw [Matrix.map_sub _ (map_sub _), map_funMat, map_funMat, horb, horb]
        simp [quaternions]
      rwa [Matrix.map_sub _ (map_sub _), map_funMat, map_funMat, sub_eq_zero] at this
    have e5 : mat (σ.1 (.inr 1)) = mat (σ.1 (.inl 0)) := by
      have := hid (funMat (.inr 1) - X) fun h => by
        rw [Matrix.map_sub _ (map_sub _), map_funMat, map_funMat, horb, horb]
        simp [quaternions]
      rwa [Matrix.map_sub _ (map_sub _), map_funMat, map_funMat, sub_eq_zero] at this
    obtain ⟨P, hP, hPi, hPj⟩ := exists_conj_quaternion e1 e2 e3
    refine ⟨mkPt P hP, Subtype.ext (funext fun i => ?_)⟩
    simp only [Representation.conj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [mul_inv_eq_iff_eq_mul, eq_mul_iff]
    rcases i with i | i <;> fin_cases i <;> simp [quaternions, mat_mkPt, e4, e5, hPi, hPj]
  · rw [Representation.conj_eq_self_iff, mem_center_iff_scalar]
    constructor
    · intro hfix
      have h1 := eq_mul_iff.1 (hfix (.inl 0))
      have h2 := eq_mul_iff.1 (hfix (.inr 0))
      simp only [quaternions, Sum.elim_inl, Sum.elim_inr, if_true, mat_mkPt] at h1 h2
      have a := congrFun (congrFun h1 0) 1
      have b := congrFun (congrFun h1 1) 0
      have c := congrFun (congrFun h2 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c
      refine ⟨mat h 0 0, ?_⟩
      have a' : mat h 0 1 = 0 := by
        refine (mul_eq_zero.1 (show mat h 0 1 * (2 * Complex.I) = 0 by linear_combination -a)).resolve_right ?_
        simp [Complex.I_ne_zero]
      have b' : mat h 1 0 = 0 := by
        refine (mul_eq_zero.1 (show mat h 1 0 * (2 * Complex.I) = 0 by linear_combination b)).resolve_right ?_
        simp [Complex.I_ne_zero]
      rw [eta_fin_two (mat h), a', b', c]
      simp
    · rintro hc i
      exact (Subgroup.mem_center_iff.1 ((mem_center_iff_scalar h).2 hc) _).symm

/-- The tuple `(diag (2, 1/2), diag (2, 1/2), u, u)` for a matrix `u = (1 t; 0 1)`. -/
def borelTuple (t : A) : Fin 2 ⊕ Fin 2 → Points ℂ SL2 A :=
  let d := mkPt !![algebraMap ℂ A 2, 0; 0, algebraMap ℂ A 2⁻¹]
    (by simp [det_fin_two, ← map_mul])
  let u := mkPt !![1, t; 0, 1] (by simp [det_fin_two])
  Sum.elim (fun n => if n = 0 then d else u) (fun n => if n = 0 then d else u)

theorem borelTuple_rel (t : A) : commutatorProduct (borelTuple t) = 1 := by
  simp [borelTuple, commutatorProduct, List.ofFn_succ]

/-- The representation in upper triangular matrices. -/
def borel (t : ℂ) : Representation SL2 2 := ⟨borelTuple t, borelTuple_rel t⟩

/-- A reducible representation of the genus two surface in `SL₂` with stabiliser the centre is
not good: its orbit has a diagonal representation in its closure. -/
theorem not_isGood_borel :
    (∀ h, Representation.conj h (borel 1) = borel 1 ↔ h ∈ Subgroup.center (Points ℂ SL2 ℂ)) ∧
      ¬ (borel 1).IsGood := by
  refine ⟨fun h => ?_, fun hgood => ?_⟩
  · rw [Representation.conj_eq_self_iff, mem_center_iff_scalar]
    constructor
    · intro hfix
      have h1 : mat h * !![2, 0; 0, 2⁻¹] = !![2, 0; 0, 2⁻¹] * mat h := by
        simpa [borel, borelTuple, mat_mkPt] using eq_mul_iff.1 (hfix (.inl 0))
      have h2 : mat h * !![1, 1; 0, 1] = !![1, 1; 0, 1] * mat h := by
        simpa [borel, borelTuple, mat_mkPt] using eq_mul_iff.1 (hfix (.inl 1))
      have a := congrFun (congrFun h1 0) 1
      have b := congrFun (congrFun h1 1) 0
      have c := congrFun (congrFun h2 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c
      refine ⟨mat h 0 0, ?_⟩
      have a' : mat h 0 1 = 0 := by linear_combination (2 / 3 : ℂ) * (-a)
      have b' : mat h 1 0 = 0 := by linear_combination (2 / 3 : ℂ) * b
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a', b']
      linear_combination -c
    · rintro hc i
      exact (Subgroup.mem_center_iff.1 ((mem_center_iff_scalar h).2 hc) _).symm
  · obtain ⟨⟨S, hS⟩, -⟩ := hgood
    -- the orbit contains the representations with `t ≠ 0`
    have hmem : ∀ t : ℂ, t ≠ 0 → borel t ∈ Set.range fun h => Representation.conj h (borel 1) := by
      intro t ht
      obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = t := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
      have hs0 : s ≠ 0 := by rintro rfl; simp [eq_comm, ht] at hs
      refine ⟨mkPt !![s, 0; 0, s⁻¹] (by simp [det_fin_two, hs0]), Subtype.ext (funext fun i => ?_)⟩
      simp only [Representation.conj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [mul_inv_eq_iff_eq_mul, eq_mul_iff]
      have hu : s = t * s⁻¹ := by rw [← hs]; field_simp
      rcases i with i | i <;> fin_cases i <;> simp [borel, borelTuple, mat_mkPt] <;>
        first | exact hu | exact ⟨mul_comm _ _, mul_comm _ _⟩
    let P := repLift (borelTuple (Polynomial.X : Polynomial ℂ)) (borelTuple_rel _)
    have heval : ∀ (t : ℂ), (Polynomial.aeval t).comp P = (borel t).eval := by
      intro t
      refine repRing_algHom_ext fun i => ?_
      rw [Representation.map_eval_repPoint, map_comp_of_eq _ (map_repPoint_repLift _ _ i)]
      refine mat_injective ?_
      ext a b
      rcases i with i | i <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [borel, borelTuple, mat, mkPt]
    have hzero : borel 0 ∈ {σ : Representation SL2 2 | ∀ f ∈ S, σ.eval f = 0} := by
      intro f hf
      have hp : P f = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
          (Set.finite_singleton (0 : ℂ)).infinite_compl)
        intro t ht
        have h' : borel t ∈ {σ : Representation SL2 2 | ∀ f ∈ S, σ.eval f = 0} := hS ▸ hmem t ht
        have h := h' f hf
        rw [← heval, AlgHom.comp_apply] at h
        simpa [Polynomial.IsRoot] using h
      rw [← heval, AlgHom.comp_apply, hp, map_zero]
    rw [← hS] at hzero
    obtain ⟨h, hh⟩ := hzero
    have h2 := congrArg (fun σ : Representation SL2 2 => σ.1 (.inl 1)) hh
    simp only [Representation.conj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h2
    rw [mul_inv_eq_iff_eq_mul, eq_mul_iff] at h2
    replace h2 : mat h * !![1, 1; 0, 1] = !![1, 0; 0, 1] * mat h := by
      simpa [borel, borelTuple, mat_mkPt] using h2
    have d := det_mat h
    have h3 := congrFun (congrFun h2 0) 1
    have h4 := congrFun (congrFun h2 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h3 h4
    rw [det_fin_two, h3, h4] at d
    simp at d

/-- The condition of closed orbit is not automatic: some representation has the centre as its
stabiliser and is not good. -/
theorem exists_center_stabiliser_not_isGood :
    ∃ ρ : Representation (HopfAlgebra.SpecialLinearFunctions ℂ 2) 2,
      (∀ h, Representation.conj h ρ = ρ ↔
          h ∈ Subgroup.center (Points ℂ (HopfAlgebra.SpecialLinearFunctions ℂ 2) ℂ)) ∧
        ¬ ρ.IsGood :=
  ⟨borel 1, not_isGood_borel⟩

/-- The homomorphism from the surface group to the matrices of determinant one that belongs to a
representation in `SL₂`. -/
def matrixHom (ρ : Representation SL2 g) : SurfaceGroup g →* SpecialLinearGroup (Fin 2) ℂ where
  toFun w := ⟨mat (representationEquivHom ρ w), det_mat _⟩
  map_one' := Subtype.ext ((congrArg mat (map_one _)).trans mat_one)
  map_mul' v w := Subtype.ext ((congrArg mat (map_mul _ v w)).trans (mat_mul _ _))

/-- The trace of an element of the surface group is an invariant function on the representations
in `SL₂`. -/
theorem exists_invariant_eq_trace (w : SurfaceGroup g) :
    ∃ f ∈ CoordinateRing SL2 g, ∀ ρ : Representation SL2 g,
      ρ.eval f = CharacterVariety.character (matrixHom ρ) w := by
  let τ : SurfaceGroup g →* Points ℂ SL2 (RepRing SL2 g) :=
    PresentedGroup.toGroup (f := repPoint SL2 g) fun r hr => by
      rw [Set.mem_singleton_iff.1 hr, commutatorProduct_of_eq_relator, commutatorProduct_repPoint]
  have hτ : ∀ i, τ (PresentedGroup.of i) = repPoint SL2 g i := fun i => PresentedGroup.toGroup.of _
  have hmat : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
      (φ : A →ₐ[ℂ] B) (p : Points ℂ SL2 A), φ (mat p).trace = (mat (Points.map φ p)).trace :=
    fun φ p => by simp [Matrix.trace_fin_two, mat]
  refine ⟨(mat (τ w)).trace, ?_, fun ρ => ?_⟩
  · have h1 : (Points.map (conjAction SL2 g)).comp τ =
        (MulAut.conj (conjugator SL2 g)).toMonoidHom.comp
          ((Points.map Algebra.TensorProduct.includeLeft).comp τ) :=
      PresentedGroup.ext fun i => by
        simp only [MonoidHom.comp_apply, hτ, map_conjAction_repPoint]
        rfl
    change conjAction SL2 g _ = Algebra.TensorProduct.includeLeft _
    rw [hmat, hmat, show Points.map (conjAction SL2 g) (τ w) = _ from DFunLike.congr_fun h1 w]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mat_mul]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← mat_mul, inv_mul_cancel, mat_one,
      Matrix.one_mul]
  · have h1 : (Points.map ρ.eval).comp τ = representationEquivHom ρ :=
      PresentedGroup.ext fun i => by
        rw [MonoidHom.comp_apply, hτ, Representation.map_eval_repPoint]
        exact congrFun (congrArg Subtype.val (representationEquivHom.symm_apply_apply ρ).symm) i
    rw [hmat, show Points.map ρ.eval (τ w) = _ from DFunLike.congr_fun h1 w]
    rfl

/-- Representations in `SL₂` with the same character, as a point of the character variety, have
the same character as a trace function. -/
theorem trace_character_eq {ρ σ : Representation SL2 g} (h : ρ.character = σ.character) :
    CharacterVariety.character (matrixHom ρ) = CharacterVariety.character (matrixHom σ) := by
  funext w
  obtain ⟨f, hf, hw⟩ := exists_invariant_eq_trace w
  let k : CoordinateRing SL2 g := ⟨f, hf⟩ - algebraMap ℂ _ (ρ.eval f)
  have hk : ∀ π : Representation SL2 g, k ∈ π.character.asIdeal ↔ π.eval f = ρ.eval f := fun π => by
    simp [k, Representation.character, RingHom.mem_ker, sub_eq_zero]
  rw [← hw, ← hw]
  exact ((hk σ).1 (h ▸ (hk ρ).2 rfl)).symm

/-- Representations in `SL₂` with the same character have the same traces of the loops and of their
products. -/
theorem trace_eq_of_character_eq {ρ σ : Representation SL2 2} (h : ρ.character = σ.character)
    (i j : Fin 2 ⊕ Fin 2) : (mat (ρ.1 i)).trace = (mat (σ.1 i)).trace ∧
      (mat (ρ.1 i) * mat (ρ.1 j)).trace = (mat (σ.1 i) * mat (σ.1 j)).trace := by
  have hof (π : Representation SL2 2) (i : Fin 2 ⊕ Fin 2) :
      (matrixHom π (PresentedGroup.of i)).1 = mat (π.1 i) :=
    congrArg mat (congrFun (congrArg Subtype.val (representationEquivHom.symm_apply_apply π)) i)
  have key := trace_character_eq h
  have h1 := congrFun key (PresentedGroup.of i)
  have h2 := congrFun key (PresentedGroup.of i * PresentedGroup.of j)
  simp only [CharacterVariety.character, map_mul, SpecialLinearGroup.coe_mul, hof] at h1 h2
  exact ⟨h1, h2⟩

/-- A matrix of determinant one and trace `5/2` is conjugate to `diag (2, 1/2)`. -/
theorem exists_diagonal {X : Matrix (Fin 2) (Fin 2) ℂ} (hd : X.det = 1) (ht : X.trace = 5 / 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det = 1 ∧ P * !![2, 0; 0, 2⁻¹] = X * P := by
  suffices h : ∃ Q : Matrix (Fin 2) (Fin 2) ℂ, Q.det ≠ 0 ∧ Q * !![2, 0; 0, 2⁻¹] = X * Q by
    obtain ⟨Q, hQ, e⟩ := h
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = Q.det⁻¹ := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
    exact ⟨s • Q, by rw [det_smul, Fintype.card_fin, hs, inv_mul_cancel₀ hQ],
      by rw [Matrix.smul_mul, e, Matrix.mul_smul]⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two X⟩
  rw [det_fin_two_of] at hd
  rw [trace_fin_two_of] at ht
  have hE {p q r s p' q' r' s' : ℂ} (h₁ : p = p') (h₂ : q = q') (h₃ : r = r') (h₄ : s = s') :
      !![p, q; r, s] = !![p', q'; r', s'] := by rw [h₁, h₂, h₃, h₄]
  by_cases h : c = 0
  · by_cases h' : b = 0
    · subst h h'
      have : (a - 2) * (a - 2⁻¹) = 0 := by linear_combination -hd + a * ht
      rcases mul_eq_zero.1 this with h2 | h2
      · exact ⟨1, by simp, by
          rw [sub_eq_zero.1 h2, show d = 2⁻¹ by linear_combination ht - h2, Matrix.one_mul,
            Matrix.mul_one]⟩
      · refine ⟨!![0, 1; 1, 0], by simp, ?_⟩
        rw [sub_eq_zero.1 h2, show d = 2 by linear_combination ht - h2]
        simp
    · refine ⟨!![b, b; 2 - a, 2⁻¹ - a], ?_, ?_⟩
      · rw [det_fin_two_of]
        intro h0
        exact h' (by linear_combination (-2 / 3 : ℂ) * h0)
      · rw [mul_fin_two, mul_fin_two]
        exact hE (by ring) (by ring) (by linear_combination hd - 2 * ht)
          (by linear_combination hd - 2⁻¹ * ht)
  · refine ⟨!![2 - d, 2⁻¹ - d; c, c], ?_, ?_⟩
    · rw [det_fin_two_of]
      intro h0
      exact h (by linear_combination (2 / 3 : ℂ) * h0)
    · rw [mul_fin_two, mul_fin_two]
      exact hE (by linear_combination hd - 2 * ht) (by linear_combination hd - 2⁻¹ * ht)
        (by ring) (by ring)

/-- The tuple `(diag (a, 1/a), diag (a, 1/a), u s, u t)` for the matrices `u r = (1 r; 0 1)`. -/
def triTuple {A : Type*} [CommRing A] [Algebra ℂ A] (a : ℂˣ) (s t : A) :
    Fin 2 ⊕ Fin 2 → Points ℂ SL2 A :=
  let d := mkPt !![algebraMap ℂ A a, 0; 0, algebraMap ℂ A ↑a⁻¹] (by
    rw [det_fin_two_of, ← map_mul, a.mul_inv, map_one, mul_zero, sub_zero])
  let u (r : A) := mkPt !![1, r; 0, 1] (by simp)
  Sum.elim (fun n => if n = 0 then d else u s) (fun n => if n = 0 then d else u t)

/-- The tuple satisfies the relation of the surface group. -/
theorem triTuple_rel {A : Type*} [CommRing A] [Algebra ℂ A] (a : ℂˣ) (s t : A) :
    commutatorProduct (triTuple a s t) = 1 := by
  have h : ∀ p q : Points ℂ SL2 A, p * q = q * p → ⁅p, q⁆ = 1 := fun p q h =>
    commutatorElement_eq_one_iff_mul_comm.2 h
  have e := h (triTuple a s t (.inl 1)) (triTuple a s t (.inr 1)) (eq_mul_iff.2 (by
    simp [triTuple, mat_mkPt, add_comm]))
  simpa [triTuple, commutatorProduct, List.ofFn_succ] using e

/-- The representation in upper triangular matrices with two parameters. -/
def tri (a : ℂˣ) (s t : ℂ) : Representation SL2 2 := ⟨triTuple a s t, triTuple_rel a s t⟩

/-- A representation conjugate to one in upper triangular matrices is not good: with its orbit
closed it would be conjugate to a diagonal one, which all diagonal matrices fix. -/
theorem not_isGood_of_conj_eq_tri {ρ : Representation SL2 2} {k : Points ℂ SL2 ℂ} {a : ℂˣ}
    {s t : ℂ} (h : Representation.conj k ρ = tri a s t) : ¬ ρ.IsGood := by
  rintro ⟨⟨S, hS⟩, hstab⟩
  have hcc (p q : Points ℂ SL2 ℂ) (σ : Representation SL2 2) :
      Representation.conj p (Representation.conj q σ) = Representation.conj (p * q) σ :=
    Subtype.ext (funext fun i => by simp [Representation.conj, mul_assoc])
  have hmem (r : ℂ) (hr : r ≠ 0) :
      tri a (r * s) (r * t) ∈ Set.range fun h => Representation.conj h ρ := by
    obtain ⟨q, hq⟩ : ∃ q : ℂ, q ^ 2 = r := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
    have hq0 : q ≠ 0 := by rintro rfl; simp [eq_comm, hr] at hq
    refine ⟨mkPt !![q, 0; 0, q⁻¹] (by simp [hq0]) * k, ?_⟩
    dsimp only
    rw [← hcc, h]
    refine Subtype.ext (funext fun i => ?_)
    simp only [Representation.conj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [mul_inv_eq_iff_eq_mul, eq_mul_iff]
    have hu (x : ℂ) : q * x = r * x * q⁻¹ := by rw [← hq]; field_simp
    rcases i with i | i <;> fin_cases i <;> simp [tri, triTuple, mat_mkPt] <;>
      first | exact hu _ | exact ⟨mul_comm _ _, mul_comm _ _⟩
  let P := repLift (triTuple a (Polynomial.X * Polynomial.C s) (Polynomial.X * Polynomial.C t))
    (triTuple_rel _ _ _)
  have heval (r : ℂ) : (Polynomial.aeval r).comp P = (tri a (r * s) (r * t)).eval := by
    refine repRing_algHom_ext fun i => ?_
    rw [Representation.map_eval_repPoint, map_comp_of_eq _ (map_repPoint_repLift _ _ i)]
    refine mat_injective ?_
    ext x y
    rcases i with i | i <;> fin_cases i <;> fin_cases x <;> fin_cases y <;>
      simp [tri, triTuple, mat, mkPt] <;> exact mul_comm _ _
  have hzero : tri a 0 0 ∈ {σ : Representation SL2 2 | ∀ f ∈ S, σ.eval f = 0} := by
    intro f hf
    have hp : P f = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
        (Set.finite_singleton (0 : ℂ)).infinite_compl)
      intro r hr
      have h' : tri a (r * s) (r * t) ∈ {σ : Representation SL2 2 | ∀ f ∈ S, σ.eval f = 0} :=
        hS ▸ hmem r hr
      have h := h' f hf
      rw [← heval, AlgHom.comp_apply] at h
      simpa [Polynomial.IsRoot] using h
    have h0 := heval 0
    rw [zero_mul, zero_mul] at h0
    rw [← h0, AlgHom.comp_apply, hp, map_zero]
  rw [← hS] at hzero
  obtain ⟨l, hl⟩ := hzero
  dsimp only at hl
  let e : Points ℂ SL2 ℂ := mkPt !![2, 0; 0, 2⁻¹] (by simp)
  have he : Representation.conj e (tri a 0 0) = tri a 0 0 := by
    refine (Representation.conj_eq_self_iff e _).2 fun i => eq_mul_iff.2 ?_
    rcases i with i | i <;> fin_cases i <;> simp [e, tri, triTuple, mat_mkPt, mul_comm]
  rw [← hl, hcc] at he
  have hfix : Representation.conj (l⁻¹ * (e * l)) ρ = ρ := by
    rw [← hcc, he, hcc, inv_mul_cancel]
    exact Subtype.ext (funext fun i => by simp [Representation.conj])
  have hc := (hstab _).1 hfix
  have hec : e ∈ Subgroup.center (Points ℂ SL2 ℂ) := by
    have := (inferInstance : (Subgroup.center (Points ℂ SL2 ℂ)).Normal).conj_mem _ hc l
    simpa [mul_assoc] using this
  obtain ⟨c, hc⟩ := (mem_center_iff_scalar e).1 hec
  rw [mat_mkPt] at hc
  have h0 := congrFun (congrFun hc 0) 0
  have h1 := congrFun (congrFun hc 1) 1
  simp at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- A representation with the matrices `diag (a, 1/a)`, `(a b; 0 1/a)`, `u s` and `u t` is the one
with `b = 0`, as the first two commute. -/
theorem eq_tri {σ : Representation SL2 2} {a : ℂˣ} (ha : (a : ℂ) ≠ ↑a⁻¹) {b s t : ℂ}
    (h0 : mat (σ.1 (.inl 0)) = !![(a : ℂ), 0; 0, ↑a⁻¹])
    (h1 : mat (σ.1 (.inr 0)) = !![(a : ℂ), b; 0, ↑a⁻¹])
    (h2 : mat (σ.1 (.inl 1)) = !![1, s; 0, 1]) (h3 : mat (σ.1 (.inr 1)) = !![1, t; 0, 1]) :
    σ = tri a s t := by
  have e : ⁅σ.1 (.inl 1), σ.1 (.inr 1)⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.2 (eq_mul_iff.2 (by rw [h2, h3]; simp [add_comm]))
  have hr : ⁅σ.1 (.inl 0), σ.1 (.inr 0)⁆ = 1 := by
    simpa [commutatorProduct, List.ofFn_succ, e] using σ.2
  have hb := congrFun (congrFun (eq_mul_iff.1 (commutatorElement_eq_one_iff_mul_comm.1 hr)) 0) 1
  rw [h0, h1] at hb
  have hb0 : b = 0 := by
    simp only [mul_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
    exact (mul_eq_zero.1 (show ((a : ℂ) - ↑a⁻¹) * b = 0 by linear_combination hb)).resolve_left
      (sub_ne_zero.2 ha)
  refine Subtype.ext (funext fun i => mat_injective ?_)
  rcases i with i | i <;> fin_cases i <;> simp [tri, triTuple, mat_mkPt, h0, h1, h2, h3, hb0]

/-- A representation in the class of `borel 1` is conjugate to one in triangular matrices. -/
theorem exists_conj_eq_tri {ρ : Representation SL2 2} (h : ρ.character = (borel 1).character) :
    ∃ k a s t, Representation.conj k ρ = tri a s t := by
  obtain ⟨P, hP, e⟩ := exists_diagonal (det_mat (ρ.1 (.inl 0)))
    ((trace_eq_of_character_eq h (.inl 0) (.inl 0)).1.trans (by
      simp [borel, borelTuple, mat_mkPt]; norm_num))
  let k := (mkPt P hP)⁻¹
  let σ := Representation.conj k ρ
  have T := trace_eq_of_character_eq ((Representation.character_conj k ρ).trans h)
  have h0 : mat (σ.1 (.inl 0)) = !![2, 0; 0, 2⁻¹] := by
    have : σ.1 (.inl 0) = mkPt !![2, 0; 0, 2⁻¹] (by simp) := by
      simp only [σ, k, Representation.conj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_mul_iff, mat_mkPt, mat_mkPt, e]
    rw [this, mat_mkPt]
  have hE (i) : ∃ p q r s : ℂ, mat (σ.1 i) = !![p, q; r, s] ∧ p * s - q * r = 1 :=
    ⟨_, _, _, _, eta_fin_two _, by rw [← det_fin_two, det_mat]⟩
  obtain ⟨b₁, b₂, b₃, b₄, hb, db⟩ := hE (.inr 0)
  obtain ⟨c₁, c₂, c₃, c₄, hc, dc⟩ := hE (.inl 1)
  obtain ⟨e₁, e₂, e₃, e₄, he, de⟩ := hE (.inr 1)
  have tb := T (.inr 0) (.inl 0)
  have tc := T (.inl 1) (.inl 0)
  have te := T (.inr 1) (.inl 0)
  have tbc := (T (.inr 0) (.inl 1)).2
  have tbe := (T (.inr 0) (.inr 1)).2
  have tce := (T (.inl 1) (.inr 1)).2
  simp [σ, h0, hb, hc, he, borel, borelTuple, mat_mkPt] at tb tc te tbc tbe tce
  have b1 : b₁ = 2 := by linear_combination (2 / 3 : ℂ) * tb.2 - (1 / 3 : ℂ) * tb.1
  have b4 : b₄ = 2⁻¹ := by linear_combination tb.1 - b1
  have c1 : c₁ = 1 := by linear_combination (2 / 3 : ℂ) * tc.2 - (1 / 3 : ℂ) * tc.1
  have c4 : c₄ = 1 := by linear_combination tc.1 - c1
  have e1 : e₁ = 1 := by linear_combination (2 / 3 : ℂ) * te.2 - (1 / 3 : ℂ) * te.1
  have e4 : e₄ = 1 := by linear_combination te.1 - e1
  subst b1 b4 c1 c4 e1 e4
  have key : (b₃ = 0 ∧ c₃ = 0 ∧ e₃ = 0) ∨ (b₂ = 0 ∧ c₂ = 0 ∧ e₂ = 0) := by
    have hk {x₂ x₃ y₂ y₃ : ℂ} (hx : x₂ ≠ 0) (h : x₂ * x₃ = 0) (h' : x₂ * y₃ + x₃ * y₂ = 0) :
        x₃ = 0 ∧ y₃ = 0 := by
      have h3 := (mul_eq_zero.1 h).resolve_left hx
      rw [h3, zero_mul, add_zero] at h'
      exact ⟨h3, (mul_eq_zero.1 h').resolve_left hx⟩
    have hbb : b₂ * b₃ = 0 := by linear_combination -db
    have hcc : c₂ * c₃ = 0 := by linear_combination -dc
    have hee : e₂ * e₃ = 0 := by linear_combination -de
    have hcb : c₂ * b₃ + c₃ * b₂ = 0 := by linear_combination tbc
    have hce : c₂ * e₃ + c₃ * e₂ = 0 := by linear_combination tce
    have heb : e₂ * b₃ + e₃ * b₂ = 0 := by linear_combination tbe
    have hec : e₂ * c₃ + e₃ * c₂ = 0 := by linear_combination tce
    have hbc : b₂ * c₃ + b₃ * c₂ = 0 := by linear_combination tbc
    have hbe : b₂ * e₃ + b₃ * e₂ = 0 := by linear_combination tbe
    by_cases hb2 : b₂ = 0
    · by_cases hc2 : c₂ = 0
      · by_cases he2 : e₂ = 0
        · exact .inr ⟨hb2, hc2, he2⟩
        · exact .inl ⟨(hk he2 hee heb).2, (hk he2 hee hec).symm⟩
      · exact .inl ⟨(hk hc2 hcc hcb).2, hk hc2 hcc hce⟩
    · exact .inl ⟨(hk hb2 hbb hbc).1, (hk hb2 hbb hbc).2, (hk hb2 hbb hbe).2⟩
  rcases key with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨k, Units.mk0 2 two_ne_zero, c₂, e₂, eq_tri (by norm_num) (by simpa using h0)
      (by simpa using hb) hc he⟩
  · have hq (i) (p r s : ℂ) (h : mat (σ.1 i) = !![p, 0; r, s]) :
        mat ((Representation.conj (mkPt qj det_qj) σ).1 i) = !![s, -r; 0, p] := by
      have h' : (Representation.conj (mkPt qj det_qj) σ).1 i * mkPt qj det_qj =
          mkPt qj det_qj * σ.1 i := by simp [Representation.conj]
      have h'' := eq_mul_iff.1 h'
      rw [mat_mkPt, h] at h''
      have hj : qj * !![0, -1; 1, 0] = 1 := by simp [one_fin_two]
      rw [← Matrix.mul_one (mat _), ← hj, ← Matrix.mul_assoc, h'']
      simp
    refine ⟨mkPt qj det_qj * k, Units.mk0 2⁻¹ (by norm_num), -c₃, -e₃, ?_⟩
    have := eq_tri (σ := Representation.conj (mkPt qj det_qj) σ) (a := Units.mk0 2⁻¹ (by norm_num))
      (by norm_num) (by simpa using hq _ _ _ _ h0) (by simpa using hq _ _ _ _ hb)
      (hq _ _ _ _ hc) (hq _ _ _ _ he)
    rw [← this]
    exact Subtype.ext (funext fun i => by simp [σ, Representation.conj, mul_assoc])

/-- **The class of a representation whose stabiliser is the centre need not be good**: all
representations in the class of `borel 1` are reducible. -/
theorem character_borel_notMem_goodLocus : (borel 1).character ∉ goodLocus SL2 2 := by
  rintro ⟨ρ, hρ, h⟩
  obtain ⟨k, a, s, t, e⟩ := exists_conj_eq_tri h
  exact not_isGood_of_conj_eq_tri e hρ

/-- The condition of closed orbit is needed for the good locus as well: some representation has the
centre as its stabiliser, and its class is not that of a good one. -/
theorem exists_center_stabiliser_character_notMem_goodLocus :
    ∃ ρ : Representation (HopfAlgebra.SpecialLinearFunctions ℂ 2) 2,
      (∀ h, Representation.conj h ρ = ρ ↔
          h ∈ Subgroup.center (Points ℂ (HopfAlgebra.SpecialLinearFunctions ℂ 2) ℂ)) ∧
        ρ.character ∉ goodLocus (HopfAlgebra.SpecialLinearFunctions ℂ 2) 2 :=
  ⟨borel 1, not_isGood_borel.1, character_borel_notMem_goodLocus⟩

end SpecialLinear

end ChainFactorization.ClassicalCharacterVariety

end
