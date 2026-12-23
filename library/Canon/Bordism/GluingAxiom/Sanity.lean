/-
Tests for the gluing axiom of a field theory.
-/
import Canon.Bordism.EulerTheory
import Canon.Bordism.GluingAxiom
import Canon.Bordism.PositivePoint
import Canon.Bordism.TQFT
import Canon.Bordism.VacuumExpectation
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.CategoryTheory.PartialTraceLoop
import Canon.Lemmas.Pivotal.Cabling
import Canon.Lemmas.YangBaxter.PartialTrace
import Canon.YangBaxter.PartialTrace

/-!
# Tests for `Canon.Bordism.GluingAxiom`

The diagonal blocks: the block of a tensor product `u ⊗ h` at `i` is `h` times the diagonal
entry of `u`; the sum of the blocks over a finite basis is `tr u • h` for `u ⊗ h` and the
identity for the exchange of the two factors of `V ⊗ V`; it does not depend on the basis, and
for an endomorphism it is the partial trace `YangBaxter.partialTraceRight` over `V`, after the
exchange of the two factors.

The self-gluing: the cylinder is the identity and the two bent cylinders satisfy the zigzag
identities; the self-gluing is the left partial trace of the rigid bordism category; it is
natural in the two ends which are not glued; the self-gluing of the exchange of two copies of
`S` is the identity of `S`; the Euler characteristic of a self-gluing of `W` along `S` is
`χ(W) - χ(S)`, and that of a self-gluing of the cylinder over `S ⊔ A` is `χ(A)`.

The axiom: every topological quantum field theory, a symmetric monoidal functor, satisfies it
for its tensor comparisons, in particular the Euler characteristic theories and the theories of
colourings.  A theory which satisfies it sends the self-gluing of `f` to the sum of the diagonal
blocks over any finite basis, has finite-dimensional state spaces as soon as one of them is
nonzero, and sends the self-gluing of the identity of `S ⊔ A` to `dim Φ(S)` times the identity.
When the two glued ends are the only ends, a theory sends the self-gluing to the trace; read as
a closed manifold, its vacuum expectation value is the trace.

The trivial theory, the constant functor at the complex line, satisfies the axiom for the
multiplication of the line, and fails it when the comparison isomorphisms are doubled on the
pairs whose second manifold is empty.  A theory with a nonzero state space and a state space of
infinite dimension fails the axiom: so does the constant functor at the space of finitely
supported sequences, for every choice of the comparison isomorphisms.
-/

namespace BordismB.GluingAxiomSanity

open CategoryTheory MonoidalCategory AlgebraicTopology SatisfiesGluingAxiom
open scoped TensorProduct

variable {m : ℕ}

/-! ### Diagonal blocks -/

section diagonalBlock

variable {V A B : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] {ι : Type*} (v : Module.Basis ι ℂ V)

/-- The diagonal block at `i` sends `a` to `g (vᵢ ⊗ a)` with its first factor replaced by its
`i`-th coordinate. -/
theorem diagonalBlock_apply (g : V ⊗[ℂ] A →ₗ[ℂ] V ⊗[ℂ] B) (i : ι) (a : A) :
    diagonalBlock v g i a =
      TensorProduct.lid ℂ B ((v.coord i).rTensor B (g (v i ⊗ₜ[ℂ] a))) :=
  rfl

/-- The diagonal block of a tensor product `u ⊗ h` at `i` is `h` times the diagonal entry of `u`
at `i`. -/
theorem diagonalBlock_map (u : V →ₗ[ℂ] V) (h : A →ₗ[ℂ] B) (i : ι) :
    diagonalBlock v (TensorProduct.map u h) i = v.coord i (u (v i)) • h := by
  ext a
  simp [diagonalBlock]

/-- The diagonal blocks of a sum are the sums of the diagonal blocks. -/
theorem diagonalBlock_add (g g' : V ⊗[ℂ] A →ₗ[ℂ] V ⊗[ℂ] B) (i : ι) :
    diagonalBlock v (g + g') i = diagonalBlock v g i + diagonalBlock v g' i := by
  ext a
  simp [diagonalBlock]

/-- The diagonal blocks in a basis with its indices renamed are the diagonal blocks in the
basis. -/
theorem diagonalBlock_reindex {κ : Type*} (e : ι ≃ κ) (g : V ⊗[ℂ] A →ₗ[ℂ] V ⊗[ℂ] B) (j : κ) :
    diagonalBlock (v.reindex e) g j = diagonalBlock v g (e.symm j) := by
  have hc : (v.reindex e).coord j = v.coord (e.symm j) := by
    ext x
    simp
  simp only [diagonalBlock, hc, Module.Basis.reindex_apply]

/-- The sum of the diagonal blocks of a tensor product `u ⊗ h` is `tr u • h`. -/
theorem sum_diagonalBlock_map [Fintype ι] (u : V →ₗ[ℂ] V) (h : A →ₗ[ℂ] B) :
    ∑ i, diagonalBlock v (TensorProduct.map u h) i = LinearMap.trace ℂ V u • h := by
  classical
  simp only [diagonalBlock_map, ← Finset.sum_smul]
  rw [LinearMap.trace_eq_matrix_trace ℂ v u, Matrix.trace]
  simp [LinearMap.toMatrix_apply]

/-- The sum of the diagonal blocks of the exchange of the two factors of `V ⊗ V` is the
identity of `V`. -/
theorem sum_diagonalBlock_comm [Fintype ι] :
    ∑ i, diagonalBlock v (TensorProduct.comm ℂ V V).toLinearMap i = LinearMap.id := by
  ext a
  simp [diagonalBlock, v.sum_repr]

/-- The sum of the diagonal blocks does not depend on the basis. -/
theorem sum_diagonalBlock_eq [Fintype ι] {κ : Type*} [Fintype κ] (w : Module.Basis κ ℂ V)
    (g : V ⊗[ℂ] A →ₗ[ℂ] V ⊗[ℂ] B) : ∑ i, diagonalBlock v g i = ∑ j, diagonalBlock w g j := by
  ext a
  simp only [LinearMap.sum_apply, diagonalBlock_apply]
  exact TensorProduct.sum_lid_rTensor_coord_eq v w g a

/-- For an endomorphism `g` of `V ⊗ A`, with `V` and `A` of finite dimension, the sum of the
diagonal blocks is the partial trace of `g` over `V`: the partial trace over the second factor
of `g` read on `A ⊗ V`. -/
theorem sum_diagonalBlock_eq_partialTraceRight [Fintype ι] [Module.Finite ℂ V]
    [Module.Finite ℂ A] (g : V ⊗[ℂ] A →ₗ[ℂ] V ⊗[ℂ] A) :
    ∑ i, diagonalBlock v g i =
      YangBaxter.partialTraceRight ℂ A V ((TensorProduct.comm ℂ V A).toLinearMap ∘ₗ g ∘ₗ
        (TensorProduct.comm ℂ V A).symm.toLinearMap) := by
  have key : ∀ X : Module.End ℂ (A ⊗[ℂ] V),
      ∑ i, diagonalBlock v ((TensorProduct.comm ℂ V A).symm.toLinearMap ∘ₗ X ∘ₗ
        (TensorProduct.comm ℂ V A).toLinearMap) i = YangBaxter.partialTraceRight ℂ A V X := by
    intro X
    induction X using YangBaxter.end_tensor_induction with
    | hmap f u =>
      have h : (TensorProduct.comm ℂ V A).symm.toLinearMap ∘ₗ TensorProduct.map f u ∘ₗ
          (TensorProduct.comm ℂ V A).toLinearMap = TensorProduct.map u f := by
        ext x a
        simp
      rw [h, sum_diagonalBlock_map, YangBaxter.partialTraceRight_map]
    | hadd X Y hX hY =>
      rw [map_add, ← hX, ← hY, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← diagonalBlock_add, LinearMap.add_comp, LinearMap.comp_add]
  rw [← key]
  congr 1
  ext i : 1
  congr 1
  ext x a
  simp

end diagonalBlock

/-! ### The self-gluing -/

section selfGlue

variable {S A B : ClosedOrientedManifold m}

/-- The class of the cylinder over `S` is the identity of `S`. -/
theorem mk_cylinder (S : ClosedOrientedManifold m) : (Hom.mk (cylinder S) : S ⟶ S) = 𝟙 S :=
  rfl

/-- The two bent cylinders over `S`, glued along the end `S̄`, give the cylinder over `S`: the
first zigzag identity. -/
theorem mk_bendIn_whiskerRight_comp_whiskerLeft_mk_bendOut (S : ClosedOrientedManifold m) :
    (Hom.mk (cylinder S).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ S ⊗ S.reverse) ▷ S ≫
        (α_ S S.reverse S).hom ≫
        S ◁ (Hom.mk (cylinder S).bendOut : S.reverse ⊗ S ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      (λ_ S).hom ≫ (ρ_ S).inv :=
  ExactPairing.evaluation_coevaluation S S.reverse

/-- The two bent cylinders over `S`, glued along the end `S`, give the cylinder over `S̄`: the
second zigzag identity. -/
theorem whiskerLeft_mk_bendIn_comp_mk_bendOut_whiskerRight (S : ClosedOrientedManifold m) :
    S.reverse ◁ (Hom.mk (cylinder S).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ S ⊗ S.reverse) ≫
        (α_ S.reverse S S.reverse).inv ≫
        (Hom.mk (cylinder S).bendOut : S.reverse ⊗ S ⟶ 𝟙_ (ClosedOrientedManifold m)) ▷
          S.reverse =
      (ρ_ S.reverse).hom ≫ (λ_ S.reverse).inv :=
  ExactPairing.coevaluation_evaluation S S.reverse

/-- The self-gluing is the left partial trace of the bordism category over `S`, for the duality
of `S` with `S̄` given by the bent cylinders and the duality of `S̄` with `S` obtained from it by
the symmetry. -/
theorem selfGlue_eq_leftPartialTrace (f : S ⊗ A ⟶ S ⊗ B) :
    selfGlue f = @Pivotal.leftPartialTrace _ _ _ S S.reverse _
      (BraidedCategory.exactPairing_swap S S.reverse) A B f := by
  let _ := BraidedCategory.exactPairing_swap S S.reverse
  have hη : η_ S.reverse S = η_ S S.reverse ≫ (β_ S S.reverse).hom := by
    change η_ S S.reverse ≫ (β_ S.reverse S).inv = _
    rw [SymmetricCategory.braiding_swap_eq_inv_braiding]
  unfold selfGlue Pivotal.leftPartialTrace
  rw [hη]
  rfl

/-- A class glued to the incoming end `A` which is not glued to itself may be glued before or
after the self-gluing. -/
theorem selfGlue_whiskerLeft_comp {A' : ClosedOrientedManifold m} (a : A' ⟶ A)
    (f : S ⊗ A ⟶ S ⊗ B) : selfGlue (S ◁ a ≫ f) = a ≫ selfGlue f := by
  let _ := BraidedCategory.exactPairing_swap S S.reverse
  simp only [selfGlue_eq_leftPartialTrace]
  exact Pivotal.leftPartialTrace_comp_left S S.reverse a f

/-- A class glued to the outgoing end `B` which is not glued to itself may be glued before or
after the self-gluing. -/
theorem selfGlue_comp_whiskerLeft {B' : ClosedOrientedManifold m} (f : S ⊗ A ⟶ S ⊗ B)
    (b : B ⟶ B') : selfGlue (f ≫ S ◁ b) = selfGlue f ≫ b := by
  let _ := BraidedCategory.exactPairing_swap S S.reverse
  simp only [selfGlue_eq_leftPartialTrace]
  exact Pivotal.leftPartialTrace_comp_right S S.reverse f b

/-- The exchange of two copies of `S`, two cylinders over `S` which cross, glued to itself
along the first copy is the identity of `S`, one cylinder. -/
theorem selfGlue_braiding (S : ClosedOrientedManifold m) : selfGlue (β_ S S).hom = 𝟙 S := by
  have h := Pivotal.leftPartialTrace_braiding_self S S.reverse (Iso.refl S)
    (by simp [← SymmetricCategory.braiding_swap_eq_inv_braiding])
  rw [Iso.refl_hom] at h
  rw [← h]
  unfold selfGlue Pivotal.leftPartialTrace
  rw [Pivotal.twistedSwap_coevaluation]
  simp [← SymmetricCategory.braiding_swap_eq_inv_braiding]
  rfl

end selfGlue

/-! ### The axiom -/

variable {Φ : ClosedOrientedManifold m ⥤ ModuleCat.{0} ℂ}
  {φ : ∀ X Y : ClosedOrientedManifold m, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y)}

/-- A theory which satisfies the gluing axiom sends the self-gluing of `f` along `S` to the sum
of the diagonal blocks `⟨vⁱ| Φ(f) |vᵢ⟩`, for every finite basis `v` of the state space of `S`,
indexed by any type. -/
theorem map_selfGlue_hom_of_satisfiesGluingAxiom (h : SatisfiesGluingAxiom Φ φ)
    {S A B : ClosedOrientedManifold m} (f : S ⊗ A ⟶ S ⊗ B) {ι : Type*} [Fintype ι]
    (v : Module.Basis ι ℂ (Φ.obj S)) :
    (Φ.map (selfGlue f)).hom =
      ∑ i, diagonalBlock v ((φ S A).hom ≫ Φ.map f ≫ (φ S B).inv).hom i := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨s, hs, h1⟩ := h S A B f _ (v.reindex (Fintype.equivFin ι)) a
  rw [h1, LinearMap.sum_apply, Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hs i hi]
  simp only [diagonalBlock_reindex]
  exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ => rfl

/-- A theory which satisfies the gluing axiom and has a nonzero state space has
finite-dimensional state spaces: the self-gluing of the cylinder over `S ⊔ A` along `S` has one
diagonal block equal to the identity for every vector of a basis of the state space of `S`. -/
theorem finite_of_satisfiesGluingAxiom (h : SatisfiesGluingAxiom Φ φ)
    (S A : ClosedOrientedManifold m) [Nontrivial (Φ.obj A)] : Module.Finite ℂ (Φ.obj S) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : Φ.obj A)
  let v := Module.Basis.ofVectorSpace ℂ (Φ.obj S)
  obtain ⟨s, hs, -⟩ := h S A A (𝟙 _) _ v a
  have hd : ∀ i, diagonalBlock v ((φ S A).hom ≫ Φ.map (𝟙 (S ⊗ A)) ≫ (φ S A).inv).hom i a = a := by
    intro i
    simp [diagonalBlock_apply]
  have hall : ∀ i, i ∈ s := fun i => by_contra fun hi => ha ((hd i).symm.trans (hs i hi))
  have : Fintype (Module.Basis.ofVectorSpaceIndex ℂ (Φ.obj S)) := ⟨s, hall⟩
  exact Module.Finite.of_basis v

/-- The state spaces of a theory which satisfies the gluing axiom are finite-dimensional, so
that every basis of a state space is finite and none of another kind is to be considered. -/
theorem finite_obj_of_satisfiesGluingAxiom (h : SatisfiesGluingAxiom Φ φ)
    (S : ClosedOrientedManifold m) : Module.Finite ℂ (Φ.obj S) := by
  rcases subsingleton_or_nontrivial (Φ.obj S) with hS | hS
  · infer_instance
  · exact finite_of_satisfiesGluingAxiom h S S

/-- A theory which satisfies the gluing axiom sends the self-gluing along `S` of the identity
of `S ⊔ A`, the disjoint union of `A × [0, 1]` and `S × S¹`, to the dimension of the state
space of `S` times the identity. -/
theorem map_selfGlue_id_of_satisfiesGluingAxiom (h : SatisfiesGluingAxiom Φ φ)
    (S A : ClosedOrientedManifold m) :
    (Φ.map (selfGlue (𝟙 (S ⊗ A)))).hom =
      (Module.finrank ℂ (Φ.obj S) : ℂ) • LinearMap.id := by
  rcases subsingleton_or_nontrivial (Φ.obj A) with hA | hA
  · exact LinearMap.ext fun a => Subsingleton.elim _ _
  · have := finite_of_satisfiesGluingAxiom h S A
    rw [map_selfGlue_hom_of_satisfiesGluingAxiom h (𝟙 (S ⊗ A)) (Module.finBasis ℂ (Φ.obj S))]
    refine LinearMap.ext fun a => ?_
    simp [diagonalBlock_apply, Nat.cast_smul_eq_nsmul]

/-- A theory with a nonzero state space and a state space which is not finite-dimensional
fails the gluing axiom. -/
theorem not_satisfiesGluingAxiom_of_not_finite (S A : ClosedOrientedManifold m)
    [Nontrivial (Φ.obj A)] (hS : ¬ Module.Finite ℂ (Φ.obj S)) : ¬ SatisfiesGluingAxiom Φ φ :=
  fun h => hS (finite_of_satisfiesGluingAxiom h S A)

/-- The state spaces of a topological quantum field theory are finite-dimensional. -/
theorem finite_obj_of_tqft (Z : TQFT m (ModuleCat.{0} ℂ)) (S : ClosedOrientedManifold m) :
    Module.Finite ℂ (Z.obj S) :=
  let _ := Functor.Monoidal.mapExactPairing Z.toFunctor S S.reverse
  ModuleCat.finite_of_exactPairing (Z.obj S) (Z.obj S.reverse)

/-- Every topological quantum field theory with values in the complex vector spaces, a
symmetric monoidal functor on the bordism category, satisfies the gluing axiom for its tensor
comparisons. -/
theorem satisfiesGluingAxiom_of_tqft (Z : TQFT m (ModuleCat.{0} ℂ)) :
    SatisfiesGluingAxiom Z.toFunctor fun X Y => Functor.Monoidal.μIso Z.toFunctor X Y := by
  intro S A B f ι v a
  have hfin := finite_obj_of_tqft Z S
  have : Finite ι := Module.Finite.finite_basis v
  cases nonempty_fintype ι
  exact ⟨Finset.univ, fun i hi => absurd (Finset.mem_univ i) hi,
    Functor.Braided.map_loop_hom_apply Z.toFunctor v f a⟩

/-- The Euler characteristic theories satisfy the gluing axiom. -/
theorem eulerTQFT_satisfiesGluingAxiom (κ ℓ : ℂ) :
    SatisfiesGluingAxiom (eulerTQFT m κ ℓ).toFunctor
      fun X Y => Functor.Monoidal.μIso (eulerTQFT m κ ℓ).toFunctor X Y :=
  satisfiesGluingAxiom_of_tqft _

/-- The theory of colourings with a finite set `κ` of colours, whose state space on `M` has the
colourings of `M` as a basis, satisfies the gluing axiom. -/
theorem colouringTQFT_satisfiesGluingAxiom (κ : Type) [Finite κ] :
    SatisfiesGluingAxiom (colouringTQFT ℂ κ m).toFunctor
      fun X Y => Functor.Monoidal.μIso (colouringTQFT ℂ κ m).toFunctor X Y :=
  satisfiesGluingAxiom_of_tqft _

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- Read through the tensor comparisons, the value of a theory on a class from `S` to `S` with
the empty manifold added at both ends is its value on the class, tensored with the identity. -/
theorem μ_map_rightUnitor_conj_δ (Z : TQFT m (ModuleCat.{0} ℂ)) {S : ClosedOrientedManifold m}
    (h : S ⟶ S) :
    μ Z.toFunctor S (𝟙_ _) ≫ Z.map ((ρ_ S).hom ≫ h ≫ (ρ_ S).inv) ≫ δ Z.toFunctor S (𝟙_ _) =
      Z.map h ▷ Z.obj (𝟙_ _) := by
  simp only [Functor.map_comp, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Functor.Monoidal.μ_δ,
    Functor.Monoidal.μ_δ_assoc, Category.comp_id]
  rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.η_ε]
  simp

/-- The closed case.  When the two glued ends are the only ends of a class `h` from `S` to `S`,
a topological quantum field theory sends the self-gluing of `h`, a class from the empty manifold
to itself, to the multiplication by the trace of its value on `h`. -/
theorem map_selfGlue_closed (Z : TQFT m (ModuleCat.{0} ℂ)) {S : ClosedOrientedManifold m}
    (h : S ⟶ S) :
    (Z.map (selfGlue ((ρ_ S).hom ≫ h ≫ (ρ_ S).inv))).hom =
      LinearMap.trace ℂ (Z.obj S) (Z.map h).hom • LinearMap.id := by
  have hfin := finite_obj_of_tqft Z S
  rw [map_selfGlue_hom_of_satisfiesGluingAxiom (satisfiesGluingAxiom_of_tqft Z) _
    (Module.finBasis ℂ (Z.obj S))]
  have key : ((Functor.Monoidal.μIso Z.toFunctor S (𝟙_ _)).hom ≫
      Z.map ((ρ_ S).hom ≫ h ≫ (ρ_ S).inv) ≫
        (Functor.Monoidal.μIso Z.toFunctor S (𝟙_ _)).inv).hom =
      TensorProduct.map (Z.map h).hom LinearMap.id :=
    congrArg ModuleCat.Hom.hom (μ_map_rightUnitor_conj_δ Z h)
  rw [key, sum_diagonalBlock_map]

/-- The closed case as a number.  If the closed manifold `W` is a self-gluing of a class `h`
from `S` to `S`, its vacuum expectation value in a topological quantum field theory is the
trace of the value of the theory on `h`. -/
theorem vacuumExpectation_eq_trace (Z : TQFT m (ModuleCat.{0} ℂ))
    {S : ClosedOrientedManifold m} (h : S ⟶ S)
    (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
    (hW : (Hom.mk W : 𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      selfGlue ((ρ_ S).hom ≫ h ≫ (ρ_ S).inv)) :
    vacuumExpectation Z.toFunctor (Functor.Monoidal.εIso Z.toFunctor) W =
      LinearMap.trace ℂ (Z.obj S) (Z.map h).hom := by
  have h1 := map_selfGlue_closed Z h
  rw [← hW] at h1
  unfold vacuumExpectation
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  erw [h1]
  have h2 : (Functor.OplaxMonoidal.η Z.toFunctor).hom
      ((Functor.LaxMonoidal.ε Z.toFunctor).hom (1 : ℂ)) = 1 :=
    congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => φ.hom 1)
      (Functor.Monoidal.ε_η Z.toFunctor)
  simp [h2]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The Euler characteristic of a self-gluing.  If the bordism `W'` from `A` to `B` is a
self-gluing along `S` of the bordism `W` from `S ⊔ A` to `S ⊔ B`, then `χ(W') = χ(W) - χ(S)`:
the two copies of `S` in `W` have become one. -/
theorem eulerCharacteristic_selfGlue {S A B : ClosedOrientedManifold m}
    (W : BordismB (S ⊗ A) (S ⊗ B)) (W' : BordismB A B)
    (h : (Hom.mk W' : A ⟶ B) = selfGlue (Hom.mk W)) :
    eulerCharacteristic W'.carrier =
      eulerCharacteristic W.carrier - eulerCharacteristic S.carrier := by
  have hZ := map_selfGlue_hom_of_satisfiesGluingAxiom (eulerTQFT_satisfiesGluingAxiom 1 0)
    (Hom.mk W)
    (Module.Basis.singleton Unit ℂ : Module.Basis Unit ℂ ((eulerTQFT m 1 0).obj S))
  rw [← h] at hZ
  have h1 := LinearMap.congr_fun hZ (1 : ℂ)
  have hμ : ∀ X Y : ClosedOrientedManifold m,
      (μ (eulerTQFT m 1 0).toFunctor X Y).hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) :=
    fun X Y => mul_one (1 : ℂ)
  have hδ : (δ (eulerTQFT m 1 0).toFunctor S B).hom (1 : ℂ) = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
    have h2 : (δ (eulerTQFT m 1 0).toFunctor S B).hom
        ((μ (eulerTQFT m 1 0).toFunctor S B).hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) =
          (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) :=
      congrArg (fun φ : (eulerTQFT m 1 0).obj S ⊗ (eulerTQFT m 1 0).obj B ⟶
        (eulerTQFT m 1 0).obj S ⊗ (eulerTQFT m 1 0).obj B => φ.hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)))
      (Functor.Monoidal.μ_δ (eulerTQFT m 1 0).toFunctor S B)
    rwa [hμ] at h2
  rw [Fintype.sum_unique] at h1
  have h3 : ((eulerTQFT m 1 0).map (Hom.mk W' : A ⟶ B)).hom (1 : ℂ) =
      TensorProduct.lid ℂ ℂ (((Module.Basis.singleton Unit ℂ).coord default).rTensor ℂ
        ((δ (eulerTQFT m 1 0).toFunctor S B).hom
          (((eulerTQFT m 1 0).map (Hom.mk W : S ⊗ A ⟶ S ⊗ B)).hom
            ((μ (eulerTQFT m 1 0).toFunctor S A).hom
              (Module.Basis.singleton Unit ℂ default ⊗ₜ[ℂ] (1 : ℂ)))))) := h1
  rw [Module.Basis.singleton_apply, hμ] at h3
  have h4 : ((eulerTQFT m 1 0).map (Hom.mk W : S ⊗ A ⟶ S ⊗ B)).hom (1 : ℂ) =
      Complex.exp (1 * (eulerCharacteristic W.carrier -
        0 * eulerCharacteristic (S ⊗ A).carrier -
        (1 - 0) * eulerCharacteristic (S ⊗ B).carrier)) • (1 : ℂ) := rfl
  have h5 : ((eulerTQFT m 1 0).map (Hom.mk W' : A ⟶ B)).hom (1 : ℂ) =
      Complex.exp (1 * (eulerCharacteristic W'.carrier - 0 * eulerCharacteristic A.carrier -
        (1 - 0) * eulerCharacteristic B.carrier)) * (1 : ℂ) := rfl
  rw [h4] at h3
  erw [map_smul] at h3
  rw [hδ, h5] at h3
  erw [map_smul, map_smul] at h3
  simp only [LinearMap.rTensor_tmul, Module.Basis.coord_apply, Module.Basis.singleton_repr,
    TensorProduct.lid_tmul, smul_eq_mul, mul_one, one_mul, zero_mul, sub_zero] at h3
  have h6 : eulerCharacteristic (S ⊗ B).carrier =
      eulerCharacteristic S.carrier + eulerCharacteristic B.carrier :=
    ClosedOrientedManifold.eulerCharacteristic_sum S B
  have h7 : Complex.exp
      (((eulerCharacteristic W'.carrier - eulerCharacteristic B.carrier : ℤ) : ℝ) : ℂ) =
      Complex.exp
        (((eulerCharacteristic W.carrier - eulerCharacteristic (S ⊗ B).carrier : ℤ) : ℝ) : ℂ) := by
    push_cast
    exact h3
  have h8 := congrArg norm h7
  rw [Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re, Complex.ofReal_re] at h8
  have h9 := Int.cast_injective (Real.exp_injective h8)
  rw [h6] at h9
  omega

/-- The self-gluing along `S` of the cylinder over `S ⊔ A`, the disjoint union of `A × [0, 1]`
and `S × S¹`, has the Euler characteristic of `A`. -/
theorem eulerCharacteristic_selfGlue_id {S A : ClosedOrientedManifold m} (W' : BordismB A A)
    (h : (Hom.mk W' : A ⟶ A) = selfGlue (𝟙 (S ⊗ A))) :
    eulerCharacteristic W'.carrier = eulerCharacteristic A.carrier := by
  have h1 := eulerCharacteristic_selfGlue (cylinder (S ⊗ A)) W' h
  have h2 : eulerCharacteristic (S ⊗ A).carrier =
      eulerCharacteristic S.carrier + eulerCharacteristic A.carrier :=
    ClosedOrientedManifold.eulerCharacteristic_sum S A
  rw [eulerCharacteristic_cylinder, h2] at h1
  omega

/-! ### The trivial theory, and theories which fail the axiom -/

/-- The trivial theory, the constant functor at the complex line which sends every class of
bordisms to the identity, satisfies the gluing axiom for the multiplication of the line as
comparison isomorphism. -/
theorem satisfiesGluingAxiom_const_unit (m : ℕ) :
    SatisfiesGluingAxiom
      ((Functor.const (ClosedOrientedManifold m)).obj (𝟙_ (ModuleCat.{0} ℂ)))
      fun _ _ => λ_ (𝟙_ (ModuleCat.{0} ℂ)) := by
  intro S A B f ι v a
  have v' : Module.Basis ι ℂ ℂ := v
  have : Finite ι := Module.Finite.finite_basis v'
  cases nonempty_fintype ι
  have hcard : Fintype.card ι = 1 := by
    rw [← Module.finrank_eq_card_basis v', Module.finrank_self]
  refine ⟨Finset.univ, fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩
  have hd : ∀ i, diagonalBlock v ((λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫
      ((Functor.const (ClosedOrientedManifold m)).obj (𝟙_ (ModuleCat.{0} ℂ))).map f ≫
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv).hom i a = a := by
    intro i
    simp [diagonalBlock]
  simp only [hd]
  rw [Finset.sum_const, Finset.card_univ, hcard, one_smul]
  rfl

open Classical in
/-- The trivial theory fails the gluing axiom when its comparison isomorphisms are changed to
twice the multiplication of the line on the pairs whose second manifold is empty: for a
nonempty `N`, the class of the cylinder over `N` with both ends outgoing, glued to itself along
the empty manifold, would go to twice the identity. -/
theorem not_satisfiesGluingAxiom_const_rescaled (N : ClosedOrientedManifold m)
    [Nonempty N.carrier] :
    ¬ SatisfiesGluingAxiom
      ((Functor.const (ClosedOrientedManifold m)).obj (𝟙_ (ModuleCat.{0} ℂ)))
      fun _ Y => if IsEmpty Y.carrier then
          λ_ (𝟙_ (ModuleCat.{0} ℂ)) ≪≫
            (LinearEquiv.smulOfNeZero ℂ ℂ (2 : ℂ) two_ne_zero).toModuleIso
        else λ_ (𝟙_ (ModuleCat.{0} ℂ)) := by
  intro h
  have hE : IsEmpty (𝟙_ (ClosedOrientedManifold m)).carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty m).carrier)
  have hN : ¬ IsEmpty (N ⊗ N.reverse).carrier := by
    rw [not_isEmpty_iff]
    exact (inferInstance : Nonempty (N.carrier ⊕ N.reverse.carrier))
  obtain ⟨s, hs, h1⟩ := h (𝟙_ _) (𝟙_ _) (N ⊗ N.reverse)
    ((λ_ (𝟙_ _)).hom ≫ η_ N N.reverse ≫ (λ_ (N ⊗ N.reverse)).inv) Unit
    (Module.Basis.singleton Unit ℂ) (1 : ℂ)
  simp only [if_pos hE, if_neg hN] at hs h1
  have hl : (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom.hom ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) :=
    one_smul ℂ (1 : ℂ)
  have hli : (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv.hom (2 : ℂ) = (1 : ℂ) ⊗ₜ[ℂ] (2 : ℂ) := rfl
  have h2s : (LinearEquiv.smulOfNeZero ℂ ℂ (2 : ℂ) two_ne_zero) (1 : ℂ) = 2 := by
    rw [LinearEquiv.smulOfNeZero_apply, smul_eq_mul, mul_one]
  have ht : TensorProduct.lid ℂ ℂ
      (((Module.Basis.singleton Unit ℂ).coord default).rTensor ℂ
        ((λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv.hom
          ((LinearEquiv.smulOfNeZero ℂ ℂ (2 : ℂ) two_ne_zero)
            ((λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom.hom
              (Module.Basis.singleton Unit ℂ default ⊗ₜ[ℂ] (1 : ℂ)))))) = (2 : ℂ) := by
    rw [Module.Basis.singleton_apply, hl, h2s, hli]
    simp only [LinearMap.rTensor_tmul, Module.Basis.coord_apply, Module.Basis.singleton_repr,
      TensorProduct.lid_tmul, smul_eq_mul, one_mul]
  by_cases hmem : default ∈ s
  · have hsu : s = Finset.univ := Finset.eq_univ_of_forall fun i => by
      rwa [Subsingleton.elim i default]
    rw [hsu, Fintype.sum_unique] at h1
    have h2 : (1 : ℂ) = 2 := h1.trans ht
    norm_num at h2
  · have h2 : (2 : ℂ) = 0 := ht.symm.trans (hs default hmem)
    norm_num at h2

open Classical in
/-- In dimension zero the point is a nonempty manifold: the trivial theory with the comparison
isomorphisms doubled on the pairs whose second manifold is empty fails the gluing axiom. -/
theorem not_satisfiesGluingAxiom_const_rescaled_point :
    ¬ SatisfiesGluingAxiom
      ((Functor.const (ClosedOrientedManifold 0)).obj (𝟙_ (ModuleCat.{0} ℂ)))
      fun _ Y => if IsEmpty Y.carrier then
          λ_ (𝟙_ (ModuleCat.{0} ℂ)) ≪≫
            (LinearEquiv.smulOfNeZero ℂ ℂ (2 : ℂ) two_ne_zero).toModuleIso
        else λ_ (𝟙_ (ModuleCat.{0} ℂ)) :=
  have : Nonempty point.carrier := ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩
  not_satisfiesGluingAxiom_const_rescaled point

/-- The space of finitely supported sequences of complex numbers is isomorphic to its tensor
square: comparison isomorphisms exist for the constant functor at this space. -/
theorem nonempty_finsupp_tensor_iso :
    Nonempty (ModuleCat.of ℂ (ℕ →₀ ℂ) ⊗ ModuleCat.of ℂ (ℕ →₀ ℂ) ≅ ModuleCat.of ℂ (ℕ →₀ ℂ)) :=
  ⟨((finsuppTensorFinsupp' ℂ ℕ ℕ).trans (Finsupp.domLCongr Nat.pairEquiv)).toModuleIso⟩

/-- The constant functor at the space of finitely supported sequences, which sends every class
of bordisms to the identity, fails the gluing axiom for every choice of the comparison
isomorphism: the self-gluing of a cylinder would go to the trace of the identity of a space of
infinite dimension. -/
theorem not_satisfiesGluingAxiom_const_finsupp (m : ℕ)
    (φ : ModuleCat.of ℂ (ℕ →₀ ℂ) ⊗ ModuleCat.of ℂ (ℕ →₀ ℂ) ≅ ModuleCat.of ℂ (ℕ →₀ ℂ)) :
    ¬ SatisfiesGluingAxiom
      ((Functor.const (ClosedOrientedManifold m)).obj (ModuleCat.of ℂ (ℕ →₀ ℂ)))
      fun _ _ => φ := by
  have hnt : Nontrivial (((Functor.const (ClosedOrientedManifold m)).obj
      (ModuleCat.of ℂ (ℕ →₀ ℂ))).obj (𝟙_ (ClosedOrientedManifold m))) :=
    inferInstanceAs (Nontrivial (ℕ →₀ ℂ))
  refine not_satisfiesGluingAxiom_of_not_finite (𝟙_ (ClosedOrientedManifold m))
    (𝟙_ (ClosedOrientedManifold m)) fun hfin => ?_
  have hfin' : Module.Finite ℂ (ℕ →₀ ℂ) := hfin
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
  exact not_finite ℕ

end BordismB.GluingAxiomSanity
