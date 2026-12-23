/-
The truncated moduli algebra of a closed surface: proof.
-/
import Canon.AGS.Representation.Proofs.LevelCategory
import Canon.AGS.Representation.Statements
import Canon.Lemmas.AGS.BoundaryAlgebra
import Canon.Lemmas.AGS.RibbonRoot
import Canon.Lemmas.AGS.StateSpaceTransport

/-!
# The truncated moduli algebra of a closed surface is a full matrix algebra

The category of a level is modular.  The loop algebra of the standard graph of genus `g` acts
faithfully on the `g`-th tensor power of the coend, the loop around the cilium by the double
braiding, so the quantum characters act by loops and the flatness projection by the projection
on the invariant vectors, which form the state space of genus `g`.

## Main results

* `AGS.moduliAlgebra_iso_end_stateSpace_proved`
-/

open QuantumGroup CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AGS

universe w v u

/-- The category side of the theorem: in a modular category the loop algebra of genus `g` has a
monodromy of the loop around the cilium whose moduli algebra is the endomorphisms of the state
space. -/
theorem moduliAlgebra_iso_end_stateSpace_of_isModular {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [TensorCat.IsFusion k D] [HasFiniteBiproducts D]
    [Finite (TensorCat.SimpleClass D)] {θ : 𝟭 D ≅ 𝟭 D} (h : TensorCat.IsModular k θ)
    (F : BraidedCategory.CoendAlgebra D) :
    ∃ _ : ∀ X : D, (tensorLeft X).IsLeftAdjoint,
      ∀ κ : 𝟭 D ≅ 𝟭 D, κ ≪≫ κ = θ.symm → ∀ g : ℕ,
        ∃ M : Monodromy (graphAlgebra F g).X,
          IsBoundaryMonodromy κ F g 0 M ∧
          (∀ (a : TensorCat.SimpleClass D) x,
            invariantMul (quantumCharacter κ M a.out) x =
              invariantMul x (quantumCharacter κ M a.out)) ∧
          (∀ a b : TensorCat.SimpleClass D,
            invariantMul (quantumCharacter κ M a.out) (quantumCharacter κ M b.out) =
              ∑ᶠ c : TensorCat.SimpleClass D,
                (TensorCat.fusionCoeff k a.out b.out c.out : k) •
                  quantumCharacter κ M c.out) ∧
          (∀ a : TensorCat.SimpleClass D,
            invariantMul (quantumCharacter κ M a.out) (flatnessProjection k κ M) =
              TensorCat.ribbonScalarDim k θ a.out • flatnessProjection k κ M) ∧
          IsModuliAlgebra k κ F g Fin.elim0
            (Module.End k (ReshetikhinTuraev.stateSpace k D g)) ∧
          (Module.finrank k (ReshetikhinTuraev.stateSpace k D g) : k) =
            TensorCat.premodularDim k θ ^ ((g : ℤ) - 1) *
              ∑ᶠ a : TensorCat.SimpleClass D,
                TensorCat.ribbonScalarDim k θ a.out ^ (2 - 2 * (g : ℤ)) := by
  have := fun X : D => isLeftAdjoint_tensorLeft k X
  refine ⟨this, fun κ hκ g => ?_⟩
  have := Fintype.ofFinite (TensorCat.SimpleClass D)
  obtain ⟨e, -⟩ := exists_biproduct_iso_coend k F
  obtain ⟨ψ⟩ := nonempty_linearEquiv_unit_hom (k := k) F.X e g
  obtain ⟨M, hMb, hcen, hfusion, hproj, hmoduli⟩ := exists_boundary_moduliAlgebra h hκ F g ψ
  exact ⟨M, hMb, hcen, hfusion, hproj, hmoduli, finrank_stateSpace_eq h g⟩

/-- **The truncated moduli algebra of a closed surface is a full matrix algebra.**

Route: the source restricts a faithful representation of the loop algebra to the moduli algebra.
Its theorem on the representation of the algebra of one handle is `AGS.exists_handleFamily`, that on
the loop algebra of genus `g` is `AGS.exists_boundaryAction`, and the restriction is irreducible by
`AGS.moduliAlgebra_of_doubleBraidingAction`; together they are `AGS.exists_boundary_moduliAlgebra`.
The category of a level is modular by `AGS.exists_modular_levelCategory`; the dimension is that of
the genus count for modular categories (`AGS.finrank_stateSpace_eq`).  Departures: the loop algebra
acts on a tensor power of the coend, every loop by an explicit family of braidings, and not on one
of the regular representation of the weak quasi-Hopf algebra; one handle acts faithfully because two
linked loops pair the coend with itself without degeneracy (`AGS.bijective_linkPairing`); and the
characters of the loop around the cilium are computed as loops in the modular category. -/
theorem moduliAlgebra_iso_end_stateSpace_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (hk : 1 ≤ k) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (w₀ : List I) (hw : C.IsLongestWord w₀) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, Tilting.isTilting C (s ^ C.index) M → Tilting.isTilting C (s ^ C.index) Mᘁ))
      (_ : (Tilting.isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (Tilting.isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory),
      (∀ (X Y : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (t : (X.obj ⊗ Y.obj).V),
        (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀ t) ∧
      (∀ (X : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (v : X.obj.V),
        (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w₀ v) ∧
      let N := TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory
      let θQ := TensorIdeal.Quotient.natIsoId N θ
      ∃ (_ : TensorCat.IsFusion ℂ N.Quotient) (_ : HasFiniteBiproducts N.Quotient)
        (_ : Finite (TensorCat.SimpleClass N.Quotient)),
      TensorCat.IsModular ℂ θQ ∧
      (∃ e : C.levelWeights k ≃ TensorCat.SimpleClass N.Quotient,
        ∀ x : C.levelWeights k,
          ∃ T : (Tilting.isTilting C (s ^ C.index)).FullSubcategory,
            Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) T.obj ∧
              Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj T)) ∧
      (∃ κ : 𝟭 N.Quotient ≅ 𝟭 N.Quotient, κ ≪≫ κ = θQ.symm) ∧
      Nonempty (BraidedCategory.CoendAlgebra N.Quotient) ∧
      ∀ F : BraidedCategory.CoendAlgebra N.Quotient,
        ∃ _ : ∀ X : N.Quotient, (tensorLeft X).IsLeftAdjoint,
          ∀ κ : 𝟭 N.Quotient ≅ 𝟭 N.Quotient, κ ≪≫ κ = θQ.symm → ∀ g : ℕ,
            ∃ M : Monodromy (graphAlgebra F g).X,
              IsBoundaryMonodromy κ F g 0 M ∧
              (∀ (a : TensorCat.SimpleClass N.Quotient) x,
                invariantMul (quantumCharacter κ M a.out) x =
                  invariantMul x (quantumCharacter κ M a.out)) ∧
              (∀ a b : TensorCat.SimpleClass N.Quotient,
                invariantMul (quantumCharacter κ M a.out) (quantumCharacter κ M b.out) =
                  ∑ᶠ c : TensorCat.SimpleClass N.Quotient,
                    (TensorCat.fusionCoeff ℂ a.out b.out c.out : ℂ) •
                      quantumCharacter κ M c.out) ∧
              (∀ a : TensorCat.SimpleClass N.Quotient,
                invariantMul (quantumCharacter κ M a.out) (flatnessProjection ℂ κ M) =
                  TensorCat.ribbonScalarDim ℂ θQ a.out • flatnessProjection ℂ κ M) ∧
              IsModuliAlgebra ℂ κ F g Fin.elim0
                (Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ N.Quotient g)) ∧
              (Module.finrank ℂ (ReshetikhinTuraev.stateSpace ℂ N.Quotient g) : ℂ) =
                TensorCat.premodularDim ℂ θQ ^ ((g : ℤ) - 1) *
                  ∑ᶠ a : TensorCat.SimpleClass N.Quotient,
                    TensorCat.ribbonScalarDim ℂ θQ a.out ^ (2 - 2 * (g : ℤ)) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨hD, hM, br, θ, hβ, hθ, hfus, hbip, hfin, hmod, he⟩ :=
    exists_modular_levelCategory C hC k hk s hs w₀ hw
  exact ⟨hD, hM, br, θ, hβ, hθ, hfus, hbip, hfin, hmod, he, exists_sqrt_natIso ℂ _,
    nonempty_coendAlgebra_of_isFusion ℂ,
    fun F => moduliAlgebra_iso_end_stateSpace_of_isModular hmod F⟩

end AGS
