import Canon.AlgebraicTopology.DeltaComplex.Homology
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

universe u v

namespace DeltaComplexHomology.Widening.BoundaryMap

open CategoryTheory Opposite Simplicial SemiSimplicialObject

/-- Our reading of the source's standing assumption fails in Lean at the probe's ring: `ZMod 2` is not ring-isomorphic
to `ℤ` (it is finite, `ℤ` is not). -/
theorem isEmpty_ringEquiv_zmod_two_int : IsEmpty (ZMod 2 ≃+* ℤ) :=
  ⟨fun e ↦ @not_finite ℤ _ (Finite.of_equiv _ e.toEquiv)⟩

/-- For every ring `R`, in the chains of the dunce hat with coefficients in `R`,
`∂τ = e - e + e = e` for the `2`-simplex `τ` and the edge `e`. -/
theorem boundaryMap_dunceHat (R : Type v) [Ring R] :
    (boundaryMap R dunceHat 1).hom
        (Finsupp.single (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) (1 : R)) =
      Finsupp.single (⟨by decide⟩ : dunceHat.obj (op ⦋1⦌ₛ)) 1 := by
  have hs : (boundaryMap R dunceHat 1).hom
        (Finsupp.single (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) (1 : R)) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        Finsupp.single (δ dunceHat i (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ))) (1 : R) := by
    simp only [boundaryMap, chainComplex, alternatingFaceMapComplex, ChainComplex.of_d,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    erw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
      (Finsupp.mapDomain_single (f := ConcreteCategory.hom (δ dunceHat i))
        (a := (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ))) (b := (1 : R)))
  rw [hs, Fin.sum_univ_three]
  have hd : ∀ i : Fin 3, δ dunceHat i (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) = ⟨by decide⟩ :=
    fun _ ↦ rfl
  simp only [hd]
  simp
  rfl

/-- The probe's instance: with coefficients in `ZMod 2`, `∂₂ τ = e` in the dunce hat. -/
theorem boundaryMap_zmod_two_dunceHat :
    (boundaryMap (ZMod 2) dunceHat 1).hom
        (Finsupp.single (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) (1 : ZMod 2)) =
      Finsupp.single (⟨by decide⟩ : dunceHat.obj (op ⦋1⦌ₛ)) 1 :=
  boundaryMap_dunceHat (ZMod 2)

/-- The printed case given back: with integer coefficients, `∂₂ τ = e` in the dunce hat. -/
theorem boundaryMap_int_dunceHat :
    (boundaryMap ℤ dunceHat 1).hom
        (Finsupp.single (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) (1 : ℤ)) =
      Finsupp.single (⟨by decide⟩ : dunceHat.obj (op ⦋1⦌ₛ)) 1 :=
  boundaryMap_dunceHat ℤ

/-- The boundary `∂₂ τ` of the dunce hat with coefficients in `ZMod 2` is a nonzero chain `c`
with `c + c = 0`. -/
theorem boundaryMap_zmod_two_dunceHat_ne_zero_add_self :
    (boundaryMap (ZMod 2) dunceHat 1).hom
        (Finsupp.single (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) (1 : ZMod 2)) ≠ 0 ∧
      (boundaryMap (ZMod 2) dunceHat 1).hom
          (Finsupp.single (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) (1 : ZMod 2)) +
        (boundaryMap (ZMod 2) dunceHat 1).hom
          (Finsupp.single (⟨le_rfl⟩ : dunceHat.obj (op ⦋2⦌ₛ)) (1 : ZMod 2)) = 0 := by
  rw [boundaryMap_zmod_two_dunceHat]
  refine ⟨Finsupp.single_ne_zero.2 one_ne_zero, ?_⟩
  exact (Finsupp.single_add _ _ _).symm.trans
    (Finsupp.single_eq_zero.2 (CharTwo.add_self_eq_zero 1))

/-- In the chain complex of any Δ-complex `K` with coefficients in `ZMod 2` every chain is its own
negative. -/
theorem deltaComplex_chainComplex_zmod_two_add_self :
    ∀ {X : Type u} [TopologicalSpace X] (K : Topology.DeltaComplexStructure X) (n : ℕ)
      (c : (K.chainComplex (ZMod 2)).X n), c + c = 0 :=
  fun {_} _ K n (c : K.simplex n →₀ ZMod 2) ↦
    Finsupp.ext fun a ↦ CharTwo.add_self_eq_zero (c a)

/-- `Topology.DeltaComplexStructure.chainComplex` at `R = ZMod 2` on a Δ-complex on a space: the
point, with one `0`-simplex (a degenerate space; the dunce hat above is the witness that is not
degenerate, at the level of semi-simplicial sets), has a nonzero `0`-chain `c` with `c + c = 0`. -/
theorem exists_deltaComplex_point_chain_zmod_two :
    ∃ K : Topology.DeltaComplexStructure PUnit.{1},
      ∃ c : (K.chainComplex (ZMod 2)).X 0, c ≠ 0 ∧ c + c = 0 := by
  let K : Topology.DeltaComplexStructure PUnit.{1} :=
    { simplex := fun n ↦ PLift (n = 0)
      charMap := fun _ _ ↦ ContinuousMap.const _ PUnit.unit
      injOn_charMap := by
        rintro n ⟨rfl⟩ x - y - -
        exact Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) x y
      existsUnique_mem := by
        intro x
        refine ⟨⟨0, ⟨rfl⟩⟩, ⟨stdSimplex.vertex 0, fun i ↦ ?_, Subsingleton.elim _ _⟩, ?_⟩
        · fin_cases i
          simp
        · rintro ⟨n, ⟨rfl⟩⟩ -
          rfl
      face_eq := fun n α ↦ absurd α.down (Nat.succ_ne_zero n)
      isOpen_iff := fun A ↦
        ⟨fun _ _ _ ↦ (ContinuousMap.continuous _).isOpen_preimage _ (isOpen_discrete A),
          fun _ ↦ isOpen_discrete A⟩ }
  refine ⟨K, (Finsupp.single (⟨rfl⟩ : K.simplex 0) (1 : ZMod 2) : _),
    Finsupp.single_ne_zero.2 one_ne_zero, ?_⟩
  exact (Finsupp.single_add _ _ _).symm.trans
    (Finsupp.single_eq_zero.2 (CharTwo.add_self_eq_zero 1))

end DeltaComplexHomology.Widening.BoundaryMap
