/-
The invariant of closed oriented three-manifolds of a modular category, as a function.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.Components
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The invariant of a modular category as a function of the closed manifold

For a modular category over `ℂ` and a square root `D` of its dimension every closed oriented
3-manifold has exactly one Reshetikhin–Turaev invariant.  It depends on the manifold up to
orientation-preserving homeomorphism, it is multiplicative for disjoint unions and it is `1` on
the empty manifold.

## Main results

* `Canon.IsMultiplicativeReshetikhinTuraevValue.disjointUnion_mul`: two multiplicative values have
  their product as a value of the disjoint union.
* `ReshetikhinTuraev.exists_closedInvariant`: the invariant as a function.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff

universe w v u

namespace Canon

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)] [IsModularCategory k C] {D : k}

open ClosedOrientedManifold in
/-- Two multiplicative values have their product as a value of the disjoint union. -/
theorem IsMultiplicativeReshetikhinTuraevValue.disjointUnion_mul
    {X Z : ClosedOrientedManifold 3} {x z : k}
    (hx : IsMultiplicativeReshetikhinTuraevValue k C D X x)
    (hz : IsMultiplicativeReshetikhinTuraevValue k C D Z z) :
    IsMultiplicativeReshetikhinTuraevValue k C D (X.disjointUnion Z) (x * z) := by
  have key : ∀ (n : ℕ) (N : Fin n → ClosedOrientedManifold 3) (y : Fin n → k),
      (∀ i, IsReshetikhinTuraevValue k C D (N i).orientation (y i)) →
      IsMultiplicativeReshetikhinTuraevValue k C D
        (((List.ofFn N).foldr ClosedOrientedManifold.disjointUnion (empty 3)).disjointUnion Z)
        ((∏ i, y i) * z) := by
    intro n
    induction n with
    | zero =>
      intro N y _
      have e : AreOrientedHomeomorphic Z.orientation
          ((empty 3).disjointUnion Z).orientation :=
        (AreOrientedHomeomorphic.disjointUnion_empty Z).symm.trans
          ⟨(Diffeomorph.sumComm (𝓡 3) Z.carrier ∞ (empty 3).carrier).toHomeomorph,
            isTopologicallyOrientationPreserving_of_mdifferentiable
              ((Diffeomorph.sumComm (𝓡 3) Z.carrier ∞ (empty 3).carrier).mdifferentiable (by simp))
              (isOrientationPreserving_sumComm Z.orientation (empty 3).orientation (n := ∞))⟩
      simpa using hz.of_areOrientedHomeomorphic e
    | succ n ih =>
      intro N y hy
      have h := IsMultiplicativeReshetikhinTuraevValue.disjointUnion (hy 0)
        (ih (fun i => N i.succ) (fun i => y i.succ) fun i => hy i.succ)
      rw [List.ofFn_succ, List.foldr_cons, Fin.prod_univ_succ, mul_assoc]
      set R := (List.ofFn fun i => N i.succ).foldr ClosedOrientedManifold.disjointUnion (empty 3)
      exact h.of_areOrientedHomeomorphic (AreOrientedHomeomorphic.symm
        ⟨(Diffeomorph.sumAssoc (𝓡 3) (N 0).carrier ∞ R.carrier Z.carrier).toHomeomorph,
          isTopologicallyOrientationPreserving_of_mdifferentiable
            ((Diffeomorph.sumAssoc (𝓡 3) (N 0).carrier ∞ R.carrier Z.carrier).mdifferentiable
              (by simp))
            (isOrientationPreserving_sumAssoc (N 0).orientation R.orientation Z.orientation
              (n := ∞) (by simp))⟩)
  obtain ⟨-, n, N, y, hX, hy, rfl⟩ := hx
  exact (key n N y hy).of_areOrientedHomeomorphic
    (hX.disjointUnion (AreOrientedHomeomorphic.refl Z.orientation))

end Canon

namespace ReshetikhinTuraev

/-- The invariant as a function, for a ribbon category of the other part of the library. -/
theorem exists_closedInvariant_abelian {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
    [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Finite (Canon.SimpleClass C)]
    {D : k} (hD : D ^ 2 = Canon.sphericalDim k C)
    (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X) :
    ∃ τ : BordismB.ClosedOrientedManifold 3 → k,
      (∀ M z, IsInvariant k (TensorCat.otherTwist C) D M.carrier M.orientation z ↔ z = τ M) ∧
      (∀ M N : BordismB.ClosedOrientedManifold 3,
        Canon.AreOrientedHomeomorphic M.orientation.toOther N.orientation.toOther → τ M = τ N) ∧
      (∀ M N, τ (M.sum N) = τ M * τ N) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3, IsEmpty M.carrier → τ M = 1 := by
  classical
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have hU : ∀ (N N' : Canon.ClosedOrientedManifold 3) (y y' : k),
      Canon.AreOrientedHomeomorphic N.orientation N'.orientation →
      Canon.IsReshetikhinTuraevValue k C D N.orientation y →
      Canon.IsReshetikhinTuraevValue k C D N'.orientation y' → y = y' :=
    fun _ _ _ _ h hy hy' =>
      Canon.Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic h hy hy'
  have hex : ∀ M : BordismB.ClosedOrientedManifold 3,
      ∃ x, Canon.IsMultiplicativeReshetikhinTuraevValue k C D M.toOther x := fun M =>
    Canon.IsMultiplicativeReshetikhinTuraevValue.exists_of_connected hD (fun Y hY => by
      have := hY
      obtain ⟨y, hy⟩ := Canon.Modular.exists_isReshetikhinTuraevValue Y.carrier Y.orientation hD
      exact ⟨Y, y, .refl _, hy⟩) M.toOther
  choose τ hτ using hex
  refine ⟨τ, fun M z => ?_, fun M N h => ?_, fun M N => ?_, fun M hM => ?_⟩
  · rw [isInvariant_iff_multiplicativeValue hD hmod hsimple M z]
    exact ⟨fun hz => Canon.IsMultiplicativeReshetikhinTuraevValue.unique hU hz (hτ M),
      fun h => h ▸ hτ M⟩
  · exact Canon.IsMultiplicativeReshetikhinTuraevValue.unique hU
      ((hτ M).of_areOrientedHomeomorphic h) (hτ N)
  · have h := (hτ M).disjointUnion_mul (hτ N)
    rw [← BordismB.ClosedOrientedManifold.toOther_sum] at h
    exact Canon.IsMultiplicativeReshetikhinTuraevValue.unique hU (hτ (M.sum N)) h
  · have : IsEmpty M.toOther.carrier := hM
    exact Canon.IsMultiplicativeReshetikhinTuraevValue.eq_one_of_isEmpty (hτ M)

/-- **The invariant of a modular category as a function.**  For a modular category over `ℂ` with
twist `θ` and a square root `D` of its dimension there is a function `τ` on closed oriented
3-manifolds such that `τ M` is the only Reshetikhin–Turaev invariant of `M`; orientation
preservingly homeomorphic manifolds have the same value, the value of a disjoint union is the
product, and the empty manifold has `1`. -/
theorem exists_closedInvariant {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hmod : TensorCat.IsModular ℂ θ) {D : ℂ} (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) :
    ∃ τ : BordismB.ClosedOrientedManifold 3 → ℂ,
      (∀ M z, IsInvariant ℂ θ D M.carrier M.orientation z ↔ z = τ M) ∧
      (∀ M N : BordismB.ClosedOrientedManifold 3,
        Canon.AreOrientedHomeomorphic M.orientation.toOther N.orientation.toOther → τ M = τ N) ∧
      (∀ M N, τ (M.sum N) = τ M * τ N) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3, IsEmpty M.carrier → τ M = 1 := by
  have hF : TensorCat.IsFusion ℂ C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory ℂ C := hmod.toOtherModular ℂ
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hsimple : ∀ X : C, Simple X → IsSimpleObject ℂ X := fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
  have hdim : D ^ 2 = Canon.sphericalDim ℂ C := by
    rw [hD, TensorCat.otherSphericalDim_eq ℂ hmod.1.2 hmod.1]
  rw [← htw] at hmod ⊢
  exact exists_closedInvariant_abelian hdim hmod hsimple

end ReshetikhinTuraev

end
