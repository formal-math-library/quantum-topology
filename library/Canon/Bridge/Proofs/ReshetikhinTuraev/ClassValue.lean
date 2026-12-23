/-
The numbers of closed classes of weighted bordisms of the category of a level.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.LevelModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.Phase
import Canon.Bridge.Proofs.TQFT.Reconstruction.ClosedClassValue
import Canon.Bridge.Proofs.TQFT.Reconstruction.TheoryTransport
import Canon.Lemmas.ReshetikhinTuraev.Diffeomorphic
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.OrientationBridge
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnitaryReversal

/-!
# The invariant of a level on closed classes

In a unitary modular category with positive dimensions reversal conjugates the multiplicative
values, and `c = D / Δ`, for `Δ` the Gauss sum of the inverse twists, has absolute value one.  For
the category of a level this gives the number `τ f = c ^ weight * invariant` of a closed class of
weighted bordisms, in which the phase of the surgery formula is cancelled by the weight.

## Main results

* `Canon.IsMultiplicativeReshetikhinTuraevValue.conj_reverse`: reversal conjugates the values.
* `ReshetikhinTuraev.exists_closedClassValue_of_unitaryModel`: the numbers of a unitary model.
* `ReshetikhinTuraev.exists_closedClassValue_quantumGroupCategory`: the numbers of a level.
-/

noncomputable section

open QuantumGroup CategoryTheory MonoidalCategory
open scoped Manifold ContDiff ComplexConjugate

universe v u

namespace Canon

/-- Oriented homeomorphic manifolds are so with the opposite orientations. -/
theorem AreOrientedHomeomorphic.reverse {M N : ClosedOrientedManifold 3}
    (h : AreOrientedHomeomorphic M.orientation N.orientation) :
    AreOrientedHomeomorphic M.reverse.orientation N.reverse.orientation :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.neg_orientations⟩

/-- Reversal respects disjoint unions. -/
theorem ClosedOrientedManifold.reverse_disjointUnion {d : ℕ} (M N : ClosedOrientedManifold d) :
    (M.disjointUnion N).reverse = M.reverse.disjointUnion N.reverse := by
  have h : -(M.orientation.sum N.orientation) = (-M.orientation).sum (-N.orientation) := by
    ext (x | x) <;> rfl
  exact congrArg (fun o => (⟨M.carrier ⊕ N.carrier, o⟩ : ClosedOrientedManifold d)) h

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsModularCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Finite (SimpleClass C)] {D : ℂ}

/-- In a unitary category with positive dimensions reversal conjugates the values. -/
theorem IsMultiplicativeReshetikhinTuraevValue.conj_reverse (hpos : HasPositiveDimensions C)
    (hU : IsUnitary C) {M : ClosedOrientedManifold 3} {x : ℂ}
    (h : IsMultiplicativeReshetikhinTuraevValue ℂ C D M x) :
    IsMultiplicativeReshetikhinTuraevValue ℂ C D M.reverse (conj x) := by
  obtain ⟨hD, n, N, y, hM, hN, rfl⟩ := h
  refine ⟨hD, n, fun i => (N i).reverse, fun i => conj (y i), ?_,
    fun i => (hN i).conj_neg hpos hU, map_prod _ _ _⟩
  have key : ∀ (n : ℕ) (N : Fin n → ClosedOrientedManifold 3),
      AreOrientedHomeomorphic
        ((List.ofFn fun i => (N i).reverse).foldr ClosedOrientedManifold.disjointUnion
          (ClosedOrientedManifold.empty 3)).orientation
        ((List.ofFn N).foldr ClosedOrientedManifold.disjointUnion
          (ClosedOrientedManifold.empty 3)).reverse.orientation := by
    intro n
    induction n with
    | zero =>
      intro N
      rw [List.ofFn_zero, List.ofFn_zero]
      have he : IsEmpty (ClosedOrientedManifold.empty 3).carrier := inferInstanceAs (IsEmpty Empty)
      exact ⟨Homeomorph.refl _, continuous_id, fun p _ => he.elim p⟩
    | succ n ih =>
      intro N
      rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons,
        ClosedOrientedManifold.reverse_disjointUnion]
      exact (AreOrientedHomeomorphic.refl (N 0).reverse.orientation).disjointUnion
        (ih fun i => N i.succ)
  exact (key n N).trans hM.reverse

end Canon

namespace ReshetikhinTuraev

open BordismB in
/-- **The numbers of the closed classes of a unitary model.**  If the invariants of a modular
category are the multiplicative values of a unitary modular category with positive dimensions and
`D` is a square root of the dimension of both, then the phase `c = D / Δ` and a multiplicative
`τ` on closed classes of weighted bordisms, conjugated by the dagger, give `c ^ n` times the
surgery values of the model and, at weight `0`, the invariant of the category. -/
theorem exists_closedClassValue_of_unitaryModel {Q : Type u} [Category.{v} Q] [Preadditive Q]
    [Linear ℂ Q] [MonoidalCategory Q] [BraidedCategory Q] [RightRigidCategory Q]
    {θ : 𝟭 Q ≅ 𝟭 Q} (hmod : TensorCat.IsModular ℂ θ)
    {U : Type 1} [Category.{0} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
    [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
    [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U] [Finite (Canon.SimpleClass U)]
    (hU : Canon.IsUnitary U) (hpU : Canon.HasPositiveDimensions U)
    (hdim : Canon.sphericalDim ℂ U = TensorCat.premodularDim ℂ θ)
    (hval : ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θ → ∀ (M : ClosedOrientedManifold 3) (z : ℂ),
      IsInvariant ℂ θ D M.carrier M.orientation z ↔
        Canon.IsMultiplicativeReshetikhinTuraevValue ℂ U D M.toOther z)
    {D : ℂ} (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) :
    ∃ (c : ℂ) (τ : (𝟙_ Canon.ExtendedSurface ⟶ 𝟙_ Canon.ExtendedSurface) → ℂ),
      c = D / Canon.gaussSumInv ℂ U ∧ c * conj c = 1 ∧
        (∀ (W : Canon.Bordism Canon.ExtendedSurface.empty.surface
              Canon.ExtendedSurface.empty.surface) (n : ℤ) (M : Canon.ClosedOrientedManifold 3)
            (κ : M.carrier ≃ₘ^∞⟮𝓡 3, Canon.collarModel 2⟯ W.carrier),
          Canon.IsOrientationPreserving M.orientation W.orientation κ → ∀ x,
            Canon.IsMultiplicativeReshetikhinTuraevValue ℂ U D M x →
              τ ((⟨W, n⟩ : Canon.WeightedBordism Canon.ExtendedSurface.empty
                Canon.ExtendedSurface.empty).homMk) = c ^ n * x) ∧
        (∀ (W : Canon.Bordism Canon.ExtendedSurface.empty.surface
              Canon.ExtendedSurface.empty.surface) (n : ℤ),
          τ ((⟨W, n⟩ : Canon.WeightedBordism Canon.ExtendedSurface.empty
              Canon.ExtendedSurface.empty).homMk) =
            c ^ n * τ ((⟨W, 0⟩ : Canon.WeightedBordism Canon.ExtendedSurface.empty
              Canon.ExtendedSurface.empty).homMk)) ∧
        τ (𝟙 _) = 1 ∧ (∀ f g, τ (f ≫ g) = τ f * τ g) ∧
        (∀ f, τ (Canon.ExtendedSurface.dag f) = conj (τ f)) ∧
        ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
          IsInvariant ℂ θ D X.toBordismB.carrier X.toBordismB.orientation
            (τ X.closedClass) := by
  classical
  have : Fintype (Canon.SimpleClass U) := Fintype.ofFinite _
  obtain ⟨t, ht, htiso, htsum, htempty⟩ := exists_closedInvariant hmod hD
  have htU : ∀ (M : Canon.ClosedOrientedManifold 3) (x : ℂ),
      Canon.IsMultiplicativeReshetikhinTuraevValue ℂ U D M x →
        x = t (ClosedOrientedManifold.ofOther M) := fun M x hx =>
    (ht _ x).1 ((hval _ hD (ClosedOrientedManifold.ofOther M) x).2 hx)
  have hUt : ∀ M : Canon.ClosedOrientedManifold 3,
      Canon.IsMultiplicativeReshetikhinTuraevValue ℂ U D M
        (t (ClosedOrientedManifold.ofOther M)) := fun M =>
    (hval _ hD (ClosedOrientedManifold.ofOther M) _).1 ((ht _ _).2 rfl)
  have hc := hpU.mul_conj_phase hU (hD.trans hdim.symm)
  obtain ⟨τ, hτ, hid, hcomp, hdag⟩ := Canon.ExtendedSurface.exists_closedClassValue
    (fun M => t (ClosedOrientedManifold.ofOther M)) _ hc (fun M N h => htiso _ _ h)
    (fun M N => by rw [ClosedOrientedManifold.ofOther_disjointUnion, htsum])
    (fun M hM => htempty _ hM)
    (fun M => (htU _ _ ((hUt M).conj_reverse hpU hU)).symm)
  refine ⟨_, τ,
    rfl, hc, fun W n M κ hκ x hx => by rw [hτ W n M κ hκ, htU M x hx], fun W n => ?_, hid, hcomp,
    hdag, fun X hX => ?_⟩
  · have : IsEmpty Canon.ExtendedSurface.empty.surface.carrier := inferInstanceAs (IsEmpty Empty)
    obtain ⟨M, κ, hκ⟩ := W.exists_closedOrientedManifold_diffeomorph
    rw [hτ W n M κ hκ, hτ W 0 M κ hκ, zpow_zero, one_mul]
  have : IsEmpty ExtendedSurface.empty.surface.toOther.carrier := inferInstanceAs (IsEmpty Empty)
  obtain ⟨M, κ, hκ⟩ := X.toBordismB.toOther.exists_closedOrientedManifold_diffeomorph
  have hψ : (Manifold.Orientation.ofOther M.orientation).Preserves X.toBordismB.orientation
      (κ.trans X.toBordismB.toOtherDiffeomorph.symm) := fun x =>
    (Manifold.ModelChange.preserves_equiv_symm _ _ X.toBordismB.orientation (κ x)).comp
      (((Manifold.Orientation.ofOther M.orientation).preserves_toOther_iff
        (OverCollarModel.orientation X.toBordismB.carrier X.toBordismB.orientation) κ).1 hκ x)
      (X.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
      (κ.mdifferentiable (by simp) _)
  refine IsInvariant.map_diffeomorph (M := (ClosedOrientedManifold.ofOther M).carrier)
    (κ.trans X.toBordismB.toOtherDiffeomorph.symm) hψ finrank_euclideanSpace_fin ((ht _ _).2 ?_)
  rw [ExtendedBordismB.closedClass_eq, hX]
  refine (hτ X.toBordismB.toOther 0 M κ hκ).trans ?_
  rw [zpow_zero, one_mul]

variable {I : Type} [Fintype I] [DecidableEq I]

open BordismB Tilting in
/-- **The numbers of the closed classes of a level.**  For the category of the quantum group at a
level with a modular structure of the R-matrix, `w` its dimension: a unitary model `U`, the phase
`c = √w / Δ` and a multiplicative `τ` on closed classes of weighted bordisms, conjugated by the
dagger, which is `c ^ n` times the surgery values of `U` and, at weight `0`, the invariant of the
category. -/
theorem exists_closedClassValue_quantumGroupCategory (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ)
    (s : ℂˣ) (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ)
    {w : ℝ} (hw0 : 0 < w) (hw : (w : ℂ) = TensorCat.premodularDim ℂ θ) :
    ∃ (U : Type 1) (_ : Category.{0} U) (_ : Abelian U) (_ : Linear ℂ U) (_ : MonoidalCategory U)
      (_ : MonoidalPreadditive U) (_ : MonoidalLinear ℂ U) (_ : RigidCategory U)
      (_ : BraidedCategory U) (_ : Canon.RibbonCategory U) (_ : Canon.IsModularCategory ℂ U)
      (_ : Finite (Canon.SimpleClass U)) (c : ℂ)
      (τ : (𝟙_ Canon.ExtendedSurface ⟶ 𝟙_ Canon.ExtendedSurface) → ℂ),
      Canon.IsUnitary U ∧ Canon.HasPositiveDimensions U ∧
        (((√w : ℝ) : ℂ)) ^ 2 = Canon.sphericalDim ℂ U ∧
        c = ((√w : ℝ) : ℂ) / Canon.gaussSumInv ℂ U ∧ c * conj c = 1 ∧
        (∀ (W : Canon.Bordism Canon.ExtendedSurface.empty.surface
              Canon.ExtendedSurface.empty.surface) (n : ℤ) (M : Canon.ClosedOrientedManifold 3)
            (κ : M.carrier ≃ₘ^∞⟮𝓡 3, Canon.collarModel 2⟯ W.carrier),
          Canon.IsOrientationPreserving M.orientation W.orientation κ → ∀ x,
            Canon.IsMultiplicativeReshetikhinTuraevValue ℂ U ((√w : ℝ) : ℂ) M x →
              τ ((⟨W, n⟩ : Canon.WeightedBordism Canon.ExtendedSurface.empty
                Canon.ExtendedSurface.empty).homMk) = c ^ n * x) ∧
        (∀ (W : Canon.Bordism Canon.ExtendedSurface.empty.surface
              Canon.ExtendedSurface.empty.surface) (n : ℤ),
          τ ((⟨W, n⟩ : Canon.WeightedBordism Canon.ExtendedSurface.empty
              Canon.ExtendedSurface.empty).homMk) =
            c ^ n * τ ((⟨W, 0⟩ : Canon.WeightedBordism Canon.ExtendedSurface.empty
              Canon.ExtendedSurface.empty).homMk)) ∧
        τ (𝟙 _) = 1 ∧ (∀ f g, τ (f ≫ g) = τ f * τ g) ∧
        (∀ f, τ (Canon.ExtendedSurface.dag f) = conj (τ f)) ∧
        ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
          IsInvariant ℂ θ ((√w : ℝ) : ℂ) X.toBordismB.carrier X.toBordismB.orientation
            (τ X.closedClass) := by
  obtain ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁, hU, hpU, hdim, hval⟩ :=
    exists_unitaryModel_quantumGroupCategory C hC k s hs hθ hmod
  have hD : (((√w : ℝ) : ℂ)) ^ 2 = TensorCat.premodularDim ℂ θ := by
    rw [← hw, ← Complex.ofReal_pow, Real.sq_sqrt hw0.le]
  obtain ⟨c, τ, h⟩ := exists_closedClassValue_of_unitaryModel hmod hU hpU hdim hval hD
  exact ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁, c, τ, hU, hpU, hD.trans hdim.symm, h⟩

end ReshetikhinTuraev

end
