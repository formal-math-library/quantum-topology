import Canon.Lemmas.DerivedGeometry.PerfectStacks.QuotientPerfect
import Canon.Lemmas.DerivedGeometry.PerfectStacks.RepresentationEnvelope
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.FiniteType

/-!
# Representations pulled back to a quotient stack

Let representations of an affine group act on the sheaves of `BG` by a functor that turns short
exact sequences into distinguished triangles, and let `f` be an exact monoidal pullback to `X/G`
carrying the regular representation to `A = q_* 𝒪_X`.  Then on `X/G` the unit lies in the thick
envelope of the `W ⊗ A` and `A` in the localising closure of a small family of dualisable objects
closed under shifts.  These are the inputs from representations for the twisted generators of
`X/G`.

See more: BFN, proof of Proposition 3.21.

## Main results

* `DerivedGeometry.PerfectStacks.exists_quotient_inputs_of_pullback`: the inputs.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open scoped TensorProduct

universe u v v' u₁ u₂

noncomputable section

namespace DerivedGeometry.PerfectStacks

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The regular representation of an affine group of finite type is spanned by a countable set. -/
theorem exists_countable_spanning_cofree [Algebra.FiniteType k H] :
    ∃ b : ℕ → ((Comod.cofree k H).obj (ModuleCat.of k k)).carrier,
      Submodule.span k (Set.range b) = ⊤ := by
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType k H)
  obtain ⟨b₀, hb₀⟩ := exists_surjective_nat (Option (Fin n →₀ ℕ))
  let b : ℕ → k ⊗[k] H := fun i =>
    (b₀ i).elim 0 fun m => (1 : k) ⊗ₜ g (MvPolynomial.monomial m 1)
  refine ⟨b, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨y, rfl⟩ := (TensorProduct.lid k H).symm.surjective x
  obtain ⟨p, rfl⟩ := hg y
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    obtain ⟨i, hi⟩ := hb₀ (some m)
    have h : (TensorProduct.lid k H).symm (g (MvPolynomial.monomial m c)) = c • b i := by
      rw [show MvPolynomial.monomial m c = c • MvPolynomial.monomial m 1 by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul,
        TensorProduct.lid_symm_apply]
      simp [b, hi]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem (hp trivial) (hq trivial)

/-- Every finite-dimensional comodule has an isomorphic copy on a coordinate space. -/
theorem exists_iso_coordComod (W : Comod.{u, u, u} k H)
    [Module.Finite k W.carrier] :
    ∃ d : Comod.CoordData k H, Nonempty (Comod.coordComod d ≅ W) := by
  let e := (Module.finBasis k W.carrier).equivFun
  obtain ⟨c, hc, h₁, h₂⟩ := Comod.exists_comod_of_injective W e.symm.toLinearMap e.symm.injective
    fun y => ⟨e.toLinearMap.rTensor H (W.coact (e.symm y)), by
      rw [← LinearMap.rTensor_comp_apply,
        show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id by ext; simp,
        LinearMap.rTensor_id, LinearMap.id_apply]
      rfl⟩
  let d : Comod.CoordData k H := ⟨Module.finrank k W.carrier, c, h₁, h₂⟩
  let f : Comod.coordComod d ⟶ W := Comod.ofHom (M := Comod.coordComod d) e.symm.toLinearMap hc.symm
  have : IsIso ((Comod.forget k H).map f) :=
    (ConcreteCategory.isIso_iff_bijective _).2 e.symm.bijective
  have := isIso_of_reflects_iso f (Comod.forget k H)
  exact ⟨d, ⟨asIso f⟩⟩

variable [CharZero k] [Algebra.FiniteType k H]
  {C₀ : Type u₁} [Category.{v} C₀] [Preadditive C₀] [HasZeroObject C₀] [HasShift C₀ ℤ]
  [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀] [MonoidalCategory C₀]
  {C : Type u₂} [Category.{v'} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [MonoidalCategory C] [BraidedCategory C] [∀ M : C, (tensorLeft M).CommShift ℤ]
  (f : C₀ ⥤ C) [f.Monoidal] [f.CommShift ℤ] [f.IsTriangulated]
  (Ψ₀ : Comod.{u, u, u} k H ⥤ C₀)
  [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) Ψ₀]
  [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) f]

/-- **Representations on a quotient stack.** Let `Ψ₀` turn short exact sequences of
representations into triangles and keep countable sums, let finite-dimensional representations go
to objects with duals, some representation to the unit, cofree ones to multiples of the regular
object `A₀`, and let the exact monoidal pullback `f` carry `A₀` to `A`.  Then the unit lies in the
thick envelope of the `W ⊗ A` and `A` in the localising closure of a small family of objects with
duals, closed under shifts. -/
theorem exists_quotient_inputs_of_pullback
    (hΨ₀ : ∀ S : ShortComplex (Comod.{u, u, u} k H), S.ShortExact →
      ∃ δ : Ψ₀.obj S.X₃ ⟶ (Ψ₀.obj S.X₁)⟦(1 : ℤ)⟧,
        Triangle.mk (Ψ₀.map S.f) (Ψ₀.map S.g) δ ∈ distTriang C₀)
    (hdual : ∀ W : Comod.{u, u, u} k H, Module.Finite k W.carrier →
      ∃ L : C₀, Nonempty (ExactPairing (Ψ₀.obj W) L))
    {V₁ : Comod.{u, u, u} k H} (i₁ : Ψ₀.obj V₁ ≅ 𝟙_ C₀)
    {A₀ : C₀} (hcofree : ∀ W, ∃ X, Nonempty (Ψ₀.obj ((Comod.cofree k H).obj W) ≅ X ⊗ A₀))
    (hregular : Nonempty (Ψ₀.obj ((Comod.cofree k H).obj (ModuleCat.of k k)) ≅ A₀))
    (hline : ∀ n : ℤ, ∃ L : C, Nonempty (ExactPairing ((𝟙_ C)⟦n⟧) L))
    {A : C} (hA : Nonempty (f.obj A₀ ≅ A)) :
    ObjectProperty.triangEnvelope (fun I : C => ∃ W, Nonempty (I ≅ W ⊗ A)) (𝟙_ C) ∧
      ∃ (ι : Type u) (V Vd : ι → C) (_ : ∀ a, ExactPairing (Vd a) (V a)),
        (∀ a (n : ℤ), ∃ b, Nonempty ((V a)⟦n⟧ ≅ V b)) ∧
          ObjectProperty.localizingClosure.{u} (fun I => ∃ a, Nonempty (I ≅ V a)) A := by
  obtain ⟨r⟩ := hregular
  obtain ⟨i⟩ := hA
  have hΨ : ∀ S : ShortComplex (Comod.{u, u, u} k H), S.ShortExact →
      ∃ δ : (Ψ₀ ⋙ f).obj S.X₃ ⟶ ((Ψ₀ ⋙ f).obj S.X₁)⟦(1 : ℤ)⟧,
        Triangle.mk ((Ψ₀ ⋙ f).map S.f) ((Ψ₀ ⋙ f).map S.g) δ ∈ distTriang C := fun S hS => by
    obtain ⟨δ, hδ⟩ := hΨ₀ S hS
    exact ⟨f.map δ ≫ (f.commShiftIso (1 : ℤ)).hom.app _, f.map_distinguished _ hδ⟩
  let P : ObjectProperty C := fun I => ∃ W, Nonempty (I ≅ W ⊗ A)
  refine ⟨P.triangEnvelope.prop_of_iso (f.mapIso i₁ ≪≫ (Functor.Monoidal.εIso f).symm)
    (triangEnvelope_of_cofree (P := P) (Ψ₀ ⋙ f) hΨ (fun W => ?_) V₁), ?_⟩
  · obtain ⟨X, ⟨e⟩⟩ := hcofree W
    exact ⟨f.obj X, ⟨f.mapIso e ≪≫ (Functor.Monoidal.μIso f X A₀).symm ≪≫ whiskerLeftIso _ i⟩⟩
  · let ι : Type u := Comod.CoordData k H × ℤ
    let V : ι → C := fun a => (f.obj (Ψ₀.obj (Comod.coordComod a.1)))⟦a.2⟧
    have hV : ∀ a, ∃ L, Nonempty (ExactPairing L (V a)) := fun a => by
      obtain ⟨L, ⟨_⟩⟩ := hdual (Comod.coordComod a.1) inferInstance
      let := Functor.Monoidal.mapExactPairing f (Ψ₀.obj (Comod.coordComod a.1)) L
      obtain ⟨L', ⟨_⟩⟩ := exists_exactPairing_shift hline
        (W := f.obj (Ψ₀.obj (Comod.coordComod a.1))) (W' := f.obj L) a.2
      exact ⟨L', ⟨BraidedCategory.exactPairing_swap _ L'⟩⟩
    choose Vd hVd using hV
    refine ⟨ι, V, Vd, fun a => (hVd a).some, fun a n =>
      ⟨(a.1, a.2 + n), ⟨((shiftFunctorAdd C a.2 n).app _).symm⟩⟩, ?_⟩
    obtain ⟨b, hb⟩ := exists_countable_spanning_cofree (k := k) (H := H)
    refine fun Q hQ hle => Q.prop_of_iso (f.mapIso r ≪≫ i)
      (localizingClosure_of_countable (Ψ₀ ⋙ f) hΨ (P := fun I => ∃ a, Nonempty (I ≅ V a))
        (fun W hW => ?_) _ b hb Q hQ hle)
    obtain ⟨d, ⟨e⟩⟩ := exists_iso_coordComod W
    exact ⟨(d, 0), ⟨(Ψ₀ ⋙ f).mapIso e.symm ≪≫ ((shiftFunctorZero C ℤ).app _).symm⟩⟩

end DerivedGeometry.PerfectStacks
