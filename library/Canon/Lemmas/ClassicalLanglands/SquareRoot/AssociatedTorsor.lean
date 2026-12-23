import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedVolume
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualRepresentation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorVectorBundle

/-!
# Linear algebra of the bundles associated with a torsor

For a torsor the bundle of a dual representation is the dual bundle and the bundle of
`V ⊕ V^∨` has trivial determinant in characteristic prime to `(dim V)!`.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry

namespace ClassicalLanglands.IsTorsorAction

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y P : Scheme.{u}} {f : Y ⟶ Spec (.of k)} {π : P ⟶ Y}
  {α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P}
  {hα : α ≫ π = pullback.fst _ _ ≫ π} (hT : IsTorsorAction f π α hα)

include hT

/-- For a torsor, an invariant perfect pairing makes the bundle of `V'` the dual of that of `V`. -/
theorem isIso_toDual {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
    (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
    (hperf : Function.Bijective B) :
    IsIso (SquareRoot.toDual f π α hα hT.existsUnique_toTotal B hB) :=
  SquareRoot.isIso_toDual f π α hα hT.existsUnique_toTotal B hB (hT.exists_frame V) hperf

/-- Every representation has one whose bundle is the dual bundle, on every torsor. -/
theorem exists_iso_dual (V : FDComod.{u, u} k H) :
    ∃ V' : FDComod.{u, u} k H, Nonempty (associatedBundle f π α hα V' ≅
      Scheme.Modules.dual (associatedBundle f π α hα V)) := by
  obtain ⟨V', B, hperf, hB⟩ := SquareRoot.exists_invariant_pairing V
  have := hT.isIso_toDual B hB hperf
  exact ⟨V', ⟨asIso (SquareRoot.toDual f π α hα hT.existsUnique_toTotal B hB)⟩⟩

/-- For a torsor in characteristic zero the determinant of the bundle of `V ⊕ V^∨` is trivial. -/
theorem isIso_detVolume [CharZero k] {W V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
    (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
    (hperf : Function.Bijective B) (p : W ⟶ V) (p' : W ⟶ V') (i : V ⟶ W) (i' : V' ⟶ W)
    (hip : i ≫ p = 𝟙 V) (hip' : i ≫ p' = 0) (hi'p : i' ≫ p = 0) (hi'p' : i' ≫ p' = 𝟙 V')
    (hsum : p ≫ i + p' ≫ i' = 𝟙 W) :
    IsIso (SquareRoot.detVolume f π α hα hT.existsUnique_toTotal B hB p p') :=
  SquareRoot.isIso_detVolume f π α hα hT.existsUnique_toTotal B hB p p' i i' hip hip' hi'p hi'p'
    hsum (hT.exists_frame V) hperf (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

end ClassicalLanglands.IsTorsorAction
