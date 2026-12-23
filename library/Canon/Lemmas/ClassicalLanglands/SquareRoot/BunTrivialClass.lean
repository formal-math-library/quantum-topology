import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTrivial
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConstFamily

/-!
# The class of a trivial representation

For a representation `W` with trivial action the family `P ↦ W_P ⊗ L` comes from the point, so
its class is the constant class of `D(W ⊗ L)`.

## Main results

* `ClassicalLanglands.Bun.repClass_trivial`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TensorProduct

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {L : C.left.Modules} (hL : L.IsVectorBundle)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] in
/-- The identifications with the bundle on the point form squares over the maps of bases. -/
theorem isPullbackSquare_trivialTwistIso {V : FDComod.{u, u} k H}
    (htriv : ∀ v : V, V.coact v = v ⊗ₜ[k] (1 : H))
    {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b)
    (ht : toPoint a = Bun.toBase.map φ ≫ toPoint b) :
    Scheme.Modules.IsPullbackSquare (totalMap C.hom (Bun.toBase.map φ))
      (trivialTwistIso htriv hL b).hom (trivialTwistIso htriv hL a).hom
      (DetCohomology.totalCompIso C.hom (Bun.toBase.map φ) (toPoint b) (toPoint a) ht
        (trivialModel C (Module.finrank k V) L)).inv
      (twistedBundleComparison V L φ) := by
  have h : Scheme.Modules.IsPullbackSquare (totalMap C.hom φ.base)
      (trivialTwistIso htriv hL b).hom (trivialTwistIso htriv hL a).hom
      (DetCohomology.totalCompIso C.hom φ.base (toPoint b) (toPoint a)
        (Over.OverMorphism.ext (Over.w φ.base).symm)
        (trivialModel C (Module.finrank k V) L)).inv
      (twistedBundleComparison V L φ) :=
    trivialTwistIso_natural htriv hL φ
  exact h

/-- The class of a trivial representation is constant. -/
theorem repClass_trivial (V W : FDComod.{u, u} k H) (hW : ∀ x : W, W.coact x = x ⊗ₜ[k] 1)
    (hd : Module.finrank k W = Module.finrank k V) :
    repClass C hL W = StackModule.constClass _ (isLocallyFreeOfRank_trivialDet V hL) := by
  have key : ∀ (n : ℕ), n = Module.finrank k V →
      ∀ h : Scheme.Modules.IsLocallyFreeOfRank 1 (detCohomology C.hom
        (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (trivialModel C n L)),
      StackModule.constClass (Bun.toBase (C := C)
          (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) h =
        StackModule.constClass _ (isLocallyFreeOfRank_trivialDet V hL) := by
    rintro n rfl h
    rfl
  refine Eq.trans ?_ (key _ hd (isLocallyFreeOfRank_trivialDet W hL))
  refine (repFamily W hL).detClass_eq_constClass (DetCohomology.detBaseChangeData C.hom)
    (E₀ := trivialModel C (Module.finrank k W) L)
    ((Scheme.Modules.isVectorBundle_freeModule _ _).tensorObj (hL.pullback _))
    toPoint (trivialTwistIso hW hL) fun g ht => ?_
  rw [repFamily_map_hom]
  exact isPullbackSquare_trivialTwistIso hL hW g ht

end ClassicalLanglands.Bun

end
