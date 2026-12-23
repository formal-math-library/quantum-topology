/-
Endomorphisms of distinguished objects of closed and of marked surfaces.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Canon.CategoryTheory.Monoidal.AlgebraObject.HamiltonianReduction
import Canon.CategoryTheory.Monoidal.Module.CoendCounit
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.CategoryTheory.Monoidal.Module.Rigid
import Canon.FactorizationHomology.Coefficient
import Canon.FactorizationHomology.MarkedPointModule
import Canon.FactorizationHomology.MarkedPointModule.InducedModule
import Canon.FactorizationHomology.PunctureLoop
import Canon.FurtherTheorems.AnnulusTensor
import Canon.TensorCat.Ribbon

/-!
# Endomorphisms as Hamiltonian reductions: statement

* `FactorizationHomology.nonempty_end_linearEquiv_reduction`: the endomorphisms of the
  distinguished object of a closed surface, and of the projective objects inserted at a marked
  point, are Hamiltonian reductions of the moduli algebra of the punctured surface, and those of any
  inserted object are the endomorphisms of an induced module.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction PrTensor
  InfinityCat

namespace FactorizationHomology

/-- **Theorem 5.4** of the second paper of Ben-Zvi, Brochier and Jordan on integrating quantum
groups over surfaces, with its last isomorphism restated.  The text has
`End(i_{x*} N) = Hom(𝟙, B ⊗_F End(N))` for every object `N` inserted at a marked point, where Lean
contradicts our formal reading: `FactorizationHomology.not_nonempty_end_linearEquiv_reduction`.  What holds for
every `N` is that `End(i_{x*} N)` is the algebra of endomorphisms of the `B`-module `B ⊗_F N`; for
the `A`-projective `N` it is the algebra of the text.

Let `k` be a field, `A` a braided tensor category in `Pr_c`, abelian and rigid, with a twist `θ`,
and `S` a closed connected oriented surface with a chart `e` at a point `x`; let `j : S' ⟶ S` be the
complement of `x` and `c` the plane beside the puncture.  Factorization homology with coefficients
in `(A, θ)` exists, with the module category `M` of `S'`, its distinguished object `O`, the
monodromy `Γ` around the puncture and the distinguished object of `S`, and `A` has a coend algebra.
For each one `F`, the moduli algebra `B`, the internal endomorphisms of `O`, has exactly one quantum
moment map `F ⟶ B` of the puncture, that is, of an automorphism `G` of the action which at `O` is
conjugate to the monodromy `Γ` along duality (on `O` and a dual `V*`, `G` is the mate of `Γ` on
`O ⊙ V*` and `V`).  Then:

1. With `ε` the counit of `F`, the algebra `End(O_{A,S})` is the algebra of invariants
   `Hom(𝟙, B ⊗_F 𝟙)`.
2. Let any braided module category `(𝕄, E)` be attached to `x`.  The category of the labelled
   surface is the relative tensor product `M ⊠ 𝕄` over the category `∫_Ann A` of the annulus, which
   exists, and `i_{x*} N` is `O ⊠ N`; if `𝕄` is balanced, this is factorization homology of marked
   surfaces with coefficients in `𝕄`, which exists, and its functor that inserts objects at `x`.
   Every object `N` of `𝕄` has exactly one quantum moment map `ρ`, and the algebra `End(i_{x*} N)`
   is that of the endomorphisms of the `B`-module `B ⊗_F N`, the relative tensor product along the
   two moment maps.  If `N` is `A`-projective (its internal Hom is cocontinuous), it is
   `Hom(𝟙, B ⊗_F End(N))`.

The algebras `Hom(𝟙, -)` are quantum Hamiltonian reductions.  In all these algebras of endomorphisms
the product `f g` is `f` followed by `g`.

The moment maps are given by the source's formula for `ρ_Γ` (p. 26), which is that of `IsMomentMap`:
on `V* ⊗ V`, apply the automorphism `Γ` of the action to `N ⊙ V*`, then evaluate on `V`.  Both of
them, that of the puncture at `O` and that of `N`, are the maps that Proposition 4.2 reads off the
actions of `∫_Ann A`.  This is proved in `Canon/Lemmas/FurtherNotions/AnnulusCategory`.  The discs in
the annulus are the free modules over `F`.  They act on `M` and on every `(𝕄, E)`; a disc that goes
once round the annulus acts by the inverse of `Γ` and by `E`.  The moment maps are the maps that
these actions give from `F`, the internal endomorphisms of the unit, to those of `O` and of `N`
(`FurtherNotions.AnnulusCategory.isMomentMap_iff_punctureAction` and
`FurtherNotions.AnnulusCategory.isMomentMap_iff_annulusAction`).

As in the source from Remark 3.6 on, `A` is balanced, which is why the surfaces are oriented: this
is the balanced case of the theorem, in which a framing plays no part.  A braided module category
over a balanced `A` can lack a balancing
(`FactorizationHomology.exists_forall_not_isBalancedBy`).  It then labels no point in factorization
homology of oriented surfaces (`FactorizationHomology.exists_isMarkedFactorizationHomologyOf_iff`),
but excision, the source's (5.2), still gives its labelled surface.

For an `N` that is not `A`-projective the last isomorphism in (2) can fail, even if `N` is compact
and only a linear bijection is asked for (`FactorizationHomology.exists_isEmpty_end_linearEquiv`):
on the sphere, with `A` the graded vector spaces (`θ = 1`) and `𝕄` the graded `ℂ[t, t⁻¹]`-modules
with monodromy `t ^ d` on degree `d`, the point sends `N` to `B ⊗_F N = N/(t - 1)N`.  For
`N = ℂ ⊕ ℂ[t, t⁻¹]`, in degree `0` and with `t = 1` on `ℂ`, the endomorphisms of the image have
dimension `4`, but the invariants of `End(N)/(t - 1)` have dimension `3`.

Catalogue: qt-thm-endomorphism-algebra-of-the-distinguished-object-is-the-hami
First proved or stated (we believe): Ben-Zvi, Brochier, Jordan (2018), Quantum character varieties and braided module categories.
See more: bzbj-quantum-character-varieties p.17
Convention: (2) is for A-projective N, else Lean contradicts our formal reading: S², A = ℤ-graded Vect, 𝕄 = graded R-modules, R = ℂ⟨t,t⁻¹⟩, E = t^deg, N = ℂ ⊕ R: dim End(iN) = 4 ≠ 3; i(N) is O ⊠ N over ∫_Ann A, (5.2), for any 𝕄, balanced or not; A is balanced, standing from Remark 3.6 on (cited), so S is oriented; fg: f then g. For every N the algebra of (2) is End of the B-module B ⊗_F N. -/
theorem nonempty_end_linearEquiv_reduction {k : Type w} [Field k] (A : Pr.{w, w, w+1} k)
    [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [HasCoequalizers A.carrier]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k)]
    (habelian : Nonempty (Abelian A.carrier))
    (hrigid : LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (hθ : TensorCat.IsTwist θ)
    (S : Surface.{w + 1} false) [CompactSpace S] [ConnectedSpace S]
    [BoundarylessManifold S.corners S] (e : Surface.plane.{w + 1} false ⟶ S)
    (S' : Surface.{w + 1} false) (j : S' ⟶ S) (c : Surface.plane.{w + 1} false ⟶ S')
    (hc : Surface.IsPlaneBesidePuncture e j c) :
    (∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w+1} k)
        (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a) (D : Pr.{w, w, w+1} k)
        (OS : D.carrier),
        IsIntervalModuleOf 𝔽 c A θ M ∧ IsDistinguishedObject 𝔽 S' M O ∧
          IsPunctureMonodromyOf 𝔽 e j c A M Γ ∧ IsDistinguishedObject 𝔽 S D OS) ∧
      Nonempty (BraidedCategory.CoendAlgebra A.carrier) ∧
      ∀ (F : BraidedCategory.CoendAlgebra A.carrier)
        (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w+1} k)
        [MonoidalRightAction A.carrier M.carrier] (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a),
        IsIntervalModuleOf 𝔽 c A θ M → IsDistinguishedObject 𝔽 S' M O →
        IsPunctureMonodromyOf 𝔽 e j c A M Γ →
        ∃ (_ : (actionLeft A.carrier O).IsLeftAdjoint) (momentMap : F.toMon ⟶ internalEnd O),
          (∀ momentMap' : F.toMon ⟶ internalEnd O,
              (∃ G : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a,
                IsConjugateAt O Γ G ∧ IsMomentMap F O G momentMap'.hom) ↔ momentMap' = momentMap) ∧
          (∀ (D : Pr.{w, w, w+1} k) (OS : D.carrier), IsDistinguishedObject 𝔽 S D OS →
            ∃ ε : F.toMon ⟶ Mon.trivial A.carrier,
              (∀ ε' : F.toMon ⟶ Mon.trivial A.carrier, F.IsCounit ε' ↔ ε' = ε) ∧
                Bimod.IsHamiltonianReduction k (End OS)ᵐᵒᵖ momentMap ε) ∧
          ∀ (𝕄 : Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier 𝕄.carrier]
            [Pr.IsRightModuleCategory k A 𝕄]
            (E : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier),
            (∃ (D : Pr.{w, w, w+1} k) (T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier),
              Supplements.IsAnnulusTensorProduct k Γ E T) ∧
            (∀ φ, E.IsBalancedBy θ φ → ∃ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)
              (D : Pr.{w, w, w+1} k) (i : 𝕄.carrier ⥤ D.carrier),
              IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ ∧ IsPointPushforward 𝔾 e 𝕄 D i) ∧
            (∀ φ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) (D : Pr.{w, w, w+1} k)
              (i : 𝕄.carrier ⥤ D.carrier), IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ →
              IsPointPushforward 𝔾 e 𝕄 D i → ∃ T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier,
                Supplements.IsAnnulusTensorProduct k Γ E T ∧ Nonempty (T.obj O ≅ i)) ∧
            ∀ N : 𝕄.carrier, ∃ (_ : (actionLeft A.carrier N).IsLeftAdjoint)
              (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N)),
              (∀ ρ' : F.toMon ⟶ Mon.braidedOpposite (internalEnd N),
                  IsMomentMap F N E.aut ρ'.hom ↔ ρ' = ρ) ∧
                ∀ (D : Pr.{w, w, w+1} k) (T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier)
                  (i : 𝕄.carrier ⥤ D.carrier), Supplements.IsAnnulusTensorProduct k Γ E T →
                  Nonempty (T.obj O ≅ i) →
                  IsInducedEnd k (End (i.obj N))ᵐᵒᵖ momentMap ρ ∧
                    (PreservesColimitsOfSize.{w, w} (actionLeft A.carrier N).rightAdjoint →
                      Bimod.IsHamiltonianReduction k (End (i.obj N))ᵐᵒᵖ momentMap ρ) :=
  sorry

end FactorizationHomology
