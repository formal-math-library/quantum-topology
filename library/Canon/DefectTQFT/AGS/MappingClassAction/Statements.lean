import Canon.AGS.ModuliAlgebra
import Canon.DefectTQFT.AGS.DehnTwistElement
import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.RT.Theory.QuantumRepresentation
import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.QuantumGroup.RestrictedBraiding
import Canon.ReshetikhinTuraev.StateSpace
import Canon.RootSystem.LacingNumber
import Canon.RootSystem.LevelWeights
import Canon.RootSystem.ReducedWord
import Canon.Surface.Basic
import Canon.Surface.DehnTwist
import Canon.TensorCat.Modular
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.Semisimplification
import Canon.Tilting.Category
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The mapping class group of a closed surface and its truncated moduli algebra

The theorem of Alekseev and Schomerus: the mapping class group of a closed surface acts on the
moduli algebra of the semisimple category of a quantum group at level `k` by inner
automorphisms, the Dehn twists by the elements `ĥ(x) = ∑ v_K⁻¹ χ^K(x)`, and the projective
representation so obtained is that of Reshetikhin and Turaev.
-/

open QuantumGroup CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Manifold ContDiff

namespace DefectTQFT.AGS

/-- **The mapping class group acts on the truncated moduli algebra by inner automorphisms
implementing the Reshetikhin–Turaev representation.**

Let `C` be the Cartan datum of a simple Lie algebra with lacing number `m` and index `D`, let
`k ≥ 1` and `s = exp(π i / (m (k + h^∨) D))`, so that `q = s ^ D = exp(π i / (m (k + h^∨)))`, with
short roots of squared length `2`.  On the category `T` of tilting modules of the quantum group at
`q` the universal R-matrix gives the braiding and the ribbon element the twist, both written along a
reduced word `w₀` of the longest element of the Weyl group.  The irreducible modules of nonzero
quantum dimension in `T` are the indecomposable ones whose highest weights are the dominant weights
of level `k`.  The semisimple truncation of `T` is its semisimplification `Q`, the quotient by the
negligible morphisms.  It is modular, and these modules are its simple objects.  Projections `π` of
the invariant elements of the loop algebra of genus `g` onto the moduli algebra `End(V_g)` exist;
let `π` be one.  For a closed surface of genus `g`, on which fat graphs with one vertex exist, and
every such fat graph:

* every diffeomorphism has a lift fixing the loop around the cilium, and every such lift induces
  exactly one endomorphism of the loop algebra, an automorphism; there is exactly one action `α` of
  the mapping classes on `End(V_g)` in which the class of a diffeomorphism acts as all its lifts do;
* every class acts on `End(V_g)` as conjugation by an invertible element, unique up to a nonzero
  scalar, so a projective representation `r` on `V_g` results;
* every simple closed curve `c` with a Dehn twist is represented by the class `w` of a simple
  loop at the vertex, as a curve through it; for every such `w` the twist acts trivially if
  `w = 1`, and otherwise is implemented by the inverse ribbon element `π(∑ v_K⁻¹ χ^K)` over the
  circle `x`, one of `w` and `w⁻¹`, whose characters are `c_x^I = κ_I tr_q(M^I(x))`;
* Reshetikhin–Turaev theories of `Q` exist, and one linear isomorphism of state spaces carries
  `r` to the quantum representation.

Catalogue: qt-thm-w-mapping-class-group-acts-on-the-truncated-moduli
Convention: mapping classes: diffeomorphisms up to smooth isotopy (AS p.39), on closed surfaces the same as by homeomorphisms; composing with the canonical isomorphism is read as the map induced by a lift fixing the cilium loop; twists right-handed, graph read against the orientation, so the element is v⁻¹.
First proved or stated (we believe): Alekseev, Schomerus (1995), Representation theory of Chern–Simons observables [stated, with partial proof]. -/
theorem mappingClassGroup_acts_on_moduliAlgebra {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (hk : 1 ≤ k) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (w₀ : List I) (hw : C.IsLongestWord w₀) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    let Tilt := Tilting.isTilting C (s ^ C.index)
    let T : Type 1 := Tilt.FullSubcategory
    ∃ (_ : Fact (∀ M, Tilt M → Tilt Mᘁ)) (_ : Tilt.IsMonoidal) (_ : BraidedCategory T)
      (θ : 𝟭 T ≅ 𝟭 T),
      (∀ (X Y : T) (t : (X.obj ⊗ Y.obj).V),
        (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀ t) ∧
      (∀ (X : T) (v : X.obj.V), (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w₀ v) ∧
      (∀ X : T, Simple X.obj ∧ PivotalCategoryB.dim X ≠ 0 ↔
        ∃ x : C.levelWeights k, Tilting.IsIndecomposableTilting C (s ^ C.index) x X.obj) ∧
      let N := TensorIdeal.negligible ℂ T
      let θQ := TensorIdeal.Quotient.natIsoId N θ
      let Q : Type 1 := TensorCat.Semisimplification ℂ T
      ∃ (_ : TensorCat.IsFusion ℂ Q) (_ : HasFiniteBiproducts Q)
        (_ : Finite (TensorCat.SimpleClass Q)),
      TensorCat.IsModular ℂ θQ ∧
      (∃ e : C.levelWeights k ≃ TensorCat.SimpleClass Q,
        ∀ x : C.levelWeights k, ∃ X : T,
          Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) X.obj ∧
            Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj X)) ∧
      Nonempty (BraidedCategory.CoendAlgebra Q) ∧
      ∀ F : BraidedCategory.CoendAlgebra Q,
        ∃ _ : ∀ X : Q, (tensorLeft X).IsLeftAdjoint,
          ∀ g : ℕ,
            let V := ReshetikhinTuraev.stateSpace ℂ Q g
            let EndV := Module.End ℂ V
            let AutV := V ≃ₗ[ℂ] V
            let Proj := (𝟙_ Q ⟶ (_root_.AGS.graphAlgebra F g).X) →ₗ[ℂ] EndV
            (∃ π : Proj, IsModuliProjection ℂ θQ F g Fin.elim0 π) ∧
            ∀ π : Proj, IsModuliProjection ℂ θQ F g Fin.elim0 π →
            ∀ (S : DGGPR.DecoratedSurface Q) (hS : S.marks = ∅),
              let X := S.surface.carrier
              let o := S.surface.orientation
              Surface.IsOfType X g 0 0 →
              let Γ := Surface.Mod o (∅ : Set X)
              let P := standardPattern g
              let W := FreeGroup (Fin (2 * g))
              Nonempty (FatGraph P o) ∧
              ∀ e : FatGraph P o,
                (∀ f : Surface.diffeoGroup o (∅ : Set X), (∃ ρ : MulAut W, IsLift g 0 e f ρ) ∧
                  ∀ ρ : MulAut W, IsLift g 0 e f ρ →
                    ∃ φ : GluingPattern.algebra P F ≅ GluingPattern.algebra P F, ∀ φ',
                      FurtherTheory.AGS.IsMonodromyEndomorphism θQ P F ρ.toMonoidHom φ' ↔
                        φ' = φ.hom) ∧
                ∃ (α : Γ →* (EndV ≃ₐ[ℂ] EndV)) (r : Γ →* LinearEquiv.ProjGenLinGroup ℂ V),
                  (∀ α' : Γ →* (EndV ≃ₐ[ℂ] EndV), α' = α ↔
                    ∀ (f : Surface.diffeoGroup o (∅ : Set X)) (ρ : MulAut W) φ, IsLift g 0 e f ρ →
                      FurtherTheory.AGS.IsMonodromyEndomorphism θQ P F ρ.toMonoidHom φ →
                        ∀ x, α' (QuotientGroup.mk f) (π x) = π (x ≫ φ.hom)) ∧
                  (∀ m (h : AutV), r m = QuotientGroup.mk h ↔ ∀ x, α m x = h.conj x) ∧
                  (∀ h h' : AutV, h.conj = h'.conj →
                    ∃ a : ℂ, a ≠ 0 ∧ h'.toLinearMap = a • h.toLinearMap) ∧
                  (∀ (c : Set X) (t : Γ), Surface.IsDehnTwist o ∅ c t →
                    (∃ w : W, IsSimpleLoopWord P w ∧ IsCurveWord e c w) ∧
                    ∀ w : W, IsSimpleLoopWord P w → IsCurveWord e c w →
                      (w = 1 → r t = 1) ∧ (w ≠ 1 → ∃ x, (x = w ∨ x = w⁻¹) ∧
                        ∃ κ : 𝟭 Q ≅ 𝟭 Q, κ ≪≫ κ = θQ.symm ∧ ∃ M N, ∃ h : AutV,
                          FurtherTheory.AGS.IsPathMonodromy κ P F x M ∧
                          (∀ Y : Q, _root_.AGS.quantumTrace θQ N Y =
                            _root_.AGS.quantumCharacter κ M Y) ∧
                          LinearEquiv.toLinearMap h = π (dehnTwistElement ℂ θQ N) ∧
                            r t = QuotientGroup.mk h)) ∧
                  ∀ D : ℂ, D ^ 2 = TensorCat.premodularDim ℂ θQ →
                    Nonempty (RTTheory ℂ θQ D) ∧
                    ∀ Z : RTTheory ℂ θQ D,
                      ∃ L : V ≃ₗ[ℂ] Z.obj S, ∀ m (h : AutV),
                        r m = QuotientGroup.mk h →
                        quantumRepresentation Z.isGraphTQFT.1 S hS m =
                          QuotientGroup.mk (L.symm ≪≫ₗ h ≪≫ₗ L) :=
  sorry

end DefectTQFT.AGS
