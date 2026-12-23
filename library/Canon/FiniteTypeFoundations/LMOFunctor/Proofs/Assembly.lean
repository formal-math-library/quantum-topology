/-
The LMO functor from the values on presentations.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.ClosedInput
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.ClaspProduct
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Exists
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.PresentationMoves
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Uniqueness
import Canon.Lemmas.FiniteTypeFoundations.Associator.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAId
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeClass
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.FunctorAssembly
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.IdentityValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReadsLinking
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence

/-!
# The LMO functor

The normalised values are unique, exist, compose and are the identities on the identities, so
they form the functor; its value on a closed morphism is the Århus integral.

Route: values of presentations, invariant under the moves relative to the ends; composites by
stacking over the row of clasps.

## Main results

* `FiniteTypeFoundations.exists_lmoFunctor_of_integrates`
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory MonoidalCategory StrandChord
open scoped Manifold

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- Presentations of equivalent cobordisms are related by moves after a rescaling. -/
theorem exists_rescaled_eqvGen {g f k k' : ℕ} {M M' : Cobordism g f}
    (hM : Quot.mk Cobordism.Equivalent M = Quot.mk Cobordism.Equivalent M')
    {T T' : BottomTopTangle g f} (hT : T.Presents M) (hT' : T'.Presents M')
    {S : FramedTangleB (g + f) k} {S' : FramedTangleB (g + f) k'}
    (hS : IsSurgeryOn S T) (hS' : IsSurgeryOn S' T') :
    ∃ S₀ S₀', S.IsRescaling S₀ ∧ S'.IsRescaling S₀' ∧
      Relation.EqvGen RelativeKirby.TangleMove ⟨k, S₀⟩ ⟨k', S₀'⟩ := by
  obtain ⟨S₀, hr, hw, hh, hS₀⟩ := RelativeKirby.exists_rescaled hS
  obtain ⟨S₀', hr', hw', hh', hS₀'⟩ := RelativeKirby.exists_rescaled hS'
  exact ⟨S₀, S₀', hr, hr', RelativeKirby.eqvGen_tangleMove_of_presents
    (Cobordism.equivalent_of_mk_eq hM) hT hT' hS₀ hS₀' hw hh hw' hh'⟩

/-- **The LMO functor**, given that an encircling circle integrates away. -/
theorem exists_lmoFunctor_of_integrates (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (hB2 : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → IntegratesTwistedCircle Φ ε) :
    ∃ (F : LCobQ ⥤ TsACat ℚ)
      (hF : ∀ w : LCobQ, F.obj w = NonAssocWord.length (w : NonAssocWord Unit))
      (hT : ∀ a b : LCobQ, F.obj (LCobQ.tensor a b) = F.obj a ⊗ F.obj b),
      (∀ (w v : LCobQ) (M : w ⟶ v)
          (z : topSubstantial ℚ (NonAssocWord.length (w : NonAssocWord Unit))
            (NonAssocWord.length (v : NonAssocWord Unit))),
        IsLMOValue Φ (w : NonAssocWord Unit) (v : NonAssocWord Unit) (Subtype.val M) z ↔
          F.map M = eqToHom (hF w) ≫ z ≫ eqToHom (hF v).symm) ∧
      (∀ (a a' b b' : LCobQ) (u : a ⟶ a') (v : b ⟶ b'),
        F.map (LCobQ.tensorHom u v) =
          eqToHom (hT a b) ≫ (F.map u ⊗ₘ F.map v) ≫ eqToHom (hT a' b').symm) ∧
      ∀ (M : @Quiver.Hom LCobQ _ (1 : NonAssocWord Unit) (1 : NonAssocWord Unit))
        (M₀ : Cobordism 0 0),
        Quot.mk _ M₀ = Subtype.val (M : LagrangianClass 0 0) →
        (∃ N, M₀.IsCappedBy N) ∧
        ∀ N : BordismB.ClosedOrientedManifold 3, M₀.IsCappedBy N →
          Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧
          ∃ (z : topSubstantial ℚ 0 0) (y : Jacobi.Space.Completed ℚ),
            IsLMOValue Φ 1 1 (Subtype.val M) z ∧ z.1 = JacobiSeries.ofClosed _ y ∧
            ∀ x : Jacobi.Space.Completed ℂ, Aarhus.IsValue N x ↔
              x = Jacobi.Space.Completed.baseChange (algebraMap ℚ ℂ) y := by
  have hlink : ReadsLinking Φ := readsLinking hΦ hG
  have hdiag : ∀ {g f k : ℕ} (T : BottomTopTangle g f) (S : FramedTangleB (g + f) k),
      IsSurgeryOn S T → ∀ w v : NonAssocWord Unit, w.length = g → v.length = f →
        ∃ D : QTangleDecomposition (ArcIndex g f ⊕ Fin k),
          D.Presents (presentationComponents g f k) S ∧ D.top = bulletWord w ∧
            D.bottom = bulletWord v :=
    fun _ _ hS => QTangleDecomposition.exists_presents_boundary hS
  have hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z :=
    exists_isLMOValue hΦ hG hlink (fun T hT => by
      obtain ⟨T', hc, hP, k, S, Lk, hS, h⟩ := exists_straightPresentation T hT
      exact ⟨T', hc, hP, k, S, Lk, hS.isSurgeryPresentation, h⟩) hdiag
  have huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z' :=
    fun _ _ _ _ _ h h' => isLMOValue_unique hΦ hG hB2
      (fun hM _ _ _ _ hT hT' _ _ hS hS' => exists_rescaled_eqvGen hM hT hT' hS hS') h h'
  have hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y) :=
    fun hw hx hv c d _ _ hy hz => isLMOValue_comp hΦ hG hlink exists_straightPresentation hdiag
      huniq stackPresents hw hx hv c d hy hz
  obtain ⟨F, hF, hT, hchar, htens⟩ := exists_functor_of_isLMOValue hex huniq
    (isLMOValue_identity hΦ hG hlink hex huniq hcomp) hcomp
  refine ⟨F, hF, hT, hchar, htens, fun M M₀ hM₀ => ?_⟩
  obtain ⟨P, hP, hPL⟩ := (M : LagrangianClass 0 0).2
  have hL : M₀.IsLagrangian :=
    hPL.of_equivalent (Cobordism.equivalent_of_mk_eq (hP.trans hM₀.symm))
  obtain ⟨hcap, hclosed⟩ := closed_input hΦ hG hB2 M₀ hL
  refine ⟨hcap, fun N hN => ⟨(hclosed N hN).1, ?_⟩⟩
  obtain ⟨z, hz⟩ := hex (g := 0) (f := 0) (w := 1) (v := 1) rfl rfl (M : LagrangianClass 0 0)
  obtain ⟨-, M₁, u, t, hM₁, hu, ht, rfl⟩ := id hz
  obtain ⟨T, hT, r⟩ := hu
  have he : M₁.Equivalent M₀ := Cobordism.equivalent_of_mk_eq (hM₁.trans hM₀.symm)
  obtain ⟨y, hy, hiff⟩ := (hclosed N hN).2 u.1 ⟨T, hT.of_equivalent he, r⟩
  have ht' : t = TsA.id ℚ 0 := by
    refine Subtype.ext (ht.trans ?_)
    simp [tGenus, TsA.id, show ∀ h : (0 : DiagramSpace ℚ (Fin 0 ⊕ Fin 0)) ∈
      DiagramSpace.degreePart ℚ (Fin 0 ⊕ Fin 0) 1, (⟨0, h⟩ : DiagramSpace.degreePart ℚ _ 1) = 0
      from fun _ => rfl, GradedCompletion.exp_zero]
  exact ⟨TsA.comp u t, y, hz, by rw [ht', TsA.comp_id]; exact hy, hiff⟩

end FiniteTypeFoundations

end
