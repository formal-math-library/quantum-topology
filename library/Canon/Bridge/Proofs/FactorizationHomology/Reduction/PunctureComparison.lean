/-
A universal cocone at a puncture compared with a cocone with an action at the collar.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Equivalence
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.CollarLoop
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Loops

/-!
# The universal cocone at a puncture and a comparison at the collar

A boundary action on a universal cocone of the punctured surface and an action on another
factorization homology of it, compared with joining at the joint of the collar of the puncture, are
intertwined by an equivalence, naturally in the acting object.  At the distinguished objects it
carries the unit, the associativity along the attachments and the loop of the nearer of two
attached discs.

## Main results

* `FactorizationHomology.Bridge.Puncture.exists_comparison`.
-/

universe u w uD

open CategoryTheory Limits MonoidalCategory Topology
open Canon (SurfaceOrientation DiscEmbeddings DiscConfiguration MarkedInterval DiscValue
  PresentableLinearCategory IsCocontinuousBilinear BalancedBraided)
open FactorizationHomology.IncreasingMap (mix bounded beyond)
open FactorizationHomology.Mfld2Op (nearMap nearComponent)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] Canon.MarkedInterval.BoundaryAction.monoidal

variable {M M' : Surface.{u} false} [BoundarylessManifold M.corners M]
  [BoundarylessManifold M'.corners M'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : M ≃ₜ M₀)
  {e : Surface.plane.{u} false ⟶ M} {j : M' ⟶ M} {c : Surface.plane.{u} false ⟶ M'}
  (hc : Surface.IsPlaneBesidePuncture e j c) (hp : Surface.IsProperAtEnd c)

universe v uA

/-- The universal cocone with its boundary action and a comparison at the collar are equivalent,
with the unit, the associativity along the attachments and the loop of the nearer attached disc
carried along at the distinguished objects. -/
theorem exists_comparison [LocallyCompactSpace ({(chartDisc h e).centrePoint}ᶜ : Set M₀)]
    {k : Type w} [CommRing k] {A : Type uA} [Category.{v} A] [MonoidalCategory A]
    [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
    {D D' : PresentableLinearCategory.{w, v, uD} k}
    {τ : Canon.DiscCocone k A D'.carrier (punctured (chartDisc h e))} (hτ : τ.IsUniversal)
    (B : (chartDisc h e).punctureInterval.BoundaryAction τ)
    (l : ∀ a, B.act.obj a ⟶ B.act.obj a)
    (hl : ∀ (a : A) {r : ℕ} (x : DiscEmbeddings (punctured (chartDisc h e)) r) (X : Fin r → A),
      (l a).app (τ.value.obj x X) = (B.insertion.loopIso x a X).hom)
    {ν : Canon.DiscCocone k A D.carrier (punctured (chartDisc h e))}
    (hν : ν.IsFactorizationHomology) {F : A ⥤ D.carrier ⥤ D.carrier}
    (hF : IsCocontinuousBilinear k F)
    (T : JoiningIso (collarJoint h hc hp).toDiscJoining ν F) :
    ∃ (Φ : D' ⟶ D) (ω : Φ.functor.obj τ.distinguished ≅ ν.distinguished)
      (ψ : B.act ⋙ (Functor.whiskeringRight _ _ _).obj Φ.functor ≅
        F ⋙ (Functor.whiskeringLeft _ _ _).obj Φ.functor),
      Φ.functor.IsEquivalence ∧
      ((ψ.hom.app (𝟙_ A)).app τ.distinguished ≫ (F.obj (𝟙_ A)).map ω.hom) ≫ T.unitIso.hom ≫
          ω.inv = Φ.functor.map B.insertion.unitIso.hom ∧
      (∀ a b, Φ.functor.map ((Functor.LaxMonoidal.μ B.act a b).app τ.distinguished) ≫
          (ψ.hom.app (a ⊗ b)).app τ.distinguished ≫ (F.obj (a ⊗ b)).map ω.hom =
        (ψ.hom.app b).app ((B.act.obj a).obj τ.distinguished) ≫
          (F.obj b).map ((ψ.hom.app a).app τ.distinguished ≫ (F.obj a).map ω.hom) ≫
            (T.tensorIso (assocPath h hc hp) a b).hom) ∧
      ∀ (g : I → PlanesInto M' 2),
        (∀ t i, (g t).1 i ≫ j = nearPlane e (mix (LoopTime.shrink t) IncreasingMap.id bounded)
          (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) i) →
        ∀ p : Path ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
            ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc))
          ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
            ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc)),
          (∀ t, p t = copyDiscs h hc 2 (g t)) → ∀ a b,
          Φ.functor.map ((l b).app ((B.act.obj a).obj τ.distinguished)) ≫
              (ψ.hom.app b).app ((B.act.obj a).obj τ.distinguished) ≫
                (F.obj b).map ((ψ.hom.app a).app τ.distinguished ≫ (F.obj a).map ω.hom) =
            ((ψ.hom.app b).app ((B.act.obj a).obj τ.distinguished) ≫
                (F.obj b).map ((ψ.hom.app a).app τ.distinguished ≫ (F.obj a).map ω.hom)) ≫
              (T.doubleValue a b).hom ≫ (ν.value.transport p _).hom ≫
                (T.doubleValue a b).inv := by
  obtain ⟨T₁, hu, ht, hloop⟩ := exists_joinCoconeIso_collar h hc hp T
  obtain ⟨Φ, f, ψ, hΦ, hψ⟩ :=
    exists_equivalence_of_joinCoconeIso T₁ B.insertion hτ hν hF B.colinear
  refine ⟨Φ, carryAt Φ f (DiscEmbeddings.empty _) Fin.elim0, ψ, hΦ, ?_, fun a b => ?_,
    fun g hg p hpg a b => ?_⟩
  · rw [← hu]
    exact commutation_unit T₁ B.insertion ψ hψ
  · rw [← ht, B.μ_distinguished]
    exact commutation_tensor T₁ B.insertion ψ hψ a b
  · rw [← hloop g hg p hpg a b]
    let I₁ := (chartDisc h e).punctureInterval
    let mv := B.insertion.markedValue a
    let X : Fin 1 → A := Fin.cons a Fin.elim0
    have hnat : Φ.functor.map ((B.act.obj b).map mv.hom) ≫
        (ψ.hom.app b).app (τ.value.obj I₁.disc X) =
          (ψ.hom.app b).app ((B.act.obj a).obj τ.distinguished) ≫
            (F.obj b).map (Φ.functor.map mv.hom) :=
      (ψ.hom.app b).naturality mv.hom
    let χ₁ := (ψ.hom.app b).app ((B.act.obj a).obj τ.distinguished) ≫
      (F.obj b).map (carryActed (f := f) ψ a).hom
    let m₁ := (F.obj b).mapIso (T₁.markedValue a) ≪≫ T₁.comparisonAt I₁.disc b X
    let m₁' := (B.act.obj b).mapIso mv ≪≫ B.insertion.comparisonAt I₁.disc b X
    have h₁ : χ₁ ≫ m₁.hom = Φ.functor.map m₁'.hom ≫
        (carryAt Φ f (I₁.join 1 I₁.disc) (Fin.cons b X)).hom := by
      simp only [χ₁, m₁, m₁', Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc]
      rw [← Functor.map_comp_assoc, commutation_marked T₁ B.insertion ψ hψ a,
        Functor.map_comp_assoc, ← Category.assoc,
        ← hnat, Category.assoc]
      refine congrArg (Φ.functor.map _ ≫ ·) ?_
      rw [hψ, ← Category.assoc]
      exact shiftAt_carry T₁ B.insertion Φ f b _ _
    have hlb : (l b).app ((B.act.obj a).obj τ.distinguished) ≫ (B.act.obj b).map mv.hom =
        (B.act.obj b).map mv.hom ≫ (B.insertion.loopIso I₁.disc b X).hom :=
      ((l b).naturality mv.hom).symm.trans (congrArg (_ ≫ ·) (hl b I₁.disc X))
    refine natural_across Φ.functor h₁ h₁ ?_ ?_
      (carry_transport Φ f ((chartDisc h e).punctureLoop I₁.disc) (Fin.cons b X))
    · simp only [m₁', Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
      rw [reassoc_of% hlb]
      simp [MarkedInterval.JoinCoconeIso.loopIso]
    · simp [m₁, I₁, X, MarkedInterval.JoinCoconeIso.loopIso]

end FactorizationHomology.Bridge.Puncture

end
