/-
The module of a punctured surface read as a disc cocone with joining at the collar of the puncture.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Hypotheses
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Fibres
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureComparison
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.TransportedMomentMap
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.BridgesMomentMap

/-!
# The reading at a puncture and the moment map of the monodromy

The module category of a punctured surface, with its distinguished object and its monodromy, is
read as a factorization homology of a small copy of the punctured surface, acting being joining at
the joint of the collar, with the associativity and the loop of the nearer disc up to twists of
the two labels.  Then the internal endomorphisms of the distinguished object are the algebra of
the action at the puncture of a universal cocone, and the moment map of the monodromy is that of
its loops.

* `FactorizationHomology.Bridge.Puncture.PunctureReading`: the reading.
* `FactorizationHomology.Bridge.Puncture.exists_loopMomentMap_of_reading`.
-/

universe w

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Topology
open Canon (SurfaceOrientation DiscEmbeddings DiscConfiguration PresentableLinearCategory
  IsCocontinuousBilinear)
open FactorizationHomology.IncreasingMap (mix bounded beyond)
open FactorizationHomology.Mfld2Op (nearMap)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] Canon.MarkedInterval.BoundaryAction.monoidal

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k}
  [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier]
  {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
  [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : S ≃ₜ M₀)
  {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{w + 1} false ⟶ S'}
  (hc : Surface.IsPlaneBesidePuncture e j c) (hp : Surface.IsProperAtEnd c)

/-- The category `M` with its action, the object `O` and the monodromy `L` are read as a
factorization homology of the punctured copy, the action being joining at the joint of the collar,
with the associativity and the loop of the nearer disc up to common twists of the two labels. -/
def PunctureReading {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
    (M : Pr.{w, w, w + 1} k) [MonoidalRightAction A.carrier M.carrier] (O : M.carrier)
    (L : ∀ a b : A.carrier, (O ⊙ᵣ a) ⊙ᵣ b ≅ (O ⊙ᵣ a) ⊙ᵣ b) : Prop :=
  letI := balancedBraided hθ
  haveI := locallyCompactSpace_copy h hc
  IsCocontinuousBilinear k (curriedAction A.carrier M.carrier) ∧
    ∃ ν : Canon.DiscCocone k A.carrier (ofPr M).carrier (punctured (chartDisc h e)),
      ν.IsFactorizationHomology ∧ ∃ (ω : ν.distinguished ≅ O)
        (T : JoiningIso (collarJoint h hc hp).toDiscJoining ν (curriedAction A.carrier M.carrier))
        (P : ∀ a, ν.distinguished ⊙ᵣ a ⟶ ν.distinguished ⊙ᵣ a) (R : 𝟭 A.carrier ≅ 𝟭 A.carrier)
        (g : I → PlanesInto S' 2)
        (_ : ∀ t i, (g t).1 i ≫ j = nearPlane e
          (mix (LoopTime.shrink t) IncreasingMap.id bounded)
          (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) i)
        (p : Path ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
            ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc))
          ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
            ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc)))
        (_ : ∀ t, p t = copyDiscs h hc 2 (g t)),
        ∀ a b : A.carrier,
          let τ := P a ⊵ᵣ b ≫ (ν.distinguished ⊙ᵣ a) ⊴ᵣ R.hom.app b
          (T.tensorIso (assocPath h hc hp) a b).inv = (αᵣ ν.distinguished a b).hom ≫ τ ∧
            τ ≫ (T.doubleValue a b).hom ≫ (ν.value.transport p _).hom ≫
                (T.doubleValue a b).inv =
              ((ω.hom ⊵ᵣ a) ⊵ᵣ b ≫ (L a b).hom ≫ (ω.inv ⊵ᵣ a) ⊵ᵣ b) ≫ τ

variable {h hc hp}

omit [IsLocallyFinitelyPresentable.{w} A.carrier] in

/-- From the reading at the puncture the internal endomorphisms of `O` are the algebra of the
action at the puncture of a universal cocone, and the moment map of the monodromy is that of the
loops. -/
theorem exists_loopMomentMap_of_reading
    [∀ X : A.carrier, (tensorLeft X).IsLeftAdjoint]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {hθ : TensorCat.IsTwist θ} {M : Pr.{w, w, w + 1} k}
    [MonoidalRightAction A.carrier M.carrier] {O : M.carrier}
    {Ll : ∀ a b : A.carrier, (O ⊙ᵣ a) ⊙ᵣ b ≅ (O ⊙ᵣ a) ⊙ᵣ b}
    (hread : PunctureReading h hc hp hθ M O Ll)
    [IsFinitelyAccessibleCategory.{w} A.carrier]
    (hleft : ∀ x : A.carrier, IsFinitelyPresentable.{w} x → Nonempty (HasLeftDual x))
    (hfp : ∀ (x : A.carrier) [HasRightDual x], IsFinitelyPresentable.{w} x) :
    letI := balancedBraided hθ
    ∀ {D' : PresentableLinearCategory.{w, w, w + 1} k}
      {σ₀ : Canon.DiscCocone k A.carrier D'.carrier (punctured (chartDisc h e))}
      (_ : σ₀.IsUniversal) (B : (chartDisc h e).punctureInterval.BoundaryAction σ₀)
      (L : Canon.LoopedAction B.act),
      (∀ {r : ℕ} (x : DiscEmbeddings (punctured (chartDisc h e)) r) (a : A.carrier)
        (X : Fin r → A.carrier),
        (L.loop a).hom.app (σ₀.value.obj x X) = (B.insertion.loopIso x a X).hom) →
      ∀ {G : D'.carrier ⥤ A.carrier} (adj : B.act.flip.obj σ₀.distinguished ⊣ G)
        (F : BraidedCategory.CoendAlgebra A.carrier),
        ∃ (_ : (actionLeft A.carrier O).IsLeftAdjoint)
          (φ : Canon.RightActionEnd.algebra adj ≅ internalEnd O),
          ∀ momentMap : F.toMon ⟶ internalEnd O,
            (∃ Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a,
              (∀ (V : A.carrier) [HasRightDual V],
                (Γ O (Vᘁ : A.carrier)).hom ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A.carrier) V).inv ≫
                    O ⊴ᵣ ε_ V (Vᘁ : A.carrier) ≫ (ρᵣ O).hom =
                  (Ll (Vᘁ : A.carrier) V).hom ≫ (αᵣ O (Vᘁ : A.carrier) V).inv ≫
                    O ⊴ᵣ ε_ V (Vᘁ : A.carrier) ≫ (ρᵣ O).hom) ∧
                IsMomentMap F O Γ momentMap.hom) ↔
              momentMap = L.momentMap adj (coendToOther F) ≫ φ.hom := by
  let := balancedBraided hθ
  intro D' σ₀ hσ₀ B L hL G adj F
  have := locallyCompactSpace_copy h hc
  obtain ⟨hbil, ν, hν, ω, T, P, R, g, hg, p, hpg, hread⟩ := hread
  obtain ⟨Φ, ω', ψ, hΦ, hunit, htensor, hloop⟩ :=
    exists_comparison h hc hp hσ₀ B (fun a => (L.loop a).hom) (fun a {r} x X => hL x a X) hν hbil T
  -- the comparison in the vocabulary of the module category
  let ν₀ : M.carrier := ν.distinguished
  let ω₀ : Φ.functor.obj σ₀.distinguished ≅ ν₀ := ω'
  let ω₁ : ν₀ ≅ O := ω
  let χ : ∀ (x : A.carrier) (X : D'.carrier),
      Φ.functor.obj ((B.act.obj x).obj X) ≅ Φ.functor.obj X ⊙ᵣ x := fun x X => (ψ.app x).app X
  let u₀ : ν₀ ⊙ᵣ 𝟙_ A.carrier ≅ ν₀ := T.unitIso
  let P₀ : ∀ x, ν₀ ⊙ᵣ x ⟶ ν₀ ⊙ᵣ x := P
  let t₀ : ∀ x y, (ν₀ ⊙ᵣ x) ⊙ᵣ y ≅ ν₀ ⊙ᵣ (x ⊗ y) := fun x y =>
    T.tensorIso (assocPath h hc hp) x y
  let l₀ : ∀ x y, (ν₀ ⊙ᵣ x) ⊙ᵣ y ≅ (ν₀ ⊙ᵣ x) ⊙ᵣ y := fun x y =>
    T.doubleValue x y ≪≫ ν.value.transport p _ ≪≫ (T.doubleValue x y).symm
  have hχn : ∀ (x : A.carrier) {X Y : D'.carrier} (f : X ⟶ Y),
      Φ.functor.map ((B.act.obj x).map f) ≫ (χ x Y).hom = (χ x X).hom ≫ Φ.functor.map f ⊵ᵣ x :=
    fun x {_ _} f => (ψ.hom.app x).naturality f
  have hχd : ∀ {x y : A.carrier} (f : x ⟶ y), Φ.functor.map ((B.act.map f).app σ₀.distinguished) ≫
      (χ y σ₀.distinguished).hom =
        (χ x σ₀.distinguished).hom ≫ Φ.functor.obj σ₀.distinguished ⊴ᵣ f := fun f =>
    congr_app (ψ.hom.naturality f) σ₀.distinguished
  have h₁ : ((χ (𝟙_ A.carrier) σ₀.distinguished).hom ≫ ω₀.hom ⊵ᵣ 𝟙_ A.carrier) ≫ u₀.hom ≫
      ω₀.inv = Φ.functor.map B.insertion.unitIso.hom := hunit
  have h₂ : ∀ x y : A.carrier,
      Φ.functor.map ((Functor.LaxMonoidal.μ B.act x y).app σ₀.distinguished) ≫
        (χ (x ⊗ y) σ₀.distinguished).hom ≫ ω₀.hom ⊵ᵣ (x ⊗ y) =
      (χ y ((B.act.obj x).obj σ₀.distinguished)).hom ≫
        ((χ x σ₀.distinguished).hom ≫ ω₀.hom ⊵ᵣ x) ⊵ᵣ y ≫ (t₀ x y).hom := htensor
  have h₃ : ∀ x y : A.carrier,
      Φ.functor.map ((L.loop y).hom.app ((B.act.obj x).obj σ₀.distinguished)) ≫
        (χ y ((B.act.obj x).obj σ₀.distinguished)).hom ≫
          ((χ x σ₀.distinguished).hom ≫ ω₀.hom ⊵ᵣ x) ⊵ᵣ y =
      ((χ y ((B.act.obj x).obj σ₀.distinguished)).hom ≫
          ((χ x σ₀.distinguished).hom ≫ ω₀.hom ⊵ᵣ x) ⊵ᵣ y) ≫ (l₀ x y).hom := hloop g hg p hpg
  have h₄ : ∀ x y : A.carrier,
      (t₀ x y).inv = (αᵣ ν₀ x y).hom ≫ P₀ x ⊵ᵣ y ≫ (ν₀ ⊙ᵣ x) ⊴ᵣ R.hom.app y :=
    fun x y => (hread x y).1
  have h₅ : ∀ x y : A.carrier,
      (P₀ x ⊵ᵣ y ≫ (ν₀ ⊙ᵣ x) ⊴ᵣ R.hom.app y) ≫ (l₀ x y).hom =
        ((ω₁.hom ⊵ᵣ x) ⊵ᵣ y ≫ (Ll x y).hom ≫ (ω₁.inv ⊵ᵣ x) ⊵ᵣ y) ≫
          P₀ x ⊵ᵣ y ≫ (ν₀ ⊙ᵣ x) ⊴ᵣ R.hom.app y := fun x y => (hread x y).2
  -- the associativity up to the twists, before moving to `O`
  have h₆ : ∀ x y : A.carrier, (χ y ((B.act.obj x).obj σ₀.distinguished)).hom ≫
        ((χ x σ₀.distinguished).hom ≫ ω₀.hom ⊵ᵣ x) ⊵ᵣ y =
      Φ.functor.map ((Functor.LaxMonoidal.μ B.act x y).app σ₀.distinguished) ≫
        (χ (x ⊗ y) σ₀.distinguished).hom ≫ ω₀.hom ⊵ᵣ (x ⊗ y) ≫ (αᵣ ν₀ x y).hom ≫
          P₀ x ⊵ᵣ y ≫ (ν₀ ⊙ᵣ x) ⊴ᵣ R.hom.app y := fun x y => by
    rw [← h₄, reassoc_of% (h₂ x y), Iso.hom_inv_id, Category.comp_id]
  have hnatα : ∀ {m m' : M.carrier} (f : m ⟶ m') (x y : A.carrier),
      f ⊵ᵣ (x ⊗ y) ≫ (αᵣ m' x y).hom = (αᵣ m x y).hom ≫ (f ⊵ᵣ x) ⊵ᵣ y := fun {m m'} f x y => by
    have hf := actionAssocIso_hom_naturality (D := M.carrier) f (𝟙 x) (𝟙 y)
    simpa only [id_tensorHom_id, actionHom_id] using hf
  refine exists_loopMomentMap_of_equivalence adj L Ll F Φ.functor (ω₀ ≪≫ ω₁) χ hχn
    (fun {x y} f => ?_)
    (((MonoidalRightAction.actionRight M.carrier (𝟙_ A.carrier)).mapIso ω₁).symm ≪≫ u₀ ≪≫ ω₁)
    (fun x => ω₁.inv ⊵ᵣ x ≫ P₀ x ≫ ω₁.hom ⊵ᵣ x) R ?_ (fun x y => ?_) (fun x y => ?_)
    (fun f X => congr_app (ψ.hom.naturality f) X) (exists_loopTurnedBack hleft hfp L)
  · rw [reassoc_of% (hχd f), Category.assoc, action_exchange]
  · rw [B.η_distinguished, ← h₁]
    simp only [Iso.trans_hom, comp_actionHomLeft,
      Category.assoc, Iso.inv_hom_id_assoc]
    change _ = _ ≫ _ ≫ ω₁.hom ⊵ᵣ 𝟙_ A.carrier ≫ ω₁.inv ⊵ᵣ 𝟙_ A.carrier ≫ u₀.hom ≫ ω₁.hom
    rw [← comp_actionHomLeft_assoc ω₁.hom, Iso.hom_inv_id, id_actionHomLeft, Category.id_comp]
  · simp only [Iso.trans_hom]
    rw [comp_actionHomLeft ω₀.hom ω₁.hom x, ← Category.assoc (χ x σ₀.distinguished).hom,
      comp_actionHomLeft _ (ω₁.hom ⊵ᵣ x) y, ← Category.assoc (χ y _).hom, h₆,
      comp_actionHomLeft ω₀.hom ω₁.hom, Category.assoc, reassoc_of% (hnatα ω₁.hom x y)]
    simp only [comp_actionHomLeft, Category.assoc]
    rw [← comp_actionHomLeft_assoc (ω₁.hom ⊵ᵣ x), ← comp_actionHomLeft, Iso.hom_inv_id,
      id_actionHomLeft, id_actionHomLeft, Category.id_comp, ← action_exchange]
    rfl
  · simp only [Iso.trans_hom, comp_actionHomLeft, Category.assoc, hnatα ω₁.hom x y,
      reassoc_of% (hnatα ω₁.hom x y)]
    have : IsIso (P₀ x ⊵ᵣ y ≫ (ν₀ ⊙ᵣ x) ⊴ᵣ R.hom.app y) := by
      rw [show P₀ x ⊵ᵣ y ≫ (ν₀ ⊙ᵣ x) ⊴ᵣ R.hom.app y =
        (αᵣ ν₀ x y).inv ≫ (t₀ x y).inv by rw [h₄, Iso.inv_hom_id_assoc]]
      infer_instance
    have h₇ : Φ.functor.map ((L.loop y).hom.app ((B.act.obj x).obj σ₀.distinguished)) ≫
        Φ.functor.map ((Functor.LaxMonoidal.μ B.act x y).app σ₀.distinguished) ≫
          (χ (x ⊗ y) σ₀.distinguished).hom ≫ ω₀.hom ⊵ᵣ (x ⊗ y) ≫ (αᵣ ν₀ x y).hom =
        Φ.functor.map ((Functor.LaxMonoidal.μ B.act x y).app σ₀.distinguished) ≫
          (χ (x ⊗ y) σ₀.distinguished).hom ≫ ω₀.hom ⊵ᵣ (x ⊗ y) ≫ (αᵣ ν₀ x y).hom ≫
            (ω₁.hom ⊵ᵣ x) ⊵ᵣ y ≫ (Ll x y).hom ≫ (ω₁.inv ⊵ᵣ x) ⊵ᵣ y := by
      rw [← cancel_mono (P₀ x ⊵ᵣ y ≫ (ν₀ ⊙ᵣ x) ⊴ᵣ R.hom.app y)]
      simp only [Category.assoc]
      rw [← h₆, h₃, h₆]
      simp only [Category.assoc]
      have h := h₅ x y
      simp only [Category.assoc] at h
      rw [h]
    rw [reassoc_of% h₇, ← comp_actionHomLeft, ← comp_actionHomLeft, Iso.inv_hom_id,
      id_actionHomLeft, id_actionHomLeft, Category.comp_id]

end FactorizationHomology.Bridge.Puncture

end
