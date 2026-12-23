/-
The associativity and the loop at a puncture, up to twists, on a disc cocone compared with the
tame planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingTwice
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.EmptyValue
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.LiftedLoop
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.LoopAssembly
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureLift

/-!
# The associativity and the loop at a puncture

When a disc cocone of the small copy of a punctured surface is compared with the values of the
tame planes in the reading of an action, joining along the collar of the puncture has, at the
distinguished object, the associator of the action and the monodromy as associativity and loop,
up to common twists of the two labels and one isomorphism with the object of the empty surface.

## Main results

* `FactorizationHomology.Bridge.Puncture.exists_twistedLaws`.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction Topology PrTensor PrTensor.PrOp.Fam
  InfinityCat InfinityCat.OperadicNerve
open Canon (DiscEmbeddings DiscConfiguration swapFirst BalancedBraided)
open FactorizationHomology.IncreasingMap (mix bounded beyond)
open FactorizationHomology.Mfld2Op (nearMap)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

section Carry

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalRightAction C D] {m m' : D} (v : m ≅ m') {a b : C} {P : m ⊙ᵣ a ⟶ m ⊙ᵣ a} {r : b ⟶ b}

/-- The twists of two labels, carried along an isomorphism of the object. -/
theorem twists_carried :
    (v.inv ⊵ᵣ a ≫ P ≫ v.hom ⊵ᵣ a) ⊵ᵣ b ≫ (m' ⊙ᵣ a) ⊴ᵣ r =
      (v.inv ⊵ᵣ a) ⊵ᵣ b ≫ (P ⊵ᵣ b ≫ (m ⊙ᵣ a) ⊴ᵣ r) ≫ (v.hom ⊵ᵣ a) ⊵ᵣ b := by
  simp only [comp_actionHomLeft, Category.assoc]
  rw [action_exchange]

/-- The associativity up to twists, carried along an isomorphism of the object. -/
theorem tensor_carried {t : (m ⊙ᵣ a) ⊙ᵣ b ≅ m ⊙ᵣ (a ⊗ b)} {t' : (m' ⊙ᵣ a) ⊙ᵣ b ≅ m' ⊙ᵣ (a ⊗ b)}
    (hs : (v.hom ⊵ᵣ a) ⊵ᵣ b ≫ t'.hom = t.hom ≫ v.hom ⊵ᵣ (a ⊗ b))
    (ht : t.inv = (αᵣ m a b).hom ≫ P ⊵ᵣ b ≫ (m ⊙ᵣ a) ⊴ᵣ r) :
    t'.inv = (αᵣ m' a b).hom ≫ (v.inv ⊵ᵣ a ≫ P ≫ v.hom ⊵ᵣ a) ⊵ᵣ b ≫ (m' ⊙ᵣ a) ⊴ᵣ r := by
  have h := actionAssocIso_hom_naturality (D := D) v.inv (𝟙 a) (𝟙 b)
  simp only [id_tensorHom_id, actionHom_id] at h
  have e : t'.inv = v.inv ⊵ᵣ (a ⊗ b) ≫ t.inv ≫ (v.hom ⊵ᵣ a) ⊵ᵣ b := by
    rw [← cancel_epi t'.hom, Iso.hom_inv_id, ← cancel_epi ((v.hom ⊵ᵣ a) ⊵ᵣ b), Category.comp_id,
      reassoc_of% hs, ← comp_actionHomLeft_assoc, Iso.hom_inv_id, id_actionHomLeft,
      Category.id_comp, Iso.hom_inv_id_assoc]
  rw [e, ht, twists_carried]
  simp only [Category.assoc]
  rw [reassoc_of% h]

/-- A natural family of maps of acting twice is the one at an isomorphic object, carried along
the isomorphism. -/
theorem conj_of_natural {O : D} (ω : m ≅ O) {G : (m ⊙ᵣ a) ⊙ᵣ b ⟶ (m ⊙ᵣ a) ⊙ᵣ b}
    {G' : (O ⊙ᵣ a) ⊙ᵣ b ⟶ (O ⊙ᵣ a) ⊙ᵣ b}
    (h : (ω.hom ⊵ᵣ a) ⊵ᵣ b ≫ G' = G ≫ (ω.hom ⊵ᵣ a) ⊵ᵣ b) :
    G = (ω.hom ⊵ᵣ a) ⊵ᵣ b ≫ G' ≫ (ω.inv ⊵ᵣ a) ⊵ᵣ b := by
  rw [reassoc_of% h, ← comp_actionHomLeft, ← comp_actionHomLeft, Iso.hom_inv_id,
    id_actionHomLeft, id_actionHomLeft, Category.comp_id]

/-- The loop up to twists, carried along an isomorphism of the object. -/
theorem loop_carried {O : D} (ω : m ≅ O) (L : (O ⊙ᵣ a) ⊙ᵣ b ⟶ (O ⊙ᵣ a) ⊙ᵣ b)
    {l : (m ⊙ᵣ a) ⊙ᵣ b ⟶ (m ⊙ᵣ a) ⊙ᵣ b} {l' : (m' ⊙ᵣ a) ⊙ᵣ b ⟶ (m' ⊙ᵣ a) ⊙ᵣ b}
    (hs : (v.hom ⊵ᵣ a) ⊵ᵣ b ≫ l' = l ≫ (v.hom ⊵ᵣ a) ⊵ᵣ b)
    (hl : (P ⊵ᵣ b ≫ (m ⊙ᵣ a) ⊴ᵣ r) ≫ l =
      ((ω.hom ⊵ᵣ a) ⊵ᵣ b ≫ L ≫ (ω.inv ⊵ᵣ a) ⊵ᵣ b) ≫ P ⊵ᵣ b ≫ (m ⊙ᵣ a) ⊴ᵣ r) :
    ((v.inv ⊵ᵣ a ≫ P ≫ v.hom ⊵ᵣ a) ⊵ᵣ b ≫ (m' ⊙ᵣ a) ⊴ᵣ r) ≫ l' =
      (((v.symm ≪≫ ω).hom ⊵ᵣ a) ⊵ᵣ b ≫ L ≫ ((v.symm ≪≫ ω).inv ⊵ᵣ a) ⊵ᵣ b) ≫
        (v.inv ⊵ᵣ a ≫ P ≫ v.hom ⊵ᵣ a) ⊵ᵣ b ≫ (m' ⊙ᵣ a) ⊴ᵣ r := by
  rw [twists_carried]
  simp only [Category.assoc, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    comp_actionHomLeft] at hl ⊢
  rw [hs, reassoc_of% hl, ← comp_actionHomLeft_assoc (v.hom ⊵ᵣ a), ← comp_actionHomLeft,
    Iso.hom_inv_id, id_actionHomLeft, id_actionHomLeft, Category.id_comp]

end Carry

section Descend

open DiscSystem DiscSystem.JoinLift

variable {𝒮 : DiscSystem} {X : Type*} [TopologicalSpace X] {o : Canon.SurfaceOrientation X}
  {k : Type w} [CommRing k] {A : Type*} [Category A] [MonoidalCategory A] [BraidedCategory A]
  [BalancedBraided A] [Preadditive A] [Linear k A] {E : Type*} [Category E] [Preadditive E]
  [Linear k E] [MonoidalRightAction A E]
  {φ : Map 𝒮 (disc o)} [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]
  {J : Canon.DiscJoining o o} {L : JoinLift φ J} {V : Value 𝒮 A E} {Ω : Ops V}
  (c : L.LiftedIso Ω (curriedAction A E)) (ν : Canon.DiscCocone k A E o)
  (κ : Comparison Ω (⟨ν.relabel, ν.fuse, ν.unit⟩ : Ops (S := disc o) ν.value) φ (𝟭 E))

/-- Associativity and loop up to twists on a system give them on a compared cocone. -/
theorem exists_twists_descended (y₀ : 𝒮.Y 0) {O : E}
    {ℓ : ∀ a b : A, (O ⊙ᵣ a) ⊙ᵣ b ⟶ (O ⊙ᵣ a) ⊙ᵣ b}
    {γ : Path (𝒮.pre (DiscConfiguration.pair 0) (L.join 0 y₀))
      (𝒮.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))}
    {δ : Path (𝒮.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
      (𝒮.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))}
    (γ' : Path ((DiscConfiguration.pair 0).precomp J.disc)
      ((DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc)))
    (δ' : Path ((DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc))
      ((DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc)))
    (hγ : ∀ t, γ' t = φ.toMap 2 (γ t)) (hδ : ∀ t, δ' t = φ.toMap 2 (δ t))
    (ω : V.obj y₀ Fin.elim0 ≅ O) (P : ∀ a : A, V.obj y₀ Fin.elim0 ⊙ᵣ a ⟶ V.obj y₀ Fin.elim0 ⊙ᵣ a)
    (R : 𝟭 A ≅ 𝟭 A)
    (h : ∀ a b, (c.tensorAt y₀ γ a b).inv =
        (αᵣ (V.obj y₀ Fin.elim0) a b).hom ≫ P a ⊵ᵣ b ≫ (_ ⊙ᵣ a) ⊴ᵣ R.hom.app b ∧
      (P a ⊵ᵣ b ≫ (_ ⊙ᵣ a) ⊴ᵣ R.hom.app b) ≫ (c.loopAt y₀ δ a b).hom =
        ((ω.hom ⊵ᵣ a) ⊵ᵣ b ≫ ℓ a b ≫ (ω.inv ⊵ᵣ a) ⊵ᵣ b) ≫
          P a ⊵ᵣ b ≫ (_ ⊙ᵣ a) ⊴ᵣ R.hom.app b) :
    ∃ (ω' : ν.distinguished ≅ O) (P' : ∀ a : A, ν.distinguished ⊙ᵣ a ⟶ ν.distinguished ⊙ᵣ a),
      ∀ a b, ((c.toJoiningIso ν κ).tensorIso γ' a b).inv =
          (αᵣ ν.distinguished a b).hom ≫ P' a ⊵ᵣ b ≫ (_ ⊙ᵣ a) ⊴ᵣ R.hom.app b ∧
        (P' a ⊵ᵣ b ≫ (_ ⊙ᵣ a) ⊴ᵣ R.hom.app b) ≫ ((c.toJoiningIso ν κ).doubleValue a b).hom ≫
            (ν.value.transport δ' _).hom ≫ ((c.toJoiningIso ν κ).doubleValue a b).inv =
          ((ω'.hom ⊵ᵣ a) ⊵ᵣ b ≫ ℓ a b ≫ (ω'.inv ⊵ᵣ a) ⊵ᵣ b) ≫
            P' a ⊵ᵣ b ≫ (_ ⊙ᵣ a) ⊴ᵣ R.hom.app b := by
  let v : V.obj y₀ Fin.elim0 ≅ ν.distinguished :=
    LiftedIso.valueIso ν κ y₀ Fin.elim0 (DiscEmbeddings.ext fun i => i.elim0)
  exact ⟨v.symm ≪≫ ω, fun a => v.inv ⊵ᵣ a ≫ P a ≫ v.hom ⊵ᵣ a, fun a b =>
    ⟨tensor_carried v (c.tensorIso_square ν κ y₀ γ γ' hγ a b) (h a b).1,
      loop_carried v ω (ℓ a b) (c.loop_square ν κ y₀ δ δ' hδ a b) (h a b).2⟩⟩

end Descend

open DiskFunctor DiskFunctor.Elements DiscSystem DiscSystem.JoinLift

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
  [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
  {h : S ≃ₜ M₀} {χ : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'} (hc : Surface.IsPlaneBesidePuncture χ j c)
  (hp : Surface.IsProperAtEnd c)
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  [MonoidalRightAction A.carrier M.carrier]
  (hS : SendsAttachmentsTo 𝔽 c A M) (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2)
  {K : PlaneCoordinates (familiesReading 𝔽) A.carrier} (η₁ : K.one ≅ planeIn hS)
  (η₂ : K.mult 2 ≅ labelsIn hS) {Q : PlaneMultiplication K}
  (hQ : ∀ x : Fin 2 → A.carrier,
    Q.mul x = Elements.move (K.ofNatIso (readingMul hS η₁ η₂) x) pairBack)
  {O : M.carrier} {Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}

namespace Puncture

/-- Attaching twice along the collar, in the copy, is the isotopy of the attachments. -/
theorem copyMap_tameAssocPath
    (y₀ : TamePlanes S' 0) (t : I) :
    assocPath h hc hp t = (copyMap h hc).toMap 2 (tameAssocPath y₀ c hp t) := by
  refine congrArg (copyDiscs h hc 2) ?_
  change _ = (((tamePairPath y₀ c hp).trans (tameAssocPlanes y₀ c hp)) t).planes
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with ht
  · exact congrArg (fun g : PlanesInto S' 1 => g.precomp _) (planes_attach_zero y₀ c hp).symm
  · exact (precomp_assocStrips c _).symm

omit [BoundarylessManifold S.corners S] [BoundarylessManifold S'.corners S']
  [BalancedBraided A.carrier] in
include hQ in
/-- On the tame planes, the associativity and the loop of acting twice along the collar are the
associator and the monodromy, up to common twists of the two labels. -/
theorem exists_tameLaws {M' : Type} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
    {φ : Map (DiscSystem.smooth S') (disc o)} {J : Canon.DiscJoining o o} (J' : JoinLift φ J)
    (hJ : J'.join = TamePlanes.attach c hp) (hΓ : IsPunctureMonodromyOf 𝔽 χ j c A M Γ)
    (y₀ : TamePlanes S' 0)
    (δ : Path ((DiscSystem.smooth S').pre (DiscConfiguration.relabel (swapFirst 0))
        (J'.join 1 (J'.join 0 y₀)))
      ((DiscSystem.smooth S').pre (DiscConfiguration.relabel (swapFirst 0))
        (J'.join 1 (J'.join 0 y₀))))
    (hδ : ∀ t i, (δ t).planes.1 i ≫ j = (loopPlanesAt χ t).1 i)
    (γ : Path ((DiscSystem.smooth S').pre (DiscConfiguration.pair 0) (J'.join 0 y₀))
      ((DiscSystem.smooth S').pre (DiscConfiguration.relabel (swapFirst 0))
        (J'.join 1 (J'.join 0 y₀))))
    (hγ : ∀ t, γ t = tameAssocPath y₀ c hp t) :
    let m := (Q.surfaceValue (surfaceEquiv hS) (smoothModel S' K.mem)).obj y₀ Fin.elim0
    ∃ (Pt : ∀ a : A.carrier, m ⊙ᵣ a ⟶ m ⊙ᵣ a) (Rt : 𝟭 A.carrier ≅ 𝟭 A.carrier),
      ∀ a b, ((DiscElements.Beside.liftedIso Q
          (readingBeside hS h𝔽 η₁ hp J'.join hJ)).tensorAt y₀ γ a b).inv =
          (αᵣ m a b).hom ≫ Pt a ⊵ᵣ b ≫ (m ⊙ᵣ a) ⊴ᵣ Rt.hom.app b ∧
        (Pt a ⊵ᵣ b ≫ (m ⊙ᵣ a) ⊴ᵣ Rt.hom.app b) ≫ ((DiscElements.Beside.liftedIso Q
            (readingBeside hS h𝔽 η₁ hp J'.join hJ)).loopAt y₀ δ a b).hom =
          (Γ (m ⊙ᵣ a) b).hom ≫ Pt a ⊵ᵣ b ≫ (m ⊙ᵣ a) ⊴ᵣ Rt.hom.app b := by
  obtain ⟨join, h₁, h₂, h₃, h₄⟩ := J'
  change join = TamePlanes.attach c hp at hJ
  subst hJ
  let J' : JoinLift φ J := ⟨TamePlanes.attach c hp, h₁, h₂, h₃, h₄⟩
  obtain rfl : γ = tameAssocPath y₀ c hp := Path.ext (funext hγ)
  intro m
  let W : TwiceData Q (readingBeside hS h𝔽 η₁ hp J'.join rfl) y₀
      (readingTwoElements hS h𝔽 η₁ η₂ hp m) :=
    readingTwice hS h𝔽 η₁ η₂ hp hQ y₀
  have := isEquivalence_one hS η₁
  obtain ⟨Pt, Rt, htw⟩ := W.exists_twists
  have hω := W.exists_loopAt_eq_monodromy χ j hS h𝔽 η₁ η₂ hp
    (twoPlanesHom_discsHom (S := S')).symm hΓ
  have ht := fun a b => W.tensorAt_inv_of_twists (fun a b => (αᵣ _ a b).hom)
    (Mfld2Op.attachAssocPath c hp) (fun a b => move_mul_comp_attach hS h𝔽 η₁ η₂ hp _ a b)
    (tameAssocPath y₀ c hp) (homotopic_tameAssocPath hS h𝔽 η₁ η₂ hp hQ y₀) Pt Rt htw a b
  exact ⟨Pt, Rt, fun a b => ⟨ht a b, hω Pt Rt htw δ hδ a b⟩⟩

include h𝔽 hQ in
/-- Joining along the collar of the puncture has, at the distinguished object of a cocone compared
with the tame planes, the associator and the monodromy as associativity and loop, up to common
twists of the two labels and an isomorphism with the object of the empty surface. -/
theorem exists_twistedLaws [LocallyCompactSpace ({(chartDisc h χ).centrePoint}ᶜ : Set M₀)]
    (hΓ : IsPunctureMonodromyOf 𝔽 χ j c A M Γ) (hO : SendsEmptyTo 𝔽 S' M O)
    (y₀ : TamePlanes S' 0)
    (ν : Canon.DiscCocone k A.carrier M.carrier (punctured (chartDisc h χ)))
    (κ : Comparison (Q.surfaceOps (surfaceEquiv hS) (smoothModel S' K.mem))
      (⟨ν.relabel, ν.fuse, ν.unit⟩ : Ops (S := disc (punctured (chartDisc h χ))) ν.value)
      (copyMap h hc) (𝟭 M.carrier)) :
    let T := LiftedIso.toJoiningIso (S := DiscSystem.smooth S') (φ := copyMap h hc)
      (DiscElements.Beside.liftedIso Q
        (readingBeside hS h𝔽 η₁ hp (copyCollarLift h hc hp).join rfl)) ν κ
    ∃ (ω : ν.distinguished ≅ O) (P : ∀ a : A.carrier, ν.distinguished ⊙ᵣ a ⟶ ν.distinguished ⊙ᵣ a)
      (R : 𝟭 A.carrier ≅ 𝟭 A.carrier) (g : I → PlanesInto S' 2)
      (_ : ∀ t i, (g t).1 i ≫ j = nearPlane χ
        (mix (LoopTime.shrink t) IncreasingMap.id bounded)
        (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) i)
      (p : Path ((DiscConfiguration.relabel (swapFirst 0)).precomp
          ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc))
        ((DiscConfiguration.relabel (swapFirst 0)).precomp
          ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc)))
      (_ : ∀ t, p t = copyDiscs h hc 2 (g t)),
      ∀ a b : A.carrier,
        let τ := P a ⊵ᵣ b ≫ (ν.distinguished ⊙ᵣ a) ⊴ᵣ R.hom.app b
        (T.tensorIso (assocPath h hc hp) a b).inv = (αᵣ ν.distinguished a b).hom ≫ τ ∧
          τ ≫ (T.doubleValue a b).hom ≫ (ν.value.transport p _).hom ≫ (T.doubleValue a b).inv =
            ((ω.hom ⊵ᵣ a) ⊵ᵣ b ≫ (Γ (O ⊙ᵣ a) b).hom ≫ (ω.inv ⊵ᵣ a) ⊵ᵣ b) ≫ τ := by
  intro T
  let L' := copyCollarLift h hc hp
  obtain ⟨δ, hδ⟩ := exists_tameLoop hc hp y₀
  obtain ⟨Pt, Rt, hlaws⟩ := exists_tameLaws hp hS h𝔽 η₁ η₂ hQ L' rfl hΓ y₀ δ hδ
    (tameAssocPath y₀ c hp) fun _ => rfl
  obtain ⟨-, -, -, -, -, hnat, -⟩ := hΓ
  obtain ⟨ω⟩ := nonempty_surfaceValue_zero_iso hS hO Q y₀
  have hlaws' := fun a b => (hlaws a b).imp_right fun h => h.trans (congrArg (· ≫ _)
    (conj_of_natural ω (G' := (Γ (O ⊙ᵣ a) b).hom)
      (by simpa only [actionHom_id] using hnat (ω.hom ⊵ᵣ a) (𝟙 b))))
  let p := (δ.map ((copyMap h hc).toMap 2).continuous).cast (LiftedIso.toMap_twice L' y₀).symm
    (LiftedIso.toMap_twice L' y₀).symm
  let c₀ : L'.LiftedIso (Q.surfaceOps (surfaceEquiv hS) (smoothModel S' K.mem))
      (curriedAction A.carrier M.carrier) :=
    DiscElements.Beside.liftedIso Q (readingBeside hS h𝔽 η₁ hp L'.join rfl)
  obtain ⟨ω', P, hP⟩ := exists_twists_descended (𝒮 := DiscSystem.smooth S') (φ := copyMap h hc)
    c₀ ν κ y₀ (O := O) (ℓ := fun a b => (Γ (O ⊙ᵣ a) b).hom) (γ := tameAssocPath y₀ c hp) (δ := δ)
    (assocPath h hc hp) p (copyMap_tameAssocPath hc hp y₀) (fun _ => rfl) ω Pt Rt hlaws'
  exact ⟨ω', P, Rt, fun t => (δ t).planes, hδ, p, fun t => copyMap_toMap h hc (δ t), hP⟩

end Puncture

end FactorizationHomology.Bridge

end
