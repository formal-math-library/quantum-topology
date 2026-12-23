/-
Sides of exchange squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Configure
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lift
import Canon.Lemmas.BordismPresentation.Presentation.Rules.OfStandard

/-!
# Sides of squares

A side of a square is a pair of handles of index one with a given composite, a given second belt
and a first belt carried to a given circle.  The sides of a square exchange the two
circles.  Sides are pulled back along diffeomorphisms of the two ends and translated sides have
corresponding values.

## Main definitions

* `BordismPresentation.Surgery.Side X a b`: a side, with `Side.value`.
* `BordismPresentation.Surgery.StandsOn x a p`: the components of the feet.

## Main results

* `BordismPresentation.Surgery.Side.exists_pullback`: sides pulled back.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {K L M : ClosedOrientedManifold 2}

namespace StandardPieces

variable (S : StandardPieces D Z)

/-- Equal classes have equal values. -/
theorem mapOf_congr {x y : L ⟶ M} (h : x = y) (hx : diffeoClasses 2 x) (hy : diffeoClasses 2 y) :
    S.mapOf x hx = S.mapOf y hy := by
  subst h
  rfl

/-- The value of a diffeomorphism with the class of the identity. -/
theorem mapOf_ofDiffeo_eq_id {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier}
    {hf : L.orientation.Preserves L.orientation f} (h : (Hom.ofDiffeo f hf : L ⟶ L) = 𝟙 L) :
    S.mapOf _ (diffeoClasses.ofDiffeo f hf) = 𝟙 (S.objOf L) :=
  (S.mapOf_congr h _ _).trans (S.mapOf_id L)

/-- The values of a diffeomorphism and its inverse cancel. -/
theorem mapOf_comp_symm (g : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hg : L.orientation.Preserves M.orientation g) :
    S.mapOf _ (diffeoClasses.ofDiffeo g hg) ≫
      S.mapOf _ (diffeoClasses.ofDiffeo g.symm (preserves_symm g hg)) = 𝟙 (S.objOf L) :=
  (S.mapOf_comp _ _).symm.trans
    ((S.mapOf_congr (ClosedOrientedManifold.isoOfDiffeo g hg).hom_inv_id _ _).trans (S.mapOf_id L))

end StandardPieces

/-- A side of a square: handles of index one composing to `X`, the second with belt `a` up to
homotopy and reversal, the first with a belt carried to `b`. -/
structure Side (X : K ⟶ M) (a b : C(Circle, M.carrier)) where
  /-- The middle surface. -/
  middle : ClosedOrientedManifold 2
  /-- The first handle. -/
  fst : K ⟶ middle
  /-- The second handle. -/
  snd : middle ⟶ M
  /-- The first belt. -/
  belt₁ : C(Circle, middle.carrier)
  /-- The second belt. -/
  belt₂ : C(Circle, M.carrier)
  /-- The first is a handle. -/
  isBelt_fst : IsBelt fst belt₁
  /-- The second is a handle. -/
  isBelt_snd : IsBelt snd belt₂
  /-- The composite. -/
  comp_eq : fst ≫ snd = X
  /-- The second belt is the given circle. -/
  sameCircle : SameCircle a belt₂
  /-- The first belt is carried to the other circle. -/
  carried : Carried snd (some belt₁) (some b)

namespace Side

variable {X : K ⟶ M} {a b : C(Circle, M.carrier)}

/-- The value of a side. -/
def value (S : StandardPieces D Z) (Q : Side X a b) : S.objOf K ⟶ S.objOf M :=
  S.el (.one Q.belt₁ Q.isBelt_fst) ≫ S.el (.one Q.belt₂ Q.isBelt_snd)

end Side

/-- The incoming components which `x` links to the circle `a` are those of the two points. -/
def StandsOn (x : K ⟶ L) (a : C(Circle, L.carrier)) (p : Bool → K.carrier) : Prop :=
  ∀ z, Linked x z (a 1) ↔ ∃ i, z ∈ connectedComponent (p i)

namespace Side

variable {K' M' : ClosedOrientedManifold 2} {X : K ⟶ M} {X₀ : K' ⟶ M'}
  {a b : C(Circle, M.carrier)} {u v : C(Circle, M'.carrier)}
  {f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K'.carrier} {hf : K.orientation.Preserves K'.orientation f}
  {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}

/-- The composite of two translated handles. -/
theorem comp_eq_of_translate (Q : Side X a b) (A : Side X₀ u v)
    {g₁ : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A.middle.carrier}
    {hg₁ : Q.middle.orientation.Preserves A.middle.orientation g₁}
    (e₁ : Q.fst ≫ (Hom.ofDiffeo g₁ hg₁ : Q.middle ⟶ A.middle) =
      (Hom.ofDiffeo f hf : K ⟶ K') ≫ A.fst)
    (e₂ : Q.snd ≫ (Hom.ofDiffeo g hg : M ⟶ M') =
      (Hom.ofDiffeo g₁ hg₁ : Q.middle ⟶ A.middle) ≫ A.snd) :
    X ≫ (Hom.ofDiffeo g hg : M ⟶ M') = (Hom.ofDiffeo f hf : K ⟶ K') ≫ X₀ := by
  refine ((congrArg (· ≫ (Hom.ofDiffeo g hg : M ⟶ M')) Q.comp_eq.symm).trans ?_).trans
    (congrArg ((Hom.ofDiffeo f hf : K ⟶ K') ≫ ·) A.comp_eq)
  rw [Category.assoc, e₂, ← Category.assoc, e₁, Category.assoc]

/-- **The values of translated sides.** -/
theorem value_comp_mapOf (S : StandardPieces D Z) (Q : Side X a b) (A : Side X₀ u v)
    {g₁ : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A.middle.carrier}
    {hg₁ : Q.middle.orientation.Preserves A.middle.orientation g₁}
    (h₁ : (Piece.one Q.belt₁ Q.isBelt_fst).IsTranslate f hf g₁ hg₁
      (.one A.belt₁ A.isBelt_fst))
    (h₂ : (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate g₁ hg₁ g hg
      (.one A.belt₂ A.isBelt_snd)) :
    Q.value S ≫ S.mapOf _ (diffeoClasses.ofDiffeo g hg) =
      S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫ A.value S := by
  rw [value, value, Category.assoc, S.natural_el g₁ hg₁ g hg h₂, ← Category.assoc,
    S.natural_el f hf g₁ hg₁ h₁, Category.assoc]

/-- **A side pulled back** along diffeomorphisms of the two ends: its handles are translates of
those of the side. -/
theorem exists_pullback (B : Side X₀ v u)
    (hX : X ≫ (Hom.ofDiffeo g hg : M ⟶ M') = (Hom.ofDiffeo f hf : K ⟶ K') ≫ X₀)
    (hb : SameCircle ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp b) v)
    (ha : SameCircle ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp a) u) :
    ∃ (N : Side X b a) (k : N.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.middle.carrier)
      (hk : N.middle.orientation.Preserves B.middle.orientation k),
      (Piece.one N.belt₁ N.isBelt_fst).IsTranslate f hf k hk (.one B.belt₁ B.isBelt_fst) ∧
        (Piece.one N.belt₂ N.isBelt_snd).IsTranslate k hk g hg (.one B.belt₂ B.isBelt_snd) := by
  let L' := B.middle
  have hg' : M'.orientation.Preserves M.orientation g.symm := preserves_symm g hg
  let xN : K ⟶ L' := (Hom.ofDiffeo f hf : K ⟶ K') ≫ B.fst
  let yN : L' ⟶ M := B.snd ≫ (Hom.ofDiffeo g.symm hg' : M' ⟶ M)
  have hid : (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) L'.carrier ∞) (preserves_refl L') : L' ⟶ L') =
      𝟙 L' := Hom.ofDiffeo_refl _
  have cx : xN ≫ (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) L'.carrier ∞) (preserves_refl L') :
      L' ⟶ L') = (Hom.ofDiffeo f hf : K ⟶ K') ≫ B.fst := by
    rw [hid, Category.comp_id]
  have cy : yN ≫ (Hom.ofDiffeo g hg : M ⟶ M') =
      (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) L'.carrier ∞) (preserves_refl L') : L' ⟶ L') ≫
        B.snd := by
    rw [hid, Category.id_comp, Category.assoc]
    exact (congrArg (B.snd ≫ ·) (ClosedOrientedManifold.isoOfDiffeo g hg).inv_hom_id).trans
      (Category.comp_id B.snd)
  have hgg : ∀ γ : C(Circle, M'.carrier), (g.toHomeomorph : C(M.carrier, M'.carrier)).comp
      ((g.symm.toHomeomorph : C(M'.carrier, M.carrier)).comp γ) = γ := fun γ =>
    ContinuousMap.ext fun t => g.apply_symm_apply (γ t)
  have hgg' : ∀ γ : C(Circle, M.carrier), (g.symm.toHomeomorph : C(M'.carrier, M.carrier)).comp
      ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp γ) = γ := fun γ =>
    ContinuousMap.ext fun t => g.symm_apply_apply (γ t)
  refine ⟨{
    middle := L', fst := xN, snd := yN, belt₁ := B.belt₁
    belt₂ := (g.symm.toHomeomorph : C(M'.carrier, M.carrier)).comp B.belt₂
    isBelt_fst := B.isBelt_fst.of_comm cx
    isBelt_snd := B.isBelt_snd.of_comm cy
    comp_eq := ?_, sameCircle := ?_, carried := ?_ },
    Diffeomorph.refl (𝓡 2) L'.carrier ∞, preserves_refl L',
    ⟨cx, rfl, .none, .some (SameCircle.refl B.belt₁)⟩,
    ⟨cy, rfl, .none, .some (by rw [hgg]; exact SameCircle.refl B.belt₂)⟩⟩
  · refine Eq.trans ?_ ((congrArg (X ≫ ·)
      (ClosedOrientedManifold.isoOfDiffeo g hg).hom_inv_id).trans (Category.comp_id X))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ (Hom.ofDiffeo g.symm hg' : M' ⟶ M)) hX.symm)
    simp only [xN, yN, Category.assoc]
    exact congrArg ((Hom.ofDiffeo f hf : K ⟶ K') ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (Hom.ofDiffeo g.symm hg' : M' ⟶ M)) B.comp_eq))
  · have h := (hb.trans B.sameCircle).map (g.symm.toHomeomorph : C(M'.carrier, M.carrier))
    rwa [hgg'] at h
  · have h : Carried yN (some B.belt₁)
        (some ((g.symm.toHomeomorph : C(M'.carrier, M.carrier)).comp u)) :=
      B.carried.translate (x' := yN) (f := Diffeomorph.refl (𝓡 2) L'.carrier ∞)
        (hf := preserves_refl L') (g := g.symm) (hg := hg') (by rw [hid, Category.id_comp])
    refine h.congr (SameCircle.refl _) ?_
    have h' := ha.map (g.symm.toHomeomorph : C(M'.carrier, M.carrier))
    rw [hgg'] at h'
    exact h'.symm

end Side

end BordismPresentation.Surgery
