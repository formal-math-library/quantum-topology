import Canon.CobordismGeneral.Values.Proofs.Exchange.Principle
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Equation

/-!
# The exchange by one member

In a word system with two dualities let two members have wholes in one component.  The first has
the handle of the lower index beside the second letter, after the unit of the one duality
whiskered; the second has the handle of the higher index beside it, after the other unit
whiskered; both up to invertible 1-morphisms at the source, since the first columns are only
joined by paths.  Each unit meets the first half of its handle in an invertible zigzag.  When the
first handle is a counit, the second, read between the identity and a composite of two short
edges, is a unit.

## Main results

* `CobordismGeneral.Exchange.WordSystem.exists_unit_eq_of_members`
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

section Bicat

open Bicategory

/-- Bending by a composite of a 1-morphism and a unit is bending by the unit, precomposed. -/
def bendUnitCompIso {B B' : Type*} [Bicategory B] [Bicategory B'] {P c : B} {a b M N : B'}
    (ε : a ⟶ b) (η : b ⟶ M) (G : (P ⟶ c) ⥤ (M ⟶ N)) :
    bendUnit (ε ≫ η) G ≅ bendUnit η G ⋙ (precomposing a b N).obj ε :=
  Functor.isoWhiskerLeft G (associatorNatIsoRight ε η N) ≪≫ (Functor.associator _ _ _).symm

/-- The composite of 1-morphisms inverse to one another after composites inverse to one another. -/
def compCancelIso {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {f' : b ⟶ a} {g : b ⟶ c}
    {g' : c ⟶ b} (e : g ≫ g' ≅ 𝟙 b) (e' : f ≫ f' ≅ 𝟙 a) : (f ≫ g) ≫ (g' ≫ f') ≅ 𝟙 a :=
  α_ f g (g' ≫ f') ≪≫
    whiskerLeftIso f ((α_ g g' f').symm ≪≫ whiskerRightIso e f' ≪≫ λ_ f') ≪≫ e'

/-- An isomorphism of arrows after precomposing two functors can be carried to one side. -/
def cancelTwistIso {B C C' : Type*} [Bicategory B] [Category C] [Category C'] {a b c : B}
    (R : C ⥤ (b ⟶ c)) (L : C' ⥤ (a ⟶ c)) {δ : a ⟶ b} {δ' : b ⟶ a} {ε : a ⟶ a}
    (h : δ' ≫ δ ≅ 𝟙 b) {φ : Arrow C} {ψ : Arrow C'}
    (e : (L ⋙ (precomposing a a c).obj ε).mapArrow.obj ψ ≅
      (R ⋙ (precomposing a b c).obj δ).mapArrow.obj φ) :
    (L ⋙ (precomposing b a c).obj (δ' ≫ ε)).mapArrow.obj ψ ≅ R.mapArrow.obj φ :=
  ((Functor.mapArrowFunctor _ _).mapIso (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft L (associatorNatIsoRight δ' ε c).symm)).symm.app ψ ≪≫
    ((precomposing b a c).obj δ').mapArrow.mapIso e ≪≫
      ((Functor.mapArrowFunctor _ _).mapIso (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft R ((associatorNatIsoRight δ' δ c).symm ≪≫
          (precomposing b b c).mapIso h ≪≫ leftUnitorNatIso b c) ≪≫
        Functor.rightUnitor R)).app φ

end Bicat

end CobordismGeneral.Exchange

namespace CobordismGeneral.Exchange.WordSystem

variable {K : Type u} [Category.{v} K]
  {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})} {hY : IsSegalFamily Y}
  {edge : Bool → Bool → K}
  {cut : ∀ a b c, ShapePair Y (edge a b) (edge b c) (edge a c)}
  {cut₃ : ∀ a b c d, ShapeTriple Y (cut a b c) (cut a c d) (cut b c d) (cut a b d)}
  (D : WordSystem hY edge cut cut₃) {x y : Bool}
  (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)
  (u : D.empty x ⟶ D.loop hf hh) (v : D.loop hh hf ⟶ D.empty y)
  (u' : D.empty y ⟶ D.loop hh hf) (v' : D.loop hf hh ⟶ D.empty x)

variable {v₀ : D.loop hh hf ⟶ D.empty y} {v₀' : D.loop hf hh ⟶ D.empty x}

/-- **The exchange by one member.** -/
theorem exists_unit_eq_of_members (z : D.Zigzags hf hh u v₀) (z' : D.Zigzags hh hf u' v₀')
    (hv : IsInvertible (D.letterThenUnit hf hh u ≫ D.counitThenLetter hf hh v))
    (hv' : IsInvertible (D.unitThenLetter hh hf u' ≫ D.letterThenCounit hh hf v'))
    {f' : D.empty y ⟶ D.loop hh hf} (adj : Bicategory.Adjunction f' v)
    {a a' : D.empty x ⟶ D.loop hf hh} (adj' : Bicategory.Adjunction v' a)
    (M : PinnedRows (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)) (D.word 1 hh)
      (D.word 3 ((hh.add hf rfl).add hh rfl)))
    (M' : PinnedRows (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)) (D.word 1 hh)
      (D.word 3 ((hh.add hf rfl).add hh rfl)))
    (hwhole : SSet.π₀.mk M.whole = SSet.π₀.mk M'.whole)
    {δ δ' : D.word 1 hh ⟶ D.word 1 hh} (hδ : δ ≫ δ' ≅ 𝟙 _) (hδ' : δ' ≫ δ ≅ 𝟙 _)
    (i : M.before ≅ δ ≫ D.letterThenUnit hf hh u) (r : M.after ≅ 𝟙 _)
    {ε ε' : D.word 1 hh ⟶ D.word 1 hh} (hε : ε ≫ ε' ≅ 𝟙 _) (hε' : ε' ≫ ε ≅ 𝟙 _)
    (i' : M'.before ≅ ε ≫ D.unitThenLetter hh hf u') (r' : M'.after ≅ 𝟙 _)
    {g g' : D.loop hh hf ⟶ D.loop hh hf}
    (hg : edgeSource _ (imageAt (pinnedMap (Y.map (cut y y x).fstMap)) M.handle) = g.edge)
    (hg' : edgeTarget _ (imageAt (pinnedMap (Y.map (cut y y x).fstMap)) M.handle) = g'.edge)
    {o : levelPoint (Y.obj (edge y x)) 1}
    (ho : SSet.π₀.mk (imageAt (pinnedι _)
        (imageAt (pinnedMap (Y.map (cut y y x).sndMap)) M.handle)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o))
    {j : Fin 2}
    (hp : Nonempty ((imageHom hY (cut y y x).sndMap
        (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)).snd_eq
        (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)).snd_eq).obj (M.handleRow j) ≅ 𝟙 _))
    (hβ : Nonempty (Arrow.mk (squareCell _ hg hg') ≅ Arrow.mk adj.counit))
    {k k' : D.loop hf hh ⟶ D.loop hf hh}
    (hk : edgeSource _ (imageAt (pinnedMap (Y.map (cut y x x).sndMap)) M'.handle) = k.edge)
    (hk' : edgeTarget _ (imageAt (pinnedMap (Y.map (cut y x x).sndMap)) M'.handle) = k'.edge)
    {o' : levelPoint (Y.obj (edge y x)) 1}
    (ho' : SSet.π₀.mk (imageAt (pinnedι _)
        (imageAt (pinnedMap (Y.map (cut y x x).fstMap)) M'.handle)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o'))
    {j' : Fin 2}
    (hp' : Nonempty ((imageHom hY (cut y x x).fstMap
        (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)).fst_eq
        (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)).fst_eq).obj (M'.handleRow j') ≅ 𝟙 _))
    (e₀ : k ≅ 𝟙 (D.loop hf hh)) (e₁ : k' ≅ v' ≫ a') :
    ∃ adj'' : Bicategory.Adjunction v' a',
      adj''.unit = e₀.inv ≫ squareCell _ hk hk' ≫ e₁.hom := by
  obtain ⟨c⟩ := hβ
  obtain ⟨E⟩ := nonempty_arrowIso_bendUnit_fst M i r hg hg' ho hp
  obtain ⟨E'⟩ := nonempty_arrowIso_bendUnit_snd M' i' r' hk hk' ho' hp'
  let γ : 𝟙 (D.loop hf hh) ⟶ v' ≫ a' := e₀.inv ≫ squareCell _ hk hk' ≫ e₁.hom
  have hγ : Arrow.mk (squareCell _ hk hk') ≅ Arrow.mk γ :=
    Arrow.isoMk e₀ e₁ (by simp [γ])
  refine exists_unit_eq_of_twistedBends D hf hh u v u' v' z z' hv hv' adj adj' γ
    (ε := δ' ≫ ε) ⟨ε' ≫ δ, ⟨(compCancelIso hε hδ').symm⟩, ⟨compCancelIso hδ hε'⟩⟩ ?_
  let R := D.rightBend hf hh u (n := 1) (k := 2) hh (hh.add hf rfl)
  let L := D.leftBend hh hf u' (n := 1) (k := 2) hh (hf.add hh rfl)
  let pre := Bicategory.precomposing (D.word 1 hh) (D.word 1 hh)
    (D.word 3 (hh.add (hf.add hh rfl) rfl))
  let F := bendUnit (δ ≫ D.letterThenUnit hf hh u)
    (CompObj.whiskRight (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3))
      (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)))
  let ρ : F ≅ R ⋙ pre.obj δ := bendUnitCompIso _ _ _
  let F' := bendUnit (ε ≫ D.unitThenLetter hh hf u')
    (CompObj.whiskLeft (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))
      (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)))
  let ρ' : F' ≅ L ⋙ pre.obj ε := bendUnitCompIso _ _ _
  let E₁ : F.mapArrow.obj (Arrow.mk (squareCell _ hg hg')) ≅
      (R ⋙ pre.obj δ).mapArrow.obj (Arrow.mk adj.counit) :=
    ((Functor.mapArrowFunctor _ _).mapIso ρ).app _ ≪≫ (R ⋙ pre.obj δ).mapArrow.mapIso c
  let E₂ : F'.mapArrow.obj (Arrow.mk (squareCell _ hk hk')) ≅
      (L ⋙ pre.obj ε).mapArrow.obj (Arrow.mk γ) :=
    ((Functor.mapArrowFunctor _ _).mapIso ρ').app _ ≪≫ (L ⋙ pre.obj ε).mapArrow.mapIso hγ
  obtain ⟨e⟩ := nonempty_arrowIso_equation M M' hwhole (R ⋙ pre.obj δ) (L ⋙ pre.obj ε)
    (φ := Arrow.mk adj.counit) (ψ := Arrow.mk γ) ⟨E ≪≫ E₁⟩ ⟨E' ≪≫ E₂⟩
  have e₂ := cancelTwistIso R L hδ' e
  exact ⟨e₂⟩

end CobordismGeneral.Exchange.WordSystem
