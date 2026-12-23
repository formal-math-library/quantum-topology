/-
The value at the bounding circle depends on the truncation of a theory alone.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.SameTruncation
import Canon.Lemmas.CircleCore.Restriction
import Canon.Lemmas.CircleCore.Uniqueness.CircleValues
import Canon.Lemmas.CircleCore.Uniqueness.ClosedBordisms

/-!
# The braided category of the truncation

The states on the bounding circle, their products and the braiding are read off the circle and the
planar surfaces. These are bordisms of positive dimension, whose corners are empty. So the braided
category that a theory assigns to the bounding circle depends on its truncation alone: theories that
agree, up to equivalence, on closed 1-manifolds and on the bordisms between these have the same
value there.

That the bounding circle and the planar surfaces have empty corners is an assumption here, the class
`AdditionalLemmas.CircleCore.HasClosedSurfaces`: the imports show it only for the circle and
for surfaces whose ends are cuts with a margin.

## Main results

* `HigherFusion.FusEmbedding.IsCircleValue.of_haveSameTruncation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas.Discs
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f f' : PBordFrGamma 3 3 ⟶ R}

/-- Two functors agree on the bordisms between closed curves. -/
def AgreeOnClosed (f f' : PBordFrGamma 3 3 ⟶ R) : Prop :=
  subGamma.ι (PBordFrGamma 3 3) emptyPoints Set.univ ≫ f = subGamma.ι _ _ _ ≫ f'

/-- They have the same values at chains of such bordisms. -/
theorem AgreeOnClosed.gridsHom_eq (h : AgreeOnClosed f f')
    {m : SegalGamma} {a l : ℕ}
    {s : (((grids (PBordFrGamma 3 3)).obj (m, op ⦋1⦌, op ⦋a⦌)).obj (op (zeroIndex 1))) _⦋l⦌}
    (hs : IsClosedBord s) :
    (((gridsHom f).app (m, op ⦋1⦌, op ⦋a⦌)).app _).app _ s =
      (((gridsHom f').app (m, op ⦋1⦌, op ⦋a⦌)).app _).app _ s :=
  congrArg (fun t => ((t.app m).app (op ((consFunctor 2).obj
    (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1))))).app (op ⦋l⦌) ⟨s, hs⟩) h

/-- Fillings of equal chains. -/
def fillingsOfEq {m : SegalGamma} {a : ℕ} {z z' : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (e : z = z') : Fillings z ⟶ Fillings z' where
  app k := SSet.Subcomplex.lift (SSet.Subcomplex.ι _) (by
    rintro l _ ⟨T, rfl⟩
    exact e ▸ T.2)
  naturality k k' φ := by
    ext l T
    rfl

variable (h : AgreeOnClosed f f')

/-- The states on a closed bordism are the same for both functors. -/
def fillSwap {m a : ℕ} {s : (Bord m a).Obj} (hs : IsClosedBord (l := 0) s) :
    Fill f s ⟶ Fill f' s :=
  fillingsOfEq (h.gridsHom_eq hs)

/-- Chains of bordisms between closed curves, with states for the other functor. -/
def swapFilled {m a k : ℕ} (u : Filled f m a k) (hu : IsClosedBord (l := 0) u.bordism) :
    Filled f' m a k :=
  ⟨u.bordism, u.cell.map (fillSwap h hu)⟩

/-- Equal chains with states. -/
theorem swapFilled_congr {m a k : ℕ} {u u' : Filled f m a k} (e : u = u')
    (hu : IsClosedBord (l := 0) u.bordism) (hu' : IsClosedBord (l := 0) u'.bordism) :
    swapFilled h u hu = swapFilled h u' hu' := by
  subst e
  rfl

/-- Faces have empty corners. -/
theorem closed_face {m a k : ℕ} {u : Filled f m (a + 1) k} (hu : IsClosedBord (l := 0) u.bordism)
    (i : Fin (a + 2)) : IsClosedBord (l := 0) (u.face i).bordism :=
  hu.map _ _

/-- So have chains whose colours got other names. -/
theorem closed_fold {m m' a k : ℕ} {u : Filled f m a k} (hu : IsClosedBord (l := 0) u.bordism)
    (γ : Fin m → Fin (m' + 1)) : IsClosedBord (l := 0) (u.fold γ).bordism :=
  hu.map _ _

/-- The corners of a chain are empty when they are so after its colours got other names. -/
theorem closed_of_fold {m m' a k : ℕ} {u : Filled f m a k} {γ : Fin m → Fin (m' + 1)}
    (hγ : ∀ i, γ i ≠ 0) (hu : IsClosedBord (l := 0) (u.fold γ).bordism) :
    IsClosedBord (l := 0) u.bordism :=
  .of_fold hγ hu

/-- The faces are the same. -/
theorem swapFilled_face {m a k : ℕ} (u : Filled f m (a + 1) k)
    (hu : IsClosedBord (l := 0) u.bordism) (i : Fin (a + 2)) :
    swapFilled h (u.face i) (closed_face hu i) = (swapFilled h u hu).face i :=
  congrArg (Sigma.mk _) (Subtype.ext rfl)

/-- Other names of the colours. -/
theorem swapFilled_fold {m m' a k : ℕ} (u : Filled f m a k)
    (hu : IsClosedBord (l := 0) u.bordism) (γ : Fin m → Fin (m' + 1)) :
    swapFilled h (u.fold γ) (closed_fold hu γ) = (swapFilled h u hu).fold γ :=
  congrArg (Sigma.mk _) (Subtype.ext rfl)

/-- The ends of 3-morphisms of states. -/
theorem swapFilled_vertex {m a k : ℕ} (u : Filled f m a k)
    (hu : IsClosedBord (l := 0) u.bordism) (i : Fin (k + 1)) :
    (swapFilled h u hu).vertex i = swapFilled h (u.vertex i) hu :=
  congrArg (Sigma.mk _) (u.cell.vertex_map (fillSwap h hu) i)

/-- The corners of the bounding circle and of the planar surfaces are empty. This is an assumption of
the statements below. It is not proved here for all surfaces: `isClosedBord_circle` shows it for the
circle, and `isClosedBord_surface` for surfaces whose ends are cuts. -/
class HasClosedSurfaces : Prop where
  /-- The bounding circle has empty corners. -/
  isClosedBord_circle : IsClosedBord (l := 0) circle
  /-- Planar surfaces have empty corners. -/
  closed_surface {l : ℕ} (Z : SurfaceFamily l) : IsClosedBord (l := l) Z.bordism

export HasClosedSurfaces (closed_surface)

end AdditionalLemmas.CircleCore

variable [AdditionalLemmas.CircleCore.HasClosedSurfaces]

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f f' : PBordFrGamma 3 3 ⟶ R}
  (h : AgreeOnClosed f f')

/-- Continuations of states for the other functor. -/
def swapContinuation {k : ℕ} {r : Chain (Fill f circle) k} (c : Continuation f r) :
    Continuation f' (r.map (fillSwap h isClosedBord_circle)) :=
  ⟨c.surface, c.cell.map (fillSwap h (closed_surface _)), c.2.2⟩

/-- The curves of a pair of states have empty corners. -/
theorem closed_of_isPair {k : ℕ} {r₁ r₂ r : Chain (Fill f circle) k} {v : Filled f 2 0 k}
    {c₁ : Continuation f r₁} {c₂ : Continuation f r₂} {c : Continuation f r}
    (hp : IsPair v c₁ c₂ c) : IsClosedBord (l := 0) v.bordism := by
  have e : (c.chain.face 1).bordism = (v.fold ![1, 1]).bordism := congrArg Sigma.fst hp.union
  refine closed_of_fold (m' := 1) (γ := ![1, 1]) (by decide) ?_
  exact Set.mem_of_eq_of_mem e.symm (closed_face (u := c.chain) (closed_surface _) 1)

/-- Pairs of states are the same. -/
theorem isPair_swap {k : ℕ} {r₁ r₂ r : Chain (Fill f circle) k} {v : Filled f 2 0 k}
    {c₁ : Continuation f r₁} {c₂ : Continuation f r₂} {c : Continuation f r}
    (hp : IsPair v c₁ c₂ c) (hv : IsClosedBord (l := 0) v.bordism) :
    IsPair (swapFilled h v hv) (swapContinuation h c₁) (swapContinuation h c₂)
      (swapContinuation h c) := by
  have key {r : Chain (Fill f circle) k} {c : Continuation f r} {γ : Fin 2 → Fin 2}
      (e : c.chain.face 1 = v.fold γ) :
      (swapContinuation h c).chain.face 1 = (swapFilled h v hv).fold γ :=
    (swapFilled_face h c.chain (closed_surface _) 1).symm.trans
      ((swapFilled_congr h e _ _).trans (swapFilled_fold h v hv γ))
  exact ⟨key hp.first, key hp.second, key hp.union, hp.order⟩

/-- Lower parts of surfaces are the same. -/
theorem isRaised_swap {U : Filled f 1 1 0} {r : Chain (Fill f circle) 0} {c c' : Continuation f r}
    (hr : IsRaised U c c') (hU : IsClosedBord (l := 0) U.bordism) :
    IsRaised (swapFilled h U hU) (swapContinuation h c) (swapContinuation h c') := by
  obtain ⟨K, e, e₁, e₀⟩ := hr
  have hK : IsClosedBord (l := 0) K.bordism := by
    refine .of_faces fun i => ?_
    change IsClosedBord (l := 0) (K.face i).bordism
    match i with
    | 0 => exact Set.mem_of_eq_of_mem (congrArg Sigma.fst e₀) (closed_surface c'.surface)
    | 1 => exact Set.mem_of_eq_of_mem (congrArg Sigma.fst e₁) (closed_surface c.surface)
    | 2 => exact Set.mem_of_eq_of_mem (congrArg Sigma.fst e) hU
  exact ⟨swapFilled h K hK, (swapFilled_face h K hK 2).symm.trans (swapFilled_congr h e _ _),
    (swapFilled_face h K hK 1).symm.trans (swapFilled_congr h e₁ _ (closed_surface _)),
    (swapFilled_face h K hK 0).symm.trans (swapFilled_congr h e₀ _ (closed_surface _))⟩

/-- Motions of surfaces are the same. -/
theorem isIsotopic_swap {r : Chain (Fill f circle) 0} {c c' : Continuation f r}
    (hi : IsIsotopic c c') : IsIsotopic (swapContinuation h c) (swapContinuation h c') := by
  obtain ⟨P, t, h₀, h₁, ht, hi⟩ := hi
  exact ⟨P, t, h₀, h₁, ht.trans (h.gridsHom_eq (closed_surface P)), hi⟩

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]

/-- Products of states are the same for both functors. -/
def swapProducts {V : hoCat (Fill f' circle) ⥤ B}
    (P : Products f' (fun r => V.obj (hoCat.mk r)) fun r => V.map r.hom) :
    Products f (fun r => (hoCat.map (fillSwap h isClosedBord_circle) ⋙ V).obj (hoCat.mk r))
      fun r => (hoCat.map (fillSwap h isClosedBord_circle) ⋙ V).map r.hom where
  product hp := P.product (isPair_swap h hp (closed_of_isPair hp))
  natural {v r₁ r₂ r c₁ c₂ c} hp := by
    have hr (r : Chain (Fill f circle) 1) (i : Fin 2) :=
      r.vertex_map (fillSwap h isClosedBord_circle) i
    have hc {r : Chain (Fill f circle) 1} (c : Continuation f r) (i : Fin 2) :=
      c.cell.vertex_map (fillSwap h (closed_surface c.surface)) i
    have hv := closed_of_isPair hp
    have k (i : Fin 2) := product_eq P (swapFilled_vertex h v hv i) (hr r₁ i) (hr r₂ i) (hr r i)
      (hc c₁ i) (hc c₂ i) (hc c i) ((isPair_swap h hp hv).vertex i) (isPair_swap h (hp.vertex i) hv)
    exact natural_of_eq V _ _ _ _ _ _ (chain_hom_map _ r₁) (chain_hom_map _ r₂) (chain_hom_map _ r)
      (k 0) (k 1) (P.natural (isPair_swap h hp hv))
  isotopy _ _ i₁ i₂ i := P.isotopy _ _ (isIsotopic_swap h i₁) (isIsotopic_swap h i₂)
    (isIsotopic_swap h i)
  raise {U r₁ r₂ r c₁ c₁' c₂ c₂' c c'} h₁ h₂ i₁ i₂ i := by
    have hU : IsClosedBord (l := 0) U.bordism := .of_faces fun i => by
      change IsClosedBord (l := 0) (U.face i).bordism
      match i with
      | 0 => exact closed_of_isPair h₂
      | 1 => exact closed_of_isPair h₁
    have l (γ) {r : Chain (Fill f circle) 0} {c c' : Continuation f r}
        (hr : IsRaised (U.fold γ) c c') := swapFilled_fold h U hU γ ▸ isRaised_swap h hr
          (closed_fold hU γ)
    have k := isPair_swap h h₁ (closed_face hU 1)
    have k' := isPair_swap h h₂ (closed_face hU 0)
    change P.product k = P.product k'
    revert k k'
    rw [swapFilled_face h U hU, swapFilled_face h U hU]
    exact fun k k' => P.raise k k' (l _ i₁) (l _ i₂) (l _ i)
  assoc {v r₁ r₂ r₃ r₁₂ r₂₃ r c₁ c₂ c₃ c₁₂ c₂₃ c} h₁₂ h₂₃ h₀ h' a₁ a₂ a₃ a₄ := by
    have hv : IsClosedBord (l := 0) v.bordism := closed_of_fold (by decide) (closed_of_isPair h₀)
    have k₁₂ := isPair_swap h h₁₂ (closed_fold hv _)
    have k₂₃ := isPair_swap h h₂₃ (closed_fold hv _)
    have k := isPair_swap h h₀ (closed_fold hv _)
    have k' := isPair_swap h h' (closed_fold hv _)
    change (P.product k₁₂).hom ▷ _ ≫ (P.product k).hom =
          (α_ _ _ _).hom ≫ _ ◁ (P.product k₂₃).hom ≫ (P.product k').hom
    revert k₁₂ k₂₃ k k'
    simp only [swapFilled_fold h v hv]
    exact fun k₁₂ k₂₃ k k' => P.assoc k₁₂ k₂₃ k k' a₁ a₂ a₃ a₄
  braiding {v r₁ r₂ r c₁ c₂ c} hp h' a b := by
    have hv := closed_of_isPair hp
    have k' := isPair_swap h h' (closed_fold hv _)
    change (P.product (isPair_swap h hp hv)).hom = (β_ _ _).hom ≫ (P.product k').hom
    revert k'
    rw [swapFilled_fold h v hv]
    exact fun k' => P.braiding (isPair_swap h hp hv) k' a b
  disc {_ c} hc hc' := by
    have hc'' : ((swapContinuation h c).chain.face 1).cell.1 ∈ (unitCells R _ _).obj _ := by
      have e : (swapContinuation h c).chain.face 1 = swapFilled h (c.chain.face 1) _ :=
        (swapFilled_face h c.chain (closed_surface _) 1).symm
      rw [e]
      exact hc'
    exact P.disc (c := swapContinuation h c) hc hc''

omit [HasClosedSurfaces] in
/-- Strict maps to homotopy pullbacks stay strict after a map of the source. -/
theorem isStrict_precomp {W W' X Y Z : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {s : W ⟶ hoPullback f g}
    {a : W ⟶ X} (h : IsStrict s a) (t : W' ⟶ W) : IsStrict (t ≫ s) (t ≫ a) := by
  obtain ⟨b, h, rfl⟩ := h
  exact ⟨t ≫ b, by rw [Category.assoc, h, Category.assoc], hoPullback.comp_lift _ _⟩

/-- **The braided category of states** is the same for both functors. -/
def swapComparisons (c : Comparisons f' B) : Comparisons f B where
  unit := c.unit
  source := c.source
  target := c.target
  state := fillSwap h isClosedBord_circle ≫ c.state
  state_app k := by
    obtain ⟨a, h₁, h₂⟩ := c.state_app k
    exact ⟨_, isStrict_precomp h₁ ((fillSwap h isClosedBord_circle).app k),
      isStrict_precomp h₂ ((fillSwap h isClosedBord_circle).app k)⟩
  functor := c.functor
  isEquivalence := c.isEquivalence
  products := (swapProducts h (V := hoCat.map c.state ⋙ c.functor) c.products).ofIso
    (eqToIso (by rw [hoCat.map_comp, Functor.assoc]))

end AdditionalLemmas.CircleCore

namespace HigherFusion.FusEmbedding

open AdditionalLemmas.CircleCore

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C} {B : Type*}
  [Category* B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]

/-- **The value at the bounding circle belongs to the truncation**: theories in the fully dualizable
part with the same truncation have the same braided categories as values there. -/
theorem IsCircleValue.imageTheory_of_haveSameTruncation
    {T T' : (symmMonoidalFun (PBordFrGamma 3 3) E.part).Obj} (h : HaveSameTruncation T T')
    (hB : E.IsCircleValue (imageTheory E.partι T) B) :
    E.IsCircleValue (imageTheory E.partι T') B := by
  obtain ⟨T₀, R, j, f, c, e, hm, hl⟩ := hB
  have : Mono E.partι := by
    simpa [NatTrans.mono_iff_mono_app, mono_iff_injective] using fun m K => (E.isPart.2.1.1 m K).1
  obtain rfl := imageTheory_injective E.partι e
  obtain ⟨f', hm', hf⟩ := hm.exists_agree _ (fun m K =>
    inferInstanceAs (Mono (subGammaLevel (PBordFrGamma 3 3) emptyPoints Set.univ m K).ι)) h
  exact ⟨T', R, j, f', swapComparisons hf c, rfl, hm', hl⟩

/-- **The braided category of a Turaev–Viro theory belongs to its truncation**: Turaev–Viro theories
with the same truncation have the same value at the bounding circle. -/
theorem IsCircleValue.of_haveSameTruncation
    {T T' : (symmMonoidalFun (PBordFrGamma 3 3) E.model).Obj} (h : HaveSameTruncation T T')
    (hB : E.IsCircleValue (E.theoryIn T) B) : E.IsCircleValue (E.theoryIn T') B := by
  have e (T : (symmMonoidalFun (PBordFrGamma 3 3) E.model).Obj) :
      E.theoryIn T = imageTheory E.partι (imageTheory E.incl T) :=
    (postcomp_postcomp T E.incl E.partι).symm
  rw [e] at hB ⊢
  refine hB.imageTheory_of_haveSameTruncation ?_
  exact (congrArg SSet.π₀.mk (restrictAlong_postcomp _ E.incl T)).trans
    ((congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp positiveBord E.incl)) h).trans
      (congrArg SSet.π₀.mk (restrictAlong_postcomp _ E.incl T')).symm)

end HigherFusion.FusEmbedding

end
