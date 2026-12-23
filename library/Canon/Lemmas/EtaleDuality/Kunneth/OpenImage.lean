import Canon.Lemmas.EtaleDuality.Detection
import Canon.Lemmas.EtaleDuality.EtaleBaseChange
import Canon.Lemmas.EtaleDuality.Integral.Complement

/-!
# Direct images from open subschemes

A complex of étale sheaves on a scheme `X` is a direct image from an open subscheme `U` if and only
if it is the direct image of its restriction to `U`. We show that this can be checked after an étale
covering. It can also be checked after direct image along a morphism `X ⟶ Y` and after restriction
to the complement of a closed subscheme that is finite over `Y`, if `U` is the preimage of an open
subscheme of `Y`.

## Main results

* `EtaleDuality.EtaleComplex.essImage_push_of_etale`
* `EtaleDuality.EtaleComplex.essImage_push_of_isFinite`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {U V X Y : Scheme.{u}} {j : U ⟶ X} {j' : V ⟶ Y}

/-- The inverse image under an étale morphism of a direct image from an open subscheme is a direct
image from an open subscheme. -/
theorem essImage_push_pull {g : Y ⟶ X} [Etale g] {g' : V ⟶ U} (sq : IsPullback g' j' j g)
    {K : EtaleComplex κ X} (hK : (push κ j).essImage K) :
    (push κ j').essImage ((pull κ g).obj K) := by
  obtain ⟨L, ⟨e⟩⟩ := hK
  have := isIso_baseChange_of_etale sq L
  exact ⟨_, ⟨(asIso ((baseChange sq.w).app L)).symm ≪≫ (pull κ g).mapIso e⟩⟩

variable [IsOpenImmersion j]

/-- A complex that is a direct image from two open subschemes is a direct image from their
intersection. -/
theorem essImage_push_of_isPullback {j' : Y ⟶ X} [IsOpenImmersion j'] {i : V ⟶ U} {i' : V ⟶ Y}
    (sq : IsPullback i i' j j') {K : EtaleComplex κ X} (h : (push κ j).essImage K)
    (h' : (push κ j').essImage K) : (push κ (i ≫ j)).essImage K := by
  obtain ⟨L, ⟨e⟩⟩ := essImage_push_pull sq.flip h'
  have := (pullPushAdj κ j).isIso_unit_app_iff_mem_essImage.2 h
  exact ⟨L, ⟨(pushComp rfl).symm.app L ≪≫ (push κ j).mapIso e ≪≫
    (asIso ((pullPushAdj κ j).unit.app K)).symm⟩⟩

/-- A direct image from an open subscheme is zero if its restriction to the open subscheme is. -/
theorem isZero_of_essImage_push {K : EtaleComplex κ X} (h : (push κ j).essImage K)
    (h' : IsZero ((pull κ j).obj K)) : IsZero K :=
  have : IsIso ((pullPushAdj κ j).unit.app K) := (Adjunction.isIso_unit_app_iff_mem_essImage _).2 h
  ((push κ j).map_isZero h').of_iso (asIso ((pullPushAdj κ j).unit.app K))

/-- Retracts of direct images from an open subscheme are direct images from it. -/
instance : (push κ j).essImage.IsStableUnderRetracts where
  of_retract r h := (pullPushAdj κ j).isIso_unit_app_iff_mem_essImage.1
    (MorphismProperty.of_retract (P := .isomorphisms _)
      (NatTrans.retractArrowApp (pullPushAdj κ j).unit r)
        ((pullPushAdj κ j).isIso_unit_app_iff_mem_essImage.2 h))

/-- Let `N` be the cone of the morphism from `K` to the direct image of its restriction to an open
subscheme. A functor takes `N` to zero if it is compatible with direct images from open subschemes
and takes `K` to one. -/
theorem isZero_obj_of_essImage_push [IsOpenImmersion j'] (G : EtaleComplex κ X ⥤ EtaleComplex κ Y)
    [G.CommShift ℤ] [G.IsTriangulated]
    (h₁ : ∀ L, (push κ j').essImage (G.obj ((push κ j).obj L)))
    (h₂ : ∀ N, IsZero ((pull κ j).obj N) → IsZero ((pull κ j').obj (G.obj N)))
    {K N : EtaleComplex κ X} (hK : (push κ j').essImage (G.obj K)) {b c}
    (hT : Triangle.mk (Z := N) ((pullPushAdj κ j).unit.app K) b c ∈ distTriang _) :
    IsZero (G.obj N) :=
  isZero_of_essImage_push (ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
    (G.map_distinguished _ hT) hK (h₁ _)) (h₂ N
      ((Triangle.isZero₃_iff_isIso₁ _ ((pull κ j).map_distinguished _ hT)).2
        (inferInstanceAs (IsIso ((pull κ j).map ((pullPushAdj κ j).unit.app K))))))

/-- A complex is a direct image from an open subscheme if it is one after an étale covering. -/
theorem essImage_push_of_etale {I : Type*} {Y V : I → Scheme.{u}} {g : ∀ i, Y i ⟶ X}
    [∀ i, Etale (g i)] (hg : ∀ x, ∃ i, x ∈ Set.range (g i)) {g' : ∀ i, V i ⟶ U}
    {j' : ∀ i, V i ⟶ Y i} (sq : ∀ i, IsPullback (g' i) (j' i) j (g i)) {K : EtaleComplex κ X}
    (hK : ∀ i, (push κ (j' i)).essImage ((pull κ (g i)).obj K)) : (push κ j).essImage K := by
  obtain ⟨N, b, c, hT⟩ := distinguished_cocone_triangle ((pullPushAdj κ j).unit.app K)
  refine (pullPushAdj κ j).isIso_unit_app_iff_mem_essImage.1 ((Triangle.isZero₃_iff_isIso₁ _ hT).1
    ((isZero_iff_pull g hg).2 fun i ↦ ?_))
  have : IsOpenImmersion (j' i) := MorphismProperty.of_isPullback (sq i) ‹_›
  exact isZero_obj_of_essImage_push (pull κ (g i))
    (fun L ↦ essImage_push_pull (sq i) ⟨L, ⟨Iso.refl _⟩⟩) (fun N hN ↦ ((pull κ (g' i)).map_isZero
      hN).of_iso ((pullComp (sq i).w.symm).symm.app N ≪≫ (pullComp rfl).app N)) (hK i) hT

/-- Let `f` be a morphism from `X` to `Y`, and `Z` a closed subscheme of `X` that is finite over
`Y`. A complex on `X` is a direct image from the preimage of an open subscheme of `Y` if its direct
image to `Y` and its restriction to the complement of `Z` are direct images from open subschemes. -/
theorem essImage_push_of_isFinite {f : X ⟶ Y} {f' : U ⟶ V} (sq : IsPullback f' j j' f)
    [IsOpenImmersion j'] {Z W T : Scheme.{u}} {i : Z ⟶ X} [IsClosedImmersion i] [IsFinite (i ≫ f)]
    {w : W ⟶ X} [IsOpenImmersion w] (h : IsCompl (Set.range i) (Set.range w)) {w' : T ⟶ U}
    {j'' : T ⟶ W} (sq' : IsPullback w' j'' j w) {K : EtaleComplex κ X}
    (h₁ : (push κ j').essImage ((push κ f).obj K))
    (h₂ : (push κ j'').essImage ((pull κ w).obj K)) : (push κ j).essImage K := by
  have : IsOpenImmersion j'' := MorphismProperty.of_isPullback sq' ‹_›
  obtain ⟨N, b, c, hT⟩ := distinguished_cocone_triangle ((pullPushAdj κ j).unit.app K)
  refine (pullPushAdj κ j).isIso_unit_app_iff_mem_essImage.1 ((Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_of_push_of_pull (f := f) h ?_ ?_))
  · refine isZero_obj_of_essImage_push (j' := j') (push κ f)
      (fun L ↦ ⟨_, ⟨(pushSquareIso sq.w).app L⟩⟩) (fun N hN ↦ ?_) h₁ hT
    have := isIso_baseChange_of_etale sq.flip N
    exact ((push κ f').map_isZero hN).of_iso (asIso ((baseChange sq.flip.w).app N))
  · exact isZero_obj_of_essImage_push (j' := j'') (pull κ w)
      (fun L ↦ essImage_push_pull sq' ⟨L, ⟨Iso.refl _⟩⟩) (fun N hN ↦ ((pull κ w').map_isZero
        hN).of_iso ((pullComp sq'.w.symm).symm.app N ≪≫ (pullComp rfl).app N)) h₂ hT

end EtaleDuality.EtaleComplex
