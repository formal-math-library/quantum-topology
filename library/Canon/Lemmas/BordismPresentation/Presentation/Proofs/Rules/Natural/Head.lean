/-
Translations of cells which live in the first component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Determined
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Split
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Laws
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cover

/-!
# Naturality of cells in the first component

A handle of index one whose feet and belt lie in the first component is carried by a translation
into another such: the map of the outgoing surfaces keeps the first component, so it is an
isomorphism of that component beside one of the rest.  If the isomorphism of the component passes
the cell and the rest interchanges with it, the values are natural; likewise for index two.

## Main results

* `BordismPresentation.StandardPiece.comm_of_value`: an equation of values gives one of classes.
* `BordismPresentation.StandardPiece.natural_first_one`, `natural_first_two`: the naturality.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

/-- A morphism exchanged with two in succession. -/
theorem comp_exchange {C : Type*} [Category C] {X Y X' Y' : C} {e : X ⟶ Y} {u : Y ⟶ Y}
    {v : Y ⟶ Y'} {u' : X ⟶ X} {v' : X ⟶ X'} {e' : X' ⟶ Y'}
    (h₁ : CategoryStruct.comp u' e = CategoryStruct.comp e u)
    (h₂ : CategoryStruct.comp e v = CategoryStruct.comp v' e') :
    CategoryStruct.comp e (CategoryStruct.comp u v) =
      CategoryStruct.comp (CategoryStruct.comp u' v') e' := by
  rw [← Category.assoc, ← h₁, Category.assoc, h₂, Category.assoc]

open Generation Surgery
open TwoBordism (Class)
open StandardAction (IsComponentAction componentMod)

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction φ₀ φ ρ)

/-- The value of a diffeomorphism of standard surfaces. -/
abbrev mapValue {A B : List ℕ}
    (f : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier)
    (hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f) :
    φ.sentence (closedStandard A) ⟶ φ.sentence (closedStandard B) :=
  diffeoValue (Z := standardSurface φ₀) (obj := fun A => φ.sentence (closedStandard A))
    (fun _ _ x hx => StandardAction.map H x hx) f hf

include H in
/-- Homotopic diffeomorphisms of standard surfaces have one value. -/
theorem mapValue_eq_of_homotopic {A B : List ℕ}
    (f f' : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier)
    (hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f)
    (hf' : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f')
    (h : (f.toHomeomorph : C((standardSurface φ₀ A).carrier,
      (standardSurface φ₀ B).carrier)).Homotopic f'.toHomeomorph) :
    mapValue H f hf = mapValue H f' hf' := by
  refine StandardAction.map_eq_of_homotopic H _ _ (toClass_ofDiffeo f hf)
    (toClass_ofDiffeo f' hf') ?_
  exact ((ContinuousMap.Homotopic.refl ((surfaceEquiv (closedValue φ₀ B)).symm.toHomeomorph :
    C((standardSurface φ₀ B).carrier, (closedValue φ₀ B).carrier))).comp h).comp
      (ContinuousMap.Homotopic.refl ((surfaceEquiv (closedValue φ₀ A)).toHomeomorph :
        C((closedValue φ₀ A).carrier, (standardSurface φ₀ A).carrier)))

/-- Reading an isomorphism of bordisms as a diffeomorphism and back. -/
theorem collarDiffeo_surfaceDiffeo {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty N.carrier] {S T : BordismB M N} (q : CollarDiffeo S T) :
    collarDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q) = q :=
  CollarDiffeo.ext fun x => by
    show (surfaceEquiv T).symm (surfaceDiffeo q (surfaceEquiv S x)) = q x
    simp [surfaceDiffeo]

/-- The value of a glued diffeomorphism. -/
theorem mapValue_glue {h : ℕ} {A B : List ℕ}
    {f : (standardSurface φ₀ (h :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ (h :: B)).carrier}
    {hf : (standardSurface φ₀ (h :: A)).orientation.Preserves
      (standardSurface φ₀ (h :: B)).orientation f}
    (a : CollarDiffeo (componentValue φ₀ h) (componentValue φ₀ h))
    (b : CollarDiffeo (closedValue φ₀ A) (closedValue φ₀ B))
    (hab : collarDiffeo f hf = glueDiffeo a b) :
    mapValue H f hf =
      ((ρ h (QuotientGroup.mk (toMember a))).hom ▷ φ.sentence (closedStandard A)) ≫
        (φ.sentence (closedComponentSentence h) ◁
          mapValue H (surfaceDiffeo b) (preserves_surfaceDiffeo b)) :=
  StandardAction.map_glue H _ (diffeoClasses.ofDiffeo _ (preserves_surfaceDiffeo b)) a
    ((toClass_ofDiffeo f hf).trans (congrArg Class.ofDiffeo hab))
    ((toClass_ofDiffeo _ _).trans (congrArg Class.ofDiffeo (collarDiffeo_surfaceDiffeo b)))

include H in
/-- An equation of values of two cells and two diffeomorphisms is one of their classes. -/
theorem comm_of_value {A B A' B' : List ℕ} {x : standardSurface φ₀ A ⟶ standardSurface φ₀ B}
    {x' : standardSurface φ₀ A' ⟶ standardSurface φ₀ B'}
    {p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard A) (closedStandard B)}
    {p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard A')
      (closedStandard B')}
    (hx : toClass x = φ₀.paragraph p) (hx' : toClass x' = φ₀.paragraph p')
    {f : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ A').carrier}
    {hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ A').orientation f}
    {g : (standardSurface φ₀ B).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B').carrier}
    {hg : (standardSurface φ₀ B).orientation.Preserves (standardSurface φ₀ B').orientation g}
    (h : φ.paragraph p ≫ mapValue H g hg = mapValue H f hf ≫ φ.paragraph p') :
    x ≫ Hom.ofDiffeo g hg = Hom.ofDiffeo f hf ≫ x' := by
  obtain ⟨pg, hpg, hpg₀⟩ := StandardAction.isLifted_map_ofDiffeo H g hg
  obtain ⟨pf, hpf, hpf₀⟩ := StandardAction.isLifted_map_ofDiffeo H f hf
  have key := H.le (pg.append p) (p'.append pf)
    ((N.evalParagraph_append φ.obj φ.hom φ.hom₂ pg p).trans
      (((congrArg (φ.paragraph p ≫ ·) hpg).trans (h.trans
        (congrArg (· ≫ φ.paragraph p') hpf.symm))).trans
          (N.evalParagraph_append φ.obj φ.hom φ.hom₂ p' pf).symm))
  refine toClass_injective ?_
  refine (toClass_comp x (Hom.ofDiffeo g hg)).trans (Eq.trans ?_
    (toClass_comp (Hom.ofDiffeo f hf) x').symm)
  refine ((congrArg₂ Class.vcomp hx ((toClass_ofDiffeo g hg).trans hpg₀.symm)).trans ?_).trans
    (congrArg₂ Class.vcomp ((toClass_ofDiffeo f hf).trans hpf₀.symm) hx').symm
  exact (((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ pg p).symm.trans key).trans
    ((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ p' pf)

variable {h k : ℕ} {A B : List ℕ}

include H in
/-- **Naturality of a handle of index one in the first component.** -/
theorem natural_first_one
    {x : standardSurface φ₀ (h :: A) ⟶ standardSurface φ₀ (k :: A)}
    {x' : standardSurface φ₀ (h :: B) ⟶ standardSurface φ₀ (k :: B)}
    {p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard (h :: A))
      (closedStandard (k :: A))}
    {p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard (h :: B))
      (closedStandard (k :: B))}
    (hx : toClass x = φ₀.paragraph p) (hx' : toClass x' = φ₀.paragraph p')
    {W : BordismB (standardSurface φ₀ (h :: A)) (standardSurface φ₀ (k :: A))}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → (standardSurface φ₀ (h :: A)).carrier}
    {γ₀ γ₀' : C(Circle, (componentValue φ₀ k).carrier)}
    {hp : IsBelt x ((inFirst (componentValue φ₀ k) (closedValue φ₀ A)).comp γ₀)}
    {hq : IsBelt x' ((inFirst (componentValue φ₀ k) (closedValue φ₀ B)).comp γ₀')}
    (hxW : x = Hom.mk W)
    (hW : Handle.IsBeltAt W d ((inFirst (componentValue φ₀ k) (closedValue φ₀ A)).comp γ₀))
    (hd : ∀ i, ∃ w, d i 0 = inFirst (componentValue φ₀ h) (closedValue φ₀ A) w)
    (hpass : ∀ a : CollarDiffeo (componentValue φ₀ k) (componentValue φ₀ k),
      SameCircle ((a.toDiffeomorph.toHomeomorph :
        C((componentValue φ₀ k).carrier, (componentValue φ₀ k).carrier)).comp γ₀) γ₀' →
      ∃ y : CollarDiffeo (componentValue φ₀ h) (componentValue φ₀ h),
        ((ρ h (QuotientGroup.mk (toMember y))).hom ▷ φ.sentence (closedStandard A)) ≫
            φ.paragraph p =
          φ.paragraph p ≫
            ((ρ k (QuotientGroup.mk (toMember a))).hom ▷ φ.sentence (closedStandard A)))
    (hrest : ∀ m : φ.sentence (closedStandard A) ⟶ φ.sentence (closedStandard B),
      φ.paragraph p ≫ (φ.sentence (closedComponentSentence k) ◁ m) =
        (φ.sentence (closedComponentSentence h) ◁ m) ≫ φ.paragraph p')
    {f : (standardSurface φ₀ (h :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ (h :: B)).carrier}
    {hf : (standardSurface φ₀ (h :: A)).orientation.Preserves
      (standardSurface φ₀ (h :: B)).orientation f}
    {g : (standardSurface φ₀ (k :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ (k :: B)).carrier}
    {hg : (standardSurface φ₀ (k :: A)).orientation.Preserves
      (standardSurface φ₀ (k :: B)).orientation g}
    (ht : (Piece.one _ hp).IsTranslate f hf g hg (Piece.one _ hq)) :
    φ.paragraph p ≫ mapValue H g hg = mapValue H f hf ≫ φ.paragraph p' := by
  have : PreconnectedSpace (componentValue φ₀ k).carrier :=
    (H.isOfType k).connectedSpace.toPreconnectedSpace
  obtain ⟨hcirc⟩ := ht.outCircle
  obtain ⟨a, b, hab, ha⟩ := exists_split_of_sameCircle (S := componentValue φ₀ k)
    (T := componentValue φ₀ k) (S' := closedValue φ₀ A) (T' := closedValue φ₀ B) g hg γ₀ γ₀' hcirc
  obtain ⟨y, hy⟩ := hpass a ha
  let f' : (standardSurface φ₀ (h :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ (h :: B)).carrier := surfaceDiffeo (glueDiffeo y b)
  have hf' : (standardSurface φ₀ (h :: A)).orientation.Preserves
      (standardSurface φ₀ (h :: B)).orientation f' := preserves_surfaceDiffeo _
  have he : φ.paragraph p ≫ mapValue H g hg =
      mapValue H f' hf' ≫ φ.paragraph p' := by
    rw [mapValue_glue H a b hab, mapValue_glue H y b (collarDiffeo_surfaceDiffeo _)]
    exact comp_exchange hy (hrest _)
  refine natural_one_of_exists (obj := fun A => φ.sentence (closedStandard A)) _
    (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy)
    (mapValue_eq_of_homotopic H) hxW hW ht
    ⟨f', hf', ⟨comm_of_value H hx hx' he, rfl, .none, .some hcirc⟩, he⟩
    fun hfeet => absurd ?_ (hfeet false).1
  obtain ⟨w, hw⟩ := hd false
  obtain ⟨w', hw'⟩ := hd true
  have : PreconnectedSpace (componentValue φ₀ h).carrier :=
    (H.isOfType h).connectedSpace.toPreconnectedSpace
  show d true 0 ∈ _
  rw [hw, hw']
  exact (isPreconnected_range (inFirst (componentValue φ₀ h)
    (closedValue φ₀ A)).continuous).subset_connectedComponent ⟨w, rfl⟩ ⟨w', rfl⟩

include H in
/-- **Naturality of a handle of index two in the first component.** -/
theorem natural_first_two
    {x : standardSurface φ₀ (h :: A) ⟶ standardSurface φ₀ (k :: A)}
    {x' : standardSurface φ₀ (h :: B) ⟶ standardSurface φ₀ (k :: B)}
    {p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard (h :: A))
      (closedStandard (k :: A))}
    {p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard (h :: B))
      (closedStandard (k :: B))}
    (hx : toClass x = φ₀.paragraph p) (hx' : toClass x' = φ₀.paragraph p')
    {W : BordismB (standardSurface φ₀ (k :: A)) (standardSurface φ₀ (h :: A))}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → (standardSurface φ₀ (k :: A)).carrier}
    {γ₀ γ₀' : C(Circle, (componentValue φ₀ h).carrier)}
    {hp : IsBelt (Hom.reverse x : standardSurface φ₀ (k :: A) ⟶ standardSurface φ₀ (h :: A))
      ((inFirst (componentValue φ₀ h) (closedValue φ₀ A)).comp γ₀)}
    {hq : IsBelt (Hom.reverse x' : standardSurface φ₀ (k :: B) ⟶ standardSurface φ₀ (h :: B))
      ((inFirst (componentValue φ₀ h) (closedValue φ₀ B)).comp γ₀')}
    (hxW : (Hom.reverse x : standardSurface φ₀ (k :: A) ⟶ standardSurface φ₀ (h :: A)) = Hom.mk W)
    (hW : Handle.IsBeltAt W d ((inFirst (componentValue φ₀ h) (closedValue φ₀ A)).comp γ₀))
    (hd : ∀ i, ∃ w, d i 0 = inFirst (componentValue φ₀ k) (closedValue φ₀ A) w)
    (hpass : ∀ a : CollarDiffeo (componentValue φ₀ h) (componentValue φ₀ h),
      SameCircle ((a.toDiffeomorph.toHomeomorph :
        C((componentValue φ₀ h).carrier, (componentValue φ₀ h).carrier)).comp γ₀) γ₀' →
      ∃ y : CollarDiffeo (componentValue φ₀ k) (componentValue φ₀ k),
        ((ρ h (QuotientGroup.mk (toMember a))).hom ▷ φ.sentence (closedStandard A)) ≫
            φ.paragraph p =
          φ.paragraph p ≫
            ((ρ k (QuotientGroup.mk (toMember y))).hom ▷ φ.sentence (closedStandard A)))
    (hrest : ∀ m : φ.sentence (closedStandard A) ⟶ φ.sentence (closedStandard B),
      φ.paragraph p ≫ (φ.sentence (closedComponentSentence k) ◁ m) =
        (φ.sentence (closedComponentSentence h) ◁ m) ≫ φ.paragraph p')
    {f : (standardSurface φ₀ (h :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ (h :: B)).carrier}
    {hf : (standardSurface φ₀ (h :: A)).orientation.Preserves
      (standardSurface φ₀ (h :: B)).orientation f}
    {g : (standardSurface φ₀ (k :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ (k :: B)).carrier}
    {hg : (standardSurface φ₀ (k :: A)).orientation.Preserves
      (standardSurface φ₀ (k :: B)).orientation g}
    (ht : (Piece.two _ hp).IsTranslate f hf g hg (Piece.two _ hq)) :
    φ.paragraph p ≫ mapValue H g hg = mapValue H f hf ≫ φ.paragraph p' := by
  have : PreconnectedSpace (componentValue φ₀ h).carrier :=
    (H.isOfType h).connectedSpace.toPreconnectedSpace
  obtain ⟨hcirc⟩ := ht.inCircle
  obtain ⟨a, b, hab, ha⟩ := exists_split_of_sameCircle (S := componentValue φ₀ h)
    (T := componentValue φ₀ h) (S' := closedValue φ₀ A) (T' := closedValue φ₀ B) f hf γ₀ γ₀' hcirc
  obtain ⟨y, hy⟩ := hpass a ha
  let g' : (standardSurface φ₀ (k :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface φ₀ (k :: B)).carrier := surfaceDiffeo (glueDiffeo y b)
  have hg' : (standardSurface φ₀ (k :: A)).orientation.Preserves
      (standardSurface φ₀ (k :: B)).orientation g' := preserves_surfaceDiffeo _
  have he : φ.paragraph p ≫ mapValue H g' hg' =
      mapValue H f hf ≫ φ.paragraph p' := by
    rw [mapValue_glue H a b hab, mapValue_glue H y b (collarDiffeo_surfaceDiffeo _)]
    exact comp_exchange hy (hrest _)
  refine natural_two_of_exists (obj := fun A => φ.sentence (closedStandard A)) _
    (fun hx hy => StandardAction.map_comp H hx hy) (mapValue_eq_of_homotopic H) hxW hW ht
    ⟨g', hg', ⟨comm_of_value H hx hx' he, rfl, .some hcirc, .none⟩, he⟩
    fun hfeet => absurd ?_ (hfeet false).1
  obtain ⟨w, hw⟩ := hd false
  obtain ⟨w', hw'⟩ := hd true
  have : PreconnectedSpace (componentValue φ₀ k).carrier :=
    (H.isOfType k).connectedSpace.toPreconnectedSpace
  show d true 0 ∈ _
  rw [hw, hw']
  exact (isPreconnected_range (inFirst (componentValue φ₀ k)
    (closedValue φ₀ A)).continuous).subset_connectedComponent ⟨w, rfl⟩ ⟨w', rfl⟩

end BordismPresentation.StandardPiece
