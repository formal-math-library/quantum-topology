/-
Components split in two are natural for translations.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Join
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.SphereSplit

/-!
# Naturality of a component split in two

Read backwards a split is a join, so the two summands of translated splits have the same genera
in one of the two orders.  In the same order the map of the component passes the split when it
keeps the neck; in the opposite order one translation which crosses reduces this to the first.

## Main results

* `BordismPresentation.StandardPiece.natural_split_straight`: one order.
* `BordismPresentation.StandardPiece.natural_split`: naturality.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery
open BordismPresentation.Model
open StandardAction (IsComponentAction componentMod)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {I : BuildInput} (hI : I.IsCircleInput)
  {ι : I.mul.carrier → ℂ}
  (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι)
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ)
  {a b a' b' : ℕ} {hs hs' : List ℕ}

/-- A split read backwards is the join. -/
theorem reverse_cls_split (a b : ℕ) (hs : List ℕ) :
    (Hom.reverse (Cell.cls (builtModel hI.isAnomalyFree_data) (.split a b hs)) :
      standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs) ⟶
        standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)) =
      Cell.cls (builtModel hI.isAnomalyFree_data) (.join a b hs) :=
  let ⟨_, _, h, h', _⟩ := joinBelt_spec hI hI.isAnomalyFree_data a b hs
  h'.trans h.symm

variable
  (hstab : ∀ (a b : ℕ) (hs : List ℕ)
    (γ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier))
    (x : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
      (componentValue (builtModel hI.isAnomalyFree_data) (b + a))),
    Topology.IsEmbedding γ → range γ = componentNeck I a b →
    SameCircle ((x.toDiffeomorph.toHomeomorph :
      C((componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier,
        (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier)).comp γ) γ →
    ∃ (s : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier)
      (hs' : (standardSurface (builtModel hI.isAnomalyFree_data)
        (a :: b :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).orientation s),
      ((ρ (b + a) (QuotientGroup.mk (toMember x))).hom ▷ φ.sentence (closedStandard hs)) ≫
          φ.paragraph (splitPara a b hs) =
        φ.paragraph (splitPara a b hs) ≫ mapValue H s hs')

include hstab in
/-- **Naturality of a split to one with the same order of summands.** -/
theorem natural_split_straight
    {f : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs')).carrier}
    {hf : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs')).orientation f}
    {g : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs')).carrier}
    {hg : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs')).orientation g}
    (ht : (pieceOf hI hI.isAnomalyFree_data hι (.split a b hs)).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι (.split a b hs'))) :
    φ.paragraph (splitPara a b hs) ≫ mapValue H g hg =
      mapValue H f hf ≫ φ.paragraph (splitPara a b hs') := by
  obtain ⟨W, d, -, hxW, hW, -, ⟨w, hw⟩, ⟨w', hw'⟩, -⟩ :=
    joinBelt_spec hI hI.isAnomalyFree_data a b hs
  obtain ⟨W', d', -, hxW', hW', -⟩ := joinBelt_spec hI hI.isAnomalyFree_data a b hs'
  have hp := isBelt_of_isBeltAt hxW hW
  have hq := isBelt_of_isBeltAt hxW' hW'
  replace ht : (Piece.two _ hp).IsTranslate f hf g hg (Piece.two _ hq) := ht
  obtain ⟨γ₀, γ₁, hγ, h01, he, hr⟩ := exists_lift_joinBelt hI hI.isAnomalyFree_data a b hs
  obtain ⟨γ₀', γ₁', hγ', h01', he', hr'⟩ := exists_lift_joinBelt hI hI.isAnomalyFree_data a b hs'
  have : PreconnectedSpace (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier :=
    (H.isOfType (b + a)).connectedSpace.toPreconnectedSpace
  obtain ⟨hcirc⟩ := ht.inCircle
  rw [hγ, hγ'] at hcirc
  obtain ⟨x, r, hxr, hx⟩ := exists_split_of_sameCircle
    (S := componentValue (builtModel hI.isAnomalyFree_data) (b + a))
    (T := componentValue (builtModel hI.isAnomalyFree_data) (b + a))
    (S' := closedValue (builtModel hI.isAnomalyFree_data) hs)
    (T' := closedValue (builtModel hI.isAnomalyFree_data) hs') f hf γ₀ γ₀' hcirc
  obtain ⟨s, hs₁, hsv⟩ := hstab a b hs γ₁ x he hr
    (((h01.symm.map _).trans hx).trans
      (h01'.trans (sameCircle_of_range_eq he' he (hr'.trans hr.symm))))
  let r' : CollarDiffeo (closedValue (builtModel hI.isAnomalyFree_data) (b :: hs))
      (closedValue (builtModel hI.isAnomalyFree_data) (b :: hs')) :=
    glueDiffeo (CollarDiffeo.refl (componentValue (builtModel hI.isAnomalyFree_data) b)) r
  let t : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs')).carrier :=
    surfaceDiffeo (glueDiffeo
      (CollarDiffeo.refl (componentValue (builtModel hI.isAnomalyFree_data) a)) r')
  have ht' : (standardSurface (builtModel hI.isAnomalyFree_data)
      (a :: b :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs')).orientation t :=
    preserves_surfaceDiffeo _
  have htv : mapValue H t ht' = φ.sentence (closedComponentSentence a) ◁
      (φ.sentence (closedComponentSentence b) ◁
        mapValue H (surfaceDiffeo r) (preserves_surfaceDiffeo r)) :=
    (mapValue_keep H a r').trans (congrArg _ (mapValue_keep H b r))
  have he₁ : φ.paragraph (splitPara a b hs) ≫ mapValue H (s.trans t) (preserves_trans hs₁ ht') =
      mapValue H f hf ≫ φ.paragraph (splitPara a b hs') := by
    refine (congrArg (φ.paragraph (splitPara a b hs) ≫ ·)
      (diffeoValue_trans (Z := standardSurface _)
        (obj := fun A => φ.sentence (closedStandard A)) _
        (fun hx hy => StandardAction.map_comp H hx hy) s hs₁ t ht')).symm.trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ φ.paragraph (splitPara a b hs'))
      (mapValue_glue H x r hxr)).symm
    exact comp_exchange hsv
      ((congrArg (φ.paragraph (splitPara a b hs) ≫ ·) htv).trans
        (paragraph_splitPara_natural φ a b _))
  refine natural_two_of_exists (obj := fun A => φ.sentence (closedStandard A)) _
    (fun hx hy => StandardAction.map_comp H hx hy)
    (mapValue_eq_of_homotopic H) hxW hW ht
    ⟨s.trans t, preserves_trans hs₁ ht', ⟨comm_of_value H (Cell.toClass_cls _ (.split a b hs))
      (Cell.toClass_cls _ (.split a b hs')) he₁, rfl, ht.inCircle, .none⟩, he₁⟩
    fun hfeet => ?_
  have hfalse := (hfeet false).2
  have htrue := (hfeet true).2
  rw [hw] at hfalse
  rw [hw'] at htrue
  obtain rfl := eq_zero_of_sphere H.isOfType w hfalse
  obtain rfl := eq_zero_of_sphere_second H.isOfType φ w' htrue
  exact exchange_split H hp hxW hW

variable {f : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).carrier
    ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) ((b' + a') :: hs')).carrier}
  {hf : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).orientation.Preserves
    (standardSurface (builtModel hI.isAnomalyFree_data) ((b' + a') :: hs')).orientation f}
  {g : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: b' :: hs')).carrier}
  {hg : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).orientation.Preserves
    (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: b' :: hs')).orientation g}
  (hcross : ∀ (a b : ℕ) (hs : List ℕ),
    ∃ (s : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (b :: a :: hs)).carrier)
      (hs₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        (a :: b :: hs)).orientation.Preserves
        (standardSurface (builtModel hI.isAnomalyFree_data) (b :: a :: hs)).orientation s)
      (t : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).carrier
        ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface (builtModel hI.isAnomalyFree_data) ((a + b) :: hs)).carrier)
      (ht₁ : (standardSurface (builtModel hI.isAnomalyFree_data)
        ((b + a) :: hs)).orientation.Preserves
          (standardSurface (builtModel hI.isAnomalyFree_data) ((a + b) :: hs)).orientation t),
      (pieceOf hI hI.isAnomalyFree_data hι (.split a b hs)).IsTranslate t ht₁ s hs₁
          (pieceOf hI hI.isAnomalyFree_data hι (.split b a hs)) ∧
        φ.paragraph (splitPara a b hs) ≫ mapValue H s hs₁ =
          mapValue H t ht₁ ≫ φ.paragraph (splitPara b a hs))

include hstab hcross in
/-- **A component split in two is natural.** -/
theorem natural_split
    (ht : (pieceOf hI hI.isAnomalyFree_data hι (.split a b hs)).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι (.split a' b' hs'))) :
    φ.paragraph (splitPara a b hs) ≫ mapValue H g hg =
      mapValue H f hf ≫ φ.paragraph (splitPara a' b' hs') := by
  obtain ⟨_, _, -, hxW, hW, -⟩ := joinBelt_spec hI hI.isAnomalyFree_data a b hs
  obtain ⟨_, _, -, hxW', hW', -⟩ := joinBelt_spec hI hI.isAnomalyFree_data a' b' hs'
  have hp := isBelt_of_isBeltAt hxW hW
  have hq := isBelt_of_isBeltAt hxW' hW'
  rcases eq_or_swap_of_join hI H (reverse_cls_split hI a b hs) (reverse_cls_split hI a' b' hs')
      (Piece.IsTranslate.isTranslate_reverse.1
        (ht : (Piece.two _ hp).IsTranslate f hf g hg (Piece.two _ hq))) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact natural_split_straight hI hι H hstab ht
  obtain ⟨s, hs₁, t, ht₁, hst, hv⟩ := hcross a b hs
  have key := natural_split_straight hI hι H hstab (hst.symm.trans ht)
  rw [← mapValue_comp_eq H t ht₁ (t.symm.trans f) (preserves_trans (preserves_symm t ht₁) hf) f hf
      (fun z => by simp),
    ← mapValue_comp_eq H s hs₁ (s.symm.trans g) (preserves_trans (preserves_symm s hs₁) hg) g hg
      (fun z => by simp)]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (CategoryStruct.comp · _) hv).trans
    ((Category.assoc _ _ _).trans ((congrArg _ key).trans (Category.assoc _ _ _).symm)))

end BordismPresentation.StandardPiece
