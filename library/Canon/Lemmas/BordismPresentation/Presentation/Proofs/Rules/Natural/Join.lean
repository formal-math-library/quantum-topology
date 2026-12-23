/-
Joins of two components are natural for translations.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.JoinFacts
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.SphereExchange

/-!
# Naturality of two components joined

A translation between two standard joins keeps the joined component, whose map carries neck to
neck, and the feet go to the feet, so the two summands have the same genera in one of the two
orders.  In the same order the map of the joined component passes the join when it keeps the neck,
the other components interchange with it, and two spheres can be exchanged; in the opposite order
one translation which crosses the feet reduces this to the first case.

## Main results

* `BordismPresentation.StandardPiece.eq_or_swap_of_join`: the genera.
* `BordismPresentation.StandardPiece.natural_join_straight`: one order.
* `BordismPresentation.StandardPiece.natural_join`: naturality.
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
  {f : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: b' :: hs')).carrier}
  {hf : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).orientation.Preserves
    (standardSurface (builtModel hI.isAnomalyFree_data) (a' :: b' :: hs')).orientation f}
  {g : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).carrier
    ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) ((b' + a') :: hs')).carrier}
  {hg : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).orientation.Preserves
    (standardSurface (builtModel hI.isAnomalyFree_data) ((b' + a') :: hs')).orientation g}

/-- The belt of a standard join. -/
theorem isBelt_join (a b : ℕ) (hs : List ℕ) :
    IsBelt (Cell.cls (builtModel hI.isAnomalyFree_data) (.join a b hs))
      (joinBelt hI hI.isAnomalyFree_data a b hs) :=
  let ⟨_, _, h, _, hW, _⟩ := joinBelt_spec hI hI.isAnomalyFree_data a b hs
  isBelt_of_isBeltAt h hW

include H in
/-- **The genera of two joins translated into each other** agree in one of the two orders; the
classes may be given as those of joins or of reversed splits. -/
theorem eq_or_swap_of_join
    {x : standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs) ⟶
      standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)}
    {x' : standardSurface (builtModel hI.isAnomalyFree_data) (a' :: b' :: hs') ⟶
      standardSurface (builtModel hI.isAnomalyFree_data) ((b' + a') :: hs')}
    (hxj : x = Cell.cls (builtModel hI.isAnomalyFree_data) (.join a b hs))
    (hxj' : x' = Cell.cls (builtModel hI.isAnomalyFree_data) (.join a' b' hs'))
    {hp : IsBelt x (joinBelt hI hI.isAnomalyFree_data a b hs)}
    {hq : IsBelt x' (joinBelt hI hI.isAnomalyFree_data a' b' hs')}
    (ht : (Piece.one _ hp).IsTranslate f hf g hg (Piece.one _ hq)) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  obtain ⟨W, d, hxW, -, hW, -, ⟨w, hw⟩, ⟨w', hw'⟩, -⟩ :=
    joinBelt_spec hI hI.isAnomalyFree_data a b hs
  obtain ⟨W', d', hxW', -, hW', -, ⟨v, hv⟩, ⟨v', hv'⟩, -⟩ :=
    joinBelt_spec hI hI.isAnomalyFree_data a' b' hs'
  replace hxW := hxj.trans hxW
  replace hxW' := hxj'.trans hxW'
  -- the joined components
  obtain ⟨γ₀, -, hγ, -⟩ := exists_lift_joinBelt hI hI.isAnomalyFree_data a b hs
  obtain ⟨γ₀', -, hγ', -⟩ := exists_lift_joinBelt hI hI.isAnomalyFree_data a' b' hs'
  have hsum : b + a = b' + a' := by
    obtain ⟨hc⟩ := ht.outCircle
    rw [hγ, hγ'] at hc
    exact eq_of_mem_first H.isOfType g hg (v := γ₀' 1) (w := γ₀ 1)
      (mem_connectedComponent_of_sameCircle hc)
  obtain ⟨j, hj, hj'⟩ := ht.exists_feet_image hxW hW hxW' hW' fun h =>
    second_notMem_component w w' (hw' ▸ hw ▸ h)
  cases j with
  | false =>
    rw [hv, hw] at hj
    have := eq_of_mem_first H.isOfType f hf (v := v) (w := w) hj
    exact .inl ⟨this, by omega⟩
  | true =>
    obtain ⟨q, hq', hqv⟩ := exists_exchangeFirst (φ₀ := builtModel hI.isAnomalyFree_data) φ a b hs
    simp only [Bool.not_true] at hj'
    rw [hv, hw', ← hqv w'] at hj'
    have := eq_of_mem_first H.isOfType (q.trans f) (preserves_trans hq' hf) (v := v) (w := w') hj'
    exact .inr ⟨by omega, this⟩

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
      φ.paragraph (joinPara a b hs) ≫
          ((ρ (b + a) (QuotientGroup.mk (toMember x))).hom ▷ φ.sentence (closedStandard hs)) =
        mapValue H s hs' ≫ φ.paragraph (joinPara a b hs))

include hstab in
/-- **Naturality of a join to one with the same order of summands.** -/
theorem natural_join_straight {hs hs' : List ℕ}
    {f : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs')).carrier}
    {hf : (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) (a :: b :: hs')).orientation f}
    {g : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs')).carrier}
    {hg : (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs)).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) ((b + a) :: hs')).orientation g}
    (ht : (pieceOf hI hI.isAnomalyFree_data hι (.join a b hs)).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι (.join a b hs'))) :
    φ.paragraph (joinPara a b hs) ≫ mapValue H g hg =
      mapValue H f hf ≫ φ.paragraph (joinPara a b hs') := by
  obtain ⟨W, d, hxW, -, hW, -, ⟨w, hw⟩, ⟨w', hw'⟩, -⟩ :=
    joinBelt_spec hI hI.isAnomalyFree_data a b hs
  obtain ⟨W', d', hxW', -, hW', -⟩ := joinBelt_spec hI hI.isAnomalyFree_data a b hs'
  have hp := isBelt_of_isBeltAt hxW hW
  have hq := isBelt_of_isBeltAt hxW' hW'
  replace ht : (Piece.one _ hp).IsTranslate f hf g hg (Piece.one _ hq) := ht
  obtain ⟨γ₀, γ₁, hγ, h01, he, hr⟩ := exists_lift_joinBelt hI hI.isAnomalyFree_data a b hs
  obtain ⟨γ₀', γ₁', hγ', h01', he', hr'⟩ := exists_lift_joinBelt hI hI.isAnomalyFree_data a b hs'
  have : PreconnectedSpace (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier :=
    (H.isOfType (b + a)).connectedSpace.toPreconnectedSpace
  obtain ⟨hcirc⟩ := ht.outCircle
  rw [hγ, hγ'] at hcirc
  obtain ⟨x, r, hxr, hx⟩ := exists_split_of_sameCircle
    (S := componentValue (builtModel hI.isAnomalyFree_data) (b + a))
    (T := componentValue (builtModel hI.isAnomalyFree_data) (b + a))
    (S' := closedValue (builtModel hI.isAnomalyFree_data) hs)
    (T' := closedValue (builtModel hI.isAnomalyFree_data) hs') g hg γ₀ γ₀' hcirc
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
  have he₁ : φ.paragraph (joinPara a b hs) ≫ mapValue H g hg =
      mapValue H (s.trans t) (preserves_trans hs₁ ht') ≫ φ.paragraph (joinPara a b hs') := by
    refine Eq.trans ?_ (congrArg (· ≫ φ.paragraph (joinPara a b hs'))
      (diffeoValue_trans (Z := standardSurface _)
        (obj := fun A => φ.sentence (closedStandard A)) _
        (fun hx hy => StandardAction.map_comp H hx hy) s hs₁ t ht'))
    refine (congrArg (φ.paragraph (joinPara a b hs) ≫ ·) (mapValue_glue H x r hxr)).trans ?_
    refine comp_exchange hsv.symm ((paragraph_joinPara_natural φ a b _).trans ?_)
    exact congrArg (CategoryStruct.comp · _) htv.symm
  refine natural_one_of_exists (obj := fun A => φ.sentence (closedStandard A)) _
    (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy)
    (mapValue_eq_of_homotopic H) hxW hW ht
    ⟨s.trans t, preserves_trans hs₁ ht', ⟨comm_of_value H (Cell.toClass_cls _ (.join a b hs))
      (Cell.toClass_cls _ (.join a b hs')) he₁, rfl, .none, ht.outCircle⟩, he₁⟩
    fun hfeet => ?_
  have hfalse := (hfeet false).2
  have htrue := (hfeet true).2
  rw [hw] at hfalse
  rw [hw'] at htrue
  obtain rfl := eq_zero_of_sphere H.isOfType w hfalse
  obtain rfl := eq_zero_of_sphere_second H.isOfType φ w' htrue
  exact exchange_join H hp hxW hW

variable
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
      (pieceOf hI hI.isAnomalyFree_data hι (.join a b hs)).IsTranslate s hs₁ t ht₁
          (pieceOf hI hI.isAnomalyFree_data hι (.join b a hs)) ∧
        φ.paragraph (joinPara a b hs) ≫ mapValue H t ht₁ =
          mapValue H s hs₁ ≫ φ.paragraph (joinPara b a hs))

include hstab hcross in
/-- **Two components joined are natural.** -/
theorem natural_join
    (ht : (pieceOf hI hI.isAnomalyFree_data hι (.join a b hs)).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι (.join a' b' hs'))) :
    φ.paragraph (joinPara a b hs) ≫ mapValue H g hg =
      mapValue H f hf ≫ φ.paragraph (joinPara a' b' hs') := by
  rcases eq_or_swap_of_join hI H rfl rfl (Piece.IsTranslate.mk ht.comm rfl .none ht.outCircle :
    (Piece.one _ (isBelt_join hI a b hs)).IsTranslate f hf g hg
      (Piece.one _ (isBelt_join hI a' b' hs'))) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact natural_join_straight hI hι H hstab ht
  obtain ⟨s, hs₁, t, ht₁, hst, hv⟩ := hcross a b hs
  have key := natural_join_straight hI hι H hstab (hst.symm.trans ht)
  rw [← mapValue_comp_eq H t ht₁ (t.symm.trans g) (preserves_trans (preserves_symm t ht₁) hg) g hg
      (fun z => by simp),
    ← mapValue_comp_eq H s hs₁ (s.symm.trans f) (preserves_trans (preserves_symm s hs₁) hf) f hf
      (fun z => by simp)]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (CategoryStruct.comp · _) hv).trans
    ((Category.assoc _ _ _).trans ((congrArg _ key).trans (Category.assoc _ _ _).symm)))

end BordismPresentation.StandardPiece
