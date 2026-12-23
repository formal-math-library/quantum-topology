/-
Isomorphisms which keep the neck, moved past the join and the split.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.GenusPair
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.JoinFacts
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.JoinStabiliser
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.RowExchange

/-!
# The stabiliser of the neck at the joins and splits of standard surfaces

An isomorphism of a joined component which comes out of the join and of the split as
diffeomorphisms of the standard surface, whatever the other components are, passes the join and
the split; those which do so form a group.  It has the values which come out as pairs of
isomorphisms of the summands, and for equal summands it may also have exchanges of them.  So it
has the stabiliser of the neck, for equal summands once it has one exchange which keeps the neck
up to homotopy and reversal.

## Main definitions

* `BordismPresentation.StandardPiece.neckPassing`: the group.

## Main results

* `BordismPresentation.StandardPiece.exists_mem_neckPassing_rowExchange`: the exchange of rows.
* `BordismPresentation.StandardPiece.mem_neckPassing_of_sameCircle`: the stabiliser.
-/

open scoped Manifold ContDiff
open Set CategoryTheory Bicategory BordismB
open Lyubashenko.MappingClass

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation MappingClass StandardHandle Surgery
open BordismPresentation.Model
open StandardAction (IsComponentAction componentMod)

/-- An intertwining morphism intertwines the inverses. -/
private theorem intertwine_inverse {C : Type*} [Category C] {X Y : C} {A : X ⟶ Y} {u u' : X ⟶ X}
    {z z' : Y ⟶ Y} (hu : CategoryStruct.comp u' u = 𝟙 X) (hz : CategoryStruct.comp z z' = 𝟙 Y)
    (e : CategoryStruct.comp A z = CategoryStruct.comp u A) :
    CategoryStruct.comp A z' = CategoryStruct.comp u' A := by
  calc
    _ = CategoryStruct.comp (CategoryStruct.comp u' u) (CategoryStruct.comp A z') := by simp [hu]
    _ = CategoryStruct.comp u' (CategoryStruct.comp A (CategoryStruct.comp z z')) := by
      rw [Category.assoc, reassoc_of% e]
    _ = _ := by simp [hz]

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}

section General

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction φ₀ φ ρ)

/-- The mapping classes of the joined component whose values pass, next to every standard surface,
the join and the split, coming out as values of diffeomorphisms of the surface with the two
summands apart. -/
def neckPassing (a b : ℕ) : Subgroup (componentMod φ₀ (b + a)) where
  carrier := {z | ∀ hs : List ℕ,
    (∃ (s : (standardSurface φ₀ (a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface φ₀ (a :: b :: hs)).carrier)
        (hs' : (standardSurface φ₀ (a :: b :: hs)).orientation.Preserves
          (standardSurface φ₀ (a :: b :: hs)).orientation s),
      φ.paragraph (joinPara a b hs) ≫ ((ρ (b + a) z).hom ▷ φ.sentence (closedStandard hs)) =
        mapValue H s hs' ≫ φ.paragraph (joinPara a b hs)) ∧
    ∃ (s : (standardSurface φ₀ (a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface φ₀ (a :: b :: hs)).carrier)
        (hs' : (standardSurface φ₀ (a :: b :: hs)).orientation.Preserves
          (standardSurface φ₀ (a :: b :: hs)).orientation s),
      ((ρ (b + a) z).hom ▷ φ.sentence (closedStandard hs)) ≫ φ.paragraph (splitPara a b hs) =
        φ.paragraph (splitPara a b hs) ≫ mapValue H s hs'}
  one_mem' hs := by
    have h := mapValue_surfaceDiffeo_refl H (a :: b :: hs)
    have e : (ρ (b + a) 1).hom ▷ φ.sentence (closedStandard hs) = 𝟙 _ := by
      rw [map_one]
      exact id_whiskerRight _ _
    exact ⟨⟨_, _, (congrArg (CategoryStruct.comp _) e).trans ((Category.comp_id _).trans
        ((Category.id_comp _).symm.trans (congrArg (CategoryStruct.comp · _) h.symm)))⟩,
      _, _, (congrArg (CategoryStruct.comp · _) e).trans ((Category.id_comp _).trans
        ((Category.comp_id _).symm.trans (congrArg (CategoryStruct.comp _) h.symm)))⟩
  mul_mem' {z z'} hz hz' hs := by
    obtain ⟨⟨s, h₁, e⟩, s₂, h₂, e₂⟩ := hz hs
    obtain ⟨⟨t, k₁, f⟩, t₂, k₂, f₂⟩ := hz' hs
    have e' : (ρ (b + a) (z * z')).hom ▷ φ.sentence (closedStandard hs) =
        ((ρ (b + a) z').hom ▷ φ.sentence (closedStandard hs)) ≫
          ((ρ (b + a) z).hom ▷ φ.sentence (closedStandard hs)) := by
      rw [map_mul, ← comp_whiskerRight]
      rfl
    refine ⟨⟨t.trans s, preserves_trans k₁ h₁, ?_⟩, t₂.trans s₂, preserves_trans k₂ h₂, ?_⟩
    · refine (congrArg (CategoryStruct.comp _) e').trans ?_
      refine Eq.trans ?_ (congrArg (CategoryStruct.comp · _) (mapValue_comp_eq H t k₁ s h₁ _
        (preserves_trans k₁ h₁) fun _ => rfl))
      exact (((Category.assoc _ _ _).symm.trans (congrArg (CategoryStruct.comp · _) f)).trans
        (Category.assoc _ _ _)).trans
          ((congrArg (CategoryStruct.comp _) e).trans (Category.assoc _ _ _).symm)
    · refine (congrArg (CategoryStruct.comp · _) e').trans ?_
      refine Eq.trans ?_ (congrArg (CategoryStruct.comp _) (mapValue_comp_eq H t₂ k₂ s₂ h₂ _
        (preserves_trans k₂ h₂) fun _ => rfl))
      exact (((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _) e₂)).trans
        (Category.assoc _ _ _).symm).trans
          ((congrArg (CategoryStruct.comp · _) f₂).trans (Category.assoc _ _ _))
  inv_mem' {z} hz hs := by
    obtain ⟨⟨s, h₁, e⟩, s₂, h₂, e₂⟩ := hz hs
    have e' : ((ρ (b + a) z).hom ▷ φ.sentence (closedStandard hs)) ≫
        ((ρ (b + a) z⁻¹).hom ▷ φ.sentence (closedStandard hs)) = 𝟙 _ := by
      rw [map_inv, ← comp_whiskerRight, ← id_whiskerRight]
      exact congrArg (· ▷ _) (Iso.hom_inv_id _)
    have e'' : ((ρ (b + a) z⁻¹).hom ▷ φ.sentence (closedStandard hs)) ≫
        ((ρ (b + a) z).hom ▷ φ.sentence (closedStandard hs)) = 𝟙 _ := by
      rw [map_inv, ← comp_whiskerRight, ← id_whiskerRight]
      exact congrArg (· ▷ _) (Iso.inv_hom_id _)
    have hinv : ∀ (u : (standardSurface φ₀ (a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface φ₀ (a :: b :: hs)).carrier) (hu) (hu'),
        mapValue H u hu ≫ mapValue H u.symm hu' = 𝟙 _ ∧
          mapValue H u.symm hu' ≫ mapValue H u hu = 𝟙 _ := fun u hu hu' =>
      ⟨(mapValue_comp_eq H u hu u.symm hu' _ (preserves_surfaceDiffeo
          (CollarDiffeo.refl (closedValue φ₀ (a :: b :: hs)))) fun z => by
            simp [surfaceDiffeo]).trans (mapValue_surfaceDiffeo_refl H _),
        (mapValue_comp_eq H u.symm hu' u hu _ (preserves_surfaceDiffeo
          (CollarDiffeo.refl (closedValue φ₀ (a :: b :: hs)))) fun z => by
            simp [surfaceDiffeo]).trans (mapValue_surfaceDiffeo_refl H _)⟩
    refine ⟨⟨s.symm, preserves_symm s h₁, ?_⟩, s₂.symm, preserves_symm s₂ h₂, ?_⟩
    · exact intertwine_inverse (hinv s h₁ (preserves_symm s h₁)).2 e' e
    · exact (intertwine_inverse e'' (hinv s₂ h₂ (preserves_symm s₂ h₂)).1 e₂.symm).symm

include H in
/-- Values which come out as values of isomorphisms of the two summands are in the group. -/
theorem mem_neckPassing_of_squares {a b : ℕ} {z : componentMod φ₀ (b + a)}
    (h : ∀ hs : List ℕ, ∃ y₁ y₂,
      ((φ.sentence (closedComponentSentence a) ◁
            ((ρ b (QuotientGroup.mk (toMember y₂))).hom ▷ φ.sentence (closedStandard hs))) ≫
          ((ρ a (QuotientGroup.mk (toMember y₁))).hom ▷
            (φ.sentence (closedComponentSentence b) ≫ φ.sentence (closedStandard hs)))) ≫
          φ.paragraph (joinPara a b hs) =
        φ.paragraph (joinPara a b hs) ≫ ((ρ _ z).hom ▷ φ.sentence (closedStandard hs)) ∧
      ((ρ _ z).hom ▷ φ.sentence (closedStandard hs)) ≫ φ.paragraph (splitPara a b hs) =
        φ.paragraph (splitPara a b hs) ≫
          ((φ.sentence (closedComponentSentence a) ◁
            ((ρ b (QuotientGroup.mk (toMember y₂))).hom ▷ φ.sentence (closedStandard hs))) ≫
          ((ρ a (QuotientGroup.mk (toMember y₁))).hom ▷
            (φ.sentence (closedComponentSentence b) ≫ φ.sentence (closedStandard hs))))) :
    z ∈ neckPassing H a b := fun hs => by
  obtain ⟨y₁, y₂, hj, hsp⟩ := h hs
  let r := glueDiffeo y₂ (CollarDiffeo.refl (closedValue φ₀ hs))
  have hr := ((mapValue_glue H (A := hs) (B := hs) y₂ _ (collarDiffeo_surfaceDiffeo r)).trans
    (congrArg _ (congrArg _ (mapValue_surfaceDiffeo_refl H hs)))).trans
      ((congrArg _ (whiskerLeft_id _ _)).trans (Category.comp_id _))
  have hs' := ((mapValue_glue H (A := b :: hs) (B := b :: hs) y₁ r
    (collarDiffeo_surfaceDiffeo _)).trans (congrArg _ (congrArg _ hr))).trans
      (whisker_exchange _ _).symm
  exact ⟨⟨_, _, hj.symm.trans (congrArg (CategoryStruct.comp · _) hs'.symm)⟩,
    _, _, hsp.trans (congrArg (CategoryStruct.comp _) hs'.symm)⟩

include H in
/-- **The exchange of two equal rows** inside a component is the value of an isomorphism which
passes the joins and the splits, coming out as exchanges of the two summands. -/
theorem exists_mem_neckPassing_rowExchange {b : Aut (torus (dataOfModel φ))}
    (hb : b.hom = (dataOfModel φ).dehnTwistA)
    {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
    (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g)
    (hrow : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ u, HEq (ρ g u).hom
      ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        g).toHandleData.chainTwist i).hom) (a : ℕ) :
    ∃ q : CollarDiffeo (componentValue φ₀ (a + a)) (componentValue φ₀ (a + a)),
      HEq (ρ _ (QuotientGroup.mk (toMember q))).hom
          (JoinSwap.rowExchange (isAnomalyFree_dataOfModel φ).1.1 a a) ∧
        QuotientGroup.mk (toMember q) ∈ neckPassing H a a := by
  obtain ⟨u, hu⟩ := exists_heq_of_mem_closure (sentence_closedComponent_model φ (a + a))
    (ρ (a + a)) (by
      rintro _ ⟨i, hi, rfl⟩
      rcases Nat.eq_zero_or_pos (a + a) with hg | hg
      · simp [hg, Surface.humphriesIndices] at hi
      · obtain ⟨u, hu⟩ := hrow _ hg i hi
        exact ⟨u, hu.symm⟩)
    (componentTwists_le _ _ middle hb (hT (a + a))
      (surfaceHom_towerSwap_mem (isAnomalyFree_dataOfModel φ).1.1 (isAnomalyFree_dataOfModel φ)
        (hexagonLaw'_dataOfModel φ) hb a a))
  have e : (surfaceHom (dataOfModel φ) (a + a)
      (towerSwap (isAnomalyFree_dataOfModel φ).1.1 a a)).hom =
      JoinSwap.rowExchange (isAnomalyFree_dataOfModel φ).1.1 a a := by
    show (beforeHom _ _ (afterHom _ _ (towerSwap _ a a))).hom = _
    rw [beforeHom_hom, afterHom_hom]
    simp [towerSwap, JoinSwap.rowExchange]
  replace hu : HEq (ρ (a + a) u).hom
      (JoinSwap.rowExchange (isAnomalyFree_dataOfModel φ).1.1 a a) := hu.symm.trans (heq_of_eq e)
  obtain ⟨q, rfl⟩ : ∃ q, QuotientGroup.mk (toMember q) = u :=
    let ⟨f, hf⟩ := QuotientGroup.mk_surjective u
    ⟨ofMember f, by rw [toMember_ofMember, hf]⟩
  refine ⟨q, hu, fun hs => ?_⟩
  obtain ⟨s, hs₁, t, ht, -, htv, hj, hsp⟩ := exists_mapValue_exchange H hb hT hrow a a hs
  have key : ∀ {X X' C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {y : X ⟶ X} {y' : X' ⟶ X'}, X = X' → C = C' → HEq y y' → HEq (y ▷ C) (y' ▷ C') := by
    rintro _ _ _ _ _ _ rfl rfl h
    rw [eq_of_heq h]
  have et := eq_of_heq (htv.trans (key (sentence_closedComponent_model φ (a + a))
    (sentence_closedStandard_model φ hs).symm hu.symm))
  exact ⟨⟨s, hs₁, (congrArg (CategoryStruct.comp _) et.symm).trans hj⟩,
    s, hs₁, (congrArg (CategoryStruct.comp · _) et.symm).trans hsp.symm⟩

end General

section Built

variable {I : BuildInput} (hI : I.IsCircleInput)
  {b₁ : Aut (torus (dataOfModel φ))}
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b₁ middle
    g).toHandleData.IsClosedHandleTwists g)
  {ι : I.mul.carrier → ℂ}
  (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι)
  (V : ∀ g, ℕ → Set (componentValue (builtModel hI.isAnomalyFree_data) g).carrier)
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ)
  (hjunction : ∀ g, 1 ≤ g → IsJunctionCurves ι g (V g))
  (hcurves : ∀ g, 1 ≤ g → IsHandleCurves g (componentMeridian (I := I) (collarWidth / 2) g)
    (componentLongitude (I := I) ι g) (V g))
  (htwist : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
    Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
        (componentLongitude (I := I) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹))
  (hval : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∀ q,
    Surface.IsDehnTwist (componentValue (builtModel hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
        (componentLongitude (I := I) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹) →
    HEq (ρ g (QuotientGroup.mk (toMember q))).hom
      ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b₁ middle
        g).toHandleData.chainTwist i).hom)

include hT hι hjunction hcurves htwist hval in
/-- **The stabiliser of the neck passes the joins and the splits.**  For summands of the same
positive genus one isomorphism is needed which passes them, keeps the neck up to homotopy and
reversal and is not isotopic to one which keeps both sides. -/
theorem mem_neckPassing_of_sameCircle {a b : ℕ}
    (γ : C(Circle, (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier))
    (x : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
      (componentValue (builtModel hI.isAnomalyFree_data) (b + a)))
    (hγ : Topology.IsEmbedding γ) (hγr : range γ = componentNeck I a b)
    (hx : SameCircle ((x.toDiffeomorph.toHomeomorph :
      C((componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier,
        (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier)).comp γ) γ)
    (hswap : 1 ≤ a → a = b → ∃ q : CollarDiffeo
        (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
        (componentValue (builtModel hI.isAnomalyFree_data) (b + a)),
      QuotientGroup.mk (toMember q) ∈ neckPassing H a b ∧
        SameCircle ((q.toDiffeomorph.toHomeomorph :
          C((componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier,
            (componentValue (builtModel hI.isAnomalyFree_data) (b + a)).carrier)).comp γ) γ ∧
        ∀ h : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
            (componentValue (builtModel hI.isAnomalyFree_data) (b + a)),
          (QuotientGroup.mk (toMember h) :
              componentMod (builtModel hI.isAnomalyFree_data) (b + a)) =
            QuotientGroup.mk (toMember q) →
          h '' componentNeck I a b = componentNeck I a b →
          ∀ F G, Separating.IsCut (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
              (componentNeck I a b) F G →
            (∀ j : Fin (b + a), a ≤ j → range (componentHandle I _ j) ⊆ F) →
            (∀ j : Fin (b + a), (j : ℕ) < a → range (componentHandle I _ j) ⊆ G) →
            (h '' Fᶜ ∩ Gᶜ).Nonempty) :
    QuotientGroup.mk (toMember x) ∈ neckPassing H a b := by
  choose σ hσ' using fun g => exists_action_congr (sentence_closedComponent_model φ g) (ρ g)
  have hσ : ∀ g z, HEq (σ g z).hom (ρ g z).hom := fun g z => (hσ' g z).1
  by_cases h0 : a = 0 ∨ b = 0
  · exact mem_neckPassing_of_squares H fun hs =>
      exists_passing_join_of_zero hI hT V ρ hcurves htwist hval h0 _ hs
  · obtain ⟨a, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 (value_mem_of_sameCircle hI H.le H.surjective hT hι V
      ρ H.isLift hjunction hcurves htwist hval σ hσ
      ((neckPassing H (a + 1) (b + 1)).map (σ _)) (by
        rintro _ ⟨hz, z, rfl⟩
        exact Subgroup.mem_map_of_mem _
          (mem_neckPassing_of_squares H fun hs => exists_squares_of_mem ρ σ hσ hz hs))
      x γ hγ hγr (fun e => by
        obtain ⟨q, hq, hqγ, hside⟩ := hswap (Nat.le_add_left 1 a) (congrArg (· + 1) e)
        exact ⟨q, Subgroup.mem_map_of_mem _ hq, hqγ, fun h hh hhγ F G hc hF hG =>
          hside h hh hhγ F G hc (fun j hj => hF j hj) fun j hj => hG j (Nat.le_of_lt_succ hj)⟩) hx)
    intro hs
    have e : ρ _ (QuotientGroup.mk (toMember x)) = ρ _ y :=
      Iso.ext (eq_of_heq ((hσ _ _).symm.trans ((heq_of_eq (congrArg Iso.hom hyx.symm)).trans
        (hσ _ _))))
    have := hy hs
    rwa [← e] at this

end Built

end BordismPresentation.StandardPiece
