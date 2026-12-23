/-
The stabiliser of the neck passes the cells which join two components and split one.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.NeckTwist
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Values
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.GenusStabiliser
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.SameCircleIsotopic
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.NeckSides
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardJoinPassing

/-!
# The stabiliser of the neck of a component

Let the mapping class groups of the standard components act with the twists along the rows of
tori for values on the twists about the curves of the handles, lifting the mapping cylinders.
The twists about the curves on the two sides of a neck and about the neck have values which pass
the cells that join the two sides and split them.  So does the value of every isomorphism which
keeps the neck up to homotopy and reversal when the sides have different genus; for equal genus
one value of an exchange of the sides is needed besides.  When one side has no handle the value
of every isomorphism passes.

## Main results

* `BordismPresentation.mem_range_row`: the twists along a row are values of the action.
* `BordismPresentation.value_mem_of_sameCircle`: the stabiliser of the neck.
* `BordismPresentation.value_mem_joinPassing_of_zero`: a side without handles.
* `BordismPresentation.exists_squares_of_mem`: what passes gives squares of paragraphs.
* `BordismPresentation.exists_passing_join_of_zero`: the passage, next to any standard surface.
-/

universe w v u₁

open CategoryTheory Bicategory BordismB
open CategoryTheory.Bicategory.RibbonGen₁ (A one)
open Lyubashenko.MappingClass

noncomputable section

namespace BordismPresentation

open MappingClass StandardHandle Generation
open BordismPresentation.Model
open BordismPresentation.Surgery (SameCircle)
open StandardAction (componentMod)
open StandardPiece (componentValue componentNeck)
open TwoBordism (Class)

/-- Squares next to a 1-cell for two 1-cells in succession, carried along equalities. -/
theorem whiskered_join_squares {B : Type*} [Bicategory B] {a : B} {X X' Y Y' Z Z' C C' : a ⟶ a}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hC : C = C') {e : X ≫ Y ⟶ Z}
    {p : X' ≫ Y' ≫ C' ⟶ Z' ≫ C'} (hp : HEq p ((α_ X Y C).inv ≫ e ▷ C)) {e' : Z ⟶ X ≫ Y}
    {p' : Z' ≫ C' ⟶ X' ≫ Y' ≫ C'} (hp' : HEq p' (e' ▷ C ≫ (α_ X Y C).hom))
    {x : Aut X} {x' : Aut X'} (hx : HEq x.hom x'.hom) {y : Aut Y} {y' : Aut Y'}
    (hy : HEq y.hom y'.hom) {z : Aut Z} {z' : Aut Z'} (hz : HEq z.hom z'.hom)
    (h : (afterHom X Y x * beforeHom X Y y).hom ≫ e = e ≫ z.hom)
    (h' : z.hom ≫ e' = e' ≫ (afterHom X Y x * beforeHom X Y y).hom) :
    (X' ◁ (y'.hom ▷ C') ≫ x'.hom ▷ (Y' ≫ C')) ≫ p = p ≫ z'.hom ▷ C' ∧
      z'.hom ▷ C' ≫ p' = p' ≫ X' ◁ (y'.hom ▷ C') ≫ x'.hom ▷ (Y' ≫ C') := by
  subst hX hY hZ hC
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hp'
  obtain rfl : x = x' := Iso.ext (eq_of_heq hx)
  obtain rfl : y = y' := Iso.ext (eq_of_heq hy)
  obtain rfl : z = z' := Iso.ext (eq_of_heq hz)
  have key : (X ◁ (y.hom ▷ C) ≫ x.hom ▷ (Y ≫ C)) ≫ (α_ X Y C).inv =
      (α_ X Y C).inv ≫ (afterHom X Y x * beforeHom X Y y).hom ▷ C := by
    rw [aut_mul_hom, afterHom_hom, beforeHom_hom]
    simp
  have key' : (afterHom X Y x * beforeHom X Y y).hom ▷ C ≫ (α_ X Y C).hom =
      (α_ X Y C).hom ≫ X ◁ (y.hom ▷ C) ≫ x.hom ▷ (Y ≫ C) := by
    rw [aut_mul_hom, afterHom_hom, beforeHom_hom]
    simp
  constructor
  · rw [← Category.assoc, key, Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight,
      Category.assoc]
  · rw [← Category.assoc, ← comp_whiskerRight, h', comp_whiskerRight, Category.assoc,
      Category.assoc]
    exact congrArg (e' ▷ C ≫ ·) key'

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {I : BuildInput}

/-- **The twists along the row are values**: a group with the twists of Humphries' labels has the
twists of every torus, tube and neck of the row. -/
theorem mem_range_row {b : Aut (torus (dataOfModel φ))}
    {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
    {g : ℕ} (hT : (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g)
    {R : Subgroup (Aut (surface (dataOfModel φ) g))}
    (hR : ∀ i ∈ Surface.humphriesIndices g, (torusRow (dataOfModel φ)
      (isAnomalyFree_dataOfModel φ).1.1 b middle g).toHandleData.chainTwist i ∈ R)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ g) :
    surfaceHom (dataOfModel φ) g (torusAt (dataOfModel φ) g k b) ∈ R ∧
      surfaceHom (dataOfModel φ) g
          (torusAt (dataOfModel φ) g k (leftTube (dataOfModel φ))) ∈ R ∧
      surfaceHom (dataOfModel φ) g
          (torusAt (dataOfModel φ) g k (rightTube (dataOfModel φ))) ∈ R ∧
      surfaceHom (dataOfModel φ) g (neckAt (dataOfModel φ) g k (dataOfModel φ).twist) ∈ R ∧
      (k < g → surfaceHom (dataOfModel φ) g (joinAt (dataOfModel φ) g k
        (joinTube (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1)) ∈ R) := by
  have hall : ∀ i ≤ 2 * g, (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.chainTwist i ∈ R := fun i hi => by
    by_cases h : i ∈ Surface.humphriesIndices g
    · exact hR i h
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ g = 1 := by
        unfold Surface.humphriesIndices at h
        split at h <;> simp at h <;> omega
      show surfaceHom (dataOfModel φ) 1
        (torusAt (dataOfModel φ) 1 2 (leftTube (dataOfModel φ))) ∈ R
      rw [show torusAt (dataOfModel φ) 1 2 (leftTube (dataOfModel φ)) = 1 by
        simp only [torusAt]
        exact map_one (beforeHom (torus (dataOfModel φ)) (tower (dataOfModel φ) 0)), map_one]
      exact one_mem R
  obtain ⟨hb, he, hd, hz⟩ := mem_of_chainTwist_mem hT.toIsHandleTwists hall hk hk'
  refine ⟨hb, he, hd, hz, fun hlt => ?_⟩
  have := hall (2 * k + 1) (by omega)
  rwa [HandleData.chainTwist_odd hk] at this

/-- **A twist with a value in a subgroup**: a Dehn twist which is the value of a paragraph whose
value in the model is in the image of the action has its value there. -/
theorem exists_twist_value_mem {hA : I.data.IsAnomalyFree} {g : ℕ}
    (hle : ∀ p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedComponentSentence g) (closedComponentSentence g),
      φ.paragraph p = φ.paragraph p' →
        (modelOfData.{1, 1, 1, 0} I.data hA).paragraph p =
          (modelOfData.{1, 1, 1, 0} I.data hA).paragraph p')
    (hsurj : Function.Surjective fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedComponentSentence g) (closedComponentSentence g) => φ.paragraph p)
    (hS : Surface.IsOfType (componentValue (modelOfData.{1, 1, 1, 0} I.data hA) g).carrier
      g 0 0)
    {ρ : componentMod (modelOfData.{1, 1, 1, 0} I.data hA) g →*
      Aut (φ.sentence (closedComponentSentence g))}
    (hρ : ∀ q, IsLift (modelOfData.{1, 1, 1, 0} I.data hA) φ
      (ρ (QuotientGroup.mk (toMember q))) q)
    {σ : componentMod (modelOfData.{1, 1, 1, 0} I.data hA) g →*
      Aut (surface (dataOfModel φ) g)}
    (hσ : ∀ z, HEq (σ z).hom (ρ z).hom)
    {K : Subgroup (Aut (surface (dataOfModel φ) g))} {z : Aut (surface (dataOfModel φ) g)}
    (hzK : z ∈ K) (hzσ : z ∈ σ.range)
    {P : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedComponentSentence g)
      (closedComponentSentence g)}
    (hv : HEq (dataValue (dataOfModel φ) P) z.hom)
    {c : Set (componentValue (modelOfData.{1, 1, 1, 0} I.data hA) g).carrier} {q}
    (hq : (modelOfData.{1, 1, 1, 0} I.data hA).paragraph P = Class.ofDiffeo q)
    (hqt : Surface.IsDehnTwist (componentValue (modelOfData.{1, 1, 1, 0} I.data hA) g).orientation
      ∅ c (QuotientGroup.mk (toMember (if Action.twistSign then q else q.symm)))) :
    ∃ τ, Surface.IsDehnTwist (componentValue (modelOfData.{1, 1, 1, 0} I.data hA) g).orientation
      ∅ c τ ∧ σ τ ∈ K := by
  have : IsEmpty ((modelOfData.{1, 1, 1, 0} I.data hA).word .unit).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  obtain ⟨z₀, rfl⟩ := hzσ
  have hu : φ.paragraph P = (ρ z₀).hom :=
    eq_of_heq ((paragraph_heq_dataValue φ P).trans (hv.trans (hσ z₀)))
  have h := eq_of_isLift_of_mem_range hle hsurj hS hρ ⟨z₀, rfl⟩ (q := q)
    (isLift_of_paragraph hle hu hq)
  have h' : σ (QuotientGroup.mk (toMember q)) = σ z₀ :=
    Iso.ext (eq_of_heq ((hσ _).trans ((heq_of_eq (congrArg Iso.hom h)).trans (hσ z₀).symm)))
  refine ⟨_, hqt, ?_⟩
  rw [mk_toMember_ite]
  cases Action.twistSign
  · simpa [h'] using hzK
  · simpa [h'] using hzK

section Surface

open scoped Manifold ContDiff

variable {M M' : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty M'.carrier]
  {S : BordismB M M'}

/-- An isomorphism of a surface, read on its copy over the plane. -/
theorem homeoClass_mk_toMember (x : CollarDiffeo S S) :
    homeoClass S (QuotientGroup.mk (toMember x)) = Surface.toHomeoMod (toSurface S).orientation
      (QuotientGroup.mk (Surface.diffeoGroupCongr (surfaceEquiv S) (preserves_surfaceEquiv S)
        (toMember x))) := by
  rw [homeoClass, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Surface.modCongr_mk]

/-- Images under the copy over the plane. -/
theorem diffeoGroupCongr_image (x : CollarDiffeo S S) (s : Set S.carrier) :
    ((Surface.diffeoGroupCongr (surfaceEquiv S) (preserves_surfaceEquiv S) (toMember x) :
        (toSurface S).carrier ≃ₜ (toSurface S).carrier)) '' (surfaceEquiv S '' s) =
      surfaceEquiv S '' (x '' s) := by
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun y _ =>
    congrArg (fun y => surfaceEquiv S (x y)) ((surfaceEquiv S).symm_apply_apply y)

/-- An isomorphism which keeps a circle up to homotopy and reversal fixes the class of its
image. -/
theorem homeoClass_smul_of_sameCircle (x : CollarDiffeo S S) {γ : C(Circle, S.carrier)}
    (hγ : Topology.IsEmbedding γ) {c : Set S.carrier} (hc : Set.range γ = c)
    (hx : SameCircle ((x.toDiffeomorph.toHomeomorph : C(_, _)).comp γ) γ)
    (hcurve : Surface.IsSimpleClosedCurve (surfaceEquiv S '' c)) :
    homeoClass S (QuotientGroup.mk (toMember x)) • Surface.CurveClass.mk _ hcurve =
      Surface.CurveClass.mk _ hcurve := by
  let Φ := surfaceEquiv S
  let f := Surface.diffeoGroupCongr Φ (preserves_surfaceEquiv S) (toMember x)
  let γX : C(Circle, (toSurface S).carrier) := (⟨Φ, Φ.continuous⟩ : C(_, _)).comp γ
  have hγX : Topology.IsEmbedding γX := Φ.toHomeomorph.isEmbedding.comp hγ
  have hfγ : ((f : (toSurface S).carrier ≃ₜ (toSurface S).carrier) :
      C((toSurface S).carrier, (toSurface S).carrier)).comp γX =
        (⟨Φ, Φ.continuous⟩ : C(_, _)).comp
          ((x.toDiffeomorph.toHomeomorph : C(_, _)).comp γ) :=
    ContinuousMap.ext fun z => congrArg (fun y => Φ (x y)) (Φ.symm_apply_apply (γ z))
  have hfX : SameCircle (((f : (toSurface S).carrier ≃ₜ (toSurface S).carrier) :
      C((toSurface S).carrier, (toSurface S).carrier)).comp γX) γX := by
    rw [hfγ]
    exact hx.map _
  have h := Surgery.isotopic_of_sameCircle
    ((f : (toSurface S).carrier ≃ₜ (toSurface S).carrier).isEmbedding.comp hγX) hγX hfX
  rw [homeoClass_mk_toMember, Surface.toHomeoMod_mk, Surface.CurveClass.mk_smul_mk,
    Surface.CurveClass.mk_eq_mk_iff]
  have hr : Set.range γX = Φ '' c := hc ▸ Set.range_comp Φ γ
  have hfr : Set.range (((f : (toSurface S).carrier ≃ₜ (toSurface S).carrier) :
      C((toSurface S).carrier, (toSurface S).carrier)).comp γX) =
      (f : (toSurface S).carrier ≃ₜ (toSurface S).carrier) '' (Φ '' c) :=
    (Set.range_comp _ γX).trans (congrArg _ hr)
  rw [hfr, hr] at h
  exact h

end Surface

section Stabiliser

open scoped Manifold ContDiff

variable (hI : I.IsCircleInput)
  (hle : ∀ {f g : BinarySentence RibbonGen₁.{0} .unit .unit}
    (p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g),
    φ.paragraph p = φ.paragraph p' →
      (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p =
        (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p')
  (hsurj : ∀ k : BinarySentence RibbonGen₁.{0} .unit .unit, Function.Surjective
    fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p)
  {b : Aut (torus (dataOfModel φ))}
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
    g).toHandleData.IsClosedHandleTwists g)
  {ι : I.mul.carrier → ℂ} (hι : IsStandardPants I.mul ι)
  (V : ∀ g, ℕ → Set (componentValue
    (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) g).carrier)
  (ρ : ∀ g, componentMod (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g)))
  (hlift : ∀ g q, IsLift (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) φ
    (ρ g (QuotientGroup.mk (toMember q))) q)
  (hjunction : ∀ g, 1 ≤ g → IsJunctionCurves ι g (V g))
  (hcurves : ∀ g, 1 ≤ g → IsHandleCurves g (componentMeridian (I := I) (collarWidth / 2) g)
    (componentLongitude (I := I) ι g) (V g))
  (htwist : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
    Surface.IsDehnTwist (componentValue (modelOfData.{1, 1, 1, 0} I.data
        hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
        (componentLongitude (I := I) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹))
  (hval : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∀ q,
    Surface.IsDehnTwist (componentValue (modelOfData.{1, 1, 1, 0} I.data
        hI.isAnomalyFree_data) g).orientation ∅
      (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
        (componentLongitude (I := I) ι g) (V g) i)
      (if Action.twistSign then QuotientGroup.mk (toMember q)
        else (QuotientGroup.mk (toMember q))⁻¹) →
    HEq (ρ g (QuotientGroup.mk (toMember q))).hom
      ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        g).toHandleData.chainTwist i).hom)
  (σ : ∀ g, componentMod (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) g →*
    Aut (surface (dataOfModel φ) g))
  (hσ : ∀ g z, HEq (σ g z).hom (ρ g z).hom)

include htwist hval hσ in
/-- The twists of Humphries' labels are values. -/
theorem chainTwist_mem_range {g : ℕ} (hg : 1 ≤ g) {i : ℕ}
    (hi : i ∈ Surface.humphriesIndices g) :
    (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.chainTwist i ∈ (σ g).range := by
  obtain ⟨q, hq⟩ := htwist g hg i hi
  exact ⟨_, Iso.ext (eq_of_heq ((hσ g _).trans (hval g hg i hi q hq)))⟩

include hle hsurj hT hι hlift hjunction hcurves htwist hval hσ in
/-- **The stabiliser of the neck.**  A subgroup with every value which passes the join and the
split of `a + 1` and `b + 1` handles and, if the two are equal, with the value of one exchange of
the sides has the value of every isomorphism which keeps the neck up to homotopy and reversal.  The
exchange need only keep the neck up to homotopy and reversal, as long as no isotopic map keeping
it as a set keeps both sides. -/
theorem value_mem_of_sameCircle {a b' : ℕ}
    (K : Subgroup (Aut (surface (dataOfModel φ) (b' + 1 + (a + 1)))))
    (hK : joinPassing (dataOfModel φ) (a + 1) (b' + 1) (σ (a + 1)).range (σ (b' + 1)).range ⊓
      (σ (b' + 1 + (a + 1))).range ≤ K)
    (x : CollarDiffeo
      (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) (b' + 1 + (a + 1)))
      (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) (b' + 1 + (a + 1))))
    (γ : C(Circle, (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
      (b' + 1 + (a + 1))).carrier))
    (hγ : Topology.IsEmbedding γ) (hγr : Set.range γ = componentNeck I (a + 1) (b' + 1))
    (hswap : a = b' → ∃ q : CollarDiffeo
        (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) (b' + 1 + (a + 1)))
        (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) (b' + 1 + (a + 1))),
      σ _ (QuotientGroup.mk (toMember q)) ∈ K ∧
        SameCircle ((q.toDiffeomorph.toHomeomorph : C(_, _)).comp γ) γ ∧
        ∀ h : CollarDiffeo
            (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
              (b' + 1 + (a + 1)))
            (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
              (b' + 1 + (a + 1))),
          (QuotientGroup.mk (toMember h) :
              componentMod (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
                (b' + 1 + (a + 1))) = QuotientGroup.mk (toMember q) →
          h '' componentNeck I (a + 1) (b' + 1) = componentNeck I (a + 1) (b' + 1) →
          ∀ F G, Separating.IsCut
              (componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
                (b' + 1 + (a + 1))) (componentNeck I (a + 1) (b' + 1)) F G →
            (∀ j : Fin (b' + 1 + (a + 1)), a < j → Set.range (componentHandle I _ j) ⊆ F) →
            (∀ j : Fin (b' + 1 + (a + 1)), (j : ℕ) ≤ a → Set.range (componentHandle I _ j) ⊆ G) →
            (h '' Fᶜ ∩ Gᶜ).Nonempty)
    (hx : SameCircle ((x.toDiffeomorph.toHomeomorph : C(_, _)).comp γ) γ) :
    σ _ (QuotientGroup.mk (toMember x)) ∈ K := by
  have : IsEmpty ((modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).word .unit).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  have hg : 1 ≤ b' + 1 + (a + 1) := by omega
  have hS : Surface.IsOfType (componentValue (modelOfData.{1, 1, 1, 0} I.data
      hI.isAnomalyFree_data) (b' + 1 + (a + 1))).carrier (b' + 1 + (a + 1)) 0 0 :=
    isOfType_closedComponentValue hI _
  let S := componentValue (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
    (b' + 1 + (a + 1))
  -- the twists along the rows of the sides and of the whole
  have hrow := fun g (hg : 1 ≤ g) k (hk : 1 ≤ k) (hk' : k ≤ g) => mem_range_row (hT g hg)
    (fun i hi => chainTwist_mem_range hI V ρ htwist hval σ hσ hg hi) hk hk'
  have hA := hrow (a + 1) (Nat.le_add_left 1 a)
  have hB := hrow (b' + 1) (Nat.le_add_left 1 b')
  have hG := hrow _ hg
  have step := fun {z} hzK hzσ {P} hv {c q} hq hqt => exists_twist_value_mem
    (fun p p' => hle p p') (hsurj _) hS (hlift _) (hσ _) (K := K) (z := z) hzK hzσ (P := P) hv
    (c := c) (q := q) hq hqt
  have hM : ∀ i : Fin (b' + 1 + (a + 1)), ∃ τ, Surface.IsDehnTwist S.orientation ∅
      (componentHandle I _ i '' handleMeridian I.mul (collarWidth / 2)) τ ∧ σ _ τ ∈ K := fun i => by
    obtain ⟨q, hq, hqt⟩ := Action.exists_isDehnTwist_leftTubePara hI i.2
    rw [Separating.componentMeridian_eq] at hqt
    exact step (hK ⟨torusAt_mem_joinPassing (leftTube (dataOfModel φ))
        (fun k hk hk' => (hA k hk hk').2.1) (fun k hk hk' => (hB k hk hk').2.1)
        (Nat.le_add_left 1 i) i.2, (hG _ (Nat.le_add_left 1 i) i.2).2.1⟩)
      (hG _ (Nat.le_add_left 1 i) i.2).2.1
      (dataValue_surfacePara_heq _
        (dataValue_torusAtPara_heq _ (dataValue_tubes (dataOfModel φ)).1 _ _)) hq hqt
  have hR : ∀ i : Fin (b' + 1 + (a + 1)), ∃ τ, Surface.IsDehnTwist S.orientation ∅
      (componentHandle I _ i '' Separating.rightLevel I.mul (collarWidth / 2)) τ ∧
        σ _ τ ∈ K := fun i => by
    obtain ⟨q, hq, hqt⟩ := Action.exists_isDehnTwist_rightTubePara hI i.2
    exact step (hK ⟨torusAt_mem_joinPassing (rightTube (dataOfModel φ))
        (fun k hk hk' => (hA k hk hk').2.2.1) (fun k hk hk' => (hB k hk hk').2.2.1)
        (Nat.le_add_left 1 i) i.2, (hG _ (Nat.le_add_left 1 i) i.2).2.2.1⟩)
      (hG _ (Nat.le_add_left 1 i) i.2).2.2.1
      (dataValue_surfacePara_heq _
        (dataValue_torusAtPara_heq _ (dataValue_tubes (dataOfModel φ)).2 _ _)) hq hqt
  have hN : ∃ τ, Surface.IsDehnTwist S.orientation ∅ (componentNeck I (a + 1) (b' + 1)) τ ∧
      σ _ τ ∈ K := by
    obtain ⟨q, hq, hqt⟩ := Action.exists_isDehnTwist_neckPara hI a b'
    exact step (hK ⟨neck_mem_joinPassing (dataOfModel φ).twist
        (hA _ (Nat.le_add_left 1 a) le_rfl).2.2.2.1,
          (hG _ (Nat.le_add_left 1 a) (by omega)).2.2.2.1⟩)
      (hG _ (Nat.le_add_left 1 a) (by omega)).2.2.2.1
      (dataValue_neckAtPara_heq _ (by omega)) hq hqt
  have chain : ∀ n ∈ Surface.humphriesIndices (b' + 1 + (a + 1)),
      (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
        (b' + 1 + (a + 1))).toHandleData.chainTwist n ∈
          joinPassing (dataOfModel φ) (a + 1) (b' + 1) (σ (a + 1)).range (σ (b' + 1)).range →
      ∃ τ, Surface.IsDehnTwist S.orientation ∅ (humphriesChain
        (componentMeridian (I := I) (collarWidth / 2) (b' + 1 + (a + 1)))
        (componentLongitude (I := I) ι _) (V _) n) τ ∧ σ _ τ ∈ K := fun n hn hnK => by
    obtain ⟨q, hq⟩ := htwist _ hg n hn
    refine ⟨_, hq, ?_⟩
    replace hnK := hK ⟨hnK, chainTwist_mem_range hI V ρ htwist hval σ hσ hg hn⟩
    have e : σ _ (QuotientGroup.mk (toMember q)) = _ :=
      Iso.ext (eq_of_heq ((hσ _ _).trans (hval _ hg n hn q hq)))
    cases Action.twistSign
    · simpa [e] using hnK
    · simpa [e] using hnK
  have hidx : ∀ n, 1 ≤ n → n ≤ 2 * (b' + 1 + (a + 1)) →
      n ∈ Surface.humphriesIndices (b' + 1 + (a + 1)) := fun n _ _ => by
    unfold Surface.humphriesIndices
    split <;> simp <;> omega
  have hL : ∀ i : Fin (b' + 1 + (a + 1)), ∃ τ, Surface.IsDehnTwist S.orientation ∅
      (componentHandle I _ i '' handleLongitude I.mul ι) τ ∧ σ _ τ ∈ K := fun i => by
    obtain ⟨τ, hτ, hτK⟩ := chain (2 * i + 2) (hidx _ (by omega) (by omega)) (by
      rw [show 2 * (i : ℕ) + 2 = 2 * ((i : ℕ) + 1) from rfl,
        HandleData.chainTwist_even (Nat.le_add_left 1 _)]
      exact torusAt_mem_joinPassing b (fun k hk hk' => (hA k hk hk').1)
        (fun k hk hk' => (hB k hk hk').1) (Nat.le_add_left 1 i) i.2)
    refine ⟨τ, ?_, hτK⟩
    convert hτ using 1
    simp [humphriesChain, Separating.componentLongitude_eq]
    rfl
  have hJ : ∀ i, i + 1 < b' + 1 + (a + 1) → i ≠ a → ∃ τ, Surface.IsDehnTwist S.orientation ∅
      (V (b' + 1 + (a + 1)) i) τ ∧ σ _ τ ∈ K := fun i hi hne => by
    obtain ⟨τ, hτ, hτK⟩ := chain (2 * i + 3) (hidx _ (by omega) (by omega)) (by
      rw [show 2 * i + 3 = 2 * (i + 1) + 1 from rfl,
        HandleData.chainTwist_odd (Nat.le_add_left 1 i)]
      exact joinTube_mem_joinPassing _ (fun k hk hk' => (hA k hk hk'.le).2.2.2.2 hk')
        (fun k hk hk' => (hB k hk hk'.le).2.2.2.2 hk') (Nat.le_add_left 1 i) hi (by omega))
    refine ⟨τ, ?_, hτK⟩
    convert hτ using 1
    simp [humphriesChain, show (2 * i + 1) / 2 = i by omega, parity_simps]
  -- the component as a surface over the plane
  let Φ := surfaceEquiv S
  let K' : Subgroup (Surface.HomeoMod (toSurface S).orientation (∅ : Set (toSurface S).carrier)) :=
    (K.comap (σ _)).map (homeoClass S)
  have htransport : ∀ c, (∃ τ, Surface.IsDehnTwist S.orientation ∅ c τ ∧ σ _ τ ∈ K) →
      ∃ τ, Surface.IsDehnTwist (closedOriented hS).orientation ∅ (Φ '' c) τ ∧
        Surface.toHomeoMod (closedOriented hS).orientation τ ∈ K' := by
    rintro c ⟨τ, hτ, hτK⟩
    exact ⟨_, isDehnTwist_modCongr Φ (preserves_surfaceEquiv S) hτ,
      Subgroup.mem_map.2 ⟨τ, hτK, rfl⟩⟩
  have hcurve : Surface.IsSimpleClosedCurve (Φ '' componentNeck I (a + 1) (b' + 1)) :=
    ((Set.range_comp Φ γ).trans (congrArg _ hγr)) ▸ Nonseparating.isSimpleClosedCurve_range
      (γ := (⟨Φ, Φ.continuous⟩ : C(_, _)).comp γ) (Φ.toHomeomorph.isEmbedding.comp hγ)
  have hmem := Separating.mem_of_smul_eq_componentNeck hι (half_pos collarWidth_mem.1)
    (hjunction _ hg) (hcurves _ hg) (closedOriented hS) Φ.toHomeomorph K'
    (fun i => htransport _ (hM i)) (fun i => htransport _ (hR i)) (fun i => htransport _ (hL i))
    (fun i hi hne => htransport _ (hJ i hi hne)) (htransport _ hN)
    hcurve (fun e => by
      obtain ⟨q, hqK, hqγ, hside⟩ := hswap e
      refine ⟨_, Subgroup.mem_map.2 ⟨_, hqK, rfl⟩,
        homeoClass_smul_of_sameCircle q hγ hγr hqγ hcurve, fun h hh hhγ F G hcut hF hG => ?_⟩
      obtain ⟨q', rfl⟩ : ∃ q' : CollarDiffeo S S,
          Surface.diffeoGroupCongr Φ (preserves_surfaceEquiv S) (toMember q') = h :=
        ⟨ofMember ((Surface.diffeoGroupCongr Φ (preserves_surfaceEquiv S)).symm h),
          (Surface.diffeoGroupCongr Φ (preserves_surfaceEquiv S)).apply_symm_apply h⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, htG⟩ := hside q'
        (injective_homeoClass hS hg ((homeoClass_mk_toMember q').trans hh))
        (Φ.injective.image_injective ((diffeoGroupCongr_image q' _).symm.trans hhγ)) F G hcut hF hG
      exact ⟨_, ⟨_, Set.mem_image_of_mem Φ ht, rfl⟩, _, htG,
        (congrArg (fun y => Φ (q' y)) (Φ.symm_apply_apply t)).symm⟩)
    (k := homeoClass S (QuotientGroup.mk (toMember x)))
    (homeoClass_smul_of_sameCircle x hγ hγr hx hcurve)
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hmem
  rwa [← injective_homeoClass hS hg hyx]

include hI hT hcurves htwist hval hσ in
/-- **A side without handles.**  When one of the two sides has no handle, the value of every
isomorphism of the component passes the join and the split. -/
theorem value_mem_joinPassing_of_zero {a b' : ℕ} (h0 : a = 0 ∨ b' = 0)
    (z : componentMod (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) (b' + a)) :
    σ _ z ∈ joinPassing (dataOfModel φ) a b' (σ a).range (σ b').range := by
  rcases Nat.eq_zero_or_pos (b' + a) with h | hg
  · have hS := isOfType_closedComponentValue hI (b' + a)
    have : IsEmpty
        ((modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).word .unit).as.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
    have : Subsingleton (componentMod (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
        (b' + a)) :=
      subsingleton_mod_of_isEmpty ((congrArg (fun k => Surface.IsOfType _ k 0 0) h).mp hS)
    rw [Subsingleton.elim z 1, map_one]
    exact one_mem _
  let T := (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
    (b' + a)).toHandleData
  have hrow := fun g k (hk : 1 ≤ k) (hk' : k ≤ g) => mem_range_row (hT g (hk.trans hk'))
    (fun i hi => chainTwist_mem_range hI V ρ htwist hval σ hσ (hk.trans hk') hi) hk hk'
  have hmem : ∀ n ∈ Surface.humphriesIndices (b' + a),
      T.chainTwist n ∈ joinPassing (dataOfModel φ) a b' (σ a).range (σ b').range := fun n hn => by
    have hn' : n ≤ 2 * (b' + a) ∧ (n = 0 → 2 ≤ b' + a) := by
      unfold Surface.humphriesIndices at hn
      split at hn <;> simp at hn <;> omega
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact torusAt_mem_joinPassing _ (fun k hk hk' => (hrow a k hk hk').2.1)
        (fun k hk hk' => (hrow b' k hk hk').2.1) one_le_two (hn'.2 rfl)
    rcases HandleData.label_cases hpos with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact torusAt_mem_joinPassing _ (fun k hk hk' => (hrow a k hk hk').2.2.1)
        (fun k hk hk' => (hrow b' k hk hk').2.2.1) le_rfl hg
    · rw [HandleData.chainTwist_even hk]
      exact torusAt_mem_joinPassing _ (fun k hk hk' => (hrow a k hk hk').1)
        (fun k hk hk' => (hrow b' k hk hk').1) hk (by omega)
    · rw [HandleData.chainTwist_odd hk]
      exact joinTube_mem_joinPassing _ (fun k hk hk' => (hrow a k hk hk'.le).2.2.2.2 hk')
        (fun k hk hk' => (hrow b' k hk hk'.le).2.2.2.2 hk') hk (by omega) (by omega)
  choose q hq using htwist (b' + a) hg
  let τ : ℕ → componentMod (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) (b' + a) :=
    fun i => if h : i ∈ Surface.humphriesIndices (b' + a) then
      if Action.twistSign then QuotientGroup.mk (toMember (q i h))
        else (QuotientGroup.mk (toMember (q i h)))⁻¹ else 1
  have : IsEmpty ((modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).word .unit).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  have : ConnectedSpace (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence.{0} (b' + a))).carrier :=
    connectedSpace_closedComponentSentence hI _
  have hH : Surface.IsHumphriesSystem (b' + a) (humphriesChain
      (componentMeridian (I := I) (collarWidth / 2) (b' + a))
      (componentLongitude (I := I) ι (b' + a)) (V (b' + a))) :=
    (hcurves (b' + a) hg).isHumphriesSystem (exists_openPartialHomeomorph_complex _)
  have htop := closure_twists_eq_top_of_isEmpty (isOfType_closedComponentValue hI (b' + a)) hg
    hH (τ := τ) fun i hi => by
      rw [show τ i = _ from dif_pos hi]
      exact hq i hi
  refine (Subgroup.closure_le ((joinPassing (dataOfModel φ) a b' (σ a).range (σ b').range).comap
    (σ _))).2 ?_ (htop.symm ▸ Subgroup.mem_top z :)
  rintro _ ⟨i, hi, rfl⟩
  have e : σ _ (QuotientGroup.mk (toMember (q i hi))) = T.chainTwist i :=
    Iso.ext (eq_of_heq ((hσ _ _).trans (hval _ hg i hi (q i hi) (hq i hi))))
  rw [SetLike.mem_coe, Subgroup.mem_comap, show τ i = _ from dif_pos hi]
  cases Action.twistSign
  · simpa [e] using hmem i hi
  · simpa [e] using hmem i hi

end Stabiliser

/-- **What passes gives squares**: a value which passes the join and the split passes their
paragraphs next to any standard surface, coming out as values of isomorphisms of the sides. -/
theorem exists_squares_of_mem {hA : I.data.IsAnomalyFree}
    (ρ : ∀ g, componentMod (modelOfData.{1, 1, 1, 0} I.data hA) g →*
      Aut (φ.sentence (closedComponentSentence g)))
    (σ : ∀ g, componentMod (modelOfData.{1, 1, 1, 0} I.data hA) g →*
      Aut (surface (dataOfModel φ) g))
    (hσ : ∀ g z, HEq (σ g z).hom (ρ g z).hom) {a b' : ℕ}
    {z : componentMod (modelOfData.{1, 1, 1, 0} I.data hA) (b' + a)}
    (hz : σ _ z ∈ joinPassing (dataOfModel φ) a b' (σ a).range (σ b').range) (hs : List ℕ) :
    ∃ y₁ y₂,
      (φ.sentence (closedComponentSentence a) ◁
            ((ρ b' (QuotientGroup.mk (toMember y₂))).hom ▷ φ.sentence (closedStandard hs)) ≫
          (ρ a (QuotientGroup.mk (toMember y₁))).hom ▷
            (φ.sentence (closedComponentSentence b') ≫ φ.sentence (closedStandard hs))) ≫
          φ.paragraph (StandardPiece.joinPara a b' hs) =
        φ.paragraph (StandardPiece.joinPara a b' hs) ≫
          ((ρ _ z).hom ▷ φ.sentence (closedStandard hs)) ∧
      ((ρ _ z).hom ▷ φ.sentence (closedStandard hs)) ≫
          φ.paragraph (StandardPiece.splitPara a b' hs) =
        φ.paragraph (StandardPiece.splitPara a b' hs) ≫
          φ.sentence (closedComponentSentence a) ◁
            ((ρ b' (QuotientGroup.mk (toMember y₂))).hom ▷ φ.sentence (closedStandard hs)) ≫
          (ρ a (QuotientGroup.mk (toMember y₁))).hom ▷
            (φ.sentence (closedComponentSentence b') ≫ φ.sentence (closedStandard hs)) := by
  have : IsEmpty ((modelOfData.{1, 1, 1, 0} I.data hA).word .unit).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  obtain ⟨_, ⟨z₁, rfl⟩, _, ⟨z₂, rfl⟩, hj, hs'⟩ := hz
  obtain ⟨y₁, rfl⟩ : ∃ y, QuotientGroup.mk (toMember y) = z₁ :=
    let ⟨f, hf⟩ := QuotientGroup.mk_surjective z₁; ⟨ofMember f, by rw [toMember_ofMember, hf]⟩
  obtain ⟨y₂, rfl⟩ : ∃ y, QuotientGroup.mk (toMember y) = z₂ :=
    let ⟨f, hf⟩ := QuotientGroup.mk_surjective z₂; ⟨ofMember f, by rw [toMember_ofMember, hf]⟩
  have hC : closed (dataOfModel φ) hs = φ.sentence (closedStandard hs) := by
    induction hs with
    | nil => rfl
    | cons n hs ih =>
      show surface _ n ≫ closed _ hs = _
      rw [sentence_closedComponent_model φ n, ih]
      rfl
  obtain ⟨h₁, h₂⟩ := StandardPiece.dataValue_joinPara_heq (dataOfModel φ) a b' hs
  exact ⟨y₁, y₂, whiskered_join_squares (sentence_closedComponent_model φ _)
    (sentence_closedComponent_model φ _) (sentence_closedComponent_model φ _) hC
    ((paragraph_heq_dataValue φ _).trans h₁) ((paragraph_heq_dataValue φ _).trans h₂)
    (hσ _ _) (hσ _ _) (hσ _ _) hj hs'⟩

/-- **A component without handles joined or split off.**  When one of the two sides has no
handle, the value of every isomorphism passes the paragraphs which join and split the sides next
to any standard surface, coming out as values of isomorphisms of the sides. -/
theorem exists_passing_join_of_zero (hI : I.IsCircleInput)
    {b : Aut (torus (dataOfModel φ))}
    {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
    (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.IsClosedHandleTwists g)
    {ι : I.mul.carrier → ℂ}
    (V : ∀ g, ℕ → Set (componentValue
      (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) g).carrier)
    (ρ : ∀ g, componentMod (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) g →*
      Aut (φ.sentence (closedComponentSentence g)))
    (hcurves : ∀ g, 1 ≤ g → IsHandleCurves g (componentMeridian (I := I) (collarWidth / 2) g)
      (componentLongitude (I := I) ι g) (V g))
    (htwist : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
      Surface.IsDehnTwist (componentValue (modelOfData.{1, 1, 1, 0} I.data
          hI.isAnomalyFree_data) g).orientation ∅
        (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
          (componentLongitude (I := I) ι g) (V g) i)
        (if Action.twistSign then QuotientGroup.mk (toMember q)
          else (QuotientGroup.mk (toMember q))⁻¹))
    (hval : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∀ q,
      Surface.IsDehnTwist (componentValue (modelOfData.{1, 1, 1, 0} I.data
          hI.isAnomalyFree_data) g).orientation ∅
        (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
          (componentLongitude (I := I) ι g) (V g) i)
        (if Action.twistSign then QuotientGroup.mk (toMember q)
          else (QuotientGroup.mk (toMember q))⁻¹) →
      HEq (ρ g (QuotientGroup.mk (toMember q))).hom
        ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
          g).toHandleData.chainTwist i).hom)
    {a b' : ℕ} (h0 : a = 0 ∨ b' = 0)
    (z : componentMod (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) (b' + a))
    (hs : List ℕ) :
    ∃ y₁ y₂,
      (φ.sentence (closedComponentSentence a) ◁
            ((ρ b' (QuotientGroup.mk (toMember y₂))).hom ▷ φ.sentence (closedStandard hs)) ≫
          (ρ a (QuotientGroup.mk (toMember y₁))).hom ▷
            (φ.sentence (closedComponentSentence b') ≫ φ.sentence (closedStandard hs))) ≫
          φ.paragraph (StandardPiece.joinPara a b' hs) =
        φ.paragraph (StandardPiece.joinPara a b' hs) ≫
          ((ρ _ z).hom ▷ φ.sentence (closedStandard hs)) ∧
      ((ρ _ z).hom ▷ φ.sentence (closedStandard hs)) ≫
          φ.paragraph (StandardPiece.splitPara a b' hs) =
        φ.paragraph (StandardPiece.splitPara a b' hs) ≫
          φ.sentence (closedComponentSentence a) ◁
            ((ρ b' (QuotientGroup.mk (toMember y₂))).hom ▷ φ.sentence (closedStandard hs)) ≫
          (ρ a (QuotientGroup.mk (toMember y₁))).hom ▷
            (φ.sentence (closedComponentSentence b') ≫ φ.sentence (closedStandard hs)) := by
  choose σ hσ' using fun g => exists_action_congr (sentence_closedComponent_model φ g) (ρ g)
  have hσ : ∀ g z, HEq (σ g z).hom (ρ g z).hom := fun g z => (hσ' g z).1
  exact exists_squares_of_mem ρ σ hσ
    (value_mem_joinPassing_of_zero hI hT V ρ hcurves htwist hval σ hσ h0 z) hs

end BordismPresentation
