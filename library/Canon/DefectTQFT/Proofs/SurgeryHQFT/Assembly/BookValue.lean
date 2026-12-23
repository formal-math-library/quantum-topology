/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookFactor
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.RowLabels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Value
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingWindow
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Closed
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndSmoothing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.GraphMap

/-!
# The value of a filling from the picture of an open book

The system of a presentation, carried by a timed homeomorphism, is regular and glued, so it is
oriented and its coloured dual graph gives the value of a filling.  With the first row labelled
by the presentation, the product of the dimensions over its classes of edges is a product over
the flips and the rim times the dimensions of two colours at each component.  So if the traces
of the surgery formula of the dual graph are that factor times the coloured traces at what a slot
leaves behind (the colour of the component, the upper colour of its slit and the dual of the
lower one), the filling has the value of the presentation.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.classProduct_system_map`: the product over the
  classes.
* `DefectTQFT.SurgeryHQFT.markUnit_eq_of_bookPicture`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT

namespace SurgeryHQFT

open TetraSystem

variable {G : Type w'} [Group G] {κ : Type w''} [CommMonoid κ]

/-- **A homeomorphism fixing the boundaries of the tetrahedra keeps the product over the
classes.** -/
theorem PathDegree.classProduct_map {W : Type} [TopologicalSpace W] {B B' : Set W}
    (ρ : PathDegree W G) {T : TetraSystem W B} (hT : T.IsGlued) (e : W ≃ₜ W) (he : e '' B = B')
    (hfix : ∀ t y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) → e (T.cell t y) = T.cell t y)
    (f : G → κ) : ρ.classProduct (T.map e he) f = ρ.classProduct T f := by
  classical
  have hz : ∀ (a b : Fin 4) (q : stdSimplex ℝ (Fin 2)),
      ∃ j, (stdSimplex.map ![a, b] q : stdSimplex ℝ (Fin 4)) j = 0 := fun a b q => by
    obtain ⟨j, hj⟩ : ∃ j, ∀ i, ![a, b] i ≠ j := by revert a b; decide
    refine ⟨j, ?_⟩
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.filter_false_of_mem fun i _ => hj i, Finset.sum_empty]
  have hc : ∀ t a b, (T.map e he).edgeCentre t a b = T.edgeCentre t a b := fun t a b =>
    hfix t _ (hz a b _)
  have hd : ∀ t a b, ρ.deg ((T.map e he).edge t a b) = ρ.deg (T.edge t a b) := fun t a b =>
    ρ.deg_eq_of_apply_eq _ _ fun s => hfix t _ (hz a b _)
  have hset : (T.map e he).edgeCentres = T.edgeCentres := by
    ext p
    simp only [TetraSystem.mem_edgeCentres]
    exact exists_congr fun t => exists_congr fun a => exists_congr fun b =>
      and_congr_right fun _ => by rw [hc]
  unfold PathDegree.classProduct
  rw [hset]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨t, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hp
  rw [ρ.centreValue_eq f hT hab]
  exact (congrArg _ (hc t a b).symm).trans
    ((ρ.centreValue_eq f (hT.map e he) hab).trans (congrArg f (hd t a b)))

namespace OpenBook.Presentation

open Stages Layering

variable {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M] {n : ℕ}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} [T2Space M] (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h)

variable {B B' : Set M} (hB : B = ∅)

open scoped Classical in
/-- **The product over the classes of the carried system**, for a row labelled by the
presentation. -/
theorem classProduct_system_map (e : M ≃ₜ M) (he : e '' B = B')
    (hfix : ∀ k y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) →
      e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap k y) =
        ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap k y)
    {ρ : PathDegree M G} (hρ : P.IsRowLabelled ρ t d) (f : G → κ) :
    ρ.classProduct ((P.system hh hB).map e he) f =
      P.bookFactor hh ρ f * ∏ c, f (d c) * f 1 := by
  rw [ρ.classProduct_map (P.isGlued_system hh hB) e he hfix, P.classProduct_system hh hB ρ f,
    bookFactor, mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun c _ => ?_))
  rw [hρ.upper, hρ.lower, show ReshetikhinTuraev.Component.mk w c.out = c from Quotient.out_eq c]

end OpenBook.Presentation

open OpenBook OpenBook.Cell
open OpenBook.Stages (bookLayering bookFlips bookSchedule)

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- **The value of a filling at a presentation from the picture of its open book.**  The
hypothesis `hpicture` gives, for some straightenings of the pieces and every timed homeomorphism,
the surgery formula of the dual graph with the factor of the flips and the rim. -/
theorem markUnit_eq_of_bookPicture (S : BraidedGCrossed k G C) (hS : S.IsGModular) (D : k)
    (hD : IsNeutralRank S D) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ (Z : RTTheory k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
        pivotalIso_naturality) D)
      [Fintype (TensorCat.SimpleClass (S.grading.component 1).FullSubcategory)]
      (c : ∀ g, (S.grading.component g).FullSubcategory) (_ : ∀ g, colourDim (k := k) c g ≠ 0)
      (_ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c
        (NeutralBraiding.ofCrossed S) (fun h => h) (isModular_neutral hS) σ g hg)
      (_ : ∀ P ∈ [({0, 1} : Finset (Fin 5)), {1, 4}, {3, 4}],
        ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c
          (NeutralBraiding.ofCrossed S) (fun h => h) (isModular_neutral hS) σ P g hg)
      (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
      (h₁ : IsEmpty W.toXCobordism.xBase₁.M) [ConnectedSpace W.toXCobordism.W]
      (a : Mark x W.base₀.toXManifold) (b : Mark x W.base₁.toXManifold)
      (F : Filling W.toXCobordism a b)
      (v : Z.obj (markSurface φ c W.base₀ a) →ₗ[k] Z.obj (markSurface φ c W.base₁ b)),
      IsFillingValue φ c (NeutralBraiding.ofCrossed S) (fun h => h) Z.map F v →
    ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
      (d : ReshetikhinTuraev.Component w → G)
      (P : Presentation φ w t d (cobordismBordism W.toXCobordism).orientation
        W.toXCobordism.charMap)
      (ht : wordRow d w (slotRow w t) = slotRow w t)
      (hB : (𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier = ∅)
      (_ : ∀ ρ : PathDegree (cobordismBordism W.toXCobordism).carrier G, P.IsRowLabelled ρ t d →
        ∃ (Str : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
          (δ : Fin (bookFlips w).length → ℝ)
          (_ : ∀ j, IsStraightening (slope ((bookSchedule w).ratios j)) (δ j) (Str j)),
        ∀ (Cs : Fin (bookLayering w).flips → Set (page n)) (h : ℕ → page n → ℝ)
          (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
          (e : (cobordismBordism W.toXCobordism).carrier ≃ₜ
            (cobordismBordism W.toXCobordism).carrier)
          (he : e '' (𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier =
            (𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier)
          (τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ)
          (r : Fin (bookFlips w).length × Fin 4 → ℝ),
        ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap Str e τ r →
        (∀ j, r j < δ j.1) →
        ∃ (T' : RibbonGraphB.InManifold (S.grading.component 1).FullSubcategory
            W.toXCobordism.orientation.toOrientation)
          (m : ℕ) (ec : Fin m ≃ ReshetikhinTuraev.Component w)
          (tr : (Fin m → TensorCat.SimpleClass (S.grading.component 1).FullSubcategory) → k),
          T'.figure = ((ρ.labelling ((P.system hh hB).map e he)).data c
            (NeutralBraiding.ofCrossed S) fun h => h).innerFigure ∧
          ReshetikhinTuraev.IsGraphInvariant k (pivotalTwist
              (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality) D T' 0
            (ReshetikhinTuraev.surgeryFactor k (pivotalTwist
                (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality) D
                (ReshetikhinTuraev.braidClosureValue.signature w) m *
              ∑ col, (∏ j, TensorCat.ribbonScalarDim k (pivotalTwist
                (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)
                  (col j).out) * tr col) ∧
          ∀ col, tr col = P.bookFactor hh ρ (colourDim (k := k) c) *
            colouredBraidTrace S w t d
              (BookPage.leftObj S c d fun i => (col (ec.symm i)).out.obj)
              (BookPage.leftObj_mem S c d _ fun i => (col (ec.symm i)).out.property) ht),
    ∀ (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
      (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
      markUnit φ c Z.isGraphTQFT.1 (M := W.base₁) h₁ b
          (v ((markUnit φ c Z.isGraphTQFT.1 (M := W.base₀) h₀ a).symm 1)) =
        (D / neutralGaussSum S (R 1) (hR 1).mem false) ^ W.weight *
          xSurgeryValue k S D N R (fun a => (hR a).mem) w t d ht := by
  classical
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro Z _ c hdim hpillow hball W h₀ h₁ _ a b F v hv n w t d P ht hB hpicture N R hR
  let V := cobordismBordism W.toXCobordism
  have : ConnectedSpace V.carrier := ‹ConnectedSpace W.toXCobordism.W›
  have : IsEmpty (markSurface φ c W.base₀ a).surface.carrier := h₀
  have : IsEmpty (markSurface φ c W.base₁ b).surface.carrier := h₁
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : ∀ z, Path x z, δ₀ x = Path.refl x := by
    refine ⟨fun z => if h : z = x then (Path.refl x).cast rfl h else
      PathConnectedSpace.somePath x z, ?_⟩
    simp
  obtain ⟨l, hρ⟩ := P.exists_gauge_rowLabels ht δ₀ hδ₀
  obtain ⟨Str, δ, hStr, hfig⟩ := hpicture _ hρ
  obtain ⟨Cs, h, hh, e, τ, r, hT, hr⟩ := P.exists_timed hStr
  have he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier := by
    rw [hB, Set.image_empty]
  obtain ⟨T', m, ec, tr, hT', hinv, htr⟩ := hfig Cs h hh e he τ r hT hr
  have hfree : ∀ p, ((P.system hh hB).map e he).mate p ≠ none := fun _ => Option.some_ne_none _
  have hreg := P.isRegular_system_map (he := he) hB hStr hh hT
  obtain ⟨hmarks, Γ, hΓ, hmap⟩ :=
    hreg.isGraphMap_of_isEmpty (S := markSurface φ c W.base₀ a) (S' := markSurface φ c W.base₁ b)
      hfree Z.map ((((mapDegree φ δ₀ P.toMap).gauge l).labelling _).data c
        (NeutralBraiding.ofCrossed S) fun h => h) W.weight
  refine markUnit_eq_xSurgeryValue φ S hS D hD Z c hdim hpillow hball W h₀ h₁ a b F v hv δ₀ l
    P.toMap P.homotopic ((P.system hh hB).map e he) (hreg.isOriented hB hfree)
    ((P.isGlued_system hh hB).map e he) ⟨fun p hp => absurd hp (hfree p), hmarks⟩ Γ hmap T'
    (hT'.trans hΓ.symm) n w t d ht m ec tr hinv (fun i => (c (d i)).obj ⊗ ((c 1).objᘁ : C))
    (fun i => by
      simpa using S.grading.tensor_mem (c (d i)).property (S.grading.rightDual_mem (c 1).property))
    (P.bookFactor hh ((mapDegree φ δ₀ P.toMap).gauge l) (colourDim (k := k) c)) ?_ htr N R hR
  refine (P.classProduct_system_map hh hB e he hT.fixed hρ _).trans ?_
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => ?_)
  have := hS.2.1
  rw [PivotalCategoryB.scalarDim_tensor k hS.1.unit_end,
    PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hS.1.unit_end]
  rfl

end SurgeryHQFT

end DefectTQFT

end
