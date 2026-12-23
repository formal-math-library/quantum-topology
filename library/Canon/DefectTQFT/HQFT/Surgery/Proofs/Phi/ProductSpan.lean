/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.SplitSpan
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Vectors
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Proofs.Simples

/-!
# The vectors of decorated fillings span the theory of the centre

Every colour of the `G`-centre of a modular crossed category splits into products and every
morphism between rows of products is a combination of products of morphisms.  So the vectors of
the fillings coloured by products span the spaces of the theory of the centre.

## Main results

* `ShortProofs.SurgeryHQFT.mem_span_rowProductHoms`: products of morphisms span.
* `ShortProofs.SurgeryHQFT.span_productVector_eq_top`: the vectors span.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open TensorCat.Grading (Crossing Anchor)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The places in two rows of labels. -/
abbrev LabelPlace {α : Type*} (t : List α × List α) : Type :=
  Fin t.1.length ⊕ Fin t.2.length

/-- The first row on the places. -/
def placeInputs {B : Type*} (t : List (G × G × B) × List (G × G × B)) :
    List (G × LabelPlace t) :=
  List.ofFn fun i => ((t.1.get i).1, Sum.inl i)

/-- The second row on the places. -/
def placeOutputs {B : Type*} (t : List (G × G × B) × List (G × G × B)) :
    List (G × LabelPlace t) :=
  List.ofFn fun i => ((t.2.get i).1, Sum.inr i)

/-- A function of degrees and colours at the places. -/
def placeValue {B : Type*} {γ : Type*} (W : G → B → γ) (t : List (G × G × B) × List (G × G × B)) :
    LabelPlace t → γ :=
  Sum.elim (fun i => W (t.1.get i).2.1 (t.1.get i).2.2) fun i => W (t.2.get i).2.1 (t.2.get i).2.2

omit [Field k] [Group G] [Category.{v} C] [Preadditive C] [MonoidalCategory C] in
/-- Two rows are images of the rows on their places. -/
theorem exists_placeMap {ι : Type} {γ : Type*} (d : ι → G) (V : ι → C) (r r' : List (G × ι)) :
    ∃ j : LabelPlace (rowLabels d V r, rowLabels d V r') → ι,
      r = (placeInputs (rowLabels d V r, rowLabels d V r')).map (Prod.map id j) ∧
      r' = (placeOutputs (rowLabels d V r, rowLabels d V r')).map (Prod.map id j) ∧
      ∀ (W : G → C → γ) l, W (d (j l)) (V (j l)) =
        placeValue W (rowLabels d V r, rowLabels d V r') l := by
  refine ⟨Sum.elim (fun i => (r.get (i.cast (List.length_map _))).2)
    fun i => (r'.get (i.cast (List.length_map _))).2, ?_, ?_, ?_⟩
  · exact List.ext_getElem (by simp [placeInputs, rowLabels]) fun i h h' => by
      simp [placeInputs, rowLabels]
  · exact List.ext_getElem (by simp [placeOutputs, rowLabels]) fun i h h' => by
      simp [placeOutputs, rowLabels]
  · intro W l
    cases l <;> simp [placeValue, rowLabels] <;> rfl

/-- Recoloured fillings with corresponding coupons have one vector. -/
theorem vector_recolour_congr {S : BraidedGCrossed k G C} {X : Type v'} [TopologicalSpace X]
    {x : X} {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{0} X x 2 k}
    (v : ∀ P : Filling S φ, H.space P.surface) (P : Filling S φ) {A A' : P.graph.Arc → C}
    (hA : ∀ l, S.grading.component (P.colouring.degree l) (A l))
    (hA' : ∀ l, S.grading.component (P.colouring.degree l) (A' l))
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c))
    (f' : ∀ c, rowObj S A' (P.colouring.inputs c) ⟶ rowObj S A' (P.colouring.outputs c))
    (e : A = A') (hf : ∀ c, ∃ h h', f' c = eqToHom h ≫ f c ≫ eqToHom h') :
    v (recolour P A' hA' f') = v (recolour P A hA f) := by
  subst e
  obtain rfl : f' = f := funext fun c => by
    obtain ⟨h, h', hc⟩ := hf c
    simpa using hc
  rfl

variable (S : BraidedGCrossed k G C)

/-- A row of homogeneous colours is homogeneous. -/
theorem exists_component_rowObj {ι : Type} (d : ι → G) (V : ι → C)
    (hV : ∀ l, S.grading.component (d l) (V l)) :
    ∀ r : List (G × ι), ∃ g, S.grading.component g (rowObj S V r)
  | [] => ⟨1, S.grading.unit_mem⟩
  | c :: r =>
    (exists_component_rowObj d V hV r).elim fun _ hg =>
      ⟨_, S.grading.tensor_mem (S.map_component c.1 (d c.2) _ (hV c.2)) hg⟩

omit [Preadditive C] [Linear k C] [Field k] [Group G] in
/-- The second row of the image of a row is that of the row, when the colours correspond. -/
theorem neutralRowObj_of_map {ι ι' : Type} {j : ι → ι'} {r : List (G × ι)} {r' : List (G × ι')}
    (hr : r' = r.map (Prod.map id j)) {Y : ι' → C} {Y' : ι → C} (hY : ∀ l, Y (j l) = Y' l) :
    neutralRowObj Y r' = neutralRowObj Y' r := by
  subst hr
  obtain rfl : (fun l => Y (j l)) = Y' := funext hY
  exact neutralRowObj_map Y j r

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]
  (a : ∀ g, Anchor k S.grading g) (cr : ∀ (g : G) (A : S.grading.GCentre), Crossing S.grading g A)
  (U Y : G → S.grading.GCentre → C) (hY : ∀ g A, S.grading.component 1 (Y g A))

/-- The products of morphisms between the rows of given labels, when each colour of degree `g` is
read as the product of its factors `U g` and `Y g`. -/
def rowProductHoms (t : List (G × G × S.grading.GCentre) × List (G × G × S.grading.GCentre))
    (A B : S.grading.GCentre) : Set (A ⟶ B) :=
  {f | ∃ (p : rowObj S (placeValue U t) (placeInputs t) ⟶
        rowObj S (placeValue U t) (placeOutputs t))
      (q : neutralRowObj (placeValue Y t) (placeInputs t) ⟶
        neutralRowObj (placeValue Y t) (placeOutputs t))
      (hY' : ∀ l, S.grading.component 1 (placeValue Y t l))
      (h : A = rowObj (Crossing.structure' a cr)
        (prodColour S (placeValue U t) (placeValue Y t) hY') (placeInputs t))
      (h' : rowObj (Crossing.structure' a cr)
        (prodColour S (placeValue U t) (placeValue Y t) hY') (placeOutputs t) = B),
      f = eqToHom h ≫ prodHom S (placeValue U t) (placeValue Y t) hY' a cr
        (fun _ : Fin 1 => placeInputs t) (fun _ => placeOutputs t) (fun _ => p) (fun _ => q) 0 ≫
          eqToHom h'}

variable {S a cr U Y} {ι : Type} {d : ι → G} {V : ι → S.grading.GCentre} {r r' : List (G × ι)}

/-- A product of morphisms between rows of given labels is one between rows with these labels. -/
theorem exists_prodHom_of_mem {A B : S.grading.GCentre} {f : A ⟶ B}
    (hA : A = rowObj (Crossing.structure' a cr)
      (prodColour S (fun l => U (d l) (V l)) (fun l => Y (d l) (V l)) fun _ => hY _ _) r)
    (hB : B = rowObj (Crossing.structure' a cr)
      (prodColour S (fun l => U (d l) (V l)) (fun l => Y (d l) (V l)) fun _ => hY _ _) r')
    (hf : f ∈ rowProductHoms S a cr U Y (rowLabels d V r, rowLabels d V r') A B) :
    ∃ p q, prodHom S (fun l => U (d l) (V l)) (fun l => Y (d l) (V l)) (fun _ => hY _ _) a cr
      (fun _ : Fin 1 => r) (fun _ => r') (fun _ => p) (fun _ => q) 0 =
        eqToHom hA.symm ≫ f ≫ eqToHom hB := by
  obtain ⟨j, hr, hr', hW⟩ := exists_placeMap (γ := C) d V r r'
  obtain ⟨p, q, hY', h, h', rfl⟩ := hf
  obtain ⟨b, b', e⟩ := exists_prodHom_map a cr j (V := fun l => U (d l) (V l))
    (Y := fun l => Y (d l) (V l)) (hY := fun _ => hY _ _) (hY' := hY') (hW U) (hW Y)
    (ins := fun _ : Fin 1 => r) (outs := fun _ : Fin 1 => r')
    (f := fun _ => eqToHom (rowObj_of_map hr (hW U)) ≫ p ≫
      eqToHom (rowObj_of_map hr' (hW U)).symm)
    (g := fun _ => eqToHom (neutralRowObj_of_map hr (hW Y)) ≫ q ≫
      eqToHom (neutralRowObj_of_map hr' (hW Y)).symm)
    (f' := fun _ => p) (g' := fun _ => q) (0 : Fin 1) (0 : Fin 1) hr hr'
    ⟨_, _, rfl⟩ ⟨_, _, rfl⟩
  exact ⟨_, _, e.trans (by simp)⟩

variable [IsAlgClosed k] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (hS : S.IsGModular)

include hS in
/-- **Products of morphisms span the morphisms between rows of products.** -/
theorem mem_span_rowProductHoms (hU : ∀ l, S.grading.component (d l) (U (d l) (V l)))
    {A B : S.grading.GCentre}
    (hA : A = rowObj (Crossing.structure' a cr)
      (prodColour S (fun l => U (d l) (V l)) (fun l => Y (d l) (V l)) fun _ => hY _ _) r)
    (hB : B = rowObj (Crossing.structure' a cr)
      (prodColour S (fun l => U (d l) (V l)) (fun l => Y (d l) (V l)) fun _ => hY _ _) r')
    (f : A ⟶ B) :
    f ∈ Submodule.span k (rowProductHoms S a cr U Y (rowLabels d V r, rowLabels d V r') A B) := by
  subst hA hB
  let U' := fun l => U (d l) (V l)
  let Y' := fun l => Y (d l) (V l)
  let e := rowProdIso S U' Y' (fun _ => hY _ _) a cr r
  let e' := rowProdIso S U' Y' (fun _ => hY _ _) a cr r'
  suffices key : ∀ g ∈ prodSpan S (neutralRowObj_mem S Y' (fun _ => hY _ _) r)
      (neutralRowObj_mem S Y' (fun _ => hY _ _) r'),
      e.hom ≫ g ≫ e'.inv ∈
        Submodule.span k (rowProductHoms S a cr U Y (rowLabels d V r, rowLabels d V r') _ _) by
    obtain ⟨g, hg⟩ := exists_component_rowObj S d U' hU r
    obtain ⟨g', hg'⟩ := exists_component_rowObj S d U' hU r'
    have h := key (e.inv ≫ f ≫ e'.hom) <| by
      by_cases hgg : g = g'
      · subst hgg
        exact mem_prodSpan hS hg hg' _ _ _
      · refine (congrArg (· ∈ prodSpan S _ _) (Grading.GCentre.hom_ext ?_)).mpr (zero_mem _)
        exact S.grading.eq_zero_of_ne hgg
          (prodObj_mem S hg (neutralRowObj_mem S Y' (fun _ => hY _ _) r))
          (prodObj_mem S hg' (neutralRowObj_mem S Y' (fun _ => hY _ _) r')) _
    simpa [U', Y', e, e'] using h
  intro g hg
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨p, q⟩, rfl⟩ := hy
    obtain ⟨j, hr, hr', hW⟩ := exists_placeMap (γ := C) d V r r'
    have hY' : ∀ l, S.grading.component 1 (placeValue Y (rowLabels d V r, rowLabels d V r') l) :=
      fun l => hW Y l ▸ hY _ _
    obtain ⟨b, b', eq⟩ := exists_prodHom_map a cr j (V := U') (Y := Y') (hY := fun _ => hY _ _)
      (hY' := hY') (hW U) (hW Y)
      (ins := fun _ : Fin 1 => r) (outs := fun _ : Fin 1 => r') (f := fun _ => p) (g := fun _ => q)
      (f' := fun _ => eqToHom (rowObj_of_map hr (hW U)).symm ≫ p ≫
        eqToHom (rowObj_of_map hr' (hW U)))
      (g' := fun _ => eqToHom (neutralRowObj_of_map hr (hW Y)).symm ≫ q ≫
        eqToHom (neutralRowObj_of_map hr' (hW Y)))
      (0 : Fin 1) (0 : Fin 1) hr hr'
      ⟨rowObj_of_map hr (hW U), (rowObj_of_map hr' (hW U)).symm, by simp⟩
      ⟨neutralRowObj_of_map hr (hW Y), (neutralRowObj_of_map hr' (hW Y)).symm, by simp⟩
    exact Submodule.subset_span ⟨_, _, hY', b, b', eq⟩
  | zero => simp
  | add y z _ _ hy hz =>
    simpa only [Preadditive.add_comp, Preadditive.comp_add] using Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    simpa only [Linear.smul_comp, Linear.comp_smul] using Submodule.smul_mem _ c hy

include hS in
/-- **Every colour of the `G`-centre splits into products.** -/
theorem exists_split_prodObj (g : G) (Z : S.grading.GCentre) (hZ : S.grading.component g Z.1) :
    ∃ (m : ℕ) (W : Fin m → S.grading.GCentre) (p : ∀ i, Z ⟶ W i) (q : ∀ i, W i ⟶ Z),
      (∀ i, (∃ (M N : C) (hN : S.grading.component 1 N), S.grading.component g M ∧
          W i = prodObj S M N hN) ∧ S.grading.component g (W i).1) ∧
        ∑ i, p i ≫ q i = 𝟙 Z ∧ (∀ i, p i ≫ q i ≫ p i = p i) ∧
          ∀ i, q i ≫ p i ≫ q i = q i := by
  classical
  have hI := hS.1.isRepresentativeSimples
  obtain ⟨u, hu⟩ := (hI 1).unit_mem rfl
  have hset := isRepresentativeSet_prodSimples hS hI (hI 1) hu hu
  obtain ⟨D⟩ := (hset.isRepresentativeSimples g).nonempty_decomposition
    (γ := Grading.GCentre.grading S.grading) hZ
  let e := fun i =>
    (nonempty_prodSimples_iso S _ _ (hI 1).mem hu hu g (D.idx i)).some
  refine ⟨D.n, fun i => prodReps S _ _ (hI 1).mem g (D.idx i), fun i => D.π i ≫ (e i).hom,
    fun i => (e i).inv ≫ D.ι i, fun i => ⟨⟨_, _, _, (hI g).mem _, rfl⟩,
      prodReps_mem S _ _ (hI 1).mem (fun g => (hI g).mem) g _⟩, ?_, fun i => ?_, fun i => ?_⟩
  · simpa using D.total
  · simp [reassoc_of% D.ι_π i]
  · simp [reassoc_of% D.ι_π i]

variable {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}

include hS in
/-- **The vectors of decorated fillings span the theory of the centre.** -/
theorem span_productVector_eq_top {H : HQFT.{0} X x 2 k} {D : k}
    (v : ∀ P : Filling (centreCrossed hS) φ, H.space P.surface)
    (hmod : letI := Grading.GCentre.rightRigid S.grading
      letI := Grading.GCentre.pivotal S.grading
      (centreCrossed hS).IsGModular)
    (hspan : ∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling (centreCrossed hS) φ) (e : P.surface.XHomeomorph M),
        y = H.act e (v P)} = ⊤)
    (hglue : KeepsGluing H v) (hunion : KeepsUnion H v)
    (hclosed : letI := Grading.GCentre.rightRigid S.grading
      letI := Grading.GCentre.pivotal S.grading
      ∀ (P : Filling (centreCrossed hS) φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
        Nonempty (SurgeryPresentation P) ∧
          ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → S.grading.GCentre)
            (hR : ∀ a, (centreCrossed hS).grading.IsRepresentativeSimples k a (R a)),
            H.unitIso P.surface h (v P) = Q.value D N R fun a => (hR a).mem)
    (M : ExtendedXSurface X x) :
    Submodule.span k {z | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M) (A : _),
      z = (ExtendedHQFT.ofHQFT H).act e
        (productVector hS.1.anchor (fun g A => Crossing.ofAnchor (hS.1.anchor g) A) v P A)} =
      ⊤ := by
  classical
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  let Col : G → S.grading.GCentre → Prop := fun g A =>
    ∃ (M N : C) (hN : S.grading.component 1 N), S.grading.component g M ∧ A = prodObj S M N hN
  have hfac : ∀ g A, ∃ (M N : C) (hN : S.grading.component 1 N),
      Col g A → S.grading.component g M ∧ A = prodObj S M N hN := by
    intro g A
    by_cases h : Col g A
    · obtain ⟨M, N, hN, hM⟩ := h
      exact ⟨M, N, hN, fun _ => hM⟩
    · exact ⟨𝟙_ C, 𝟙_ C, S.grading.unit_mem, fun h' => absurd h' h⟩
  choose U Y hY hUY using hfac
  have htop := span_eq_top_of_colours (S := centreCrossed hS) (D := D) (v := v) hmod.1.unit_end
    hmod hspan hglue hunion hclosed Col (exists_split_prodObj hS)
    (rowProductHoms S hS.1.anchor (fun g A => Crossing.ofAnchor (hS.1.anchor g) A) U Y)
    (fun ι d V hcol r r' => by
      have e : V = prodColour S (fun l => U (d l) (V l)) (fun l => Y (d l) (V l))
          fun _ => hY _ _ := funext fun l => (hUY _ _ (hcol l)).2
      exact Submodule.eq_top_iff'.2 fun f => mem_span_rowProductHoms hY hS
        (fun l => (hUY _ _ (hcol l)).1) (congrArg (fun W => rowObj (centreCrossed hS) W r) e)
        (congrArg (fun W => rowObj (centreCrossed hS) W r') e) f)
    M.toXManifold
  refine top_le_iff.1 (htop ▸ Submodule.span_mono ?_)
  rintro _ ⟨P, e, hcol, hhom, rfl⟩
  have hV : P.colouring.colour = prodColour S
      (fun l => U (P.colouring.degree l) (P.colouring.colour l))
      (fun l => Y (P.colouring.degree l) (P.colouring.colour l)) fun _ => hY _ _ :=
    funext fun l => (hUY _ _ (hcol l)).2
  choose p q hpq using fun c => exists_prodHom_of_mem hY
    (congrArg (fun W => rowObj (centreCrossed hS) W (P.colouring.inputs c)) hV)
    (congrArg (fun W => rowObj (centreCrossed hS) W (P.colouring.outputs c)) hV) (hhom c)
  let Q : Filling S φ :=
    { bare := P.bare
      isEmpty₀ := P.isEmpty₀
      graph := P.graph
      map := P.map
      map_basepoint := P.map_basepoint
      colouring :=
        { arcTrack := P.colouring.arcTrack
          couponTrack := P.colouring.couponTrack
          degree := P.colouring.degree
          degree_eq := P.colouring.degree_eq
          colour := fun l => U (P.colouring.degree l) (P.colouring.colour l)
          colour_mem := fun l => (hUY _ _ (hcol l)).1
          inElem := P.colouring.inElem
          inElem_eq := P.colouring.inElem_eq
          outElem := P.colouring.outElem
          outElem_eq := P.colouring.outElem_eq
          hom := p } }
  let B : NeutralDecoration Q :=
    { colour := fun l => Y (P.colouring.degree l) (P.colouring.colour l)
      colour_mem := fun _ => hY _ _
      hom := q }
  have hv : v (prodFilling hS.1.anchor (fun g A => Crossing.ofAnchor (hS.1.anchor g) A) Q B) =
      v P :=
    vector_recolour_congr v P P.colouring.colour_mem _ P.colouring.hom _ hV
      fun c => ⟨_, _, hpq c⟩
  obtain ⟨L, hL, e', he⟩ := exists_extendedFilling_over Q M e 0
  refine ⟨ExtendedFilling.mk Q L hL 0, e', B, ?_⟩
  subst he
  exact congrArg (H.act e'.toXHomeomorph) hv.symm

end ShortProofs.SurgeryHQFT

end
