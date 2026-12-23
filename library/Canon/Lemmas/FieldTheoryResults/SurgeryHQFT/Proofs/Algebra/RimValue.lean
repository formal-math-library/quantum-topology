/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.LayerMate
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.SlitColourValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.WordLayerTrace

/-!
# The value of a presentation over the rim of a page

With colours of slits on the arcs and on the link, the morphisms of the word and of the coupons act
on the slits of a row.  So the value of a presentation is a sum of linear traces over the labels of
the slits and of the rim, the coupons acting segment by segment.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.slitHom`: morphisms between slit colours at coupons.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.slitMate`: the action of a coupon on the slits.

## Main results

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.couponBraidTrace_slitHom_eq_sum_rim`: one colouring.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.value_eq_sum_rim`: the value.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Pivotal StateSum TensorCat.Grading TensorCat.Grading.GCentre
open DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open CategoryTheory.PivotalCategoryB (scalarDim)
open StateSum.Graded (IsLabelFamily Covers)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsIdempotentComplete C] {γ : Grading G C} {n : G → ℕ}
  {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling (Crossing.structure' an cr) φ} (Q : SurgeryPresentation P)
  {J : Type*} {deg : J → G} {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, TraceDual tr (S j) (S' j)) (hi lo : P.graph.Arc ⊕ Fin Q.components → J)

/-- The morphisms `f` between the colours of slits on the arcs, at the coupons of the drawing. -/
def slitHom
    (f : ∀ c, rowObj (Crossing.structure' an cr)
        (fun a => slitColour hR S S' hi lo (Sum.inl a)) (P.colouring.inputs c) ⟶
      rowObj (Crossing.structure' an cr)
        (fun a => slitColour hR S S' hi lo (Sum.inl a)) (P.colouring.outputs c))
    (c : Fin P.graph.coupons) :
    rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (P.drawnInputs c) ⟶
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (P.drawnOutputs c) :=
  eqToHom (rowObj_map _ _ Sum.inl (P.colouring.inputs c)) ≫ f c ≫
    eqToHom (rowObj_map _ _ Sum.inl (P.colouring.outputs c)).symm

variable {w : ∀ g, Fin (n g) → k} (hw0 : ∀ g i, w g i ≠ 0)

/-- The action of a coupon on its slits: the mate of its moved morphism. -/
def slitMate
    (f : ∀ c, rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (P.drawnInputs c) ⟶
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (P.drawnOutputs c))
    (c : Fin P.graph.coupons) :
    slotsObj S S' R (dualRow hi lo ((P.drawnOutputs c).map (moveLabel (Q.shift c)))) (𝟙_ C) ⟶
      slotsObj S S' R (dualRow hi lo ((P.drawnInputs c).map (moveLabel (Q.shift c)))) (𝟙_ C) :=
  letI := rowPairing hR an cr D hi lo hw0 ((P.drawnInputs c).map (moveLabel (Q.shift c)))
  letI := rowPairing hR an cr D hi lo hw0 ((P.drawnOutputs c).map (moveLabel (Q.shift c)))
  rightMate
    (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
      ((P.drawnInputs c).map (moveLabel (Q.shift c)))).1 _
    (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
      ((P.drawnOutputs c).map (moveLabel (Q.shift c)))).1 _
    ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (Q.shift c)
          (P.drawnInputs c)).hom ≫
      ((Crossing.structure' an cr).action.F (Q.shift c)).map (f c) ≫
      (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (Q.shift c)
        (P.drawnOutputs c)).inv).f

variable (hγ : γ.IsGFusion k) (hS : IsLabelFamily k γ deg S)
  (hd : ∀ c, deg (hi c) * (deg (lo c))⁻¹ =
    (Sum.elim P.colouring.degree Q.linkDegree c)⁻¹)
  (hV : ∀ c, (Crossing.structure' an cr).grading.component
    (Sum.elim P.colouring.degree Q.linkDegree c) (slitColour hR S S' hi lo c))
  (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _)

include hγ hd hw in
/-- **One colouring over the rim**: the invariant of a drawing coloured by slit colours, times the
fifth power of the dimension of the neutral component, is a sum over the rim of traces of the word
followed by the coupons on the slits. -/
theorem couponBraidTrace_slitHom_eq_sum_rim
    (f : ∀ c, rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (P.drawnInputs c) ⟶
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (P.drawnOutputs c))
    (hs : wordLetters deg Q.word (dualRow hi lo (layerTop P.drawnInputs Q.shift Q.segments)) =
      dualRow hi lo (layerBottom P.drawnOutputs Q.shift Q.segments))
    (e : Fin 6 → G) (hcov : ∀ p, Covers γ deg S (e p))
    (he : e 5 * e 4 * e 3 * (((layerTop P.drawnInputs Q.shift Q.segments).map fun s =>
        (strandDegree (Sum.elim P.colouring.degree Q.linkDegree) s)⁻¹)).reverse.prod *
      ((e 2)⁻¹ * (e 1)⁻¹) = e 0)
    (col : Fin 6 → Finset J) (hcol : ∀ p j, j ∈ col p ↔ deg j = e p) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    ∑ r ∈ Fintype.piFinset col, (∏ p, scalarDim k (S (r p))) *
        LinearMap.trace k _ (Linear.rightComp k (S (r 0))
          ((wordMap deg hR D hS.mem Q.word
              (dualRow hi lo (layerTop P.drawnInputs Q.shift Q.segments))
              ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)) ≫
            eqToHom (congrArg (fun q => slotsObj S S' R q
              ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) hs) ≫
            segsMap hi lo P.drawnInputs P.drawnOutputs Q.shift
              (Q.slitMate hR an cr D hi lo hw0 f) Q.segments
              ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) ▷ (S' (r 2) ⊗ S' (r 1)))) =
      (∑ i, scalarDim k (R 1 i) ^ 2) ^ 5 *
        couponBraidTrace (Crossing.structure' an cr) (slitColour hR S S' hi lo) P.drawnInputs
          P.drawnOutputs Q.shift f (Sum.elim P.colouring.degree Q.linkDegree) hV Q.word Q.segments
          Q.row_eq := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  simp only [← slotsHom_rightMate_layerHom hR an cr D hi lo P.drawnInputs P.drawnOutputs Q.shift
    (Q.slitMate hR an cr D hi lo hw0 f) hw0 f (fun _ => rfl) Q.segments]
  refine sum_trace_rightComp_wordMap_comp hR an cr D hi lo hγ hS hd hV hw hw0 (hR 1) Q.word
    Q.row_eq hs _ e hcov ?_ col hcol
  rw [List.map_map]
  simp only [Function.comp_def, slotDegree_dualSlit hi lo hd]
  exact he

variable {M : G → ℕ} (lab : ∀ a, Fin (M a) → J) (hlab : ∀ a i, deg (lab a i) = a)
  (hy : ∀ a, γ.IsRepresentativeSimples k a fun i => S (lab a i))
  {e₁ e₂ : Fin Q.components → G} (he₁₂ : ∀ c, Q.linkDegree c = e₁ c * (e₂ c)⁻¹)
  {L : P.graph.Arc → Type} [∀ a, Fintype (L a)] (hiA loA : ∀ a, L a → J)
  (hdA : ∀ a l, deg (hiA a l) * (deg (loA a l))⁻¹ = (P.colouring.degree a)⁻¹)

/-- The upper labels of the slits for one choice of colours. -/
abbrev upperLabel (κ : ∀ a, L a) (j : ∀ c, Fin (M (e₂ c))) : P.graph.Arc ⊕ Fin Q.components → J :=
  Sum.elim (fun a => hiA a (κ a)) fun c => lab _ (j c)

/-- The lower labels of the slits for one choice of colours. -/
abbrev lowerLabel (κ : ∀ a, L a) (i : ∀ c, Fin (M (e₁ c))) : P.graph.Arc ⊕ Fin Q.components → J :=
  Sum.elim (fun a => loA a (κ a)) fun c => lab _ (i c)

omit [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] [∀ a, Fintype (L a)] in
include hlab he₁₂ hdA in
/-- The degrees of the labels fit those of the labels of the drawing. -/
theorem deg_upperLabel_lowerLabel (κ : ∀ a, L a) (i : ∀ c, Fin (M (e₁ c)))
    (j : ∀ c, Fin (M (e₂ c))) (c : P.graph.Arc ⊕ Fin Q.components) :
    deg (Q.upperLabel an cr lab hiA κ j c) * (deg (Q.lowerLabel an cr lab loA κ i c))⁻¹ =
      (Sum.elim P.colouring.degree Q.linkDegree c)⁻¹ := by
  rcases c with a | c
  · exact hdA a (κ a)
  · simp [hlab, he₁₂ c]

omit [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] in
/-- The word takes the slits below the coupons to those above. -/
theorem wordLetters_slitRows (hi lo : P.graph.Arc ⊕ Fin Q.components → J)
    (hd : ∀ c, deg (hi c) * (deg (lo c))⁻¹ =
      (Sum.elim P.colouring.degree Q.linkDegree c)⁻¹) :
    wordLetters deg Q.word (dualRow hi lo (layerTop P.drawnInputs Q.shift Q.segments)) =
      dualRow hi lo (layerBottom P.drawnOutputs Q.shift Q.segments) := by
  rw [← Q.row_eq]
  exact wordLetters_dualRow hi lo hd Q.word _

include hγ hlab he₁₂ hdA hy hw in
/-- **The value over the rim**: the sum over the colours of the slits and over the labels of the
rim of the traces of the word followed by the coupons acting segment by segment. -/
theorem value_eq_sum_rim (D₀ : ∀ j, TraceDual tr (S j) ((S j)ᘁ : C))
    (hmod : letI := Grading.GCentre.rightRigid γ
      letI := Grading.GCentre.pivotal γ
      (Crossing.structure' an cr).IsGModular)
    (hdim : ∑ i, scalarDim k (R 1 i) ^ 2 ≠ 0) {N : G → ℕ} {T : ∀ a, Fin (N a) → γ.GCentre}
    (hT : ∀ a, (Crossing.structure' an cr).grading.IsRepresentativeSimples k a (T a))
    (p : ∀ a l, P.colouring.colour a ⟶ induced (hR 1) (S (loA a l) ⊗ ((S (hiA a l))ᘁ : C)))
    (q : ∀ a l, induced (hR 1) (S (loA a l) ⊗ ((S (hiA a l))ᘁ : C)) ⟶ P.colouring.colour a)
    (hsum : ∀ a, ∑ l, p a l ≫ q a l = 𝟙 _)
    (hp : ∀ a l, p a l ≫ q a l ≫ p a l = p a l) (hq : ∀ a l, q a l ≫ p a l ≫ q a l = q a l)
    (e : Fin 6 → G) (hcov : ∀ p, Covers γ deg S (e p))
    (he : e 5 * e 4 * e 3 * (((layerTop P.drawnInputs Q.shift Q.segments).map fun s =>
        (strandDegree (Sum.elim P.colouring.degree Q.linkDegree) s)⁻¹)).reverse.prod *
      ((e 2)⁻¹ * (e 1)⁻¹) = e 0)
    (col : Fin 6 → Finset J) (hcol : ∀ p j, j ∈ col p ↔ deg j = e p) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    Q.value (∑ i, scalarDim k (R 1 i) ^ 2) N T (fun a => (hT a).mem) =
      (∑ i, scalarDim k (R 1 i) ^ 2) ^ (-(2 * Q.components : ℤ) - 6) *
        ∑ i : ∀ c, Fin (M (e₁ c)), ∑ j : ∀ c, Fin (M (e₂ c)),
          (∏ c, scalarDim k (S (lab _ (i c)))) * (∏ c, scalarDim k (S (lab _ (j c)))) *
            ∑ κ : ∀ a, L a, ∑ r ∈ Fintype.piFinset col, (∏ p, scalarDim k (S (r p))) *
              LinearMap.trace k _ (Linear.rightComp k (S (r 0))
                ((wordMap deg hR D₀ hS.mem Q.word
                    (dualRow (Q.upperLabel an cr lab hiA κ j) (Q.lowerLabel an cr lab loA κ i)
                      (layerTop P.drawnInputs Q.shift Q.segments))
                    ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)) ≫
                  eqToHom (congrArg (fun q => slotsObj S (fun a => ((S a)ᘁ : C)) R q
                      ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)))
                    (Q.wordLetters_slitRows an cr _ _
                      (Q.deg_upperLabel_lowerLabel an cr lab hlab he₁₂ hiA loA hdA κ i j))) ≫
                  segsMap (Q.upperLabel an cr lab hiA κ j) (Q.lowerLabel an cr lab loA κ i)
                    P.drawnInputs P.drawnOutputs Q.shift
                    (Q.slitMate hR an cr D₀ _ _ hw0
                      (Q.slitHom hR an cr _ _ fun c =>
                        rowMap (Crossing.structure' an cr) (P.colouring.inputs c)
                            (fun _ a => q a (κ a)) ≫
                          P.colouring.hom c ≫
                          rowMap (Crossing.structure' an cr) (P.colouring.outputs c)
                            fun _ a => p a (κ a)))
                    Q.segments ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) ▷
                      (((S (r 2))ᘁ : C) ⊗ ((S (r 1))ᘁ : C)))) := by
  classical
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  have hcomp : ∀ κ i j c, (Crossing.structure' an cr).grading.component
      (Sum.elim P.colouring.degree Q.linkDegree c)
      (slitColour hR S (fun a => ((S a)ᘁ : C)) (Q.upperLabel an cr lab hiA κ j)
        (Q.lowerLabel an cr lab loA κ i) c) := fun κ i j c =>
    component_slit (hR 1) (fun _ _ => Iff.rfl) (hS.mem _) (hS.mem _) (inv_injective (by
      rw [← Q.deg_upperLabel_lowerLabel an cr lab hlab he₁₂ hiA loA hdA κ i j c, mul_inv_rev,
        inv_inv]))
  have hU : ∀ a l, (Crossing.structure' an cr).grading.component (P.colouring.degree a)
      (induced (hR 1) (S (loA a l) ⊗ ((S (hiA a l))ᘁ : C))) := fun a l =>
    component_slit (hR 1) (fun _ _ => Iff.rfl) (hS.mem _) (hS.mem _) (inv_injective (by
      rw [← hdA a l, mul_inv_rev, inv_inv]))
  -- a colouring by labels is a colouring by slits
  have key : ∀ (V : P.graph.Arc ⊕ Fin Q.components → γ.GCentre)
      (hV : ∀ c, (Crossing.structure' an cr).grading.component
        (Sum.elim P.colouring.degree Q.linkDegree c) (V c))
      (A : P.graph.Arc → γ.GCentre) (hA : ∀ a, (Crossing.structure' an cr).grading.component
        (P.colouring.degree a) (A a)) (B : Fin Q.components → γ.GCentre)
      (hB : ∀ c, (Crossing.structure' an cr).grading.component (Q.linkDegree c) (B c))
      (g : ∀ c, rowObj (Crossing.structure' an cr) V (P.drawnInputs c) ⟶
        rowObj (Crossing.structure' an cr) V (P.drawnOutputs c))
      (f : ∀ c, rowObj (Crossing.structure' an cr) A (P.colouring.inputs c) ⟶
        rowObj (Crossing.structure' an cr) A (P.colouring.outputs c))
      (e : V = Sum.elim A B),
      (∀ c, g c ≫ eqToHom (congrArg (rowObj _ · (P.drawnOutputs c)) e) =
        eqToHom (congrArg (rowObj _ · (P.drawnInputs c)) e) ≫ Q.arcHom B f c) →
      couponBraidTrace (Crossing.structure' an cr) V P.drawnInputs P.drawnOutputs Q.shift g
          (Sum.elim P.colouring.degree Q.linkDegree) hV Q.word Q.segments Q.row_eq =
        Q.drawnTrace hA hB f := by
    rintro _ hV A hA B hB g f rfl hg
    obtain rfl : g = _ := funext fun c => by simpa using hg c
    rfl
  rw [Q.value_eq_sum_slit_colours (hR 1) hγ (fun _ _ => Iff.rfl) hdim hmod hT hy he₁₂ hU p q
    hsum hp hq]
  set D := ∑ i, scalarDim k (R 1 i) ^ 2
  have hD : D ^ (-(2 * Q.components : ℤ) - 1) =
      D ^ (-(2 * Q.components : ℤ) - 6) * D ^ 5 := by
    rw [← zpow_natCast, ← zpow_add₀ hdim]
    congr 1
    ring
  rw [hD, mul_assoc, Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun κ _ => ?_)
  refine Eq.trans ?_ (Q.couponBraidTrace_slitHom_eq_sum_rim hR an cr D₀ _ _ hw0 hγ hS
    (Q.deg_upperLabel_lowerLabel an cr lab hlab he₁₂ hiA loA hdA κ i j) (hcomp κ i j) hw _
    (Q.wordLetters_slitRows an cr _ _
      (Q.deg_upperLabel_lowerLabel an cr lab hlab he₁₂ hiA loA hdA κ i j)) e hcov he col hcol).symm
  refine congrArg (D ^ 5 * ·) (key _ _ _ _ _ _ _ _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    fun c => ?_).symm
  have trans' : ∀ {A A' A'' B B' B'' : γ.GCentre} (h : A = A') (h' : A = A'') (h'' : A'' = A')
      (m : A' ⟶ B') (t : B' = B) (t' : B = B'') (t'' : B' = B''),
      (eqToHom h ≫ m ≫ eqToHom t) ≫ eqToHom t' =
        eqToHom h' ≫ eqToHom h'' ≫ m ≫ eqToHom t'' := by
    rintro A _ _ B' _ _ rfl h' h'' m rfl rfl t''
    subst h'
    simp
  exact trans' _ _ _ _ _ _ _

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end
