/-
The shifts of the words and of the generators of the braided presentation.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.AnomalyLoop
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.Tensor
import Canon.Lemmas.BordismPresentation.Signature.Shift.Loops
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Congruence
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Map
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Reduction
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.SeamHorizontal

/-!
# Shifts of the braided presentation have distinct images

Let a model of the braided presentation compare with one in a componentwise-signature bordism
bicategory where the anomaly on the cylinder is a shift of nonzero total.  The anomaly passes
the pants and the copants, so every shift of a generating 1-morphism, and every shift of a
generating 2-morphism, is that of one loop of the anomaly at one circle or seam, and the total
of the shift determines it.  So the comparison is one-to-one on the shifts of every word, and on
those of every word of 2-morphisms once it is so on the shifts of sentences.

## Main results

* `BordismPresentation.Signature.loopsOverId_anomalyLoops`: the loops keep the class.
* `BordismPresentation.Signature.injOn_wordShifts`: loops of words.
* `BordismPresentation.Signature.injOn_shifts_word`: shifts of the 1-dimensional words.
* `BordismPresentation.Signature.word_unique_anomalyLoops`: the field `word_unique`.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set

noncomputable section

universe w v u₁

namespace BordismPresentation.Signature

open BordismB BordismB.CSig Planar

section Congr

/-- Equal functions shift alike. -/
theorem IsSeamShift.congr {A A' : Obj} {F : CSig.Hom A A'} {K : TwoClass F F}
    {u u' : ConnectedComponents F.bordism.carrier →₀ ℤ} (h : IsSeamShift K u) (e : u = u') :
    IsSeamShift K u' :=
  e ▸ h

end Congr

section Cocarried

universe w' v' u₁' u

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w', v', u₁'}} (φ : P.Model N)
  (L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x)))

/-- Every shift of the sentence is a loop at its target. -/
def IsCocarried {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b) : Prop :=
  ∀ ℓ ∈ sentenceShifts φ L f, ∃ y ∈ wordShifts φ L b, outLoop (φ.sentence f) y = ℓ

variable {φ L} (hL : IsLoopFamily φ L)
include hL

/-- A sentence of one word is cocarried if the loops at its source pass it. -/
theorem isCocarried_word {a b : FreeMonoidalCategory P.gen₀} {w : BinaryWord₁ P.gen₁ a b}
    (h : ∀ x ∈ wordShifts φ L a, ∃ y ∈ wordShifts φ L b,
      outLoop (φ.sentence (.word w)) y = inLoop x (φ.sentence (.word w))) :
    IsCocarried φ L (.word w) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨y', hy', e⟩ := h x hx
  exact ⟨_, comp_mem_wordShifts hL b y' hy' y hy, by rw [outLoop_comp, e]⟩

/-- A composite of cocarried sentences is cocarried. -/
theorem isCocarried_comp {a b c : FreeMonoidalCategory P.gen₀} {f : BinarySentence P.gen₁ b c}
    {g : BinarySentence P.gen₁ a b} (hf : IsCocarried φ L f) (hg : IsCocarried φ L g) :
    IsCocarried φ L (f.comp g) := by
  rintro _ ⟨y, hy, x, hx, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hg x hx
  obtain ⟨z, hz, e⟩ := hf _ (comp_mem_sentenceShifts hL f _ (inLoop_mem hL f w hw) y hy)
  refine ⟨z, hz, ?_⟩
  change outLoop (φ.sentence g ≫ φ.sentence f) z = _
  dsimp only
  rw [outLoop_comp₂, e, whiskerLeft_comp, outLoop_whiskerRight]
  rfl

omit hL in
/-- A tensor product of cocarried sentences is cocarried. -/
theorem isCocarried_tensor {a b a' b' : FreeMonoidalCategory P.gen₀}
    {f : BinarySentence P.gen₁ a b} {g : BinarySentence P.gen₁ a' b'} (hf : IsCocarried φ L f)
    (hg : IsCocarried φ L g) : IsCocarried φ L (f.tensor g) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨x, hx', rfl⟩ := hf x hx
  obtain ⟨y, hy', rfl⟩ := hg y hy
  exact ⟨_, ⟨x, hx', y, hy', rfl⟩, (tensorMap₂_outLoop _ _ _ _ _).symm⟩

/-- The structure 1-cells and their formal inverses are cocarried. -/
theorem isCocarried_sym {a b : FreeMonoidalCategory P.gen₀} (s : BinaryWord₁.Symbol P.gen₀ a b) :
    IsCocarried φ L (.word (.sym s)) ∧ IsCocarried φ L (.word (.symInv s)) := by
  constructor <;> refine isCocarried_word hL fun x hx => ?_
  · obtain ⟨y, hy, e⟩ := (isCarried_sym hL s).2 _ (outLoop_mem hL _ x hx)
    exact ⟨y, hy, (inLoop_of_inverse (N.evalSymbolCounit φ.obj _ (fun _ => Iso.refl _) s).symm
      (N.evalSymbolUnit φ.obj _ (fun _ => Iso.refl _) s).symm e).symm⟩
  · obtain ⟨y, hy, e⟩ := (isCarried_sym hL s).1 _ (outLoop_mem hL _ x hx)
    exact ⟨y, hy, (inLoop_of_inverse (N.evalSymbolUnit φ.obj _ (fun _ => Iso.refl _) s)
      (N.evalSymbolCounit φ.obj _ (fun _ => Iso.refl _) s) e).symm⟩

omit hL

variable (φ L) in
/-- Every shift of the sentence is made of loops at its two ends. -/
def IsEndGenerated {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b) : Prop :=
  ∀ ℓ ∈ sentenceShifts φ L f, ∃ x ∈ wordShifts φ L a, ∃ y ∈ wordShifts φ L b,
    inLoop x (φ.sentence f) ≫ outLoop (φ.sentence f) y = ℓ

/-- A sentence of one word is end-generated. -/
theorem isEndGenerated_word {a b : FreeMonoidalCategory P.gen₀} (w : BinaryWord₁ P.gen₁ a b) :
    IsEndGenerated φ L (.word w) := fun _ h => h

include hL

/-- A cocarried sentence is end-generated. -/
theorem IsCocarried.isEndGenerated {a b : FreeMonoidalCategory P.gen₀}
    {f : BinarySentence P.gen₁ a b} (hf : IsCocarried φ L f) : IsEndGenerated φ L f := by
  intro ℓ hℓ
  obtain ⟨y, hy, e⟩ := hf ℓ hℓ
  exact ⟨_, id_mem_wordShifts hL a, y, hy, by rw [inLoop_id, Category.id_comp, e]⟩

omit hL

/-- A cocarried sentence after a carried one is end-generated. -/
theorem isEndGenerated_comp {a b c : FreeMonoidalCategory P.gen₀} {f : BinarySentence P.gen₁ b c}
    {g : BinarySentence P.gen₁ a b} (hf : IsCocarried φ L f) (hg : IsCarried φ L g) :
    IsEndGenerated φ L (f.comp g) := by
  rintro _ ⟨y, hy, x, hx, rfl⟩
  obtain ⟨x, hx', rfl⟩ := hg x hx
  obtain ⟨y, hy', rfl⟩ := hf y hy
  refine ⟨x, hx', y, hy', ?_⟩
  change inLoop x (φ.sentence g ≫ φ.sentence f) ≫ outLoop (φ.sentence g ≫ φ.sentence f) y = _
  rw [inLoop_comp₁, outLoop_comp₂]
  rfl

include hL

/-- A carried sentence after a cocarried one has only the loops of the seam. -/
theorem exists_seam_loop {a b c : FreeMonoidalCategory P.gen₀} {f : BinarySentence P.gen₁ b c}
    {g : BinarySentence P.gen₁ a b} (hf : IsCarried φ L f) (hg : IsCocarried φ L g) :
    ∀ ℓ ∈ sentenceShifts φ L (f.comp g), ∃ z ∈ wordShifts φ L b,
      outLoop (φ.sentence g) z ▷ φ.sentence f = ℓ := by
  rintro _ ⟨y, hy, x, hx, rfl⟩
  obtain ⟨x, hx', rfl⟩ := hg x hx
  obtain ⟨y, hy', rfl⟩ := hf y hy
  refine ⟨_, comp_mem_wordShifts hL b x hx' y hy', ?_⟩
  change outLoop (φ.sentence g) (x ≫ y) ▷ φ.sentence f = _
  dsimp only
  rw [outLoop_comp, comp_whiskerRight, outLoop_whiskerRight (φ.sentence g) y]
  rfl

/-- An end-generated source lets its shifts slide to the target. -/
theorem IsEndGenerated.exists_comp_eq {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (hf : IsEndGenerated φ L f)
    (η : φ.sentence f ⟶ φ.sentence g) :
    ∀ l ∈ sentenceShifts φ L f, ∃ k ∈ sentenceShifts φ L g, l ≫ η = η ≫ k := by
  intro l hl
  obtain ⟨x, hx, y, hy, rfl⟩ := hf l hl
  exact ⟨_, comp_mem_sentenceShifts hL g _ (inLoop_mem hL g x hx) _ (outLoop_mem hL g y hy), by
    rw [Category.assoc, outLoop_natural, ← Category.assoc, inLoop_natural, Category.assoc]⟩

/-- An end-generated target lets its shifts slide to the source. -/
theorem IsEndGenerated.exists_eq_comp {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (hg : IsEndGenerated φ L g)
    (η : φ.sentence f ⟶ φ.sentence g) :
    ∀ m ∈ sentenceShifts φ L g, ∃ k ∈ sentenceShifts φ L f, η ≫ m = k ≫ η := by
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := hg m hm
  exact ⟨_, comp_mem_sentenceShifts hL f _ (inLoop_mem hL f x hx) _ (outLoop_mem hL f y hy), by
    rw [Category.assoc, outLoop_natural, ← Category.assoc, ← Category.assoc, inLoop_natural]⟩

end Cocarried

open RibbonGen₁

variable {N : SymMonBicat.{w, v, u₁}} {φ : braidedPresentation.{0}.Model N}

section Pass

variable {X Y Z : N.carrier}

/-- Loops which pass a 1-cell from a tensor product compose to one which does. -/
theorem outLoop_comp_pair {m : N.monoidal.tensorObj X Y ⟶ Z} {z z' : 𝟙 Z ⟶ 𝟙 Z}
    {x x' : 𝟙 X ⟶ 𝟙 X} {y y' : 𝟙 Y ⟶ 𝟙 Y}
    (h : outLoop m z = inLoop (pairLoop N.monoidal.toTensorAssociator x y) m)
    (h' : outLoop m z' = inLoop (pairLoop N.monoidal.toTensorAssociator x' y') m) :
    outLoop m (z ≫ z') =
      inLoop (pairLoop N.monoidal.toTensorAssociator (x ≫ x') (y ≫ y')) m := by
  rw [outLoop_comp, h, h', pairLoop_comp, inLoop_comp]

/-- Loops which pass a 1-cell to a tensor product compose to one which does. -/
theorem inLoop_comp_pair {d : Z ⟶ N.monoidal.tensorObj X Y} {z z' : 𝟙 Z ⟶ 𝟙 Z}
    {x x' : 𝟙 X ⟶ 𝟙 X} {y y' : 𝟙 Y ⟶ 𝟙 Y}
    (h : inLoop z d = outLoop d (pairLoop N.monoidal.toTensorAssociator x y))
    (h' : inLoop z' d = outLoop d (pairLoop N.monoidal.toTensorAssociator x' y')) :
    inLoop (z ≫ z') d =
      outLoop d (pairLoop N.monoidal.toTensorAssociator (x ≫ x') (y ≫ y')) := by
  rw [inLoop_comp, h, h', pairLoop_comp, outLoop_comp]

/-- A loop passes the multiplication onto the second wire if it does onto the first. -/
theorem outLoop_mul_pair_right (D : ModularObjectData N) {z : 𝟙 D.obj ⟶ 𝟙 D.obj}
    (h : outLoop D.mul z = inLoop (pairLoop N.monoidal.toTensorAssociator z (𝟙 _)) D.mul) :
    outLoop D.mul z = inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) z) D.mul := by
  rw [← cancel_mono D.braid.hom, outLoop_natural, inLoop_natural, outLoop_comp₂, h,
    ← outLoop_whiskerRight, ← inLoop_bApp, ← inLoop_comp₁]

end Pass

section Passing

/-- **The loops of the anomaly pass** the pants and the copants, onto either wire. -/
theorem anomalyLoops_pass : ∀ z ∈ anomalyLoops φ ⟨⟩,
    (outLoop (φ.sentence m) z =
        inLoop (pairLoop N.monoidal.toTensorAssociator z (𝟙 _)) (φ.sentence m) ∧
      outLoop (φ.sentence m) z =
        inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) z) (φ.sentence m)) ∧
    (inLoop z (φ.sentence RibbonGen₁.Δ) =
        outLoop (φ.sentence RibbonGen₁.Δ) (pairLoop N.monoidal.toTensorAssociator z (𝟙 _)) ∧
      inLoop z (φ.sentence RibbonGen₁.Δ) =
        outLoop (φ.sentence RibbonGen₁.Δ) (pairLoop N.monoidal.toTensorAssociator (𝟙 _) z)) := by
  let D := φ.braidedData
  have hR : D.IsRibbon := (isModular_braidedData φ).1
  have hB := biadjointLaw_of_isRibbon hR
  have key : ∀ z ∈ anomalyLoops φ ⟨⟩, outLoop D.mul z =
      inLoop (pairLoop N.monoidal.toTensorAssociator z (𝟙 _)) D.mul := by
    obtain ⟨e, e'⟩ := paragraph_anomalyCylinder φ
    refine anomalyLoops_induction φ ?_ ?_ ?_ fun x y hx hy => ?_
    · rw [e]
      exact bubble_mul D (rigidityLaw_of_isRibbon hR) hB _
    · rw [e']
      exact bubble_mul D (rigidityLaw_of_isRibbon hR) hB _
    · exact (outLoop_id _).trans ((congrArg (inLoop · _) (pairLoop_id _)).trans (inLoop_id _)).symm
    · exact (outLoop_comp_pair hx hy).trans
        (congrArg (fun t => inLoop (pairLoop _ _ t) D.mul) (Category.id_comp _))
  intro z hz
  have h := key z hz
  have h' := outLoop_mul_pair_right D (z := z) h
  exact ⟨⟨h, h'⟩, inLoop_eq_outLoop_of_adjoint hB.1.2 h,
    inLoop_eq_outLoop_of_adjoint hB.1.2 h'⟩

/-- The pants are carried and cocarried. -/
theorem isCarried_m :
    IsCarried φ (anomalyLoops φ) m ∧ IsCocarried φ (anomalyLoops φ) m := by
  refine ⟨isCarried_word (isLoopFamily_anomalyLoops φ) fun y hy => ?_,
    isCocarried_word (isLoopFamily_anomalyLoops φ) ?_⟩
  · exact ⟨_, ⟨y, hy, _, (isLoopFamily_anomalyLoops φ).id_mem ⟨⟩, rfl⟩,
      (anomalyLoops_pass y hy).1.1.symm⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨_, (isLoopFamily_anomalyLoops φ).comp_mem ⟨⟩ x hx y hy, ?_⟩
    exact (outLoop_comp_pair (anomalyLoops_pass x hx).1.1 (anomalyLoops_pass y hy).1.2).trans
      (congrArg₂ (fun s t => inLoop (pairLoop _ s t) (φ.sentence m)) (Category.comp_id _)
        (Category.id_comp _))

/-- The copants are carried and cocarried. -/
theorem isCarried_copants :
    IsCarried φ (anomalyLoops φ) RibbonGen₁.Δ ∧ IsCocarried φ (anomalyLoops φ) RibbonGen₁.Δ := by
  refine ⟨isCarried_word (isLoopFamily_anomalyLoops φ) ?_,
    isCocarried_word (isLoopFamily_anomalyLoops φ) fun x hx => ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨_, (isLoopFamily_anomalyLoops φ).comp_mem ⟨⟩ x hx y hy, ?_⟩
    exact (inLoop_comp_pair (anomalyLoops_pass x hx).2.1 (anomalyLoops_pass y hy).2.2).trans
      (congrArg₂ (fun s t => outLoop (φ.sentence RibbonGen₁.Δ) (pairLoop _ s t))
        (Category.comp_id _) (Category.id_comp _))
  · exact ⟨_, ⟨x, hx, _, (isLoopFamily_anomalyLoops φ).id_mem ⟨⟩, rfl⟩,
      (anomalyLoops_pass x hx).2.1.symm⟩

/-- The cup is cocarried and the cap is carried. -/
theorem isCocarried_u :
    IsCocarried φ (anomalyLoops φ) RibbonGen₁.u ∧ IsCarried φ (anomalyLoops φ) RibbonGen₁.e :=
  ⟨isCocarried_word (isLoopFamily_anomalyLoops φ) (by
      rintro _ rfl
      exact ⟨_, (isLoopFamily_anomalyLoops φ).id_mem ⟨⟩,
        (outLoop_id _).trans (inLoop_id _).symm⟩),
    isCarried_word (isLoopFamily_anomalyLoops φ) (by
      rintro _ rfl
      exact ⟨_, (isLoopFamily_anomalyLoops φ).id_mem ⟨⟩,
        (inLoop_id _).trans (outLoop_id _).symm⟩)⟩

end Passing

section Comparison

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}
  {ψ : braidedPresentation.{0}.Model B.toSymMonBicat} (π : ModelComparison φ ψ)

/-- The image of the loop is a shift of the cylinder by `v` at the circle. -/
def IsCircleShift (z : 𝟙 (φ.obj ⟨⟩) ⟶ 𝟙 (φ.obj ⟨⟩))
    (v : ConnectedComponents (B.obj (ψ.obj ⟨⟩)).manifold.carrier →₀ ℤ) : Prop :=
  IsSeamShift (B.hom₂ (π.map (f := one A) (g := one A) z))
    (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩)))) v)

/-- The loop is carried to shifts of the same total. -/
def KeepsTotal {a b : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
    {f : BinarySentence braidedPresentation.{0}.gen₁ a b}
    (F : (𝟙 (φ.obj ⟨⟩) ⟶ 𝟙 (φ.obj ⟨⟩)) → (φ.sentence f ⟶ φ.sentence f)) : Prop :=
  ∀ z v, IsCircleShift π z v → ∃ u, IsSeamShift (B.hom₂ (π.map (F z))) u ∧
    componentSum u univ = componentSum v univ

variable (hφ : IsParagraphFull φ) (hdet : ∀ A A', WeightsDetermine A A')
  (hloc : ∀ A A', GluingLocality A A') (hall : ∀ A A', HasAllShifts A A')
  (hh : ∀ A A' A'', HorizontalGluingLocality A A' A'')
  {v₀ : ConnectedComponents (B.obj (ψ.obj ⟨⟩)).manifold.carrier →₀ ℤ}
  (hv₀ : componentSum v₀ univ ≠ 0)
  (hξ : IsSeamShift (B.hom₂ (ψ.paragraph anomalyCylinder))
    (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩)))) v₀))

section Circle

include hφ hdet hloc hall

/-- Shifts of the cylinder add. -/
theorem IsCircleShift.comp {z z' : 𝟙 (φ.obj ⟨⟩) ⟶ 𝟙 (φ.obj ⟨⟩)}
    {v v' : ConnectedComponents (B.obj (ψ.obj ⟨⟩)).manifold.carrier →₀ ℤ}
    (h : IsCircleShift π z v) (h' : IsCircleShift π z' v') :
    IsCircleShift π (z ≫ z') (v + v') := by
  have := IsSeamShift.comp hdet hloc hall h h'
  exact (congrArg (fun t => IsSeamShift (B.hom₂ t) _)
    (π.map_comp hφ (f := one A) (g := one A) (h := one A) z z').symm).mp
    (this.congr (pushComponents_add _ v v').symm)

include hξ

/-- The inverse anomaly is the opposite shift. -/
theorem isCircleShift_inverse :
    IsCircleShift π (φ.paragraph inverseAnomalyCylinder) (-v₀) := by
  obtain ⟨κ, hκ⟩ := exists_seamShiftCell hall (𝟙 (ψ.obj ⟨⟩))
    (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩)))) (-v₀))
  have hc := IsSeamShift.comp hdet hloc hall hκ hξ
  have h1 := (hc.congr ((pushComponents_add _ _ _).symm.trans
    ((congrArg (pushComponents _) (neg_add_cancel v₀)).trans (pushComponents_zero _)))).unique
      hdet hloc hall (isSeamShift_id _)
  obtain ⟨e, e'⟩ := paragraph_anomalyCylinder φ
  have hm : φ.paragraph anomalyCylinder ≫ φ.paragraph inverseAnomalyCylinder = 𝟙 _ := by
    rw [e, e']
    exact (bubble_twistInv_comp_bubble_twist (isModular_braidedData φ)).2
  have h2 : ψ.paragraph anomalyCylinder ≫ π.map (φ.paragraph inverseAnomalyCylinder) = 𝟙 _ := by
    exact ((congrArg (fun t => t ≫ π.map (φ.paragraph inverseAnomalyCylinder))
      (π.map_paragraph anomalyCylinder).symm).trans (π.map_comp hφ _ _).symm).trans
        ((congrArg π.map hm).trans (π.map_id (one A)))
  have h3 : κ = π.map (φ.paragraph inverseAnomalyCylinder) :=
    (Category.comp_id κ).symm.trans ((congrArg (κ ≫ ·) h2.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans (Category.id_comp _))))
  exact (congrArg (fun t => IsSeamShift (B.hom₂ t) _) h3).mp hκ

include hv₀

/-- **A loop of the anomaly is a shift, determined by its total.** -/
theorem exists_isCircleShift : (∀ z ∈ anomalyLoops φ ⟨⟩, ∃ v, IsCircleShift π z v) ∧
    ∀ z ∈ anomalyLoops φ ⟨⟩, ∀ z' ∈ anomalyLoops φ ⟨⟩, ∀ v v', IsCircleShift π z v →
      IsCircleShift π z' v' → componentSum v univ = componentSum v' univ → z = z' := by
  obtain ⟨e, e'⟩ := paragraph_anomalyCylinder φ
  have hb := bubble_twistInv_comp_bubble_twist (isModular_braidedData φ)
  let U : (End (𝟙 (φ.obj ⟨⟩)))ˣ :=
    ⟨End.of (φ.paragraph anomalyCylinder), End.of (φ.paragraph inverseAnomalyCylinder),
      (by change φ.paragraph inverseAnomalyCylinder ≫ φ.paragraph anomalyCylinder = 𝟙 _
          rw [e, e']; exact hb.1),
      (by change φ.paragraph anomalyCylinder ≫ φ.paragraph inverseAnomalyCylinder = 𝟙 _
          rw [e, e']; exact hb.2)⟩
  have hU : ∀ n : ℤ, ∃ v, IsCircleShift π (U ^ n : (End (𝟙 (φ.obj ⟨⟩)))ˣ).val v ∧
      componentSum v univ = n * componentSum v₀ univ := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_, by simp [componentSum_zero]⟩
      exact (congrArg (fun t => IsSeamShift (B.hom₂ t) _) (π.map_id (one A)).symm).mp
        ((isSeamShift_id _).congr (pushComponents_zero _).symm)
    | succ n ih =>
      obtain ⟨v, hv, hn⟩ := ih
      have hξ' : IsCircleShift π (φ.paragraph anomalyCylinder) v₀ := by
        exact (congrArg (fun t => IsSeamShift (B.hom₂ t) _)
          (π.map_paragraph anomalyCylinder).symm).mp hξ
      refine ⟨v₀ + v, ?_, by rw [componentSum_add, hn]; ring⟩
      rw [zpow_add_one, Units.val_mul]
      exact hξ'.comp π hφ hdet hloc hall hv
    | pred n ih =>
      obtain ⟨v, hv, hn⟩ := ih
      refine ⟨-v₀ + v, ?_, by rw [componentSum_add, componentSum_neg, hn]; ring⟩
      rw [zpow_sub_one, Units.val_mul]
      exact (isCircleShift_inverse π hφ hdet hloc hall hξ).comp π hφ hdet hloc hall hv
  have hz : ∀ z ∈ anomalyLoops φ ⟨⟩, ∃ n : ℤ, z = (U ^ n : (End (𝟙 (φ.obj ⟨⟩)))ˣ).val :=
    anomalyLoops_induction φ ⟨1, by rw [zpow_one]⟩ ⟨-1, (by rw [zpow_neg_one]; rfl)⟩
      ⟨0, (by rw [zpow_zero]; rfl)⟩ fun x y ⟨i, hi⟩ ⟨j, hj⟩ =>
        ⟨j + i, by rw [zpow_add, Units.val_mul, ← hi, ← hj]; rfl⟩
  refine ⟨fun z h => ?_, fun z h z' h' v v' hv hv' he => ?_⟩
  · obtain ⟨n, rfl⟩ := hz z h
    exact ⟨_, (hU n).choose_spec.1⟩
  · have total : ∀ {x : 𝟙 (φ.obj ⟨⟩) ⟶ 𝟙 (φ.obj ⟨⟩)} {s t}, IsCircleShift π x s →
        IsCircleShift π x t → componentSum s univ = componentSum t univ := fun {x s t} hs ht => by
      have := IsSeamShift.componentSum_univ_right hdet hloc hall hs ht
        (η := 𝟙 (𝟙 (ψ.obj ⟨⟩))) rfl
      exact (componentSum_pushComponents_univ _ s).symm.trans
        (this.trans (componentSum_pushComponents_univ _ t))
    obtain ⟨n, rfl⟩ := hz z h
    obtain ⟨n', rfl⟩ := hz z' h'
    obtain ⟨w, hw, hwn⟩ := hU n
    obtain ⟨w', hw', hwn'⟩ := hU n'
    rw [total hv hw, total hv' hw', hwn, hwn'] at he
    rw [mul_right_cancel₀ hv₀ he]

variable {a b : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
  {f g : BinarySentence braidedPresentation.{0}.gen₁ a b}

/-- Composites with shifts of one kind at the target determine their loops. -/
theorem eq_of_map_comp_right (η : φ.sentence f ⟶ φ.sentence g)
    {F : (𝟙 (φ.obj ⟨⟩) ⟶ 𝟙 (φ.obj ⟨⟩)) → (φ.sentence g ⟶ φ.sentence g)} (hF : KeepsTotal π F)
    {z z'} (hz : z ∈ anomalyLoops φ ⟨⟩) (hz' : z' ∈ anomalyLoops φ ⟨⟩)
    (he : π.map (η ≫ F z) = π.map (η ≫ F z')) : z = z' := by
  obtain ⟨hex, hinj⟩ := exists_isCircleShift π hφ hdet hloc hall hv₀ hξ
  obtain ⟨v, hv⟩ := hex z hz
  obtain ⟨v', hv'⟩ := hex z' hz'
  obtain ⟨u, hu, hut⟩ := hF z v hv
  obtain ⟨u', hu', hut'⟩ := hF z' v' hv'
  refine hinj z hz z' hz' v v' hv hv' ?_
  rw [π.map_comp hφ, π.map_comp hφ] at he
  rw [← hut, ← hut']
  exact hu.componentSum_univ_right hdet hloc hall hu' he

/-- Composites with shifts of one kind at the source determine their loops. -/
theorem eq_of_map_comp_left (η : φ.sentence f ⟶ φ.sentence g)
    {F : (𝟙 (φ.obj ⟨⟩) ⟶ 𝟙 (φ.obj ⟨⟩)) → (φ.sentence f ⟶ φ.sentence f)} (hF : KeepsTotal π F)
    {z z'} (hz : z ∈ anomalyLoops φ ⟨⟩) (hz' : z' ∈ anomalyLoops φ ⟨⟩)
    (he : π.map (F z ≫ η) = π.map (F z' ≫ η)) : z = z' := by
  obtain ⟨hex, hinj⟩ := exists_isCircleShift π hφ hdet hloc hall hv₀ hξ
  obtain ⟨v, hv⟩ := hex z hz
  obtain ⟨v', hv'⟩ := hex z' hz'
  obtain ⟨u, hu, hut⟩ := hF z v hv
  obtain ⟨u', hu', hut'⟩ := hF z' v' hv'
  refine hinj z hz z' hz' v v' hv hv' ?_
  rw [π.map_comp hφ, π.map_comp hφ] at he
  rw [← hut, ← hut']
  exact hu.componentSum_univ_left hdet hloc hall hu' he

/-- The shifts of a word of 2-morphisms whose target has shifts of one kind only. -/
theorem word_unique_right (hf : IsEndGenerated φ (anomalyLoops φ) f)
    {F : (𝟙 (φ.obj ⟨⟩) ⟶ 𝟙 (φ.obj ⟨⟩)) → (φ.sentence g ⟶ φ.sentence g)} (hF : KeepsTotal π F)
    (hg : ∀ k ∈ sentenceShifts φ (anomalyLoops φ) g, ∃ z ∈ anomalyLoops φ ⟨⟩, F z = k)
    (e : BinaryWord₂ braidedPresentation.{0}.gen₂ f g) :
    ∀ v ∈ atomShifts φ (anomalyLoops φ) (.word e),
      ∀ v' ∈ atomShifts φ (anomalyLoops φ) (.word e), π.map v = π.map v' → v = v' := by
  have hL := isLoopFamily_anomalyLoops φ
  have key : ∀ v ∈ atomShifts φ (anomalyLoops φ) (.word e), ∃ z ∈ anomalyLoops φ ⟨⟩,
      v = φ.paragraph (.single (.word e)) ≫ F z := by
    intro v hv
    rw [atomShifts] at hv
    obtain ⟨l, hl, m, hm, rfl⟩ := hv
    obtain ⟨k, hk, ek⟩ := hf.exists_comp_eq hL (φ.paragraph (.single (.word e))) l hl
    obtain ⟨z, hz, ez⟩ := hg _ (comp_mem_sentenceShifts hL g k hk m hm)
    exact ⟨z, hz, (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ m) ek).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun t => φ.paragraph (.single (.word e)) ≫ t) ez.symm)))⟩
  intro v hv v' hv' he
  obtain ⟨z, hz, rfl⟩ := key v hv
  obtain ⟨z', hz', rfl⟩ := key v' hv'
  rw [eq_of_map_comp_right π hφ hdet hloc hall hv₀ hξ _ hF hz hz' he]

/-- The shifts of a word of 2-morphisms whose source has shifts of one kind only. -/
theorem word_unique_left (hg : IsEndGenerated φ (anomalyLoops φ) g)
    {F : (𝟙 (φ.obj ⟨⟩) ⟶ 𝟙 (φ.obj ⟨⟩)) → (φ.sentence f ⟶ φ.sentence f)} (hF : KeepsTotal π F)
    (hf : ∀ k ∈ sentenceShifts φ (anomalyLoops φ) f, ∃ z ∈ anomalyLoops φ ⟨⟩, F z = k)
    (e : BinaryWord₂ braidedPresentation.{0}.gen₂ f g) :
    ∀ v ∈ atomShifts φ (anomalyLoops φ) (.word e),
      ∀ v' ∈ atomShifts φ (anomalyLoops φ) (.word e), π.map v = π.map v' → v = v' := by
  have hL := isLoopFamily_anomalyLoops φ
  have key : ∀ v ∈ atomShifts φ (anomalyLoops φ) (.word e), ∃ z ∈ anomalyLoops φ ⟨⟩,
      v = F z ≫ φ.paragraph (.single (.word e)) := by
    intro v hv
    rw [atomShifts] at hv
    obtain ⟨l, hl, m, hm, rfl⟩ := hv
    obtain ⟨k, hk, ek⟩ := hg.exists_eq_comp hL (φ.paragraph (.single (.word e))) m hm
    obtain ⟨z, hz, ez⟩ := hf _ (comp_mem_sentenceShifts hL f l hl k hk)
    exact ⟨z, hz, (congrArg (l ≫ ·) ek).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ φ.paragraph (.single (.word e))) ez.symm))⟩
  intro v hv v' hv' he
  obtain ⟨z, hz, rfl⟩ := key v hv
  obtain ⟨z', hz', rfl⟩ := key v' hv'
  rw [eq_of_map_comp_left π hφ hdet hloc hall hv₀ hξ _ hF hz hz' he]

/-- A comparison is one-to-one on shifts of one kind. -/
theorem injOn_of_keepsTotal
    {F : (𝟙 (φ.obj ⟨⟩) ⟶ 𝟙 (φ.obj ⟨⟩)) → (φ.sentence f ⟶ φ.sentence f)} (hF : KeepsTotal π F)
    (hf : ∀ k ∈ sentenceShifts φ (anomalyLoops φ) f, ∃ z ∈ anomalyLoops φ ⟨⟩, F z = k) :
    InjOn π.map (sentenceShifts φ (anomalyLoops φ) f) := by
  intro k hk k' hk' he
  obtain ⟨z, hz, rfl⟩ := hf k hk
  obtain ⟨z', hz', rfl⟩ := hf k' hk'
  rw [eq_of_map_comp_right π hφ hdet hloc hall hv₀ hξ (𝟙 _) hF hz hz'
    ((congrArg π.map (Category.id_comp _)).trans
      (he.trans (congrArg π.map (Category.id_comp _)).symm))]

end Circle

section Keeps

include hφ hdet hloc hall hh

/-- A loop at the source keeps totals. -/
theorem keepsTotal_inLoop {b : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
    (f : BinarySentence braidedPresentation.{0}.gen₁ A b) :
    KeepsTotal π fun z => inLoop z (φ.sentence f) := by
  intro z v hv
  refine ⟨_, (π.map_inLoop hφ f z).symm ▸ isSeamShift_inLoop hdet hloc hall hh (ψ.sentence f) hv,
    componentSum_pushComponents_univ _ _⟩

/-- A loop at the target keeps totals. -/
theorem keepsTotal_outLoop {a : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
    (g : BinarySentence braidedPresentation.{0}.gen₁ a A) :
    KeepsTotal π fun z => outLoop (φ.sentence g) z := by
  intro z v hv
  refine ⟨_, (π.map_outLoop hφ g z).symm ▸ isSeamShift_outLoop hdet hloc hall hh (ψ.sentence g) hv,
    componentSum_pushComponents_univ _ _⟩

/-- A loop at a seam keeps totals. -/
theorem keepsTotal_seam {a c : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
    (f : BinarySentence braidedPresentation.{0}.gen₁ A c)
    (g : BinarySentence braidedPresentation.{0}.gen₁ a A) :
    KeepsTotal π (f := f.comp g) fun z => outLoop (φ.sentence g) z ▷ φ.sentence f := by
  intro z v hv
  obtain ⟨u, hu, ht⟩ := keepsTotal_outLoop π hφ hdet hloc hall hh g z v hv
  have h := hu.hcomp hdet hh (isSeamShift_id (ψ.sentence f))
  have he : π.map (f := f.comp g) (g := f.comp g) (outLoop (φ.sentence g) z ▷ φ.sentence f) =
      π.map (outLoop (φ.sentence g) z) ▷ ψ.sentence f ≫ ψ.sentence g ◁ 𝟙 (ψ.sentence f) := by
    exact (congrArg π.map (hcomp_id_right _).symm).trans
      ((π.map_hcomp hφ (𝟙 (φ.sentence f)) (outLoop (φ.sentence g) z)).trans
        (congrArg (fun t => π.map (outLoop (φ.sentence g) z) ▷ ψ.sentence f ≫ ψ.sentence g ◁ t)
          (π.map_id f)))
  refine ⟨_, (congrArg (fun t => IsSeamShift (B.hom₂ t) _) he.symm).mp h, ?_⟩
  rw [pushComponents_zero]
  exact (congrArg (componentSum · univ) (add_zero _)).trans
    ((componentSum_pushComponents_univ _ u).trans ht)

end Keeps

section Words

include hφ hdet hloc hall hv₀ hξ

/-- The loops of the anomaly lie over the class of the identity. -/
theorem loopsOverId_anomalyLoops : LoopsOverId π (anomalyLoops φ) := by
  rintro ⟨⟩ z hz
  obtain ⟨v, hv⟩ := (exists_isCircleShift π hφ hdet hloc hall hv₀ hξ).1 z hz
  exact IsSeamShift.bordismClass hv

/-- **The comparison is one-to-one on the shifts of words.** -/
theorem injOn_wordShifts : ∀ (a : FreeMonoidalCategory braidedPresentation.{0}.gen₀),
    InjOn (π.map (f := .word (.sym (.id a))) (g := .word (.sym (.id a))))
      (wordShifts φ (anomalyLoops φ) a)
  | .of ⟨⟩ => fun z hz z' hz' he => by
    obtain ⟨hex, hinj⟩ := exists_isCircleShift π hφ hdet hloc hall hv₀ hξ
    obtain ⟨v, hv⟩ := hex z hz
    obtain ⟨v', hv'⟩ := hex z' hz'
    refine hinj z hz z' hz' v v' hv hv' ?_
    exact (componentSum_pushComponents_univ _ v).symm.trans
      ((IsSeamShift.componentSum_univ_right hdet hloc hall hv hv' (η := 𝟙 (𝟙 (ψ.obj ⟨⟩)))
        (congrArg (fun t => 𝟙 (𝟙 (ψ.obj ⟨⟩)) ≫ t) he)).trans
          (componentSum_pushComponents_univ _ v'))
  | .unit => fun z hz z' hz' _ => hz.trans hz'.symm
  | .tensor a a' => by
    rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩ he
    have hc := sameClass_wordShift hφ
      (loopsOverId_anomalyLoops π hφ hdet hloc hall hv₀ hξ)
    have h₁ : pairLoop B.toSymMonBicat.monoidal.toTensorAssociator
        (π.map (f := .word (.sym (.id a))) (g := .word (.sym (.id a))) x)
        (π.map (f := .word (.sym (.id a'))) (g := .word (.sym (.id a'))) y) =
      pairLoop B.toSymMonBicat.monoidal.toTensorAssociator
        (π.map (f := .word (.sym (.id a))) (g := .word (.sym (.id a))) x')
        (π.map (f := .word (.sym (.id a'))) (g := .word (.sym (.id a'))) y') :=
      (π.map_pairLoop hφ x y).symm.trans (he.trans (π.map_pairLoop hφ x' y'))
    let T : BinarySentence braidedPresentation.{0}.gen₁ (a.tensor a') (a.tensor a') :=
      .tensor (.word (.sym (.id a))) (.word (.sym (.id a')))
    have htame : TameClass ψ (𝟙 (ψ.sentence T)) := tameClass_of_isIso _ inferInstance
    have h₂ := sameClass_tensor (ψ := ψ) (hc a x hx) (hc a' y hy)
    rw [tensorMap₂_id] at h₂
    obtain ⟨ex, ey⟩ := tensor_unique_of_weights hdet _ _ _ _
      (tameClass_over h₂.symm htame) ((hc a x hx).trans (hc a x' hx').symm)
      ((hc a' y hy).trans (hc a' y' hy').symm)
      ((Iso.cancel_iso_hom_right _ _ _).1 ((Iso.cancel_iso_inv_left _ _ _).1 h₁))
    rw [injOn_wordShifts a hx hx' ex, injOn_wordShifts a' hy hy' ey]

end Words

section Main

include hφ hdet hloc hall hv₀ hξ

/-- The comparison is one-to-one on loops at the source of an invertible 1-cell. -/
theorem injOn_of_isCarried {a b : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
    {f : BinarySentence braidedPresentation.{0}.gen₁ a b}
    (hf : IsCarried φ (anomalyLoops φ) f) (g : ψ.word b ⟶ ψ.word a)
    (k : 𝟙 (ψ.word a) ≅ ψ.sentence f ≫ g) :
    InjOn π.map (sentenceShifts φ (anomalyLoops φ) f) := by
  intro l hl l' hl' he
  obtain ⟨x, hx, rfl⟩ := hf l hl
  obtain ⟨x', hx', rfl⟩ := hf l' hl'
  replace he := (π.map_inLoop hφ f x).symm.trans (he.trans (π.map_inLoop hφ f x'))
  exact congrArg (inLoop · _) (injOn_wordShifts π hφ hdet hloc hall hv₀ hξ a hx hx'
    (whiskerRight_injective _ g k ((Iso.cancel_iso_hom_right _ _ _).1
      ((Iso.cancel_iso_inv_left _ _ _).1 he))))

include hh

/-- **The comparison is one-to-one on the shifts of every word.** -/
theorem injOn_shifts_word {a b : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
    (w : BinaryWord₁ braidedPresentation.{0}.gen₁ a b) :
    InjOn π.map (sentenceShifts φ (anomalyLoops φ) (.word w)) := by
  have hL := isLoopFamily_anomalyLoops φ
  cases w with
  | sym s =>
    exact injOn_of_isCarried π hφ hdet hloc hall hv₀ hξ (isCarried_sym hL s).1 _
      (B.toSymMonBicat.evalSymbolUnit ψ.obj _ (fun _ => Iso.refl _) s)
  | symInv s =>
    exact injOn_of_isCarried π hφ hdet hloc hall hv₀ hξ (isCarried_sym hL s).2 _
      (B.toSymMonBicat.evalSymbolCounit ψ.obj _ (fun _ => Iso.refl _) s).symm
  | gen x =>
    cases x with
    | pants =>
      exact injOn_of_keepsTotal π hφ hdet hloc hall hv₀ hξ
        (keepsTotal_outLoop π hφ hdet hloc hall hh m) isCarried_m.2
    | copants =>
      exact injOn_of_keepsTotal π hφ hdet hloc hall hv₀ hξ
        (keepsTotal_inLoop π hφ hdet hloc hall hh RibbonGen₁.Δ) isCarried_copants.1
    | cup =>
      exact injOn_of_keepsTotal π hφ hdet hloc hall hv₀ hξ
        (keepsTotal_outLoop π hφ hdet hloc hall hh RibbonGen₁.u) isCocarried_u.1
    | cap =>
      exact injOn_of_keepsTotal π hφ hdet hloc hall hv₀ hξ
        (keepsTotal_inLoop π hφ hdet hloc hall hh RibbonGen₁.e) isCocarried_u.2

/-- **The field `word_unique`**: the shifts of a word of 2-morphisms with one image have one
value, if the comparison is one-to-one on the shifts of sentences. -/
theorem word_unique_anomalyLoops
    (hinj : ∀ ⦃a b : FreeMonoidalCategory braidedPresentation.{0}.gen₀⦄
      (f : BinarySentence braidedPresentation.{0}.gen₁ a b),
      InjOn π.map (sentenceShifts φ (anomalyLoops φ) f))
    ⦃a b : FreeMonoidalCategory braidedPresentation.{0}.gen₀⦄
    ⦃f g : BinarySentence braidedPresentation.{0}.gen₁ a b⦄
    (e : BinaryWord₂ braidedPresentation.{0}.gen₂ f g) :
    ∀ v ∈ atomShifts φ (anomalyLoops φ) (.word e),
      ∀ v' ∈ atomShifts φ (anomalyLoops φ) (.word e), π.map v = π.map v' → v = v' := by
  have hL := isLoopFamily_anomalyLoops φ
  have key : ∀ (E : φ.sentence f ≅ φ.sentence g), SlidesTo φ (anomalyLoops φ) f g E →
      φ.paragraph (.single (.word e)) = E.hom →
      ∀ v ∈ atomShifts φ (anomalyLoops φ) (.word e),
        ∀ v' ∈ atomShifts φ (anomalyLoops φ) (.word e), π.map v = π.map v' → v = v' := by
    intro E hs hE v hv v' hv' he
    have hk : ∀ v ∈ atomShifts φ (anomalyLoops φ) (.word e),
        ∃ k ∈ sentenceShifts φ (anomalyLoops φ) g, v = E.hom ≫ k := by
      intro v hv
      rw [atomShifts] at hv
      obtain ⟨l, hl, m, hm, rfl⟩ := hv
      exact ⟨_, comp_mem_sentenceShifts hL g _ (hs l hl) m hm,
        (congrArg (fun t => l ≫ t ≫ m) hE).trans (by simp)⟩
    obtain ⟨k, hk₁, rfl⟩ := hk v hv
    obtain ⟨k', hk₁', rfl⟩ := hk v' hv'
    rw [π.map_comp hφ, π.map_comp hφ] at he
    have := congrArg (π.map E.inv ≫ ·) he
    simp only [← Category.assoc, ← π.map_comp hφ, E.inv_hom_id, Category.id_comp] at this
    rw [hinj g hk₁ hk₁' this]
  cases e with
  | sym x => exact key _ (slidesTo_symbol hL x).1 rfl
  | symInv x => exact key _ (slidesTo_symbol hL x).2 rfl
  | gen x =>
    have one_ := fun a => (isCocarried_sym (φ := φ) hL (.id a)).1
    have ends : ∀ {a b} {f : BinarySentence braidedPresentation.{0}.gen₁ a b},
        IsCocarried φ (anomalyLoops φ) f → IsEndGenerated φ (anomalyLoops φ) f :=
      fun h => h.isEndGenerated hL
    have hmA : IsCocarried φ (anomalyLoops φ) (m.tensor (one A)) :=
      isCocarried_tensor isCarried_m.2 (one_ A)
    have hAm : IsCocarried φ (anomalyLoops φ) ((one A).tensor m) :=
      isCocarried_tensor (one_ A) isCarried_m.2
    have hα : IsCocarried φ (anomalyLoops φ) (m.comp (m.tensor (one A))) :=
      isCocarried_comp hL isCarried_m.2 hmA
    have hα' : IsCocarried φ (anomalyLoops φ) ((m.comp ((one A).tensor m)).comp RibbonGen₁.a) :=
      isCocarried_comp hL (isCocarried_comp hL isCarried_m.2 hAm) (isCocarried_sym hL _).1
    have hl : IsCocarried φ (anomalyLoops φ) (m.comp (RibbonGen₁.u.tensor (one A))) :=
      isCocarried_comp hL isCarried_m.2 (isCocarried_tensor isCocarried_u.1 (one_ A))
    have hr : IsCocarried φ (anomalyLoops φ) (m.comp ((one A).tensor RibbonGen₁.u)) :=
      isCocarried_comp hL isCarried_m.2 (isCocarried_tensor (one_ A) isCocarried_u.1)
    have hσ : IsCocarried φ (anomalyLoops φ) (m.comp σ) :=
      isCocarried_comp hL isCarried_m.2 (isCocarried_sym hL _).1
    have right : ∀ {a : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
        {f g : BinarySentence braidedPresentation.{0}.gen₁ a A}
        (_ : IsEndGenerated φ (anomalyLoops φ) f) (_ : IsCocarried φ (anomalyLoops φ) g)
        (e : BinaryWord₂ braidedPresentation.{0}.gen₂ f g),
        ∀ v ∈ atomShifts φ (anomalyLoops φ) (.word e),
          ∀ v' ∈ atomShifts φ (anomalyLoops φ) (.word e), π.map v = π.map v' → v = v' :=
      fun {_ f g} hf hg => word_unique_right π hφ hdet hloc hall hv₀ hξ hf
        (keepsTotal_outLoop π hφ hdet hloc hall hh g) hg
    have hmd : IsCocarried φ (anomalyLoops φ) (m.comp RibbonGen₁.Δ) :=
      isCocarried_comp hL isCarried_m.2 isCarried_copants.2
    cases x with
    | alpha => exact right (ends hα) hα' _
    | alphaInv => exact right (ends hα') hα _
    | lam => exact right (ends hl) (isCocarried_sym hL _).1 _
    | lamInv => exact right (isEndGenerated_word _) hl _
    | rho => exact right (ends hr) (isCocarried_sym hL _).2 _
    | rhoInv => exact right (isEndGenerated_word _) hr _
    | beta => exact right (isEndGenerated_word _) hσ _
    | betaInv => exact right (ends hσ) isCarried_m.2 _
    | theta => exact right (isEndGenerated_word _) (one_ A) _
    | thetaInv => exact right (isEndGenerated_word _) (one_ A) _
    | epsilon => exact right (ends hmd) (one_ A) _
    | epsilonDagger => exact right (isEndGenerated_word _) hmd _
    | mu => exact right (isEndGenerated_comp isCocarried_u.1 isCocarried_u.2) (one_ A) _
    | muDagger =>
      exact word_unique_left π hφ hdet hloc hall hv₀ hξ
        (isEndGenerated_comp isCocarried_u.1 isCocarried_u.2)
        (keepsTotal_outLoop π hφ hdet hloc hall hh (one A)) (one_ A) _
    | eta =>
      exact word_unique_right π hφ hdet hloc hall hv₀ hξ (isEndGenerated_word _)
        (keepsTotal_seam π hφ hdet hloc hall hh RibbonGen₁.Δ m)
        (exists_seam_loop hL isCarried_copants.1 isCarried_m.2) _
    | etaDagger =>
      exact word_unique_left π hφ hdet hloc hall hv₀ hξ (isEndGenerated_word _)
        (keepsTotal_seam π hφ hdet hloc hall hh RibbonGen₁.Δ m)
        (exists_seam_loop hL isCarried_copants.1 isCarried_m.2) _
    | nu =>
      exact word_unique_right π hφ hdet hloc hall hv₀ hξ (isEndGenerated_word _)
        (keepsTotal_seam π hφ hdet hloc hall hh RibbonGen₁.e RibbonGen₁.u)
        (exists_seam_loop hL isCocarried_u.2 isCocarried_u.1) _
    | nuDagger =>
      exact word_unique_left π hφ hdet hloc hall hv₀ hξ (isEndGenerated_word _)
        (keepsTotal_seam π hφ hdet hloc hall hh RibbonGen₁.e RibbonGen₁.u)
        (exists_seam_loop hL isCocarried_u.2 isCocarried_u.1) _

end Main

end Comparison


end BordismPresentation.Signature
