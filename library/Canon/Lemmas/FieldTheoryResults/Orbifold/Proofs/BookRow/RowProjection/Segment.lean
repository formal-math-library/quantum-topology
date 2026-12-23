/-
The segment of a row at a slot and its pipe.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SlotFlip
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Monodromy

/-!
# The segment of a slot

Between the two new triangles of the gaps a slot has two triangles, one with the bottom and one
with the top.  A line over the triangles at the bottom, or at the top, crosses three of the four
strands of the segment by vertices.  One flip brings the segment to the strands of a pipe, and so
the segment has maps to and from the pipe that carry the crossings of these two lines to those
of the pipe.  Another flip gives the crossing of the second sheet in which the line only crosses
the outer strands.

## Main definitions

* `FieldTheoryResults.Orbifold.segmentCross`: the crossings of the two lines.
* `FieldTheoryResults.Orbifold.segmentProj`, `segmentIncl`: the maps to and from the pipe.
* `FieldTheoryResults.Orbifold.outerProj`: the map from the strands crossed only on the outside.

## Main results

* `FieldTheoryResults.Orbifold.segmentProj_sigma`, `segmentIncl_sigma`, `outerProj_sigma`: the crossings.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

section Tail

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A I U₁ U₁' U₂ U₂' T : C}

/-- A map of the last two of four nested strands. -/
def onTail (A I : C) (h : U₁ ⊗ U₂ ⟶ U₁' ⊗ U₂') :
    (A ⊗ (I ⊗ U₁)) ⊗ U₂ ⟶ (A ⊗ (I ⊗ U₁')) ⊗ U₂' :=
  (α_ A (I ⊗ U₁) U₂).hom ≫ A ◁ ((α_ I U₁ U₂).hom ≫ I ◁ h ≫ (α_ I U₁' U₂').inv) ≫
    (α_ A (I ⊗ U₁') U₂').inv

/-- A map of the last two strands passes a line when it passes it alone. -/
theorem onTail_cross (a : A ⊗ T ⟶ T ⊗ A) (i : I ⊗ T ⟶ T ⊗ I) {x₁ : U₁ ⊗ T ⟶ T ⊗ U₁}
    {x₂ : U₂ ⊗ T ⟶ T ⊗ U₂} {y₁ : U₁' ⊗ T ⟶ T ⊗ U₁'} {y₂ : U₂' ⊗ T ⟶ T ⊗ U₂'}
    {h : U₁ ⊗ U₂ ⟶ U₁' ⊗ U₂'}
    (e : h ▷ T ≫ crossPair y₁ y₂ = crossPair x₁ x₂ ≫ T ◁ h) :
    onTail A I h ▷ T ≫ crossPair (crossPair a (crossPair i y₁)) y₂ =
      crossPair (crossPair a (crossPair i x₁)) x₂ ≫ T ◁ onTail A I h := by
  have n := crossPair_natural (f := 𝟙 I) (a := i) (a' := i) (by simp) e
  rw [id_tensorHom] at n
  have pb : ∀ {X Y Z : C} (p : X ⊗ T ⟶ T ⊗ X) (q : Y ⊗ T ⟶ T ⊗ Y) (r : Z ⊗ T ⟶ T ⊗ Z),
      (α_ X Y Z).inv ▷ T ≫ crossPair (crossPair p q) r =
        crossPair p (crossPair q r) ≫ T ◁ (α_ X Y Z).inv := fun p q r => by
    rw [← cancel_epi ((α_ _ _ _).hom ▷ T), ← reassoc_of% crossPair_assoc p q r,
      ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp
  have m : ((α_ I U₁ U₂).hom ≫ I ◁ h ≫ (α_ I U₁' U₂').inv) ▷ T ≫ crossPair (crossPair i y₁) y₂ =
      crossPair (crossPair i x₁) x₂ ≫
        T ◁ ((α_ I U₁ U₂).hom ≫ I ◁ h ≫ (α_ I U₁' U₂').inv) := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [pb, reassoc_of% n, reassoc_of% crossPair_assoc i x₁ x₂]
  have n' := crossPair_natural (f := 𝟙 A) (a := a) (a' := a) (by simp) m
  rw [id_tensorHom] at n'
  simp only [onTail, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    at n' ⊢
  rw [pb, reassoc_of% n', reassoc_of% crossPair_assoc a (crossPair i x₁) x₂]

variable [BraidedCategory C]

/-- A map of two strands with others between them, which pass the second in front. -/
def acrossMiddle (I : C) (h : U₁ ⊗ U₂ ⟶ U₁' ⊗ U₂') : U₁ ⊗ (I ⊗ U₂) ⟶ U₁' ⊗ (I ⊗ U₂') :=
  U₁ ◁ (β_ I U₂).hom ≫ (α_ U₁ U₂ I).inv ≫ h ▷ I ≫ (α_ U₁' U₂' I).hom ≫ U₁' ◁ (β_ I U₂').inv

/-- It passes a line that passes behind the middle when the map passes it alone. -/
theorem acrossMiddle_cross {x₁ : U₁ ⊗ T ⟶ T ⊗ U₁} {x₂ : U₂ ⊗ T ⟶ T ⊗ U₂}
    {y₁ : U₁' ⊗ T ⟶ T ⊗ U₁'} {y₂ : U₂' ⊗ T ⟶ T ⊗ U₂'} {h : U₁ ⊗ U₂ ⟶ U₁' ⊗ U₂'}
    (e : h ▷ T ≫ crossPair y₁ y₂ = crossPair x₁ x₂ ≫ T ◁ h) :
    acrossMiddle I h ▷ T ≫ crossPair y₁ (crossPair (β_ I T).hom y₂) =
      crossPair x₁ (crossPair (β_ I T).hom x₂) ≫ T ◁ acrossMiddle I h := by
  have b : (β_ I U₂').inv ▷ T ≫ crossPair (β_ I T).hom y₂ =
      crossPair y₂ (β_ I T).hom ≫ T ◁ (β_ I U₂').inv := by
    rw [← cancel_epi ((β_ I U₂').hom ▷ T), reassoc_of% braiding_crossPair (X := I) y₂,
      ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp
  have b₁ := crossPair_natural (f := 𝟙 U₁') (a := y₁) (a' := y₁) (by simp) b
  have b₂ := crossPair_natural (f := 𝟙 U₁) (a := x₁) (a' := x₁) (by simp)
    (braiding_crossPair (X := I) x₂)
  have n := crossPair_natural (g := 𝟙 I) (b := (β_ I T).hom) (b' := (β_ I T).hom) e (by simp)
  rw [tensorHom_id] at n
  rw [id_tensorHom] at b₁ b₂
  have pa := crossPair_assoc y₁ y₂ (β_ I T).hom
  have pb : (α_ U₁ U₂ I).inv ▷ T ≫ crossPair (crossPair x₁ x₂) (β_ I T).hom =
      crossPair x₁ (crossPair x₂ (β_ I T).hom) ≫ T ◁ (α_ U₁ U₂ I).inv := by
    rw [← cancel_epi ((α_ U₁ U₂ I).hom ▷ T),
      ← reassoc_of% crossPair_assoc x₁ x₂ (β_ I T).hom, ← comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    simp
  simp only [acrossMiddle, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [b₁, ← reassoc_of% pa, reassoc_of% n, reassoc_of% pb, reassoc_of% b₂]

end Tail

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  (S : C)

/-- **The crossings of a segment by the lines over the triangles at the bottom and at the top.** -/
def segmentCross : Fin 2 → (pipeStrands D S ⊗ D.T ⟶ D.T ⊗ pipeStrands D S) :=
  ![crossPair (crossPair D.vertex (crossPair (crossPair (β_ D.T D.T).inv (β_ D.T S).inv)
      (transpose D.T (D.Tᘁ : C) D.vertexBar))) (transpose D.T (D.Tᘁ : C) D.vertexBar),
    crossPair (crossPair D.vertexBar (crossPair (crossPair D.vertexBar (β_ S D.T).hom)
      (β_ (D.Tᘁ : C) D.T).hom)) (transpose D.T (D.Tᘁ : C) D.vertex)]

/-- The flip from a segment to the strands of a pipe passes the lines. -/
theorem segment_flipBack_cross (i : Fin 2) :
    onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ▷ D.T ≫ pipeCross D S i =
      segmentCross D S i ≫ D.T ◁ onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [pipeCross, segmentCross, Matrix.cons_val_zero]
    rw [← crossPair_braiding_inv (D.T ⊗ S) (D.Tᘁ : C), ← crossPair_braiding_inv D.T S]
    exact onTail_cross _ _ (dualFlip_vertexBar_cross D).1
  · simp only [pipeCross, segmentCross, Matrix.cons_val_one]
    exact onTail_cross _ _ (dualFlip_vertexBar_cross D).2

/-- The flip from the strands of a pipe to a segment passes the lines. -/
theorem segment_flip_cross (i : Fin 2) :
    onTail D.T (D.T ⊗ S) (dualFlip D D.vertex) ▷ D.T ≫ segmentCross D S i =
      pipeCross D S i ≫ D.T ◁ onTail D.T (D.T ⊗ S) (dualFlip D D.vertex) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [pipeCross, segmentCross, Matrix.cons_val_zero]
    rw [← crossPair_braiding_inv (D.T ⊗ S) (D.Tᘁ : C), ← crossPair_braiding_inv D.T S]
    exact onTail_cross _ _ (dualFlip_vertex_cross D).1
  · simp only [pipeCross, segmentCross, Matrix.cons_val_one]
    exact onTail_cross _ _ (dualFlip_vertex_cross D).2

variable [IsIdempotentComplete C]

/-- The inclusion of a pipe is a map of the crossings. -/
theorem pipeIncl_sigma (i : Fin 2) : pipeIncl D S ▷ D.T ≫ pipeCross D S i =
    (pipeObject D S).sigma i ≫ D.T ◁ pipeIncl D S := by
  have h := partSlide_pipe D S
  obtain ⟨i₀, i₁⟩ := h.incl_idem (pipeIncl_proj D S) (pipeProj_incl D S)
  refine Eq.trans ?_ (congrArg (fun f => f ≫ D.T ◁ pipeIncl D S) (pipeObject_sigma D S i)).symm
  change pipeIncl D S ▷ D.T ≫ pipeCross D S i =
    (pipeIncl D S ▷ D.T ≫ pipeCross D S i ≫ D.T ◁ pipeProj D S) ≫ D.T ◁ pipeIncl D S
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, pipeProj_incl]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h.fst.above, ← h.commute_crossing.2,
      ← comp_whiskerRight_assoc, i₁]
  · rw [h.idem_comm, MonoidalCategory.whiskerLeft_comp, reassoc_of% h.snd.above,
      ← h.commute_crossing.1, ← comp_whiskerRight_assoc, i₀]

/-- **The map of a segment to its pipe.** -/
def segmentProj : pipeStrands D S ⟶ (pipeObject D S).X :=
  onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ pipeProj D S

/-- **The map of a pipe to its segment.** -/
def segmentIncl : (pipeObject D S).X ⟶ pipeStrands D S :=
  pipeIncl D S ≫ onTail D.T (D.T ⊗ S) (dualFlip D D.vertex)

/-- **The map to the pipe carries the lines to the crossings of the pipe.** -/
theorem segmentProj_sigma (i : Fin 2) :
    segmentProj D S ▷ D.T ≫ (pipeObject D S).sigma i =
      segmentCross D S i ≫ D.T ◁ segmentProj D S := by
  exact (congrArg (· ≫ (pipeObject D S).sigma i) (comp_whiskerRight ..)).trans
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (pipeProj_sigma (D := D) S i)).trans
      ((Category.assoc ..).symm.trans ((congrArg (· ≫ _) (segment_flipBack_cross D S i)).trans
        ((Category.assoc ..).trans
          (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp ..).symm))))))

/-- **The map from the pipe carries the crossings of the pipe to the lines.** -/
theorem segmentIncl_sigma (i : Fin 2) :
    segmentIncl D S ▷ D.T ≫ segmentCross D S i =
      (pipeObject D S).sigma i ≫ D.T ◁ segmentIncl D S := by
  exact (congrArg (· ≫ segmentCross D S i) (comp_whiskerRight ..)).trans
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (segment_flip_cross D S i)).trans
      ((Category.assoc ..).symm.trans ((congrArg (· ≫ _) (pipeIncl_sigma D S i)).trans
        ((Category.assoc ..).trans
          (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp ..).symm))))))

/-- The flip round the slot from the strands crossed only outside to a segment. -/
def slitFlipAround : pipeStrands D S ⟶ pipeStrands D S :=
  (α_ D.T (innerPipe D S) (D.Tᘁ : C)).hom ≫
    D.T ◁ ((α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).hom ≫
      (α_ D.T S ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))).hom ≫ D.T ◁ (α_ S (D.Tᘁ : C) (D.Tᘁ : C)).inv ≫
        acrossMiddle (S ⊗ (D.Tᘁ : C)) (aroundFlip D) ≫
      D.T ◁ (α_ S (D.Tᘁ : C) (D.Tᘁ : C)).hom ≫ (α_ D.T S ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))).inv ≫
        (α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).inv) ≫
    (α_ D.T (innerPipe D S) (D.Tᘁ : C)).inv

omit [IsIdempotentComplete C] in
/-- The flip round the slot passes the line of the second sheet. -/
theorem slitFlipAround_cross :
    slitFlipAround D S ▷ D.T ≫ segmentCross D S 1 =
      innerCross D (innerPipe D S) ≫ D.T ◁ slitFlipAround D S := by
  have hv := acrossMiddle_cross (I := S ⊗ (D.Tᘁ : C)) (aroundFlip_cross D)
  rw [← crossPair_braiding S (D.Tᘁ : C)] at hv
  have pa : ∀ {X Y Z : C} (p : X ⊗ D.T ⟶ D.T ⊗ X) (q : Y ⊗ D.T ⟶ D.T ⊗ Y)
      (r : Z ⊗ D.T ⟶ D.T ⊗ Z), (α_ X Y Z).hom ▷ D.T ≫ crossPair p (crossPair q r) =
        crossPair (crossPair p q) r ≫ D.T ◁ (α_ X Y Z).hom := fun p q r =>
    (crossPair_assoc p q r).symm
  have pb : ∀ {X Y Z : C} (p : X ⊗ D.T ⟶ D.T ⊗ X) (q : Y ⊗ D.T ⟶ D.T ⊗ Y)
      (r : Z ⊗ D.T ⟶ D.T ⊗ Z), (α_ X Y Z).inv ▷ D.T ≫ crossPair (crossPair p q) r =
        crossPair p (crossPair q r) ≫ D.T ◁ (α_ X Y Z).inv := fun p q r => by
    rw [← cancel_epi ((α_ _ _ _).hom ▷ D.T), reassoc_of% pa p q r,
      ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp
  have inside : ∀ {X X' : C} {c : X ⊗ D.T ⟶ D.T ⊗ X} {c' : X' ⊗ D.T ⟶ D.T ⊗ X'} {f : X ⟶ X'}
      {Y : C} (p : Y ⊗ D.T ⟶ D.T ⊗ Y), f ▷ D.T ≫ c' = c ≫ D.T ◁ f →
      (Y ◁ f) ▷ D.T ≫ crossPair p c' = crossPair p c ≫ D.T ◁ (Y ◁ f) := fun p h => by
    simpa using crossPair_natural (f := 𝟙 _) (a := p) (a' := p) (by simp) h
  simp only [innerCross, segmentCross, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [← crossPair_braiding (D.T ⊗ S) (D.Tᘁ : C), ← crossPair_braiding D.T S]
  simp only [slitFlipAround, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [pb, reassoc_of% inside _ (pb _ _ _), reassoc_of% inside _ (pb _ _ _),
    reassoc_of% inside _ (inside _ (pa _ _ _)), reassoc_of% inside _ hv,
    reassoc_of% inside _ (inside _ (pb _ _ _)), reassoc_of% inside _ (pa _ _ _),
    reassoc_of% inside _ (pa _ _ _), reassoc_of% pa]

/-- **The map to a pipe from the strands that a line of the second sheet crosses only on the
outside.** -/
def outerProj : pipeStrands D S ⟶ (pipeObject D S).X :=
  slitFlipAround D S ≫ segmentProj D S

/-- **It carries that crossing to the crossing of the pipe.** -/
theorem outerProj_sigma :
    outerProj D S ▷ D.T ≫ (pipeObject D S).sigma 1 =
      innerCross D (innerPipe D S) ≫ D.T ◁ outerProj D S := by
  rw [outerProj, comp_whiskerRight, Category.assoc, segmentProj_sigma,
    reassoc_of% slitFlipAround_cross, MonoidalCategory.whiskerLeft_comp]

end FieldTheoryResults.Orbifold

end
