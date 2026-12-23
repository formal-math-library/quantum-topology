import Canon.Lemmas.CobordismLow.DimensionOne.BarCell
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Adjunctions in the bar construction and exact pairings

For a diagram `P` of categories over Segal's category with invertible Segal functors, an object
over `⟨4⟩` with an adjunction cell is the same as an exact pairing of the images of its second
and third step in the monoidal category `P⟨1⟩`. The faces opposite to the middle vertices fold
those opposite to the outer ones, so the two triangle composites are the two zigzags.

## Main results

* `CobordismLow.DualLink.nonempty_exactPairing_of_adjunctionData`: an adjunction cell gives an
  exact pairing.
* `CobordismLow.DualLink.exists_adjunctionData_of_exactPairing`: every exact pairing comes from
  an adjunction cell, and `CobordismLow.DualLink.exists_adjunctionData_faces`: with the
  coevaluation and the evaluation as unit and counit.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod Simplicial HigherCat

namespace CobordismLow.DualLink

variable {P : SegalGamma ⥤ Cat.{v, u}}

/-- The face of a triangle opposite to its last vertex is its first edge. -/
theorem triangle_face_two (a b c : Fin 5) (h : a ≤ b) (h' : b ≤ c) :
    triangle a b c h h' ≫ simplexMap (SimplexCategory.δ 2) = edge a b h := by
  refine (SegalGamma.ofSimplex.map_comp _ _).symm.trans (congrArg _ (Quiver.Hom.unop_inj ?_))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))

/-- The face of a triangle opposite to its first vertex is its second edge. -/
theorem triangle_face_zero (a b c : Fin 5) (h : a ≤ b) (h' : b ≤ c) :
    triangle a b c h h' ≫ simplexMap (SimplexCategory.δ 0) = edge b c h' := by
  refine (SegalGamma.ofSimplex.map_comp _ _).symm.trans (congrArg _ (Quiver.Hom.unop_inj ?_))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))

/-- The face of a triangle opposite to its middle vertex is its long edge. -/
theorem triangle_face_one (a b c : Fin 5) (h : a ≤ b) (h' : b ≤ c) :
    triangle a b c h h' ≫ simplexMap (SimplexCategory.δ 1) = edge a c (h.trans h') := by
  refine (SegalGamma.ofSimplex.map_comp _ _).symm.trans (congrArg _ (Quiver.Hom.unop_inj ?_))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))

/-- A degenerate edge forgets all steps. -/
theorem toZero_fromZero_eq_edge (a : Fin 5) :
    gammaToZero 4 ≫ gammaFromZero = edge a a le_rfl := by
  have key : ∀ (a : Fin 5) (j : Fin 5), (gammaToZero 4 ≫ gammaFromZero).hom.toFun j =
      (edge a a le_rfl).hom.toFun j := by decide
  exact SegalGamma.hom_ext (key a)

/-- The decomposition of `⟨2⟩` by the faces of `⦋2⦌`. -/
def faceSplit : GammaSplit (simplexMap (SimplexCategory.δ (2 : Fin 3)))
    (simplexMap (SimplexCategory.δ 0)) (simplexMap (SimplexCategory.δ 1)) :=
  GammaSplit.ofValues (by decide)

/-- The long edge of a triangle is the sum of the two short ones. -/
def edgeSplit (a b c : Fin 5) (h : a ≤ b := by decide) (h' : b ≤ c := by decide) :
    GammaSplit (edge a b h) (edge b c h') (edge a c (h.trans h')) :=
  faceSplit.comp (triangle a b c h h') (triangle_face_two a b c h h')
    (triangle_face_zero a b c h h') (triangle_face_one a b c h h')

section Images

variable {m k l : ℕ} {g g' g'' : @Quiver.Hom SegalGamma _ m k}
  (d : @Quiver.Hom SegalGamma _ k l) {c c' c'' : @Quiver.Hom SegalGamma _ m l}
  (hc : g ≫ d = c) (hc' : g' ≫ d = c') (hc'' : g'' ≫ d = c'') {W : gammaLevel P m}

/-- The image of an identity is an identity. -/
theorem image_id : image P d hc hc (𝟙 ((gammaPr P g).obj W)) = 𝟙 _ := by
  simp [image]

/-- The image of a composite is the composite of the images. -/
theorem image_comp (f : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W)
    (f' : (gammaPr P g').obj W ⟶ (gammaPr P g'').obj W) :
    image P d hc hc'' (f ≫ f') = image P d hc hc' f ≫ image P d hc' hc'' f' := by
  simp [image]

/-- The images of an isomorphism and of its inverse cancel. -/
theorem image_hom_comp_image_inv (e : (gammaPr P g).obj W ≅ (gammaPr P g').obj W) :
    image P d hc hc' e.hom ≫ image P d hc' hc e.inv = 𝟙 _ := by
  rw [← image_comp, e.hom_inv_id, image_id]

/-- The images of the inverse of an isomorphism and of itself cancel. -/
theorem image_inv_comp_image_hom (e : (gammaPr P g).obj W ≅ (gammaPr P g').obj W) :
    image P d hc' hc e.inv ≫ image P d hc hc' e.hom = 𝟙 _ := by
  rw [← image_comp, e.inv_hom_id, image_id]

end Images

section Pairs

variable {m : ℕ} {g g' : @Quiver.Hom SegalGamma _ m (2 : ℕ)}
  {a a' b b' c c' : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
  (ha : g ≫ simplexMap (SimplexCategory.δ (2 : Fin 3)) = a)
  (hb : g ≫ simplexMap (SimplexCategory.δ 0) = b)
  (hc : g ≫ simplexMap (SimplexCategory.δ 1) = c)
  (ha' : g' ≫ simplexMap (SimplexCategory.δ (2 : Fin 3)) = a')
  (hb' : g' ≫ simplexMap (SimplexCategory.δ 0) = b')
  (hc' : g' ≫ simplexMap (SimplexCategory.δ 1) = c')
  (hP : SegalDiagram P) {W : gammaLevel P m}
include hP

/-- A morphism between two images over `⟨2⟩` can be given by its two outer faces. -/
theorem existsUnique_faces (u : (gammaPr P a).obj W ⟶ (gammaPr P a').obj W)
    (v : (gammaPr P b).obj W ⟶ (gammaPr P b').obj W) :
    ∃! f : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W,
      image P _ ha ha' f = u ∧ image P _ hb hb' f = v := by
  have key : ∀ {p q : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
      (_ : p = SegalGamma.segalMorphism 2 0) (_ : q = SegalGamma.segalMorphism 2 1)
      {Z Z' : gammaLevel P 2} (u : (gammaPr P p).obj Z ⟶ (gammaPr P p).obj Z')
      (v : (gammaPr P q).obj Z ⟶ (gammaPr P q).obj Z'),
      ∃! f : Z ⟶ Z', (gammaPr P p).map f = u ∧ (gammaPr P q).map f = v := by
    rintro _ _ rfl rfl Z Z' u v
    obtain ⟨f, hf, huniq⟩ :=
      hP.existsUnique_map (W := Z) (W' := Z') (Fin.cons u (Fin.cons v fun i ↦ i.elim0))
    exact ⟨f, ⟨hf 0, hf 1⟩, fun f' h ↦ huniq f' (Fin.forall_fin_two.2 h)⟩
  obtain ⟨f, hf, huniq⟩ := key (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide))
    (((SegalDiagram.cmp g _ ha).app W).inv ≫ u ≫ ((SegalDiagram.cmp g' _ ha').app W).hom)
    (((SegalDiagram.cmp g _ hb).app W).inv ≫ v ≫ ((SegalDiagram.cmp g' _ hb').app W).hom)
  refine ⟨f, ⟨by simp [image, hf.1], by simp [image, hf.2]⟩, fun f' h ↦ huniq f' ⟨?_, ?_⟩⟩
  · simp [← h.1, image]
  · simp [← h.2, image]

/-- Two morphisms between images over `⟨2⟩` with the same outer faces are equal. -/
theorem hom_ext_faces {f f' : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W}
    (h₂ : image P _ ha ha' f = image P _ ha ha' f')
    (h₀ : image P _ hb hb' f = image P _ hb hb' f') : f = f' :=
  (existsUnique_faces ha hb ha' hb' hP (image P _ ha ha' f') (image P _ hb hb' f')).unique
    ⟨h₂, h₀⟩ ⟨rfl, rfl⟩

/-- An isomorphism between two images over `⟨2⟩` can be given by its two outer faces. -/
theorem exists_iso_faces (u : (gammaPr P a).obj W ≅ (gammaPr P a').obj W)
    (v : (gammaPr P b).obj W ≅ (gammaPr P b').obj W) :
    ∃ e : (gammaPr P g).obj W ≅ (gammaPr P g').obj W,
      image P _ ha ha' e.hom = u.hom ∧ image P _ hb hb' e.hom = v.hom ∧
      image P _ ha' ha e.inv = u.inv ∧ image P _ hb' hb e.inv = v.inv := by
  obtain ⟨f, hf, -⟩ := existsUnique_faces ha hb ha' hb' hP u.hom v.hom
  obtain ⟨f', hf', -⟩ := existsUnique_faces ha' hb' ha hb hP u.inv v.inv
  refine ⟨⟨f, f', hom_ext_faces ha hb ha hb hP ?_ ?_, hom_ext_faces ha' hb' ha' hb' hP ?_ ?_⟩,
    hf.1, hf.2, hf'.1, hf'.2⟩
  · rw [image_comp _ ha ha' ha, hf.1, hf'.1, u.hom_inv_id, image_id]
  · rw [image_comp _ hb hb' hb, hf.2, hf'.2, v.hom_inv_id, image_id]
  · rw [image_comp _ ha' ha ha', hf.1, hf'.1, u.inv_hom_id, image_id]
  · rw [image_comp _ hb' hb hb', hf.2, hf'.2, v.inv_hom_id, image_id]

/-- The image of a morphism over `⟨2⟩` at the middle face folds those at the outer faces. -/
theorem fold_comp_image (s : GammaSplit a b c) (s' : GammaSplit a' b' c') {x y : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P a).obj W) (iy : y ⟶ (gammaPr P b).obj W)
    (f : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W) :
    hP.fold s ix iy ≫ image P _ hc hc' f =
      hP.fold s' (ix ≫ image P _ ha ha' f) (iy ≫ image P _ hb hb' f) := by
  rw [← cancel_mono ((SegalDiagram.cmp g' _ hc').app W).hom,
    hP.fold_comp faceSplit g' ha' hb' hc' s']
  simp only [image, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, hP.fold_comp faceSplit g ha hb hc s, hP.fold_comp_map]
  simp only [Category.assoc]

end Pairs

section Degenerate

variable (hP : SegalDiagram P) (W : gammaLevel P 4)
include hP

/-- The unit as the image at a degenerate edge. -/
noncomputable def unitEdge (a : Fin 5) :
    hP.unitObj ≅ (gammaPr P (edge a a le_rfl)).obj W :=
  hP.baseIso W ≪≫ eqToIso (by rw [toZero_fromZero_eq_edge a])

variable {W}

/-- The comparisons of the unit with images at degenerate edges commute with every morphism
that comes from `⟨0⟩`. -/
theorem unitEdge_comp_image (a b : Fin 5) {g g' : @Quiver.Hom SegalGamma _ (4 : ℕ) (0 : ℕ)}
    (d : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) (hc : g ≫ d = edge a a le_rfl)
    (hc' : g' ≫ d = edge b b le_rfl) (f : (gammaPr P g).obj W ⟶ (gammaPr P g').obj W) :
    (unitEdge hP W a).hom ≫ image P d hc hc' f = (unitEdge hP W b).hom := by
  have key : ∀ {c c' : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ)}
      (h : gammaToZero 4 ≫ gammaFromZero = c) (h' : gammaToZero 4 ≫ gammaFromZero = c')
      (hc : g ≫ d = c) (hc' : g' ≫ d = c'),
      ((hP.baseIso W).hom ≫ eqToHom (by rw [h])) ≫ image P d hc hc' f =
        (hP.baseIso W).hom ≫ eqToHom (by rw [h']) := by
    obtain rfl : d = gammaFromZero :=
      SegalGamma.hom_ext fun j ↦ Fin.cases (d.hom.map_point) (fun i ↦ i.elim0) j
    obtain rfl : g = gammaToZero 4 :=
      SegalGamma.hom_ext fun j ↦ Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : g' = gammaToZero 4 :=
      SegalGamma.hom_ext fun j ↦ Subsingleton.elim (α := Fin 1) _ _
    rintro _ _ rfl rfl hc hc'
    simp only [eqToHom_refl, Category.comp_id, SegalDiagram.baseIso, image, Iso.trans_hom,
      Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc, hP.zero_hom_ext (_ ≫ f)]
  simpa [unitEdge] using key (toZero_fromZero_eq_edge a) (toZero_fromZero_eq_edge b) hc hc'

/-- The left unit isomorphism at an edge. -/
theorem leftIso_edge {a b : Fin 5} (h : a ≤ b) {x : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P (edge a b h)).obj W) :
    (hP.leftIso x).hom ≫ ix = hP.fold (edgeSplit a a b le_rfl h) (unitEdge hP W a).hom ix := by
  have key : ∀ {c : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ)}
      (hc : gammaToZero 4 ≫ gammaFromZero = c) (s : GammaSplit c (edge a b h) (edge a b h)),
      (hP.leftIso x).hom ≫ ix =
        hP.fold s ((hP.baseIso W).hom ≫ eqToHom (by rw [hc])) ix := by
    rintro _ rfl s
    simpa using hP.leftIso_fold s ix
  exact key (toZero_fromZero_eq_edge a) _

/-- The right unit isomorphism at an edge. -/
theorem rightIso_edge {a b : Fin 5} (h : a ≤ b) {x : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P (edge a b h)).obj W) :
    (hP.rightIso x).hom ≫ ix = hP.fold (edgeSplit a b b h le_rfl) ix (unitEdge hP W b).hom := by
  have key : ∀ {c : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ)}
      (hc : gammaToZero 4 ≫ gammaFromZero = c) (s : GammaSplit (edge a b h) c (edge a b h)),
      (hP.rightIso x).hom ≫ ix =
        hP.fold s ix ((hP.baseIso W).hom ≫ eqToHom (by rw [hc])) := by
    rintro _ rfl s
    simpa using hP.rightIso_fold s ix
  exact key (toZero_fromZero_eq_edge b) _

end Degenerate

/-- An adjunction cell gives an exact pairing of the second and third edge. -/
theorem nonempty_exactPairing_of_adjunctionData (hP : SegalDiagram P) {W : gammaLevel P 4}
    (c : AdjunctionData P W) :
    letI := hP.monoidalCategory
    Nonempty (ExactPairing ((gammaPr P (edge 1 2)).obj W) ((gammaPr P (edge 2 3)).obj W)) := by
  let := hP.monoidalCategory
  let u := fun a ↦ unitEdge hP W a
  let s (a b c : Fin 5) (h : a ≤ b := by decide) (h' : b ≤ c := by decide) := edgeSplit a b c h h'
  let t₀ : (gammaPr P (edge 1 2)).obj W ⟶ (gammaPr P (edge 3 4)).obj W := face 0 c.T.hom
  let t₂ : (gammaPr P (edge 2 3)).obj W ⟶ (gammaPr P (edge 0 1)).obj W := face 2 c.T.inv
  let j := hP.foldIso (W := W) (s 1 2 3) (Iso.refl _) (Iso.refl _)
  let η := (u 1).hom ≫ (face 0 c.C : _ ⟶ (gammaPr P (edge 1 3)).obj W) ≫ j.inv
  let ε := hP.fold (s 0 1 2) t₂ (𝟙 _) ≫
    (face 2 c.D : _ ⟶ (gammaPr P (edge 2 2)).obj W) ≫ (u 2).inv
  have hε : ε ≫ (u 2).hom =
      hP.fold (s 2 3 4) (𝟙 _) t₀ ≫ (face 0 c.B : _ ⟶ (gammaPr P (edge 2 2)).obj W) := by
    rw [c.counit_eq, ← Category.assoc (hP.fold (s 2 3 4) (𝟙 _) t₀),
      fold_comp_image (triangle_face_two 2 3 4 _ _) (triangle_face_zero 2 3 4 _ _) _
        (triangle_face_two 0 1 2 _ _) (triangle_face_zero 0 1 2 _ _) _ hP _ (s 0 1 2),
      Category.id_comp, show t₀ ≫ _ = 𝟙 _ from image_hom_comp_image_inv _ _ _ c.T]
    simp [ε, t₂]
  have hη : η ≫ j.hom = (u 3).hom ≫ (face 2 c.A : _ ⟶ (gammaPr P (edge 1 3)).obj W) := by
    rw [c.unit_eq, ← Category.assoc (u 3).hom,
      unitEdge_comp_image hP 3 1 _ _ _ _]
    simp [η, u]
  have hj : j.hom = hP.fold (s 1 2 3) (𝟙 _) (𝟙 _) := rfl
  refine ⟨{ coevaluation' := η, evaluation' := ε, coevaluation_evaluation' := ?_,
            evaluation_coevaluation' := ?_ }⟩
  · rw [Iso.eq_comp_inv, Category.assoc, Category.assoc]
    change hP.tensorFunctor.map (𝟙 _ ×ₘ η) ≫ (hP.assocIso _ _ _).inv ≫
      hP.tensorFunctor.map (ε ×ₘ 𝟙 _) ≫ (hP.leftIso _).hom = (hP.rightIso _).hom
    have h₁ := fold_comp_image (triangle_face_two 0 2 3 _ _) (triangle_face_zero 0 2 3 _ _)
      (triangle_face_one 0 2 3 _ _) (triangle_face_two 2 2 3 _ _) (triangle_face_zero 2 2 3 _ _)
      (triangle_face_one 2 2 3 _ _) hP (s 0 2 3) (s 2 2 3) (hP.fold (s 0 1 2) t₂ (𝟙 _)) (𝟙 _) c.D
    have h₂ := fold_comp_image (triangle_face_two 0 1 1 _ _) (triangle_face_zero 0 1 1 _ _)
      (triangle_face_one 0 1 1 _ _) (triangle_face_two 0 1 3 _ _) (triangle_face_zero 0 1 3 _ _)
      (triangle_face_one 0 1 3 _ _) hP (s 0 1 1) (s 0 1 3) t₂ (u 1).hom c.C
    have fD : image P _ (triangle_face_zero 0 2 3 _ _) (triangle_face_zero 2 2 3 _ _) c.D = 𝟙 _ :=
      c.face_D
    have fC : image P _ (triangle_face_two 0 1 1 _ _) (triangle_face_two 0 1 3 _ _) c.C = 𝟙 _ :=
      c.face_C
    rw [fD, Category.id_comp] at h₁
    rw [fC, Category.comp_id] at h₂
    have h₃ := hP.assocIso_fold (s 0 1 2) (s 1 2 3) (s 0 2 3) (s 0 1 3) (W := W) t₂ (𝟙 _) (𝟙 _)
    rw [← Iso.eq_inv_comp] at h₃
    rw [← Category.comp_id (hP.leftIso _).hom, leftIso_edge hP (a := 2) (b := 3) (by decide),
      hP.map_comp_fold, Category.id_comp,
      show ε ≫ (u 2).hom = hP.fold (s 0 1 2) t₂ (𝟙 _) ≫ face 2 c.D by simp [ε],
      ← h₁, ← Category.assoc (hP.assocIso _ _ _).inv, ← h₃, ← Category.assoc, hP.map_comp_fold,
      Category.id_comp, ← hj, show η ≫ j.hom = (u 1).hom ≫ face 0 c.C by simp [η], ← h₂,
      ← rightIso_edge hP]
    simp only [Category.assoc]
    refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
    have : IsIso t₂ := ⟨face 2 c.T.hom, image_inv_comp_image_hom _ _ _ c.T,
      image_hom_comp_image_inv _ _ _ c.T⟩
    rw [← cancel_mono t₂, Category.id_comp, Category.assoc, Category.assoc]
    exact (congrArg (t₂ ≫ ·) c.right_triangle).trans (Category.comp_id _)
  · rw [Iso.eq_comp_inv, Category.assoc, Category.assoc]
    change hP.tensorFunctor.map (η ×ₘ 𝟙 _) ≫ (hP.assocIso _ _ _).hom ≫
      hP.tensorFunctor.map (𝟙 _ ×ₘ ε) ≫ (hP.rightIso _).hom = (hP.leftIso _).hom
    have h₁ := fold_comp_image (triangle_face_two 1 2 4 _ _) (triangle_face_zero 1 2 4 _ _)
      (triangle_face_one 1 2 4 _ _) (triangle_face_two 1 2 2 _ _) (triangle_face_zero 1 2 2 _ _)
      (triangle_face_one 1 2 2 _ _) hP (s 1 2 4) (s 1 2 2) (𝟙 _) (hP.fold (s 2 3 4) (𝟙 _) t₀) c.B
    have h₂ := fold_comp_image (triangle_face_two 3 3 4 _ _) (triangle_face_zero 3 3 4 _ _)
      (triangle_face_one 3 3 4 _ _) (triangle_face_two 1 3 4 _ _) (triangle_face_zero 1 3 4 _ _)
      (triangle_face_one 1 3 4 _ _) hP (s 3 3 4) (s 1 3 4) (u 3).hom t₀ c.A
    have fB : image P _ (triangle_face_two 1 2 4 _ _) (triangle_face_two 1 2 2 _ _) c.B = 𝟙 _ :=
      c.face_B
    have fA : image P _ (triangle_face_zero 3 3 4 _ _) (triangle_face_zero 1 3 4 _ _) c.A = 𝟙 _ :=
      c.face_A
    rw [fB, Category.id_comp] at h₁
    rw [fA, Category.comp_id] at h₂
    have h₃ := hP.assocIso_fold (s 1 2 3) (s 2 3 4) (s 1 3 4) (s 1 2 4) (W := W) (𝟙 _) (𝟙 _) t₀
    rw [← Category.comp_id (hP.rightIso _).hom, rightIso_edge hP (a := 1) (b := 2) (by decide),
      hP.map_comp_fold, Category.id_comp, hε, ← h₁, ← Category.assoc (hP.assocIso _ _ _).hom, h₃,
      ← Category.assoc, hP.map_comp_fold, Category.id_comp, ← hj, hη, ← h₂, ← leftIso_edge hP]
    simp only [Category.assoc]
    rw [show t₀ ≫ _ = 𝟙 _ from c.left_triangle, Category.comp_id]

/-- An exact pairing comes from an adjunction cell whose unit and counit are its coevaluation
and its evaluation, between the images on the edges. -/
theorem exists_adjunctionData_faces (hP : SegalDiagram P) (X Y : gammaLevel P 1)
    (p : letI := hP.monoidalCategory; ExactPairing X Y) :
    letI := hP.monoidalCategory
    ∃ (W : gammaLevel P 4) (c : AdjunctionData P W),
      Nonempty ((gammaPr P (edge 1 2)).obj W ≅ X) ∧
      Nonempty ((gammaPr P (edge 2 3)).obj W ≅ Y) ∧
      (∃ (a : (gammaPr P (edge 1 1)).obj W ≅ 𝟙_ (gammaLevel P 1))
          (b : X ⊗ Y ≅ (gammaPr P (edge 1 3)).obj W),
        face 0 c.C = a.hom ≫ p.coevaluation' ≫ b.hom) ∧
      ∃ (a : (gammaPr P (edge 0 2)).obj W ≅ Y ⊗ X)
          (b : 𝟙_ (gammaLevel P 1) ≅ (gammaPr P (edge 2 2)).obj W),
        face 2 c.D = a.hom ≫ p.evaluation' ≫ b.hom := by
  let := hP.monoidalCategory
  have z₁ : hP.tensorFunctor.map (p.coevaluation' ×ₘ 𝟙 X) ≫ (hP.assocIso X Y X).hom ≫
      hP.tensorFunctor.map (𝟙 X ×ₘ p.evaluation') ≫ (hP.rightIso X).hom = (hP.leftIso X).hom := by
    have h := p.evaluation_coevaluation'
    rw [Iso.eq_comp_inv, Category.assoc, Category.assoc] at h
    exact h
  have z₂ : hP.tensorFunctor.map (𝟙 Y ×ₘ p.coevaluation') ≫ (hP.assocIso Y X Y).inv ≫
      hP.tensorFunctor.map (p.evaluation' ×ₘ 𝟙 Y) ≫ (hP.leftIso Y).hom = (hP.rightIso Y).hom := by
    have h := p.coevaluation_evaluation'
    rw [Iso.eq_comp_inv, Category.assoc, Category.assoc] at h
    exact h
  let W := hP.lift ![Y, X, Y, X]
  let k₀ : Y ≅ (gammaPr P (edge 0 1)).obj W := hP.liftIso ![Y, X, Y, X] 0 ≪≫ eqToIso
    (by rw [show edge 0 1 = SegalGamma.segalMorphism 4 0 from SegalGamma.hom_ext (by decide)])
  let k₁ : X ≅ (gammaPr P (edge 1 2)).obj W := hP.liftIso ![Y, X, Y, X] 1 ≪≫ eqToIso
    (by rw [show edge 1 2 = SegalGamma.segalMorphism 4 1 from SegalGamma.hom_ext (by decide)])
  let k₂ : Y ≅ (gammaPr P (edge 2 3)).obj W := hP.liftIso ![Y, X, Y, X] 2 ≪≫ eqToIso
    (by rw [show edge 2 3 = SegalGamma.segalMorphism 4 2 from SegalGamma.hom_ext (by decide)])
  let k₃ : X ≅ (gammaPr P (edge 3 4)).obj W := hP.liftIso ![Y, X, Y, X] 3 ≪≫ eqToIso
    (by rw [show edge 3 4 = SegalGamma.segalMorphism 4 3 from SegalGamma.hom_ext (by decide)])
  let u := fun a ↦ unitEdge hP W a
  let s (a b c : Fin 5) (h : a ≤ b := by decide) (h' : b ≤ c := by decide) := edgeSplit a b c h h'
  let f₀₂ := hP.foldIso (s 0 1 2) k₀ k₁
  let f₂₄ := hP.foldIso (s 2 3 4) k₂ k₃
  let η := p.coevaluation' ≫ hP.fold (s 1 2 3) k₁.hom k₂.hom
  obtain ⟨T, hT₂, hT₀, hT₂', hT₀'⟩ := exists_iso_faces
    (triangle_face_two 0 1 2 (by decide) (by decide)) (triangle_face_zero 0 1 2 _ _)
    (triangle_face_two 2 3 4 (by decide) (by decide)) (triangle_face_zero 2 3 4 _ _) hP
    (k₀.symm ≪≫ k₂) (k₁.symm ≪≫ k₃)
  obtain ⟨A, ⟨hA₂, hA₀⟩, -⟩ := existsUnique_faces
    (triangle_face_two 3 3 4 (by decide) (by decide)) (triangle_face_zero 3 3 4 _ _)
    (triangle_face_two 1 3 4 (by decide) (by decide)) (triangle_face_zero 1 3 4 _ _) hP
    ((u 3).inv ≫ η) (𝟙 _)
  obtain ⟨B, ⟨hB₂, hB₀⟩, -⟩ := existsUnique_faces
    (triangle_face_two 1 2 4 (by decide) (by decide)) (triangle_face_zero 1 2 4 _ _)
    (triangle_face_two 1 2 2 (by decide) (by decide)) (triangle_face_zero 1 2 2 _ _) hP
    (𝟙 _) (f₂₄.inv ≫ p.evaluation' ≫ (u 2).hom)
  obtain ⟨C, ⟨hC₂, hC₀⟩, -⟩ := existsUnique_faces
    (triangle_face_two 0 1 1 (by decide) (by decide)) (triangle_face_zero 0 1 1 _ _)
    (triangle_face_two 0 1 3 (by decide) (by decide)) (triangle_face_zero 0 1 3 _ _) hP
    (𝟙 _) ((u 1).inv ≫ η)
  obtain ⟨D, ⟨hD₂, hD₀⟩, -⟩ := existsUnique_faces
    (triangle_face_two 0 2 3 (by decide) (by decide)) (triangle_face_zero 0 2 3 _ _)
    (triangle_face_two 2 2 3 (by decide) (by decide)) (triangle_face_zero 2 2 3 _ _) hP
    (f₀₂.inv ≫ p.evaluation' ≫ (u 2).hom) (𝟙 _)
  refine ⟨W, ⟨T, A, B, C, D, hA₀, hB₂, hC₂, hD₀, ?_, ?_, ?_, ?_⟩, ⟨k₁.symm⟩, ⟨k₂.symm⟩,
    ⟨(u 1).symm, hP.foldIso (s 1 2 3) k₁ k₂, hC₀⟩, ⟨f₀₂.symm, u 2, hD₂⟩⟩
  · rw [show (face 2 A : _ ⟶ (gammaPr P (edge 1 3)).obj W) = _ from hA₂,
      show (face 0 C : _ ⟶ (gammaPr P (edge 1 3)).obj W) = _ from hC₀, ← cancel_epi (u 3).hom,
      Iso.hom_inv_id_assoc, ← Category.assoc, unitEdge_comp_image hP 3 1 _ _ _ _,
      Iso.hom_inv_id_assoc]
  · rw [show (face 0 B : _ ⟶ (gammaPr P (edge 2 2)).obj W) = _ from hB₀,
      show (face 2 D : _ ⟶ (gammaPr P (edge 2 2)).obj W) = _ from hD₂, ← cancel_epi f₂₄.hom,
      Iso.hom_inv_id_assoc, ← Category.assoc]
    have h := fold_comp_image (triangle_face_two 2 3 4 _ _) (triangle_face_zero 2 3 4 _ _)
      (triangle_face_one 2 3 4 _ _) (triangle_face_two 0 1 2 _ _) (triangle_face_zero 0 1 2 _ _)
      (triangle_face_one 0 1 2 _ _) hP (s 2 3 4) (s 0 1 2) k₂.hom k₃.hom T.inv
    rw [hT₂', hT₀'] at h
    rw [show f₂₄.hom ≫ face 1 T.inv = f₀₂.hom from h.trans (by simp [f₀₂, SegalDiagram.foldIso]),
      Iso.hom_inv_id_assoc]
  · rw [← cancel_epi (hP.leftIso X ≪≫ k₁).hom, Category.comp_id, Iso.trans_hom, Category.assoc,
      show (face 0 T.hom : _ ⟶ (gammaPr P (edge 3 4)).obj W) = _ from hT₀, Iso.trans_hom,
      Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
      leftIso_edge hP (a := 3) (b := 4) (by decide), ← Category.assoc]
    have h₁ := fold_comp_image (triangle_face_two 3 3 4 _ _) (triangle_face_zero 3 3 4 _ _)
      (triangle_face_one 3 3 4 _ _) (triangle_face_two 1 3 4 _ _) (triangle_face_zero 1 3 4 _ _)
      (triangle_face_one 1 3 4 _ _) hP (s 3 3 4) (s 1 3 4) (u 3).hom k₃.hom A
    rw [hA₂, hA₀, Iso.hom_inv_id_assoc, Category.comp_id, ← Category.id_comp k₃.hom,
      ← hP.map_comp_fold, Category.id_comp,
      ← hP.assocIso_fold (s 1 2 3) (s 2 3 4) (s 1 3 4) (s 1 2 4)] at h₁
    have h₂ := fold_comp_image (triangle_face_two 1 2 4 _ _) (triangle_face_zero 1 2 4 _ _)
      (triangle_face_one 1 2 4 _ _) (triangle_face_two 1 2 2 _ _) (triangle_face_zero 1 2 2 _ _)
      (triangle_face_one 1 2 2 _ _) hP (s 1 2 4) (s 1 2 2) k₁.hom f₂₄.hom B
    rw [hB₂, hB₀, Iso.hom_inv_id_assoc, Category.comp_id, ← Category.id_comp k₁.hom,
      ← hP.map_comp_fold, Category.id_comp, ← rightIso_edge hP] at h₂
    rw [h₁, Category.assoc, Category.assoc]
    refine (congrArg (fun q ↦ hP.tensorFunctor.map _ ≫ (hP.assocIso X Y X).hom ≫ q) h₂).trans ?_
    rw [← z₁]
    simp only [Category.assoc]
  · rw [← cancel_epi (hP.rightIso Y ≪≫ k₀).hom, Category.comp_id, Iso.trans_hom,
      ← Category.assoc, rightIso_edge hP (a := 0) (b := 1) (by decide), ← Category.assoc]
    have h₁ := fold_comp_image (triangle_face_two 0 1 1 _ _) (triangle_face_zero 0 1 1 _ _)
      (triangle_face_one 0 1 1 _ _) (triangle_face_two 0 1 3 _ _) (triangle_face_zero 0 1 3 _ _)
      (triangle_face_one 0 1 3 _ _) hP (s 0 1 1) (s 0 1 3) k₀.hom (u 1).hom C
    have h₃ := hP.assocIso_fold (s 0 1 2) (s 1 2 3) (s 0 2 3) (s 0 1 3) k₀.hom k₁.hom k₂.hom
    rw [← Iso.eq_inv_comp] at h₃
    rw [hC₂, hC₀, Iso.hom_inv_id_assoc, Category.comp_id, ← Category.id_comp k₀.hom,
      ← hP.map_comp_fold, Category.id_comp, h₃] at h₁
    have h₂ := fold_comp_image (triangle_face_two 0 2 3 _ _) (triangle_face_zero 0 2 3 _ _)
      (triangle_face_one 0 2 3 _ _) (triangle_face_two 2 2 3 _ _) (triangle_face_zero 2 2 3 _ _)
      (triangle_face_one 2 2 3 _ _) hP (s 0 2 3) (s 2 2 3) f₀₂.hom k₂.hom D
    rw [hD₂, hD₀, Iso.hom_inv_id_assoc, Category.comp_id, ← Category.id_comp k₂.hom,
      ← hP.map_comp_fold, Category.id_comp, ← leftIso_edge hP] at h₂
    rw [h₁, Category.assoc, Category.assoc, show (face 2 T.inv : _ ⟶ (gammaPr P (edge 0 1)).obj W) =
      _ from hT₂']
    rw [← rightIso_edge hP, Category.assoc,
      show hP.fold (s 0 2 3) (hP.fold (s 0 1 2) k₀.hom k₁.hom) k₂.hom ≫ _ = _ from
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂), ← z₂]
    simp

/-- Every exact pairing comes from an adjunction cell. -/
theorem exists_adjunctionData_of_exactPairing (hP : SegalDiagram P) (X Y : gammaLevel P 1)
    (h : letI := hP.monoidalCategory; Nonempty (ExactPairing X Y)) :
    ∃ W : gammaLevel P 4, Nonempty (AdjunctionData P W) ∧
      Nonempty ((gammaPr P (edge 1 2)).obj W ≅ X) ∧
      Nonempty ((gammaPr P (edge 2 3)).obj W ≅ Y) := by
  obtain ⟨p⟩ := h
  obtain ⟨W, c, h₁, h₂, -⟩ := exists_adjunctionData_faces hP X Y p
  exact ⟨W, ⟨c⟩, h₁, h₂⟩

end CobordismLow.DualLink
