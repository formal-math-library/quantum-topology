import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Gamma

/-!
# Horizontal composition in the plane of duals as the monoidal product

The plane in which duals of the objects of a symmetric monoidal Segal space `T` are read has as
its cells the morphisms of the homotopy categories on points of the values of `T`. There the
horizontal composite of two cells is their tensor product, carried by the foldings of the
triangles of a simplex.

## Main definitions and results

* `BraidedDualizability.edgeHom`, `BraidedDualizability.triangleSplit`
* `BraidedDualizability.comparison`: the folding of a triangle of a simplex.
* `BraidedDualizability.comparison_hcomp`
* `BraidedDualizability.comparison_assoc`, `comparison_unit_left`, `comparison_unit_right`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CategoryTheory.Prod

namespace BraidedDualizability

variable {m : ℕ} {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1)} (hT : IsSymmetricMonoidal T)

/-- The map of `Γ` of the edge between two vertices of a simplex. -/
abbrev edgeHom {N : ℕ} (i j : Fin (N + 1)) : @Quiver.Hom SegalGamma _ N (1 : ℕ) :=
  SegalGamma.ofSimplex.map (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op

/-- The edge between two vertices of a simplex, in the category at `⟨1⟩`. -/
noncomputable abbrev edgeObj {N : ℕ} (W : gammaLevel (hoPointsDiagram hT) N) (i j : Fin (N + 1)) :
    gammaLevel (hoPointsDiagram hT) 1 :=
  (gammaPr (hoPointsDiagram hT) (edgeHom i j)).obj W

/-- Foldings carry a morphism between the images of one object under two maps to the tensor
product of its first two images. -/
theorem fold_conj {P : SegalGamma ⥤ Cat} (hP : SegalDiagram P) {N n : ℕ}
    {a b c : @Quiver.Hom SegalGamma _ n (1 : ℕ)} (s : GammaSplit a b c)
    {h h' : @Quiver.Hom SegalGamma _ N n}
    {a₁ b₁ c₁ a₂ b₂ c₂ : @Quiver.Hom SegalGamma _ N (1 : ℕ)} (ha : h ≫ a = a₁) (hb : h ≫ b = b₁)
    (hc : h ≫ c = c₁) (ha' : h' ≫ a = a₂) (hb' : h' ≫ b = b₂) (hc' : h' ≫ c = c₂)
    (t : GammaSplit a₁ b₁ c₁) (t' : GammaSplit a₂ b₂ c₂) (W : gammaLevel P N)
    (φ : (gammaPr P h).obj W ⟶ (gammaPr P h').obj W) :
    hP.fold t (𝟙 ((gammaPr P a₁).obj W)) (𝟙 ((gammaPr P b₁).obj W)) ≫
        ((SegalDiagram.cmp h c hc).app W).hom ≫ (gammaPr P c).map φ ≫
          ((SegalDiagram.cmp h' c hc').app W).inv =
      hP.tensorFunctor.map
          ((((SegalDiagram.cmp h a ha).app W).hom ≫ (gammaPr P a).map φ ≫
              ((SegalDiagram.cmp h' a ha').app W).inv) ×ₘ
            (((SegalDiagram.cmp h b hb).app W).hom ≫ (gammaPr P b).map φ ≫
              ((SegalDiagram.cmp h' b hb').app W).inv)) ≫
        hP.fold t' (𝟙 ((gammaPr P a₂).obj W)) (𝟙 ((gammaPr P b₂).obj W)) := by
  rw [← Category.assoc, hP.fold_comp s h ha hb hc, ← Category.assoc, hP.fold_comp_map,
    Iso.comp_inv_eq]
  simp only [Category.id_comp, Category.assoc]
  rw [hP.fold_comp s h' ha' hb' hc', hP.map_comp_fold]
  simp

/-- An image of a cell is the image of the morphism. -/
theorem face_eq {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : gammaLevel (hoPointsDiagram hT) a}
    {x' y' : gammaLevel (hoPointsDiagram hT) c}
    (hx : (gammaPr (hoPointsDiagram hT) (SegalGamma.ofSimplex.map θ.op)).obj x = x')
    (hy : (gammaPr (hoPointsDiagram hT) (SegalGamma.ofSimplex.map θ.op)).obj y = y') (f : x ⟶ y) :
    (isPinned_plane hT).face θ (congrArg HoPoint.point hx) (congrArg HoPoint.point hy) f =
      eqToHom hx.symm ≫
        (gammaPr (hoPointsDiagram hT) (SegalGamma.ofSimplex.map θ.op)).map f ≫ eqToHom hy := by
  subst hx hy
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

/-- The decomposition of the long side of a standard triangle. -/
def sideSplit : GammaSplit (SegalGamma.ofSimplex.map (SimplexCategory.δ (2 : Fin 3)).op)
    (SegalGamma.ofSimplex.map (SimplexCategory.δ (0 : Fin 3)).op)
    (SegalGamma.ofSimplex.map (SimplexCategory.δ (1 : Fin 3)).op) :=
  GammaSplit.ofValues (by decide)

/-- The map of `Γ` of a triangle of a simplex. -/
abbrev triangleHom {N : ℕ} (i j k : Fin (N + 1)) : @Quiver.Hom SegalGamma _ N (2 : ℕ) :=
  SegalGamma.ofSimplex.map (SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k) le_sup_left
    le_sup_left).op

/-- The sides of a triangle of a simplex. -/
theorem triangleHom_sides {N : ℕ} {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    triangleHom i j k ≫ SegalGamma.ofSimplex.map (SimplexCategory.δ (2 : Fin 3)).op =
        edgeHom i j ∧
      triangleHom i j k ≫ SegalGamma.ofSimplex.map (SimplexCategory.δ (0 : Fin 3)).op =
        edgeHom j k ∧
      triangleHom i j k ≫ SegalGamma.ofSimplex.map (SimplexCategory.δ (1 : Fin 3)).op =
        edgeHom i k := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine (SegalGamma.ofSimplex.map_comp _ _).symm.trans (congrArg SegalGamma.ofSimplex.map ?_)
    refine Quiver.Hom.unop_inj ?_
    ext q
    fin_cases q <;> simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
      sup_of_le_right hij, sup_of_le_right hjk, sup_of_le_right (hij.trans hjk)] <;> rfl

/-- The decomposition of the long side of a triangle of a simplex. -/
def triangleSplit {N : ℕ} {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    GammaSplit (edgeHom i j) (edgeHom j k) (edgeHom i k) :=
  sideSplit.comp (triangleHom i j k) (triangleHom_sides hij hjk).1 (triangleHom_sides hij hjk).2.1
    (triangleHom_sides hij hjk).2.2

/-- The folding of a triangle of a simplex. -/
noncomputable def comparison {N : ℕ} (W : gammaLevel (hoPointsDiagram hT) N)
    {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    edgeObj hT W i j ⊗ edgeObj hT W j k ≅ edgeObj hT W i k :=
  (segalDiagram_hoPointsDiagram hT).foldIso (triangleSplit hij hjk) (Iso.refl _) (Iso.refl _)

/-- A face of a cell between two images of one object is its conjugate by the comparisons. -/
theorem face_conj {N c a : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {t t' : @Quiver.Hom SegalGamma _ N a}
    {b b' : @Quiver.Hom SegalGamma _ N c} (hb : t ≫ SegalGamma.ofSimplex.map θ.op = b)
    (hb' : t' ≫ SegalGamma.ofSimplex.map θ.op = b') (W : gammaLevel (hoPointsDiagram hT) N)
    (w : (gammaPr (hoPointsDiagram hT) t).obj W ⟶ (gammaPr (hoPointsDiagram hT) t').obj W) :
    (isPinned_plane hT).face θ
        (congrArg HoPoint.point (Functor.congr_obj (SegalDiagram.pr_comp _ _ hb) W).symm)
        (congrArg HoPoint.point (Functor.congr_obj (SegalDiagram.pr_comp _ _ hb') W).symm) w =
      ((SegalDiagram.cmp _ _ hb).app W).hom ≫
        (gammaPr (hoPointsDiagram hT) (SegalGamma.ofSimplex.map θ.op)).map w ≫
        ((SegalDiagram.cmp _ _ hb').app W).inv := by
  have h := face_eq hT θ (Functor.congr_obj (SegalDiagram.pr_comp _ _ hb) W).symm
    (Functor.congr_obj (SegalDiagram.pr_comp _ _ hb') W).symm w
  simp only [SegalDiagram.cmp, Iso.app_hom, Iso.app_inv, eqToIso.hom, eqToIso.inv, eqToHom_app]
  exact h

/-- The horizontal composite of two cells is their tensor product. -/
theorem comparison_hcomp {N : ℕ} (W : gammaLevel (hoPointsDiagram hT) N)
    {i j k i' j' k' : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (f : edgeObj hT W i j ⟶ edgeObj hT W i' j') (g : edgeObj hT W j k ⟶ edgeObj hT W j' k') :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    (comparison hT W hij hjk).hom ≫
        (isPinned_plane hT).hcomp (ω := W.point) hij hjk hij' hjk' f g =
      (f ⊗ₘ g) ≫ (comparison hT W hij' hjk').hom := by
  let hP := segalDiagram_hoPointsDiagram hT
  let := hP.monoidalCategory
  let hW := isPinned_plane hT
  let w : (gammaPr (hoPointsDiagram hT) (triangleHom i j k)).obj W ⟶
      (gammaPr (hoPointsDiagram hT) (triangleHom i' j' k')).obj W :=
    hW.fillTriangle (ω := W.point) hij hjk hij' hjk' f g
  have h₂ : ((SegalDiagram.cmp _ _ (triangleHom_sides hij hjk).1).app W).hom ≫
      (gammaPr (hoPointsDiagram hT)
        (SegalGamma.ofSimplex.map (SimplexCategory.δ (2 : Fin 3)).op)).map w ≫
      ((SegalDiagram.cmp _ _ (triangleHom_sides hij' hjk').1).app W).inv = f :=
    (face_conj hT _ (triangleHom_sides hij hjk).1 (triangleHom_sides hij' hjk').1 W w).symm.trans
      (hW.face_fillTriangle (ω := W.point)
        (hij := hij) (hjk := hjk) (hij' := hij') (hjk' := hjk') (α := f) (β := g)).1
  have h₀ : ((SegalDiagram.cmp _ _ (triangleHom_sides hij hjk).2.1).app W).hom ≫
      (gammaPr (hoPointsDiagram hT)
        (SegalGamma.ofSimplex.map (SimplexCategory.δ (0 : Fin 3)).op)).map w ≫
      ((SegalDiagram.cmp _ _ (triangleHom_sides hij' hjk').2.1).app W).inv = g :=
    (face_conj hT _ (triangleHom_sides hij hjk).2.1
      (triangleHom_sides hij' hjk').2.1 W w).symm.trans (hW.face_fillTriangle (ω := W.point)
        (hij := hij) (hjk := hjk) (hij' := hij') (hjk' := hjk') (α := f) (β := g)).2
  have h₁ : hW.hcomp (ω := W.point) hij hjk hij' hjk' f g =
      ((SegalDiagram.cmp _ _ (triangleHom_sides hij hjk).2.2).app W).hom ≫
        (gammaPr (hoPointsDiagram hT)
          (SegalGamma.ofSimplex.map (SimplexCategory.δ (1 : Fin 3)).op)).map w ≫
        ((SegalDiagram.cmp _ _ (triangleHom_sides hij' hjk').2.2).app W).inv :=
    face_conj hT _ (triangleHom_sides hij hjk).2.2 (triangleHom_sides hij' hjk').2.2 W w
  rw [h₁]
  exact (fold_conj hP sideSplit (triangleHom_sides hij hjk).1 (triangleHom_sides hij hjk).2.1
      (triangleHom_sides hij hjk).2.2 (triangleHom_sides hij' hjk').1
      (triangleHom_sides hij' hjk').2.1 (triangleHom_sides hij' hjk').2.2
      (triangleSplit hij hjk) (triangleSplit hij' hjk') W w).trans
    (congrArg₂ (fun p q => hP.tensorFunctor.map (p ×ₘ q) ≫
      hP.fold (triangleSplit hij' hjk') (𝟙 (edgeObj hT W i' j')) (𝟙 (edgeObj hT W j' k'))) h₂ h₀)

/-- The foldings of the triangles of a tetrahedron agree up to the associator. -/
theorem comparison_assoc {N : ℕ} (W : gammaLevel (hoPointsDiagram hT) N)
    {i j k l : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    (α_ (edgeObj hT W i j) (edgeObj hT W j k) (edgeObj hT W k l)).hom ≫
        edgeObj hT W i j ◁ (comparison hT W hjk hkl).hom ≫
          (comparison hT W hij (hjk.trans hkl)).hom =
      (comparison hT W hij hjk).hom ▷ edgeObj hT W k l ≫
        (comparison hT W (hij.trans hjk) hkl).hom := by
  let hP := segalDiagram_hoPointsDiagram hT
  let := hP.monoidalCategory
  change (hP.assocIso _ _ _).hom ≫ hP.tensorFunctor.map (𝟙 _ ×ₘ hP.fold _ _ _) ≫ hP.fold _ _ _ =
    hP.tensorFunctor.map (hP.fold _ _ _ ×ₘ 𝟙 _) ≫ hP.fold _ _ _
  rw [hP.map_comp_fold, hP.map_comp_fold]
  simp only [Iso.refl_hom, Category.comp_id]
  exact hP.assocIso_fold (triangleSplit hij hjk) (triangleSplit hjk hkl)
    (triangleSplit (hij.trans hjk) hkl) (triangleSplit hij (hjk.trans hkl)) _ _ _

/-- A degenerate edge is the map that forgets all elements. -/
theorem edgeHom_self (i : Fin 5) : edgeHom i i = gammaToZero 4 ≫ gammaFromZero := by
  refine SegalGamma.hom_ext ?_
  revert i
  decide

/-- The identification of a degenerate edge with the unit. -/
noncomputable def unitEdge (W : gammaLevel (hoPointsDiagram hT) 4) (i : Fin 5) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    𝟙_ (gammaLevel (hoPointsDiagram hT) 1) ≅ edgeObj hT W i i :=
  (segalDiagram_hoPointsDiagram hT).baseIso W ≪≫
    eqToIso (congrArg (fun f => (gammaPr (hoPointsDiagram hT) f).obj W) (edgeHom_self i).symm)

/-- A triangle degenerate at its first side folds by the left unitor. -/
theorem comparison_unit_left (W : gammaLevel (hoPointsDiagram hT) 4) {i k : Fin 5} (h : i ≤ k) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    (unitEdge hT W i).hom ▷ edgeObj hT W i k ≫ (comparison hT W le_rfl h).hom =
      (λ_ (edgeObj hT W i k)).hom := by
  let hP := segalDiagram_hoPointsDiagram hT
  let := hP.monoidalCategory
  have key : ∀ (z : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ))
      (hz : z = gammaToZero 4 ≫ gammaFromZero) (s : GammaSplit z (edgeHom i k) (edgeHom i k)),
      hP.tensorFunctor.map (((hP.baseIso W).hom ≫
            eqToHom (congrArg (fun f => (gammaPr (hoPointsDiagram hT) f).obj W) hz.symm)) ×ₘ
          𝟙 (edgeObj hT W i k)) ≫ hP.fold s (𝟙 _) (𝟙 _) =
        (hP.leftIso (edgeObj hT W i k)).hom := by
    rintro z rfl s
    simp only [eqToHom_refl, Category.comp_id]
    rw [hP.map_comp_fold]
    simp only [Category.comp_id]
    rw [← hP.leftIso_fold s, Category.comp_id]
  exact key _ (edgeHom_self i) (triangleSplit le_rfl h)

/-- A triangle degenerate at its second side folds by the right unitor. -/
theorem comparison_unit_right (W : gammaLevel (hoPointsDiagram hT) 4) {i k : Fin 5} (h : i ≤ k) :
    letI := (segalDiagram_hoPointsDiagram hT).monoidalCategory
    edgeObj hT W i k ◁ (unitEdge hT W k).hom ≫ (comparison hT W h le_rfl).hom =
      (ρ_ (edgeObj hT W i k)).hom := by
  let hP := segalDiagram_hoPointsDiagram hT
  let := hP.monoidalCategory
  have key : ∀ (z : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ))
      (hz : z = gammaToZero 4 ≫ gammaFromZero) (s : GammaSplit (edgeHom i k) z (edgeHom i k)),
      hP.tensorFunctor.map (𝟙 (edgeObj hT W i k) ×ₘ ((hP.baseIso W).hom ≫
            eqToHom (congrArg (fun f => (gammaPr (hoPointsDiagram hT) f).obj W) hz.symm))) ≫
          hP.fold s (𝟙 _) (𝟙 _) =
        (hP.rightIso (edgeObj hT W i k)).hom := by
    rintro z rfl s
    simp only [eqToHom_refl, Category.comp_id]
    rw [hP.map_comp_fold]
    simp only [Category.comp_id]
    rw [← hP.rightIso_fold s, Category.comp_id]
  exact key _ (edgeHom_self k) (triangleSplit h le_rfl)

end BraidedDualizability
