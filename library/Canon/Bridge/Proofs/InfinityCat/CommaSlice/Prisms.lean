/-
Cylinders of sections on prisms of transformations to constant functors.
-/
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitUniqueness

/-!
# Cylinders of sections on prisms

A transformation of a diagram to an object gives a cylinder of a section.  A map of such
transformations gives a homotopy of cylinders.  So the section inverts a morphism along which one
colimit cylinder is carried to another, and cylinders whose diagrams differ by a transformation
that the section inverts are colimits together.

## Main definitions

* `Canon.RelativeExtension.prismDiagram`

## Main results

* `Canon.RelativeExtension.isEquivalenceEdge_val_of_prismDiagrams`
* `Canon.RelativeExtension.isColimitCylinder_prismDiagram_iff`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {D : Type u} [Category.{0} D] (χ : D ⥤ I)
  {F : I ⥤ SSet.{u}} {J : Type} [SmallCategory J]

/-- The arrows of a functor to an object under the image of its end. -/
def endLeg {E : J ⥤ D} {d : D} (σ : E ⟶ (Functor.const J).obj d) {c : I} (h : χ.obj d ⟶ c) :
    E ⋙ χ ⟶ (Functor.const J).obj c where
  app j := χ.map (σ.app j) ≫ h
  naturality j j' f := by
    refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.comp_id _).symm
    refine congrArg (· ≫ h) ((χ.map_comp _ _).symm.trans (congrArg χ.map ?_))
    exact (σ.naturality f).trans (Category.comp_id _)

/-- The prism of a transformation. -/
abbrev prism {G G' : J ⥤ D} (κ : G ⟶ G') : Fin 2 × J ⥤ D :=
  Functor.uncurry.obj (ComposableArrows.mk₁ κ)

/-- A transformation continued by the arrows of its target to an end, on its prism. -/
def prismTo {G G' : J ⥤ D} (κ : G ⟶ G') {d : D} (σ : G' ⟶ (Functor.const J).obj d) :
    prism κ ⟶ (Functor.const (Fin 2 × J)).obj d where
  app
    | (0, j) => κ.app j ≫ σ.app j
    | (1, j) => σ.app j
  naturality := by
    have hσ : ∀ {j j' : J} (f : j ⟶ j'), G'.map f ≫ σ.app j' = σ.app j :=
      fun f ↦ (σ.naturality f).trans (Category.comp_id _)
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨h, f⟩
    refine Eq.trans ?_ (Category.comp_id _).symm
    match i, i' with
    | 0, 0 =>
      show (𝟙 _ ≫ G.map f) ≫ κ.app j' ≫ σ.app j' = κ.app j ≫ σ.app j
      rw [Category.id_comp, κ.naturality_assoc, hσ]
    | 0, 1 =>
      show (κ.app j ≫ G'.map f) ≫ σ.app j' = κ.app j ≫ σ.app j
      rw [Category.assoc, hσ]
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 =>
      show (𝟙 _ ≫ G'.map f) ≫ σ.app j' = σ.app j
      rw [Category.id_comp, hσ]

variable (Φ : PartialSection (nerveProj χ) F fun {_} _ ↦ True)

/-- The cylinder of a section on the prism of a transformation continued to an end. -/
def prismDiagram {G G' : J ⥤ D} (κ : G ⟶ G') {d : D} (σ : G' ⟶ (Functor.const J).obj d) {c : I}
    (h : χ.obj d ⟶ c) : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ F.obj c :=
  Canon.nerveCylinder.{u} J ≫ sectionDiagram χ Φ (prism κ) (endLeg χ (prismTo κ σ) h)

/-- Simplices over an object agree if their chains and their arrows to it do. -/
theorem mk_eq_of_heq {c : I} {m : SimplexCategoryᵒᵖ} {σ σ' : ComposableArrows D m.unop.len}
    (e : σ = σ') {φ : χ.obj (σ.obj (Fin.last _)) ⟶ c}
    {φ' : χ.obj (σ'.obj (Fin.last _)) ⟶ c} (hφ : HEq φ φ') :
    mk (nerveProj χ) (m := m) σ φ = mk (nerveProj χ) (m := m) σ' φ' := by
  subst e
  rw [eq_of_heq hφ]

/-- Diagrams of a section on equal functors with equal arrows to the object agree. -/
theorem sectionDiagram_congr {G G' : J ⥤ D} (e : G = G') {c : I}
    {β : G ⋙ χ ⟶ (Functor.const J).obj c} {β' : G' ⋙ χ ⟶ (Functor.const J).obj c}
    (hβ : ∀ j, HEq (β.app j) (β'.app j)) :
    sectionDiagram χ Φ G β = sectionDiagram χ Φ G' β' := by
  subst e
  exact congrArg _ (NatTrans.ext (funext fun j ↦ eq_of_heq (hβ j)))

variable {G G' : J ⥤ D} (κ : G ⟶ G') {d : D} (σ : G' ⟶ (Functor.const J).obj d) {c : I}
  (h : χ.obj d ⟶ c)

/-- The start of the cylinder is the diagram of the source. -/
theorem ι₀_comp_prismDiagram :
    SSet.ι₀ ≫ prismDiagram χ Φ κ σ h = sectionDiagram χ Φ G (endLeg χ (κ ≫ σ) h) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Φ.val_congr ?_ _ trivial
  refine mk_eq_of_heq χ ?_ ?_
  · refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i i' f ↦ heq_of_eq ?_
    show 𝟙 (G.obj (x.down.obj i)) ≫ G.map (x.down.map f) = G.map (x.down.map f)
    exact Category.id_comp _
  · exact HEq.rfl

/-- The end of the cylinder is the diagram of the target. -/
theorem ι₁_comp_prismDiagram :
    SSet.ι₁ ≫ prismDiagram χ Φ κ σ h = sectionDiagram χ Φ G' (endLeg χ σ h) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Φ.val_congr ?_ _ trivial
  refine mk_eq_of_heq χ ?_ ?_
  · refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i i' f ↦ heq_of_eq ?_
    show 𝟙 (G'.obj (x.down.obj i)) ≫ G'.map (x.down.map f) = G'.map (x.down.map f)
    exact Category.id_comp _
  · exact HEq.rfl

/-- The edge of the cylinder at an object is the value at the component. -/
theorem prismDiagram_edge (j : J) (y : (SSet.uliftFunctor.{u, 0}.obj (nerve J)) _⦋1⦌)
    (hy : y.down = (Functor.const _).obj j) :
    (prismDiagram χ Φ κ σ h).app (op ⦋1⦌) (y, SSet.stdSimplex.objMk₁ 1) =
      Φ.val c (mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ (κ.app j))
        (χ.map (σ.app j) ≫ h)) trivial := by
  obtain ⟨y⟩ := y
  obtain rfl : y = (Functor.const _).obj j := hy
  refine Φ.val_congr ?_ _ trivial
  refine mk_eq_of_heq χ ?_ ?_
  · refine ComposableArrows.ext₁ ?_ ?_ ?_
    · rfl
    · rfl
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    show κ.app j ≫ G'.map (𝟙 j) = κ.app j
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  · exact HEq.rfl

section Comma

variable {K : Type} [SmallCategory K] {ι : K ⥤ D} {e : D} (p : J ⥤ CostructuredArrow ι e)

/-- The arrows of a diagram in a comma category to its object. -/
def arrowsToEnd : p ⋙ CostructuredArrow.proj ι e ⋙ ι ⟶ (Functor.const J).obj e where
  app j := (p.obj j).hom
  naturality _ _ f := (CostructuredArrow.w (p.map f)).trans (Category.comp_id _).symm

/-- The prism of the comma category, restricted, is the prism of the arrows to the object. -/
theorem nerveCylinder_sectionDiagram_commaCylinder {c₀ : I} (h₀ : χ.obj e ⟶ c₀) :
    Canon.nerveCylinder.{u} J ≫ sectionDiagram χ Φ ((𝟭 (Fin 2)).prod p ⋙ commaCylinder ι e)
        (Functor.whiskerLeft ((𝟭 (Fin 2)).prod p) (commaLeg χ ι e h₀)) =
      prismDiagram χ Φ (arrowsToEnd p) (𝟙 _) h₀ := by
  refine congrArg (Canon.nerveCylinder.{u} J ≫ ·) (sectionDiagram_congr χ Φ ?_ ?_)
  · refine CategoryTheory.Functor.hext (fun ⟨i, j⟩ ↦ match i with | 0 => rfl | 1 => rfl) ?_
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨h, f⟩
    match i, i' with
    | 0, 0 =>
      refine heq_of_eq ?_
      show ι.map (𝟙 _ ≫ p.map f).left = 𝟙 _ ≫ ι.map (p.map f).left
      rw [Category.id_comp, Category.id_comp]
    | 0, 1 => exact heq_of_eq (Category.comp_id _).symm
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact heq_of_eq (Category.comp_id _).symm
  · rintro ⟨i, j⟩
    match i with
    | 0 => exact heq_of_eq (congrArg (fun φ ↦ χ.map φ ≫ h₀) (Category.comp_id _).symm)
    | 1 => exact HEq.rfl

end Comma

section Maps

variable {G₀ G₁ : J ⥤ D} {d₀ d₁ : D} {η₀ : G₀ ⟶ (Functor.const J).obj d₀}
  {η₁ : G₁ ⟶ (Functor.const J).obj d₁} (θ : G₀ ⟶ G₁) (f : d₀ ⟶ d₁)

/-- A map of transformations to objects, as a map of their prisms. -/
def prismMap (w : θ ≫ η₁ = η₀ ≫ (Functor.const J).map f) : prism η₀ ⟶ prism η₁ :=
  Functor.uncurry.map (ComposableArrows.homMk₁ θ ((Functor.const J).map f) w.symm)

variable {c₁ : I} (k : χ.obj d₁ ⟶ c₁)

/-- The homotopy of cylinders of a map of transformations. -/
def prismHomotopy (w : θ ≫ η₁ = η₀ ≫ (Functor.const J).map f) :
    SSet.Homotopy (prismDiagram χ Φ η₀ (𝟙 _) (χ.map f ≫ k)) (prismDiagram χ Φ η₁ (𝟙 _) k) :=
  SSet.Homotopy.ofCylinder
    (Canon.nerveCylinder.{u} J ▷ Δ[1] ≫
      prismDiagram χ Φ (prismMap θ f w) (prismTo η₁ (𝟙 _)) k)
    (by
      rw [SSet.ι₀_comp_assoc, ι₀_comp_prismDiagram]
      refine congrArg (Canon.nerveCylinder.{u} J ≫ ·) (sectionDiagram_congr χ Φ rfl ?_)
      rintro ⟨i, j⟩
      refine heq_of_eq ?_
      match i with
      | 0 =>
        show χ.map (θ.app j ≫ η₁.app j ≫ 𝟙 d₁) ≫ k = χ.map (η₀.app j ≫ 𝟙 d₀) ≫ χ.map f ≫ k
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (fun φ ↦ χ.map φ ≫ χ.map f ≫ k) (Category.comp_id _).symm))
        rw [← χ.map_comp]
        refine congrArg (fun φ ↦ χ.map φ ≫ k) ?_
        exact (congrArg (θ.app j ≫ ·) (Category.comp_id (η₁.app j))).trans (NatTrans.congr_app w j)
      | 1 =>
        show χ.map (f ≫ 𝟙 d₁) ≫ k = χ.map (𝟙 d₀) ≫ χ.map f ≫ k
        exact (congrArg (fun φ ↦ χ.map φ ≫ k) (Category.comp_id f)).trans
          ((congrArg (· ≫ χ.map f ≫ k) (χ.map_id d₀)).trans (Category.id_comp _)).symm)
    (by rw [SSet.ι₁_comp_assoc, ι₁_comp_prismDiagram]; rfl)

/-- At the end of the prisms their map is the morphism of the ends. -/
theorem heq_prismMap_end (w : θ ≫ η₁ = η₀ ≫ (Functor.const J).map f) {a a' : Fin 2} (h : a ⟶ a')
    {j j' : J} (v : j ⟶ j') :
    HEq ((prism (prismMap θ f w)).map
        ((h, 𝟙 (1 : Fin 2), v) : (a, (1 : Fin 2), j) ⟶ (a', (1 : Fin 2), j')))
      ((ComposableArrows.mk₁ f).map h) := by
  match a, a' with
  | 0, 0 =>
    obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
    refine heq_of_eq ?_
    show 𝟙 d₀ ≫ 𝟙 d₀ ≫ 𝟙 d₀ = 𝟙 d₀
    rw [Category.id_comp, Category.id_comp]
  | 0, 1 =>
    refine heq_of_eq ?_
    show f ≫ 𝟙 d₁ ≫ 𝟙 d₁ = f
    rw [Category.id_comp, Category.comp_id]
  | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
  | 1, 1 =>
    obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
    refine heq_of_eq ?_
    show 𝟙 d₁ ≫ 𝟙 d₁ ≫ 𝟙 d₁ = 𝟙 d₁
    rw [Category.id_comp, Category.id_comp]

/-- At the end the homotopy is the value at the morphism of the ends. -/
theorem ι₁_whiskerRight_prismHomotopy (w : θ ≫ η₁ = η₀ ≫ (Functor.const J).map f) :
    SSet.ι₁ ▷ Δ[1] ≫ (prismHomotopy χ Φ θ f k w).h =
      snd _ _ ≫ SSet.yonedaEquiv.symm
        (Φ.val c₁ (mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ f) k) trivial) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ ?_
  refine Eq.trans ?_ (Φ.val_map (SSet.stdSimplex.objEquiv t).op _ trivial trivial)
  refine Φ.val_congr ?_ _ trivial
  refine Eq.trans ?_ (map_mk (p := nerveProj χ) _ _ _).symm
  refine mk_eq_of_heq χ (CategoryTheory.Functor.hext (fun i ↦ ?_) fun i i' g ↦ ?_) ?_
  · show (prism (prismMap θ f w)).obj
      ((SSet.stdSimplex.objEquiv t).toOrderHom i, ((1 : Fin 2), x.down.obj i)) =
        (ComposableArrows.mk₁ f).obj ((SSet.stdSimplex.objEquiv t).toOrderHom i)
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom i = z
    match z with
    | 0 => rfl
    | 1 => rfl
  · exact heq_prismMap_end θ f w _ (x.down.map g)
  · have key : ∀ (z : Fin 2) (j : J),
        HEq ((endLeg χ (prismTo (prismMap θ f w) (prismTo η₁ (𝟙 _))) k).app (z, ((1 : Fin 2), j)))
          (χ.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.le_last z))) ≫ k) := fun z j ↦
      match z with
      | 0 => heq_of_eq (congrArg (fun φ ↦ χ.map φ ≫ k) (Category.comp_id f))
      | 1 => HEq.rfl
    exact (key ((SSet.stdSimplex.objEquiv t).toOrderHom (Fin.last _)) _).trans
      (heq_of_eq (congrArg (· ≫ k) (Category.id_comp _).symm))

/-- On the diagram the homotopy of a morphism of the ends alone is constant. -/
theorem ι₀_whiskerRight_prismHomotopy {η : G₀ ⟶ (Functor.const J).obj d₀}
    (w : 𝟙 G₀ ≫ η ≫ (Functor.const J).map f = η ≫ (Functor.const J).map f) :
    SSet.ι₀ ▷ Δ[1] ≫ (prismHomotopy χ Φ (η₀ := η) (𝟙 G₀) f k w).h =
      fst _ _ ≫ sectionDiagram χ Φ G₀ (endLeg χ (η ≫ (Functor.const J).map f) k) := by
  have hmap : ∀ (a a' : Fin 2) (h : a ⟶ a') {j j' : J} (v : j ⟶ j'),
      HEq ((prism (prismMap (η₀ := η) (𝟙 G₀) f w)).map
        ((h, 𝟙 (0 : Fin 2), v) : (a, (0 : Fin 2), j) ⟶ (a', (0 : Fin 2), j'))) (G₀.map v) := by
    intro a a' h j j' v
    match a, a' with
    | 0, 0 =>
      obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
      refine heq_of_eq ?_
      show 𝟙 (G₀.obj j) ≫ 𝟙 (G₀.obj j) ≫ G₀.map v = G₀.map v
      rw [Category.id_comp, Category.id_comp]
    | 0, 1 =>
      refine heq_of_eq ?_
      show 𝟙 (G₀.obj j) ≫ 𝟙 (G₀.obj j) ≫ G₀.map v = G₀.map v
      rw [Category.id_comp, Category.id_comp]
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 =>
      obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
      refine heq_of_eq ?_
      show 𝟙 (G₀.obj j) ≫ 𝟙 (G₀.obj j) ≫ G₀.map v = G₀.map v
      rw [Category.id_comp, Category.id_comp]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ Φ.val_congr ?_ _ trivial
  refine mk_eq_of_heq χ (CategoryTheory.Functor.hext (fun i ↦ ?_) fun i i' g ↦ ?_) ?_
  · show (prism (prismMap (η₀ := η) (𝟙 G₀) f w)).obj
      ((SSet.stdSimplex.objEquiv t).toOrderHom i, ((0 : Fin 2), x.down.obj i)) =
        G₀.obj (x.down.obj i)
    generalize (SSet.stdSimplex.objEquiv t).toOrderHom i = z
    match z with
    | 0 => rfl
    | 1 => rfl
  · exact hmap _ _ _ (x.down.map g)
  · have key : ∀ (z : Fin 2) (j : J),
        HEq ((endLeg χ (prismTo (prismMap (η₀ := η) (𝟙 G₀) f w)
            (prismTo (η ≫ (Functor.const J).map f) (𝟙 _))) k).app (z, ((0 : Fin 2), j)))
          (χ.map (η.app j ≫ f) ≫ k) := fun z j ↦
      match z with
      | 0 => heq_of_eq (congrArg (fun φ ↦ χ.map φ ≫ k)
          ((Category.id_comp _).trans (Category.comp_id _)))
      | 1 => heq_of_eq (congrArg (fun φ ↦ χ.map φ ≫ k) (Category.comp_id _))
    exact key ((SSet.stdSimplex.objEquiv t).toOrderHom (Fin.last _)) _

/-- The ends of an edge of values. -/
theorem map_vertex_val (v : Fin 2) (φ : χ.obj ((ComposableArrows.mk₁ f).obj v) ⟶ c₁)
    (hφ : φ = χ.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.le_last v))) ≫ k) :
    (F.obj c₁).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op
        (Φ.val c₁ (mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ f) k) trivial) =
      vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ ((ComposableArrows.mk₁ f).obj v)) φ := by
  subst hφ
  refine (Φ.val_map _ _ trivial trivial).symm.trans (Φ.val_congr ?_ _ trivial)
  refine (map_mk _ _ _).trans ?_
  refine mk_eq_of_heq χ ?_ ?_
  · exact ComposableArrows.ext₀ rfl
  · exact heq_of_eq (congrArg (· ≫ k) (Category.id_comp _))

/-- The value at a morphism as an edge between the values at its ends. -/
def valueEdge : SSet.Edge
    (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d₀) (χ.map f ≫ k))
    (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d₁) k) :=
  SSet.Edge.mk (Φ.val c₁ (mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ f) k) trivial)
    ((congrArg (fun θ ↦ (F.obj c₁).map θ.op _) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ by fin_cases i; rfl)) :
        SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
      (map_vertex_val χ Φ f k 0 _ rfl))
    ((congrArg (fun θ ↦ (F.obj c₁).map θ.op _) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ by fin_cases i; rfl)) :
        SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
      (map_vertex_val χ Φ f k 1 _
        ((Category.id_comp k).symm.trans (congrArg (· ≫ k) (χ.map_id d₁).symm))))

end Maps

variable {d' : D}

/-- **A section inverts a morphism along which a colimit cylinder on a prism is carried to
another.** -/
theorem isEquivalenceEdge_val_of_prismDiagrams {η : G ⟶ (Functor.const J).obj d} (f : d ⟶ d')
    {c' : I} (k : χ.obj d' ⟶ c')
    (h₀ : SSet.IsColimitCylinder (prismDiagram χ Φ η (𝟙 _) (χ.map f ≫ k))
      (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d) (χ.map f ≫ k)))
    (h₁ : SSet.IsColimitCylinder (prismDiagram χ Φ (η ≫ (Functor.const J).map f) (𝟙 _) k)
      (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d') k)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c'
      (mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ f) k) trivial)) :=
  SSet.isEquivalenceEdge_of_edge_eq (e := valueEdge χ Φ f k) rfl
    (h₀.isEquivalenceEdge h₁ (prismHomotopy χ Φ (𝟙 G) f k (Category.id_comp _)) (valueEdge χ Φ f k)
      (ι₀_whiskerRight_prismHomotopy χ Φ f k (Category.id_comp _))
      (ι₁_whiskerRight_prismHomotopy χ Φ (𝟙 G) f k _))

/-- The value at an identity is degenerate. -/
theorem isEquivalenceEdge_val_id :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
      (mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 d)) h) trivial)) := by
  refine SSet.isEquivalenceEdge_of_edge_eq
    (e := SSet.Edge.id (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d) h)) ?_
    ⟨SSet.Edge.InvStruct.invStructId _⟩
  refine (SSet.Edge.id_edge _).trans ?_
  refine (Φ.val_map _ _ trivial trivial).symm.trans (Φ.val_congr ?_ _ trivial)
  refine (map_mk _ _ _).trans ?_
  refine mk_eq_of_heq χ ?_ ?_
  · refine ComposableArrows.ext₁ ?_ ?_ ?_
    · rfl
    · rfl
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl
  · refine heq_of_eq ((congrArg (· ≫ h) ?_).trans (Category.id_comp h))
    exact (Category.id_comp _).trans (χ.map_id d)

/-- **Cylinders on prisms related by a transformation that the section inverts are colimits
together.** -/
theorem isColimitCylinder_prismDiagram_iff {G₁ : J ⥤ D} (θ : G ⟶ G₁)
    (η : G₁ ⟶ (Functor.const J).obj d)
    [SSet.Quasicategory (F.obj c)]
    (hθ : ∀ j, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
      (mk (nerveProj χ) (m := op ⦋1⦌) (ComposableArrows.mk₁ (θ.app j)) (χ.map (η.app j) ≫ h))
      trivial))) :
    SSet.IsColimitCylinder (prismDiagram χ Φ (θ ≫ η) (𝟙 _) h)
        (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d) h) ↔
      SSet.IsColimitCylinder (prismDiagram χ Φ η (𝟙 _) h)
        (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d) h) := by
  have hk : χ.map (𝟙 d) ≫ h = h := (congrArg (· ≫ h) (χ.map_id d)).trans (Category.id_comp h)
  have w : θ ≫ η = (θ ≫ η) ≫ (Functor.const J).map (𝟙 d) :=
    ((congrArg ((θ ≫ η) ≫ ·) ((Functor.const J).map_id d)).trans (Category.comp_id _)).symm
  let L := prismHomotopy χ Φ θ (𝟙 d) h w
  have hL : L.IsInvertible := by
    rintro ⟨y, t⟩
    obtain ⟨j, rfl⟩ : ∃ j, y = ⟨ComposableArrows.mk₀ j⟩ :=
      ⟨y.down.obj 0, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩
    obtain ⟨v, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk'
      (Φ.val c (mk (nerveProj χ) (m := op ⦋1⦌)
        (ComposableArrows.mk₁ ((prismMap θ (𝟙 d) w).app (v, j)))
        (χ.map ((prismTo η (𝟙 _)).app (v, j)) ≫ h)) trivial)) ?_ ?_
    · refine (prismDiagram_edge χ Φ (prismMap θ (𝟙 d) w) (prismTo η (𝟙 _)) h
        (v, j) _ ?_).symm
      refine CategoryTheory.Functor.hext (fun i ↦ ?_) fun i i' g ↦ ?_
      · refine Prod.ext ?_ rfl
        fin_cases i <;> rfl
      · fin_cases i <;> fin_cases i' <;> exact heq_of_eq (Prod.ext (Subsingleton.elim _ _) rfl)
    · fin_cases v
      · refine SSet.isEquivalenceEdge_of_edge_eq ?_ (hθ j)
        exact congrArg (fun φ ↦ Φ.val c (mk (nerveProj χ) (m := op ⦋1⦌)
          (ComposableArrows.mk₁ (θ.app j)) (χ.map φ ≫ h)) trivial)
          (Category.comp_id _).symm
      · refine SSet.isEquivalenceEdge_of_edge_eq ?_
          (isEquivalenceEdge_val_id χ Φ (χ.map (𝟙 d) ≫ h))
        rfl
  refine (Iff.of_eq ?_).trans ((SSet.IsColimitCylinder.iff_of_homotopy L hL
    (valueEdge χ Φ (𝟙 d) h) (SSet.isEquivalenceEdge_of_edge_eq
      (e := SSet.Edge.mk' _) (by rfl) (isEquivalenceEdge_val_id χ Φ h))
    (ι₁_whiskerRight_prismHomotopy χ Φ θ (𝟙 d) h w)))
  exact congrArg (fun φ ↦ SSet.IsColimitCylinder (prismDiagram χ Φ (θ ≫ η) (𝟙 _) φ)
    (vertexValue (nerveProj χ) Φ (ComposableArrows.mk₀ d) φ)) hk.symm

end Canon.RelativeExtension

end
