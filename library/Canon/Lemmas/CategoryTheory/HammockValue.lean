import Canon.CategoryTheory.Localization.Hammock
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Values of hammocks under functors that invert the weak equivalences

Let `W` be a class of maps of a category `C` that contains the identities, and let `G : C ⥤ D`
send the maps of `W` to isomorphisms. A vertex of the hammock mapping space `L^H(C, W)(X, Y)` is
a zigzag from `X` to `Y` whose backward maps lie in `W`, so it has a value `G X ⟶ G Y`: apply `G`
and invert the backward maps. This file proves

* the value is the same at the two ends of an edge of the mapping space
  (`hammockVertexValue_δ`), so it is defined on path components (`hammockComponentValue`);
* it sends the identity and the composition of the mapping spaces to those of `D`, a map `f` of
  `C` to `G f`, and the formal inverse of a map `w` of `W` to the inverse of `G w`;
* a map `w` of `W` and its formal inverse are inverse to each other up to an edge of the
  mapping spaces (`π₀_mk_hammockOfHom_comp_hammockOfInv`,
  `π₀_mk_hammockOfInv_comp_hammockOfHom`).

The first two say that the path components of the mapping spaces map to every localisation of
`C` at `W`; the third that the maps of `W` become equivalences in `L^H(C, W)`.

The maps of `C` give vertices of the mapping spaces, compatibly with identities, composition
(`hammockOfHom_id`, `hammockComp_hammockOfHom`) and relative functors
(`hammockLocalizationMap_hammockOfHom`).
-/

universe v u v' u'

open CategoryTheory Localization.Construction Opposite SimplexCategory Simplicial

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}
  {D : Type u'} [Category.{v'} D]

/-- A functor that inverts `W`, on the paths of forward maps and formal backward maps. -/
noncomputable def zigzagsLiftPaths (G : C ⥤ D) (hG : W.IsInvertedBy G) :
    Paths (LocQuiver W) ⥤ D :=
  Paths.lift
    { obj := fun X => G.obj X.obj
      map := fun f => Sum.elim (fun f => G.map f) (fun w => haveI := hG w.1 w.2; inv (G.map w.1)) f }

/-- On a forward map the extension to paths is `G`. -/
theorem zigzagsLiftPaths_ψ₁ (G : C ⥤ D) (hG : W.IsInvertedBy G) {X Y : C} (f : X ⟶ Y) :
    (zigzagsLiftPaths G hG).map (ψ₁ W f) = G.map f :=
  Paths.lift_toPath _ _

/-- On a formal backward map the extension to paths is the inverse of `G`. -/
theorem zigzagsLiftPaths_ψ₂ (G : C ⥤ D) (hG : W.IsInvertedBy G) {X Y : C} (w : X ⟶ Y)
    (hw : W w) :
    (zigzagsLiftPaths G hG).map (ψ₂ W w hw) = (haveI := hG w hw; inv (G.map w)) :=
  Paths.lift_toPath _ _

/-- A functor that inverts `W` extends to the reduced zigzags. -/
noncomputable def zigzagsLift (G : C ⥤ D) (hG : W.IsInvertedBy G) : W.Zigzags ⥤ D :=
  CategoryTheory.Quotient.lift (ZigzagRel W) (zigzagsLiftPaths G hG) (by
    intro x y f₁ f₂ r
    induction r with
    | id X => rw [zigzagsLiftPaths_ψ₁, G.map_id, Functor.map_id]; rfl
    | comp f g =>
      rw [Functor.map_comp, zigzagsLiftPaths_ψ₁, zigzagsLiftPaths_ψ₁, zigzagsLiftPaths_ψ₁,
        G.map_comp]
      rfl
    | invId X hX =>
      have := hG (𝟙 X) hX
      refine (zigzagsLiftPaths_ψ₂ G hG _ hX).trans (Eq.trans ?_ (Functor.map_id _ _).symm)
      exact IsIso.inv_eq_of_hom_inv_id ((Category.comp_id _).trans (G.map_id X))
    | invComp w w' hw hw' h =>
      rw [Functor.map_comp, zigzagsLiftPaths_ψ₂, zigzagsLiftPaths_ψ₂, zigzagsLiftPaths_ψ₂]
      have := hG w hw
      have := hG w' hw'
      have := hG (w ≫ w') h
      refine IsIso.inv_eq_of_hom_inv_id ?_
      rw [G.map_comp]
      exact (Category.assoc _ _ _).trans
        ((congrArg (G.map w ≫ ·) (IsIso.hom_inv_id_assoc _ _)).trans (IsIso.hom_inv_id _)))

/-- Inverses of the two sides of a commuting square commute with the other two sides. -/
private theorem inv_comp_eq_comp_inv {A B A' B' : D} (a : A ⟶ B) (b : A' ⟶ B') [IsIso a] [IsIso b]
    (tA : A ⟶ A') (tB : B ⟶ B') (h : a ≫ tB = tA ≫ b) : inv a ≫ tA = tB ≫ inv b := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, h]

/-- A natural transformation between functors that invert `W` is natural along paths of
forward and formal backward maps. -/
theorem zigzagsLiftPaths_naturality {G₁ G₂ : C ⥤ D} (h₁ : W.IsInvertedBy G₁)
    (h₂ : W.IsInvertedBy G₂) (τ : G₁ ⟶ G₂) {a b : Paths (LocQuiver W)} (p : a ⟶ b) :
    (zigzagsLiftPaths G₁ h₁).map p ≫ τ.app b.obj = τ.app a.obj ≫ (zigzagsLiftPaths G₂ h₂).map p := by
  induction p using Paths.induction with
  | id =>
    rw [Functor.map_id, Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | comp p q ih =>
    have key : (zigzagsLiftPaths G₁ h₁).map ((Paths.of (LocQuiver W)).map q) ≫ τ.app _ =
        τ.app _ ≫ (zigzagsLiftPaths G₂ h₂).map ((Paths.of (LocQuiver W)).map q) := by
      rcases q with f | ⟨w, hw⟩
      · exact (congrArg (· ≫ _) (zigzagsLiftPaths_ψ₁ G₁ h₁ f)).trans
          ((τ.naturality f).trans (congrArg (_ ≫ ·) (zigzagsLiftPaths_ψ₁ G₂ h₂ f)).symm)
      · have := h₁ w hw
        have := h₂ w hw
        refine (congrArg (· ≫ _) (zigzagsLiftPaths_ψ₂ G₁ h₁ w hw)).trans
          (Eq.trans ?_ (congrArg (_ ≫ ·) (zigzagsLiftPaths_ψ₂ G₂ h₂ w hw)).symm)
        exact @inv_comp_eq_comp_inv _ _ _ _ _ _ (G₁.map w) (G₂.map w) (h₁ w hw) (h₂ w hw) _ _
          (τ.naturality w)
    refine (congrArg (· ≫ τ.app _) (Functor.map_comp _ p _)).trans ?_
    refine Eq.trans ?_ (congrArg (τ.app _ ≫ ·) (Functor.map_comp _ p _)).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ih).trans (Category.assoc _ _ _))

/-- A natural transformation between functors that invert `W` is natural along reduced
zigzags. -/
theorem zigzagsLift_naturality {G₁ G₂ : C ⥤ D} (h₁ : W.IsInvertedBy G₁)
    (h₂ : W.IsInvertedBy G₂) (τ : G₁ ⟶ G₂) {A B : W.Zigzags} (σ : A ⟶ B) :
    (zigzagsLift G₁ h₁).map σ ≫ τ.app B.as.obj = τ.app A.as.obj ≫ (zigzagsLift G₂ h₂).map σ := by
  induction σ using CategoryTheory.Quotient.induction with
  | h p => exact zigzagsLiftPaths_naturality h₁ h₂ τ p

/-- On a forward map the extension to reduced zigzags is `G`. -/
theorem zigzagsLift_map_ψ₁ (G : C ⥤ D) (hG : W.IsInvertedBy G) {X Y : C} (f : X ⟶ Y) :
    (zigzagsLift G hG).map ((CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W f)) =
      G.map f :=
  zigzagsLiftPaths_ψ₁ G hG f

/-- On a formal backward map the extension to reduced zigzags is the inverse of `G`. -/
theorem zigzagsLift_map_ψ₂ (G : C ⥤ D) (hG : W.IsInvertedBy G) {X Y : C} (w : X ⟶ Y)
    (hw : W w) :
    (zigzagsLift G hG).map ((CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W w hw)) =
      (haveI := hG w hw; inv (G.map w)) :=
  zigzagsLiftPaths_ψ₂ G hG w hw

section Hammock

variable (W)

/-- Evaluation of the `W`-diagrams of shape `J` at an object `j`, followed by `G`. -/
def hammockEval (G : C ⥤ D) (J : Type) [SmallCategory J] (j : J) :
    (W.hammockDiagrams J).FullSubcategory ⥤ D :=
  (W.hammockDiagrams J).ι ⋙ (evaluation J C).obj j ⋙ G

variable {W}

/-- Evaluation at a column followed by `G` inverts the pointwise maps of `W`. -/
theorem hammockEval_isInvertedBy {G : C ⥤ D} (hG : W.IsInvertedBy G) (J : Type)
    [SmallCategory J] (j : J) : (W.hammockWeq J).IsInvertedBy (hammockEval W G J j) :=
  fun _ _ _ hf => hG _ (hf j)

/-- The value at the column `j` of a hammock of width `J`, under a functor `G` that inverts `W`:
forward maps go to their components at `j`, backward maps to the inverses. -/
noncomputable def hammockValue {G : C ⥤ D} (hG : W.IsInvertedBy G) (J : Type) [SmallCategory J]
    (j : J) : (W.hammockWeq J).Zigzags ⥤ D :=
  zigzagsLift (hammockEval W G J j) (hammockEval_isInvertedBy hG J j)

/-- Restricting the columns of a hammock along `e` and taking the value at `j'` is taking the
value at `e j'`. -/
theorem hammockValue_map_restrict {G : C ⥤ D} (hG : W.IsInvertedBy G) {J J' : Type}
    [SmallCategory J] [SmallCategory J'] (e : J' ⥤ J) (j' : J')
    {A B : (W.hammockWeq J).Zigzags} (σ : A ⟶ B) :
    (hammockValue hG J' j').map ((W.hammockRestrict e).zigzags.map σ) =
      (hammockValue hG J (e.obj j')).map σ := by
  induction σ using CategoryTheory.Quotient.induction with
  | h p => ?_
  induction p with
  | nil => rfl
  | cons p q ih =>
    exact ((hammockValue hG J' j').map_comp _ _).trans
      (congrArg₂ (· ≫ ·) ih (by
        rcases q with q | ⟨w, hw⟩
        · exact zigzagsLift_map_ψ₁ _ _ _
        · exact zigzagsLift_map_ψ₂ _ _ _ _))

variable [W.ContainsIdentities]

/-- Between constant columns the value of a hammock is the same at the two ends of a map of the
shape `J`: the components of a forward or backward map at the two ends are intertwined by the
maps of the columns, which are identities at the constant columns. -/
theorem hammockValue_map_eq_of_hom {G : C ⥤ D} (hG : W.IsInvertedBy G) {J : Type}
    [SmallCategory J] {j₁ j₂ : J} (g : j₁ ⟶ j₂) {X Y : C}
    (τ : W.hammockConst J X ⟶ W.hammockConst J Y) :
    (hammockValue hG J j₁).map τ = (hammockValue hG J j₂).map τ := by
  let η : hammockEval W G J j₁ ⟶ hammockEval W G J j₂ :=
    Functor.whiskerLeft (W.hammockDiagrams J).ι (Functor.whiskerRight ((evaluation J C).map g) G)
  have h := zigzagsLift_naturality (hammockEval_isInvertedBy hG J j₁)
    (hammockEval_isInvertedBy hG J j₂) η τ
  have hX : η.app (W.hammockConst J X).as.obj = 𝟙 (G.obj X) := G.map_id X
  have hY : η.app (W.hammockConst J Y).as.obj = 𝟙 (G.obj Y) := G.map_id Y
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hY.symm).trans
    (h.trans ((congrArg (· ≫ _) hX).trans (Category.id_comp _))))

/-- The value of a vertex of the hammock mapping space under a functor `G` that inverts `W`: a
zigzag from `X` to `Y` gives a map `G X ⟶ G Y`, its backward maps being inverted. -/
noncomputable def hammockVertexValue {G : C ⥤ D} (hG : W.IsInvertedBy G) {X Y : C}
    (σ : (W.hammockLocalization X Y) _⦋0⦌) : G.obj X ⟶ G.obj Y :=
  (hammockValue hG (toCat.obj ⦋0⦌) (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1))).map
    (show W.hammockConst (toCat.obj ⦋0⦌) X ⟶ W.hammockConst (toCat.obj ⦋0⦌) Y from σ)

/-- The two ends of an edge of the hammock mapping space have the same value. -/
theorem hammockVertexValue_δ {G : C ⥤ D} (hG : W.IsInvertedBy G) {X Y : C}
    (τ : (W.hammockLocalization X Y) _⦋1⦌) :
    hammockVertexValue hG ((W.hammockLocalization X Y).δ 1 τ) =
      hammockVertexValue hG ((W.hammockLocalization X Y).δ 0 τ) := by
  have h₁ := hammockValue_map_restrict hG (toCat.map (SimplexCategory.δ (1 : Fin 2))).toFunctor
    (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1))
    (show W.hammockConst (toCat.obj ⦋1⦌) X ⟶ W.hammockConst (toCat.obj ⦋1⦌) Y from τ)
  have h₀ := hammockValue_map_restrict hG (toCat.map (SimplexCategory.δ (0 : Fin 2))).toFunctor
    (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1))
    (show W.hammockConst (toCat.obj ⦋1⦌) X ⟶ W.hammockConst (toCat.obj ⦋1⦌) Y from τ)
  refine h₁.trans (Eq.trans ?_ h₀.symm)
  exact hammockValue_map_eq_of_hom hG
    (show (show ↑(toCat.obj ⦋1⦌) from (0 : Fin 2)) ⟶ (show ↑(toCat.obj ⦋1⦌) from (1 : Fin 2)) from
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide) : (0 : Fin 2) ⟶ 1)) _

/-- The value of a path component of the hammock mapping space under a functor that inverts
`W`. -/
noncomputable def hammockComponentValue {G : C ⥤ D} (hG : W.IsInvertedBy G) {X Y : C} :
    SSet.π₀ (W.hammockLocalization X Y) → (G.obj X ⟶ G.obj Y) :=
  SSet.π₀.lift (hammockVertexValue hG) fun _ _ e =>
    (congrArg (hammockVertexValue hG) e.src_eq).symm.trans
      ((hammockVertexValue_δ hG e.edge).trans (congrArg (hammockVertexValue hG) e.tgt_eq))

end Hammock

section ZigzagLemmas

variable (W)

/-- The forward identity is the identity zigzag. -/
theorem zigzag_ψ₁_id (A : C) :
    (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W (𝟙 A)) = 𝟙 _ :=
  (CategoryTheory.Quotient.sound _ (ZigzagRel.id A)).trans (Functor.map_id _ _)

/-- The formal inverse of the identity is the identity zigzag. -/
theorem zigzag_ψ₂_id (A : C) (h : W (𝟙 A)) :
    (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W (𝟙 A) h) = 𝟙 _ :=
  (CategoryTheory.Quotient.sound _ (ZigzagRel.invId A h)).trans (Functor.map_id _ _)

/-- A forward map followed by its formal inverse depends on the map only up to an equality
of its target. -/
theorem zigzag_hom_inv_congr {A B B' : C} (h : B = B') (g : A ⟶ B) (g' : A ⟶ B') (hg : W g)
    (hg' : W g') (e : g ≫ eqToHom h = g') :
    (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W g) ≫
        (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W g hg) =
      (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W g') ≫
        (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W g' hg') := by
  subst h
  obtain rfl : g = g' := by simpa using e
  rfl

/-- The formal inverse of a map followed by the map depends on the map only up to an equality
of its source. -/
theorem zigzag_inv_hom_congr {A B B' : C} (h : B = B') (g : B ⟶ A) (g' : B' ⟶ A) (hg : W g)
    (hg' : W g') (e : g = eqToHom h ≫ g') :
    (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W g hg) ≫
        (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W g) =
      (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W g' hg') ≫
        (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W g') := by
  subst h
  obtain rfl : g = g' := by simpa using e
  rfl

variable {W}

/-- A relative functor sends a forward map to the forward map of its image. -/
theorem zigzags_map_ψ₁ {D' : Type u'} [Category.{v'} D'] {W' : MorphismProperty D'}
    (Φ : LocalizerMorphism W W') {A B : C} (g : A ⟶ B) :
    Φ.zigzags.map ((CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W g)) =
      (CategoryTheory.Quotient.functor (ZigzagRel W')).map (ψ₁ W' (Φ.functor.map g)) :=
  Paths.lift_toPath _ _

/-- A relative functor sends a formal backward map to the formal backward map of its
image. -/
theorem zigzags_map_ψ₂ {D' : Type u'} [Category.{v'} D'] {W' : MorphismProperty D'}
    (Φ : LocalizerMorphism W W') {A B : C} (g : A ⟶ B) (hg : W g) :
    Φ.zigzags.map ((CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W g hg)) =
      (CategoryTheory.Quotient.functor (ZigzagRel W')).map
        (ψ₂ W' (Φ.functor.map g) (Φ.map _ hg)) :=
  Paths.lift_toPath _ _

end ZigzagLemmas

section Vertices

variable (W) [W.ContainsIdentities]

/-- The constant `W`-diagram of shape `J` at `X`. -/
def hammockConstDiagram (J : Type) [SmallCategory J] (X : C) :
    (W.hammockDiagrams J).FullSubcategory :=
  ⟨(Functor.const J).obj X, fun _ _ _ => W.id_mem X⟩

/-- The hammock of width `J` with one forward column, constant at a map of `C`. -/
def hammockConstMap (J : Type) [SmallCategory J] {X Y : C} (f : X ⟶ Y) :
    W.hammockConst J X ⟶ W.hammockConst J Y :=
  (CategoryTheory.Quotient.functor _).map (ψ₁ (W.hammockWeq J)
    (ObjectProperty.homMk ((Functor.const J).map f) :
      W.hammockConstDiagram J X ⟶ W.hammockConstDiagram J Y))

/-- The hammock of width `J` with one backward column, constant at a map of `W`. -/
def hammockConstInv (J : Type) [SmallCategory J] {X Y : C} (w : X ⟶ Y) (hw : W w) :
    W.hammockConst J Y ⟶ W.hammockConst J X :=
  (CategoryTheory.Quotient.functor _).map (ψ₂ (W.hammockWeq J)
    (ObjectProperty.homMk ((Functor.const J).map w) :
      W.hammockConstDiagram J X ⟶ W.hammockConstDiagram J Y) (fun _ => hw))

/-- The vertex of the hammock mapping space of a map of `C`. -/
def hammockOfHom {X Y : C} (f : X ⟶ Y) : (W.hammockLocalization X Y) _⦋0⦌ :=
  W.hammockConstMap (toCat.obj ⦋0⦌) f

/-- The vertex of the hammock mapping space of the formal inverse of a map of `W`. -/
def hammockOfInv {X Y : C} (w : X ⟶ Y) (hw : W w) : (W.hammockLocalization Y X) _⦋0⦌ :=
  W.hammockConstInv (toCat.obj ⦋0⦌) w hw

variable {W}

/-- The value of the vertex of a map `f` of `C` is `G f`. -/
theorem hammockVertexValue_ofHom {G : C ⥤ D} (hG : W.IsInvertedBy G) {X Y : C} (f : X ⟶ Y) :
    hammockVertexValue hG (W.hammockOfHom f) = G.map f :=
  zigzagsLift_map_ψ₁ _ _ _

/-- The value of the vertex of the formal inverse of a map `w` of `W` is the inverse of
`G w`. -/
theorem hammockVertexValue_ofInv {G : C ⥤ D} (hG : W.IsInvertedBy G) {X Y : C} (w : X ⟶ Y)
    (hw : W w) :
    hammockVertexValue hG (W.hammockOfInv w hw) = (haveI := hG w hw; inv (G.map w)) :=
  zigzagsLift_map_ψ₂ _ _ _ _

/-- The value of the identity of the hammock mapping space is the identity. -/
theorem hammockVertexValue_id {G : C ⥤ D} (hG : W.IsInvertedBy G) (X : C) :
    hammockVertexValue hG ((W.hammockId X).app (Opposite.op ⦋0⦌) PUnit.unit) = 𝟙 (G.obj X) :=
  Functor.map_id _ _

/-- The value of a composite in the hammock mapping spaces is the composite of the values. -/
theorem hammockVertexValue_comp {G : C ⥤ D} (hG : W.IsInvertedBy G) {X Y Z : C}
    (σ : (W.hammockLocalization X Y) _⦋0⦌) (τ : (W.hammockLocalization Y Z) _⦋0⦌) :
    hammockVertexValue hG ((W.hammockComp X Y Z).app (Opposite.op ⦋0⦌) (σ, τ)) =
      hammockVertexValue hG σ ≫ hammockVertexValue hG τ :=
  Functor.map_comp _ _ _

end Vertices

section Inverse

variable [W.ContainsIdentities]

/-- A `W`-diagram of shape `[0]` is the constant diagram at its value. -/
theorem hammockDiagram_zero_eq (B : (W.hammockDiagrams (toCat.obj ⦋0⦌)).FullSubcategory) :
    B = W.hammockConstDiagram (toCat.obj ⦋0⦌)
      (B.obj.obj (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1))) := by
  refine ObjectProperty.FullSubcategory.ext (Functor.ext (fun j => ?_) (fun j j' f => ?_))
  · obtain rfl : j = (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1)) :=
      Subsingleton.elim (α := Fin 1) _ _
    rfl
  · obtain rfl : j = (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1)) :=
      Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j' = (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1)) :=
      Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : f = 𝟙 _ := Subsingleton.elim (α := ((0 : Fin 1) ⟶ (0 : Fin 1))) _ _
    simp [hammockConstDiagram]
    exact B.obj.map_id _

omit [W.ContainsIdentities] in
/-- The components of a map of `W`-diagrams that comes from an equality of diagrams. -/
theorem hammockDiagrams_eqToHom_hom_app {J : Type} [SmallCategory J]
    {B B' : (W.hammockDiagrams J).FullSubcategory} (h : B = B') (j : J) :
    (eqToHom h).hom.app j =
      eqToHom (congrArg (fun B : (W.hammockDiagrams J).FullSubcategory => B.obj.obj j) h) := by
  subst h
  rfl

/-- The `W`-diagram `X ⟶ Y` of shape `[1]` on a map `w` of `W`. -/
def hammockArrow {X Y : C} (w : X ⟶ Y) (hw : W w) :
    (W.hammockDiagrams (toCat.obj ⦋1⦌)).FullSubcategory :=
  ⟨ComposableArrows.mk₁ w, fun (i j : Fin 2) (f : i ⟶ j) => by
    have hij : i ≤ j := leOfHom f
    show W (ComposableArrows.Mk₁.map w i j hij)
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _ => exact W.id_mem X
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact hw
    | ⟨1, _⟩, ⟨1, _⟩, _ => exact W.id_mem Y⟩

/-- The map from the constant diagram at `X` to the diagram `X ⟶ Y`, the identity and `w`. -/
def hammockArrowSource {X Y : C} (w : X ⟶ Y) (hw : W w) :
    W.hammockConstDiagram (toCat.obj ⦋1⦌) X ⟶ hammockArrow w hw :=
  ObjectProperty.homMk (ComposableArrows.homMk₁ (F := (Functor.const (Fin 2)).obj X)
    (G := ComposableArrows.mk₁ w) (𝟙 X) w rfl)

/-- The map from the diagram `X ⟶ Y` to the constant diagram at `Y`, `w` and the identity. -/
def hammockArrowTarget {X Y : C} (w : X ⟶ Y) (hw : W w) :
    hammockArrow w hw ⟶ W.hammockConstDiagram (toCat.obj ⦋1⦌) Y :=
  ObjectProperty.homMk (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ w)
    (G := (Functor.const (Fin 2)).obj Y) w (𝟙 Y) rfl)

/-- The map from the constant diagram at `X` to `X ⟶ Y` is pointwise in `W`. -/
theorem hammockWeq_hammockArrowSource {X Y : C} (w : X ⟶ Y) (hw : W w) :
    W.hammockWeq (toCat.obj ⦋1⦌) (hammockArrowSource w hw) :=
  fun (j : Fin 2) => by
    match j with
    | ⟨0, _⟩ => exact W.id_mem X
    | ⟨1, _⟩ => exact hw

/-- The map from `X ⟶ Y` to the constant diagram at `Y` is pointwise in `W`. -/
theorem hammockWeq_hammockArrowTarget {X Y : C} (w : X ⟶ Y) (hw : W w) :
    W.hammockWeq (toCat.obj ⦋1⦌) (hammockArrowTarget w hw) :=
  fun (j : Fin 2) => by
    match j with
    | ⟨0, _⟩ => exact hw
    | ⟨1, _⟩ => exact W.id_mem Y

/-- The edge of the hammock mapping space from `X` to itself with the column `X ⟶ Y` in the
middle, reached forward and left backward. -/
def hammockHomInvEdge {X Y : C} (w : X ⟶ Y) (hw : W w) : (W.hammockLocalization X X) _⦋1⦌ :=
  (show W.hammockConst (toCat.obj ⦋1⦌) X ⟶ W.hammockConst (toCat.obj ⦋1⦌) X from
    (CategoryTheory.Quotient.functor _).map (ψ₁ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowSource w hw)) ≫
      (CategoryTheory.Quotient.functor _).map (ψ₂ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowSource w hw) (hammockWeq_hammockArrowSource w hw)))

/-- The source of `hammockHomInvEdge` is the identity. -/
theorem hammockHomInvEdge_δ_one {X Y : C} (w : X ⟶ Y) (hw : W w) :
    (W.hammockLocalization X X).δ 1 (hammockHomInvEdge w hw) =
      (W.hammockId X).app (Opposite.op ⦋0⦌) PUnit.unit := by
  show (W.hammockRestrict (toCat.map (SimplexCategory.δ (1 : Fin 2))).toFunctor).zigzags.map
    ((CategoryTheory.Quotient.functor _).map (ψ₁ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowSource w hw)) ≫
      (CategoryTheory.Quotient.functor _).map (ψ₂ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowSource w hw) (hammockWeq_hammockArrowSource w hw))) = 𝟙 _
  refine (Functor.map_comp _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (zigzags_map_ψ₁ _ _) (zigzags_map_ψ₂ _ _ _)).trans ?_
  refine (zigzag_hom_inv_congr _ (hammockDiagram_zero_eq _) _
    (𝟙 (W.hammockConstDiagram (toCat.obj ⦋0⦌) X)) _ (fun _ => W.id_mem X) ?_).trans ?_
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun j => ?_))
    obtain rfl : j = (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1)) :=
      Subsingleton.elim (α := Fin 1) _ _
    refine (congrArg (_ ≫ ·) (hammockDiagrams_eqToHom_hom_app _ _)).trans ?_
    exact Category.comp_id _
  · exact (congrArg₂ (· ≫ ·) (zigzag_ψ₁_id _ _) (zigzag_ψ₂_id _ _ _)).trans (Category.comp_id _)

/-- The target of `hammockHomInvEdge` is `w` followed by its formal inverse. -/
theorem hammockHomInvEdge_δ_zero {X Y : C} (w : X ⟶ Y) (hw : W w) :
    (W.hammockLocalization X X).δ 0 (hammockHomInvEdge w hw) =
      (W.hammockComp X Y X).app (Opposite.op ⦋0⦌) (W.hammockOfHom w, W.hammockOfInv w hw) := by
  show (W.hammockRestrict (toCat.map (SimplexCategory.δ (0 : Fin 2))).toFunctor).zigzags.map
    ((CategoryTheory.Quotient.functor _).map (ψ₁ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowSource w hw)) ≫
      (CategoryTheory.Quotient.functor _).map (ψ₂ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowSource w hw) (hammockWeq_hammockArrowSource w hw))) =
    W.hammockConstMap (toCat.obj ⦋0⦌) w ≫ W.hammockConstInv (toCat.obj ⦋0⦌) w hw
  refine (Functor.map_comp _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (zigzags_map_ψ₁ _ _) (zigzags_map_ψ₂ _ _ _)).trans ?_
  refine (zigzag_hom_inv_congr _ (hammockDiagram_zero_eq _) _
    (ObjectProperty.homMk ((Functor.const _).map w) :
      W.hammockConstDiagram (toCat.obj ⦋0⦌) X ⟶ W.hammockConstDiagram (toCat.obj ⦋0⦌) Y)
    _ (fun _ => hw) ?_).trans rfl
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun j => ?_))
  obtain rfl : j = (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1)) :=
    Subsingleton.elim (α := Fin 1) _ _
  refine (congrArg (_ ≫ ·) (hammockDiagrams_eqToHom_hom_app _ _)).trans ?_
  exact Category.comp_id _

/-- The edge of the hammock mapping space from `Y` to itself with the column `X ⟶ Y` in the
middle, reached backward and left forward. -/
def hammockInvHomEdge {X Y : C} (w : X ⟶ Y) (hw : W w) : (W.hammockLocalization Y Y) _⦋1⦌ :=
  (show W.hammockConst (toCat.obj ⦋1⦌) Y ⟶ W.hammockConst (toCat.obj ⦋1⦌) Y from
    (CategoryTheory.Quotient.functor _).map (ψ₂ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowTarget w hw) (hammockWeq_hammockArrowTarget w hw)) ≫
      (CategoryTheory.Quotient.functor _).map (ψ₁ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowTarget w hw)))

/-- The source of `hammockInvHomEdge` is the formal inverse of `w` followed by `w`. -/
theorem hammockInvHomEdge_δ_one {X Y : C} (w : X ⟶ Y) (hw : W w) :
    (W.hammockLocalization Y Y).δ 1 (hammockInvHomEdge w hw) =
      (W.hammockComp Y X Y).app (Opposite.op ⦋0⦌) (W.hammockOfInv w hw, W.hammockOfHom w) := by
  show (W.hammockRestrict (toCat.map (SimplexCategory.δ (1 : Fin 2))).toFunctor).zigzags.map
    ((CategoryTheory.Quotient.functor _).map (ψ₂ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowTarget w hw) (hammockWeq_hammockArrowTarget w hw)) ≫
      (CategoryTheory.Quotient.functor _).map (ψ₁ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowTarget w hw))) =
    W.hammockConstInv (toCat.obj ⦋0⦌) w hw ≫ W.hammockConstMap (toCat.obj ⦋0⦌) w
  refine (Functor.map_comp _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (zigzags_map_ψ₂ _ _ _) (zigzags_map_ψ₁ _ _)).trans ?_
  refine (zigzag_inv_hom_congr _ (hammockDiagram_zero_eq _) _
    (ObjectProperty.homMk ((Functor.const _).map w) :
      W.hammockConstDiagram (toCat.obj ⦋0⦌) X ⟶ W.hammockConstDiagram (toCat.obj ⦋0⦌) Y)
    _ (fun _ => hw) ?_).trans rfl
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun j => ?_))
  obtain rfl : j = (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1)) :=
    Subsingleton.elim (α := Fin 1) _ _
  refine Eq.trans ?_ (congrArg (· ≫ _) (hammockDiagrams_eqToHom_hom_app _ _)).symm
  exact (Category.id_comp _).symm

/-- The target of `hammockInvHomEdge` is the identity. -/
theorem hammockInvHomEdge_δ_zero {X Y : C} (w : X ⟶ Y) (hw : W w) :
    (W.hammockLocalization Y Y).δ 0 (hammockInvHomEdge w hw) =
      (W.hammockId Y).app (Opposite.op ⦋0⦌) PUnit.unit := by
  show (W.hammockRestrict (toCat.map (SimplexCategory.δ (0 : Fin 2))).toFunctor).zigzags.map
    ((CategoryTheory.Quotient.functor _).map (ψ₂ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowTarget w hw) (hammockWeq_hammockArrowTarget w hw)) ≫
      (CategoryTheory.Quotient.functor _).map (ψ₁ (W.hammockWeq (toCat.obj ⦋1⦌))
        (hammockArrowTarget w hw))) = 𝟙 _
  refine (Functor.map_comp _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (zigzags_map_ψ₂ _ _ _) (zigzags_map_ψ₁ _ _)).trans ?_
  refine (zigzag_inv_hom_congr _ (hammockDiagram_zero_eq _) _
    (𝟙 (W.hammockConstDiagram (toCat.obj ⦋0⦌) Y)) _ (fun _ => W.id_mem Y) ?_).trans ?_
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun j => ?_))
    obtain rfl : j = (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1)) :=
      Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ (congrArg (· ≫ _) (hammockDiagrams_eqToHom_hom_app _ _)).symm
    exact (Category.id_comp _).symm
  · exact (congrArg₂ (· ≫ ·) (zigzag_ψ₂_id _ _ _) (zigzag_ψ₁_id _ _)).trans (Category.comp_id _)

/-- A map of `W` followed by its formal inverse lies in the path component of the identity of
the hammock mapping space. -/
theorem π₀_mk_hammockOfHom_comp_hammockOfInv {X Y : C} (w : X ⟶ Y) (hw : W w) :
    SSet.π₀.mk ((W.hammockComp X Y X).app (Opposite.op ⦋0⦌)
        (W.hammockOfHom w, W.hammockOfInv w hw)) =
      SSet.π₀.mk ((W.hammockId X).app (Opposite.op ⦋0⦌) PUnit.unit) :=
  (SSet.π₀.sound (SSet.Edge.mk (hammockHomInvEdge w hw) (hammockHomInvEdge_δ_one w hw)
    (hammockHomInvEdge_δ_zero w hw))).symm

/-- The formal inverse of a map of `W` followed by the map lies in the path component of the
identity of the hammock mapping space. -/
theorem π₀_mk_hammockOfInv_comp_hammockOfHom {X Y : C} (w : X ⟶ Y) (hw : W w) :
    SSet.π₀.mk ((W.hammockComp Y X Y).app (Opposite.op ⦋0⦌)
        (W.hammockOfInv w hw, W.hammockOfHom w)) =
      SSet.π₀.mk ((W.hammockId Y).app (Opposite.op ⦋0⦌) PUnit.unit) :=
  SSet.π₀.sound (SSet.Edge.mk (hammockInvHomEdge w hw) (hammockInvHomEdge_δ_one w hw)
    (hammockInvHomEdge_δ_zero w hw))

end Inverse

section Strict

variable (W) [W.ContainsIdentities]

/-- The vertex of the identity map is the identity of the hammock mapping space. -/
theorem hammockOfHom_id (X : C) :
    W.hammockOfHom (𝟙 X) = (W.hammockId X).app (Opposite.op ⦋0⦌) PUnit.unit :=
  zigzag_ψ₁_id (W.hammockWeq (toCat.obj ⦋0⦌)) (W.hammockConstDiagram (toCat.obj ⦋0⦌) X)

/-- The composite of the vertices of two maps is the vertex of their composite. -/
theorem hammockComp_hammockOfHom {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (W.hammockComp X Y Z).app (Opposite.op ⦋0⦌) (W.hammockOfHom f, W.hammockOfHom g) =
      W.hammockOfHom (f ≫ g) :=
  ((CategoryTheory.Quotient.sound _ (ZigzagRel.comp
    (ObjectProperty.homMk ((Functor.const (toCat.obj ⦋0⦌)).map f) :
      W.hammockConstDiagram (toCat.obj ⦋0⦌) X ⟶ W.hammockConstDiagram (toCat.obj ⦋0⦌) Y)
    (ObjectProperty.homMk ((Functor.const (toCat.obj ⦋0⦌)).map g) :
      W.hammockConstDiagram (toCat.obj ⦋0⦌) Y ⟶ W.hammockConstDiagram (toCat.obj ⦋0⦌) Z))).trans
    (Functor.map_comp _ _ _)).symm

end Strict

section Functoriality

/-- A forward map conjugated by equalities of its two ends. -/
theorem zigzag_ψ₁_congr {A A' B B' : C} (hA : A = A') (hB : B = B') (g : A ⟶ B) (g' : A' ⟶ B')
    (e : g = eqToHom hA ≫ g' ≫ eqToHom hB.symm) :
    eqToHom (congrArg (fun Z => (CategoryTheory.Quotient.functor (ZigzagRel W)).obj (ιPaths _ Z))
          hA).symm ≫
        (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W g) ≫
          eqToHom (congrArg (fun Z => (CategoryTheory.Quotient.functor (ZigzagRel W)).obj
            (ιPaths _ Z)) hB) =
      (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W g') := by
  subst hA hB
  obtain rfl : g = g' := by simpa using e
  simp

variable [W.ContainsIdentities] {C' : Type u} [Category.{v} C'] {W' : MorphismProperty C'}
  [W'.ContainsIdentities]

/-- A relative functor sends the vertex of a map to the vertex of its image. -/
theorem hammockLocalizationMap_hammockOfHom (Φ : LocalizerMorphism W W') {X Y : C} (f : X ⟶ Y) :
    (Φ.hammockLocalizationMap X Y).app (Opposite.op ⦋0⦌) (W.hammockOfHom f) =
      W'.hammockOfHom (Φ.functor.map f) := by
  have hZ : ∀ Z : C, (Φ.hammockPost (toCat.obj ⦋0⦌)).functor.obj
      (W.hammockConstDiagram (toCat.obj ⦋0⦌) Z) =
        W'.hammockConstDiagram (toCat.obj ⦋0⦌) (Φ.functor.obj Z) := fun Z =>
    ObjectProperty.FullSubcategory.ext (Functor.ext (fun _ => rfl) (fun _ _ _ => by
      show Φ.functor.map (𝟙 Z) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      rw [Φ.functor.map_id, Category.id_comp, Category.id_comp]))
  have key := zigzags_map_ψ₁ (Φ.hammockPost (toCat.obj ⦋0⦌))
    (ObjectProperty.homMk ((Functor.const (toCat.obj ⦋0⦌)).map f) :
      W.hammockConstDiagram (toCat.obj ⦋0⦌) X ⟶ W.hammockConstDiagram (toCat.obj ⦋0⦌) Y)
  refine (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) key).trans ?_
  refine zigzag_ψ₁_congr (W := W'.hammockWeq (toCat.obj ⦋0⦌)) (hZ X) (hZ Y) _ _ ?_
  ext j
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (hammockDiagrams_eqToHom_hom_app (hZ X) j).symm
    (congrArg₂ (· ≫ ·) rfl (hammockDiagrams_eqToHom_hom_app (hZ Y).symm j).symm))
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Functoriality

end CategoryTheory.MorphismProperty
