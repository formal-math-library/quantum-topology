import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration.EvaluationContraction
import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration.Witnesses.DualityData

universe u

namespace EvaluationContractionSanity

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet SSet.Truncated SSet.Truncated.HomotopyCategory

attribute [local instance] SSet.SymmetricDualizabilityData.symmetric

/-- Test value: the group `ℤ/3`, written multiplicatively.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev G := Multiplicative (ZMod 3)

/-- Test value: the one-object category of `G`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev C := SingleObj G

/-- Test value: `BG`, the nerve of the one-object category of `ℤ/3`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev BG : SSet.{0} := nerve C

/-- Test value: the group law of `ℤ/3` as a functor `C × C ⥤ C`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def mulFunctor : C × C ⥤ C where
  obj _ := SingleObj.star G
  map f := show G from (show G from f.1) * (show G from f.2)
  map_id _ := show (1 : G) * 1 = 1 from mul_one 1
  map_comp f g := by
    show ((show G from g.1) * (show G from f.1)) * ((show G from g.2) * (show G from f.2)) =
      ((show G from g.1) * (show G from g.2)) * ((show G from f.1) * (show G from f.2))
    simp only [mul_comm, mul_left_comm]

/-- Test value: the tensor product `μ : BG × BG → BG`, the group law on simplices.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def μG : BG ⊗ BG ⟶ BG where
  app _ := TypeCat.ofHom fun p => p.1.prod' p.2 ⋙ mulFunctor

/-- Test value: the homotopy category `h(BG)`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev hB := ((truncation 2).obj BG).HomotopyCategory

/-- Test value: the functor `h(BG) ⥤ C` of the nerve adjunction.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def valFunctor : hB ⥤ C := descOfTruncation (𝟙 _)

/-- Test value: the value in `ℤ/3` of a morphism of `h(BG)`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def hval {X Y : hB} (f : X ⟶ Y) : G := valFunctor.map f

/-- The value of a composite is the product of the values.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_comp {X Y Z : hB} (f : X ⟶ Y) (g : Y ⟶ Z) : hval (f ≫ g) = hval g * hval f :=
  valFunctor.map_comp f g

/-- An identity has value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_id (X : hB) : hval (𝟙 X) = 1 := valFunctor.map_id X

/-- In the one-object category of `G` every `eqToHom` is `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem eqToHom_C {X Y : C} (h : X = Y) : eqToHom h = (show X ⟶ Y from (1 : G)) := by
  cases h; rfl

/-- An `eqToHom` of `h(BG)` has value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_eqToHom {X Y : hB} (h : X = Y) : hval (eqToHom h) = 1 := by
  cases h; exact hval_id _

/-- The class of an edge has the value of the edge.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_homMk {x y : BG _⦋0⦌} (e : Edge x y) :
    hval (edgeHoHom e) = (e.edge.hom : G) := by
  refine (descOfTruncation_map_homMk (𝟙 _) e.toTruncated).trans ?_
  simp [nerve.homEquiv]
  rfl

/-- `BG` has one vertex.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
instance subsingleton_vertex : Subsingleton (BG _⦋0⦌) := ⟨fun _ _ => ComposableArrows.ext₀ rfl⟩

/-- `h(BG)` has one object.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hB_eq (X Y : hB) : X = Y :=
  Truncated.HomotopyCategory.ext (Subsingleton.elim (α := BG _⦋0⦌) _ _)

/-- The morphisms of `h(BG)` that are classes of single edges.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def edgeProp : MorphismProperty hB := fun X Y f =>
  ∃ e : ((truncation 2).obj BG).Edge X.as.as Y.as.as, homMk e = f

/-- The composite of two edge classes of `BG` is an edge class.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem comp_edge {x y z : BG _⦋0⦌} (e : Edge x y) (e' : Edge y z) :
    ∃ e'' : Edge x z, edgeHoHom e ≫ edgeHoHom e' = edgeHoHom e'' := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e'
  obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  exact ⟨_, homMk_comp_homMk h⟩

/-- Edge classes of `h(BG)` are closed under identities and composition.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
instance isMultiplicative_edgeProp : edgeProp.IsMultiplicative where
  id_mem X := ⟨.id _, homMk_id _⟩
  comp_mem {X Y Z} f g := by
    rintro ⟨e, rfl⟩ ⟨e', rfl⟩
    obtain ⟨e'', h⟩ := comp_edge (Edge.ofTruncated e) (Edge.ofTruncated e')
    exact ⟨e''.toTruncated, h.symm⟩

/-- Test value: the edge of `BG` with value `g`, between any two vertices.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def edgeOf (x y : BG _⦋0⦌) (g : G) : Edge x y :=
  Edge.mk (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from g))
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The class of `edgeOf x y g` has value `g`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_edgeOf (x y : BG _⦋0⦌) (g : G) : hval (edgeHoHom (edgeOf x y g)) = g := by
  rw [hval_homMk]; rfl

/-- The class of the simplex of `edgeOf x₀ x₀ g`, between any two vertices, has value
`g`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_mk_edgeOf {x y x' y' : BG _⦋0⦌} (g : G) (h₁ : BG.δ 1 (edgeOf x' y' g).edge = x)
    (h₀ : BG.δ 0 (edgeOf x' y' g).edge = y) :
    hval (edgeHoHom (SSet.Edge.mk (edgeOf x' y' g).edge h₁ h₀)) = g := by
  rw [hval_homMk]; rfl

/-- Every morphism of `h(BG)` is the class of an edge.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem exists_edge (x y : BG _⦋0⦌) (f : vertexHoObj x ⟶ vertexHoObj y) :
    ∃ e : Edge x y, edgeHoHom e = f := by
  have h : edgeProp f := (morphismProperty_eq_top (W := edgeProp)
    (fun e => ⟨e, rfl⟩)).symm ▸ trivial
  obtain ⟨e, he⟩ := h
  exact ⟨Edge.ofTruncated e, he⟩

/-- A morphism of `h(BG)` is determined by its value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_injective {X Y : hB} {f g : X ⟶ Y} (h : hval f = hval g) : f = g := by
  obtain ⟨x, rfl⟩ : ∃ x : BG _⦋0⦌, vertexHoObj x = X := mk_surjective X
  obtain ⟨y, rfl⟩ : ∃ y : BG _⦋0⦌, vertexHoObj y = Y := mk_surjective Y
  obtain ⟨e, rfl⟩ := exists_edge x y f
  obtain ⟨e', rfl⟩ := exists_edge x y g
  replace h := (hval_homMk e).symm.trans (h.trans (hval_homMk e'))
  congr 1
  exact Edge.ext (ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by
    simpa [eqToHom_C] using h))

/-- An edge of `BG` is determined by its value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem edge_eq_of_hval {x y : BG _⦋0⦌} {e e' : Edge x y}
    (h : hval (edgeHoHom e) = hval (edgeHoHom e')) : e = e' := by
  replace h := (hval_homMk e).symm.trans (h.trans (hval_homMk e'))
  exact Edge.ext (ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by
    simpa [eqToHom_C] using h))

/-- Test value: the vertex of `BG`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def x₀ : BG _⦋0⦌ := nerveEquiv.symm (SingleObj.star G)

/-- Test value: the morphism of `h(BG)` with value `g`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def homOf {X Y : hB} (g : G) : X ⟶ Y :=
  eqToHom (hB_eq X (vertexHoObj x₀)) ≫ edgeHoHom (edgeOf x₀ x₀ g) ≫ eqToHom (hB_eq _ Y)

/-- `homOf g` has value `g`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_homOf {X Y : hB} (g : G) : hval (homOf (X := X) (Y := Y) g) = g := by
  simp [homOf, hval_comp, hval_eqToHom, hval_edgeOf]

/-- Test value: the isomorphism of `h(BG)` with value `g`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def isoOf {X Y : hB} (g : G) : X ≅ Y where
  hom := homOf g
  inv := homOf g⁻¹
  hom_inv_id := hval_injective (by simp [hval_comp, hval_id])
  inv_hom_id := hval_injective (by simp [hval_comp, hval_id])

/-- The forward map of `isoOf g` has value `g`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_isoOf_hom {X Y : hB} (g : G) : hval (isoOf (X := X) (Y := Y) g).hom = g :=
  hval_homOf g

/-- The inverse of `isoOf g` has value `g⁻¹`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_isoOf_inv {X Y : hB} (g : G) : hval (isoOf (X := X) (Y := Y) g).inv = g⁻¹ :=
  hval_homOf _

/-- Test value: the monoidal structure of `h(BG)`: the tensor product multiplies values, and the
associator and unitors have value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev hBMonoidal : MonoidalCategory hB where
  tensorObj _ _ := vertexHoObj x₀
  whiskerLeft _ _ _ f := homOf (hval f)
  whiskerRight f _ := homOf (hval f)
  tensorHom f g := homOf (hval f * hval g)
  tensorUnit := vertexHoObj x₀
  associator _ _ _ := isoOf 1
  leftUnitor _ := isoOf 1
  rightUnitor _ := isoOf 1
  tensorHom_def _ _ := hval_injective (by simp [hval_comp, mul_comm])
  id_tensorHom_id _ _ := hval_injective (by simp [hval_id])
  tensorHom_comp_tensorHom _ _ _ _ := hval_injective (by
    simp [hval_comp, mul_comm, mul_left_comm])
  whiskerLeft_id _ _ := hval_injective (by simp [hval_id])
  id_whiskerRight _ _ := hval_injective (by simp [hval_id])
  associator_naturality _ _ _ := hval_injective (by
    simp [hval_comp, mul_comm, mul_left_comm])
  leftUnitor_naturality _ := hval_injective (by simp [hval_comp, mul_comm])
  rightUnitor_naturality _ := hval_injective (by simp [hval_comp, mul_comm])
  pentagon _ _ _ _ := hval_injective (by simp [hval_comp])
  triangle _ _ := hval_injective (by simp [hval_comp])

attribute [local instance] hBMonoidal

/-- In `hBMonoidal`, left whiskering keeps the value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_whiskerLeft (X : hB) {Y Z : hB} (f : Y ⟶ Z) : hval (X ◁ f) = hval f :=
  hval_homOf _

/-- In `hBMonoidal`, right whiskering keeps the value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_whiskerRight {X Y : hB} (f : X ⟶ Y) (Z : hB) : hval (f ▷ Z) = hval f :=
  hval_homOf _

/-- In `hBMonoidal`, the tensor product multiplies values.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_tensorHom {X Y X' Y' : hB} (f : X ⟶ Y) (g : X' ⟶ Y') :
    hval (f ⊗ₘ g) = hval f * hval g :=
  hval_homOf _

/-- In `hBMonoidal`, the associator has value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_associator_hom (X Y Z : hB) : hval (α_ X Y Z).hom = 1 := hval_homOf _

/-- In `hBMonoidal`, the inverse associator has value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_associator_inv (X Y Z : hB) : hval (α_ X Y Z).inv = 1 :=
  (hval_homOf _).trans inv_one

/-- In `hBMonoidal`, the left unitor has value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_leftUnitor_hom (X : hB) : hval (λ_ X).hom = 1 := hval_homOf _

/-- In `hBMonoidal`, the inverse left unitor has value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_leftUnitor_inv (X : hB) : hval (λ_ X).inv = 1 :=
  (hval_homOf _).trans inv_one

/-- In `hBMonoidal`, the right unitor has value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_rightUnitor_hom (X : hB) : hval (ρ_ X).hom = 1 := hval_homOf _

/-- In `hBMonoidal`, the inverse right unitor has value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
@[simp]
theorem hval_rightUnitor_inv (X : hB) : hval (ρ_ X).inv = 1 :=
  (hval_homOf _).trans inv_one

/-- The class of `tensorEdge μ e e'` has the product value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_tensorEdge {x₀ x₁ y₀ y₁ : BG _⦋0⦌} (e : Edge x₀ x₁) (e' : Edge y₀ y₁) :
    hval (edgeHoHom (tensorEdge μG e e')) = hval (edgeHoHom e) * hval (edgeHoHom e') := by
  rw [hval_homMk, hval_homMk, hval_homMk]
  rfl

/-- Test value: the symmetric structure of `h(BG)`: every braiding has value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev hBSymmetric : @SymmetricCategory hB _ hBMonoidal :=
  letI := hBMonoidal
  { braiding _ _ := isoOf 1
    braiding_naturality_right _ _ _ _ := hval_injective (by simp [hval_comp])
    braiding_naturality_left _ _ := hval_injective (by simp [hval_comp])
    hexagon_forward _ _ _ := hval_injective (by simp [hval_comp])
    hexagon_reverse _ _ _ := hval_injective (by simp [hval_comp])
    symmetry _ _ := hval_injective (by simp [hval_comp, hval_id]) }

/-- Test value: duals in `(BG, μ)`: every vertex self-dual, evaluation of value `a`, coevaluation
of value `a⁻¹`, contraction of value `c`, with the monoidal structure `hBMonoidal`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def dualizability (a c : G) : DualizabilityData BG μG where
  unit := x₀
  dual X := X
  ev _ := (edgeOf x₀ x₀ a).edge
  ev_src _ := Subsingleton.elim _ _
  ev_tgt _ := Subsingleton.elim _ _
  coev _ := (edgeOf x₀ x₀ a⁻¹).edge
  coev_src _ := Subsingleton.elim _ _
  coev_tgt _ := Subsingleton.elim _ _
  contract _ _ _ := (edgeOf x₀ x₀ c).edge
  contract_src _ _ _ := Subsingleton.elim _ _
  contract_tgt _ _ _ := Subsingleton.elim _ _
  isDuality := (AdditionalLemmas.DualityDataSanity.dualityDataBM (toUnits a) (toUnits c)).isDuality
  monoidal := hBMonoidal
  tensorObj_mk _ _ := hB_eq _ _
  tensorHom_edgeHoHom e e' := hval_injective (by
    rw [hval_comp, hval_comp, hval_eqToHom, hval_eqToHom, hval_tensorEdge]
    simp [mul_comm])
  tensorUnit_eq := rfl
  exactPairing _ :=
    letI := hBMonoidal
    { coevaluation' := homOf a⁻¹
      evaluation' := homOf a
      coevaluation_evaluation' := hval_injective (by simp [hval_comp])
      evaluation_coevaluation' := hval_injective (by simp [hval_comp]) }
  coevaluation_eq _ := hval_injective (by
    show hval (homOf a⁻¹) = _
    simp only [hval_comp, hval_eqToHom, hval_homMk, hval_homOf, one_mul, mul_one]
    rfl)
  evaluation_eq _ := hval_injective (by
    show hval (homOf a) = _
    simp only [hval_comp, hval_eqToHom, hval_homMk, hval_homOf, one_mul, mul_one]
    rfl)

section General

variable (D : DualizabilityData BG μG)

/-- For any duals on `BG`, the tensor product of `hB` multiplies values.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_tensorHom_of {X Y X' Y' : hB} (f : X ⟶ Y) (g : X' ⟶ Y') :
    letI := D.monoidal; hval (f ⊗ₘ g) = hval f * hval g := by
  let _ := D.monoidal
  obtain ⟨x, rfl⟩ : ∃ x : BG _⦋0⦌, vertexHoObj x = X := mk_surjective X
  obtain ⟨y, rfl⟩ : ∃ y : BG _⦋0⦌, vertexHoObj y = Y := mk_surjective Y
  obtain ⟨x', rfl⟩ : ∃ x : BG _⦋0⦌, vertexHoObj x = X' := mk_surjective X'
  obtain ⟨y', rfl⟩ : ∃ y : BG _⦋0⦌, vertexHoObj y = Y' := mk_surjective Y'
  obtain ⟨e, rfl⟩ := exists_edge x y f
  obtain ⟨e', rfl⟩ := exists_edge x' y' g
  rw [D.tensorHom_edgeHoHom e e', hval_comp, hval_comp, hval_eqToHom, hval_eqToHom,
    hval_tensorEdge]
  simp

/-- For any duals on `BG`, left whiskering keeps the value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_whiskerLeft_of (X : hB) {Y Z : hB} (f : Y ⟶ Z) :
    letI := D.monoidal; hval (X ◁ f) = hval f := by
  let _ := D.monoidal
  rw [← id_tensorHom, hval_tensorHom_of, hval_id, one_mul]

/-- For any duals on `BG`, right whiskering keeps the value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_whiskerRight_of {X Y : hB} (f : X ⟶ Y) (Z : hB) :
    letI := D.monoidal; hval (f ▷ Z) = hval f := by
  let _ := D.monoidal
  rw [← tensorHom_id, hval_tensorHom_of, hval_id, mul_one]

/-- The inverse of an isomorphism of `h(BG)` has the inverse value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_iso_inv {X Y : hB} (i : X ≅ Y) : hval i.inv = (hval i.hom)⁻¹ := by
  have h := congrArg hval i.hom_inv_id
  rw [hval_comp, hval_id] at h
  exact eq_inv_of_mul_eq_one_left h

/-- Test: for any duals on `BG`, the pentagon forces the associator to have value `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_associator_of (X Y Z : hB) : letI := D.monoidal; hval (α_ X Y Z).hom = 1 := by
  let _ := D.monoidal
  have key : ∀ X Y Z X' Y' Z' : hB, hval (α_ X Y Z).hom = hval (α_ X' Y' Z').hom := by
    intro X Y Z X' Y' Z'
    obtain rfl := hB_eq X X'
    obtain rfl := hB_eq Y Y'
    obtain rfl := hB_eq Z Z'
    rfl
  have h := congrArg hval (MonoidalCategory.pentagon X X X X)
  simp only [hval_comp, hval_whiskerLeft_of, hval_whiskerRight_of] at h
  rw [key (X ⊗ X) X X X X X, key X (X ⊗ X) X X X X, key X X (X ⊗ X) X X X] at h
  rw [key X Y Z X X X]
  simpa using h

/-- Test: for any duals on `BG`, the triangle forces the left and right unitors to have the same
value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_leftUnitor_eq_rightUnitor_of (X Y : hB) :
    letI := D.monoidal; hval (λ_ X).hom = hval (ρ_ Y).hom := by
  let _ := D.monoidal
  obtain rfl := hB_eq X Y
  have h := congrArg hval (MonoidalCategory.triangle X X)
  simp only [hval_comp, hval_whiskerLeft_of, hval_whiskerRight_of, hval_associator_of] at h
  simpa using h

/-- Test: for any duals on `BG`, a braiding of `hB` has value `1` (hexagon).
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_braiding_of [@BraidedCategory hB _ D.monoidal] (X Y : hB) :
    letI := D.monoidal; hval (β_ X Y).hom = 1 := by
  let _ := D.monoidal
  have key : ∀ X Y X' Y' : hB, hval (β_ X Y).hom = hval (β_ X' Y').hom := by
    intro X Y X' Y'
    obtain rfl := hB_eq X X'
    obtain rfl := hB_eq Y Y'
    rfl
  have h := congrArg hval (BraidedCategory.hexagon_forward X X X)
  simp only [hval_comp, hval_whiskerLeft_of, hval_whiskerRight_of, hval_associator_of,
    one_mul, mul_one] at h
  rw [key X (X ⊗ X) X X] at h
  rw [key X Y X X]
  simpa using h

/-- Test: for any duals on `BG`, the symmetric structure on `hB` is unique.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem symmetric_eq_of (S S' : @SymmetricCategory hB _ D.monoidal) : S = S' := by
  let _ := D.monoidal
  have hb : S.braiding = S'.braiding := by
    funext X Y
    exact Iso.ext (hval_injective ((@hval_braiding_of D S.toBraidedCategory X Y).trans
      (@hval_braiding_of D S'.toBraidedCategory X Y).symm))
  obtain @⟨@⟨b, _, _, _, _⟩, _⟩ := S
  obtain @⟨@⟨b', _, _, _, _⟩, _⟩ := S'
  subst hb
  rfl

/-- The evaluation of the pairing has the value of `[ev X]`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_evaluation_of (X : BG _⦋0⦌) :
    letI := D.monoidal; letI := D.exactPairing X
    hval (ε_ (vertexHoObj X) (vertexHoObj (D.dual X))) =
      hval (edgeHoHom (SSet.Edge.mk (D.ev X) (D.ev_src X) (D.ev_tgt X))) := by
  let _ := D.monoidal
  let _ := D.exactPairing X
  rw [D.evaluation_eq X, hval_comp, hval_comp, hval_eqToHom, hval_eqToHom, one_mul, mul_one]

/-- The coevaluation of the pairing has the value of `[coev X]`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_coevaluation_of (X : BG _⦋0⦌) :
    letI := D.monoidal; letI := D.exactPairing X
    hval (η_ (vertexHoObj X) (vertexHoObj (D.dual X))) =
      hval (edgeHoHom (SSet.Edge.mk (D.coev X) (D.coev_src X) (D.coev_tgt X))) := by
  let _ := D.monoidal
  let _ := D.exactPairing X
  rw [D.coevaluation_eq X, hval_comp, hval_comp, hval_eqToHom, hval_eqToHom, one_mul, mul_one]

/-- Test: for duals on `BG(ℤ/3)` with `μ` the group law, the zig-zag
identity forces `[ev X] + [coev X] = 0`, whatever the unitors.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_ev_mul_hval_coev (X : BG _⦋0⦌) :
    hval (edgeHoHom (SSet.Edge.mk (D.ev X) (D.ev_src X) (D.ev_tgt X))) *
      hval (edgeHoHom (SSet.Edge.mk (D.coev X) (D.coev_src X) (D.coev_tgt X))) = 1 := by
  let _ := D.monoidal
  let _ := D.exactPairing X
  have h := congrArg hval (ExactPairing.coevaluation_evaluation (vertexHoObj X)
    (vertexHoObj (D.dual X)))
  simp only [hval_comp, hval_whiskerLeft_of, hval_whiskerRight_of, hval_iso_inv,
    hval_associator_of, inv_one, mul_one, hval_evaluation_of, hval_coevaluation_of] at h
  rw [hval_leftUnitor_eq_rightUnitor_of D _ (vertexHoObj (D.dual X)), inv_mul_cancel] at h
  exact h

/-- Test of `DualizabilityData.contractionHom`: on `BG` its value is `[λ_Z] + [ev Y]`: the
associators and the symmetry contribute nothing, and the evaluation of `Y` enters once.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20 (3),
pdf p. 67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_contractionHom [@BraidedCategory hB _ D.monoidal] (X Y Z : BG _⦋0⦌) :
    hval (D.contractionHom X Y Z) =
      hval (@MonoidalCategoryStruct.leftUnitor hB _ D.monoidal.toMonoidalCategoryStruct
        (vertexHoObj Z)).hom *
      hval (edgeHoHom (SSet.Edge.mk (D.ev Y) (D.ev_src Y) (D.ev_tgt Y))) := by
  simp only [hval_comp, DualizabilityData.contractionHom, hval_whiskerLeft_of,
    hval_whiskerRight_of, hval_associator_of, hval_iso_inv, hval_braiding_of,
    hval_evaluation_of, mul_one, inv_one]

end General

/-- Inhabitant: symmetric duals in `(BG(ℤ/3), +)`, every vertex self-dual, evaluation of value
`1`, coevaluation of value `-1 = 2`, contraction of value `1` (the value that the law forces).
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def symDualityBG : SymmetricDualizabilityData BG μG where
  toDualizabilityData := dualizability (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  symmetric := hBSymmetric
  contract_eq X Y Z := hval_injective (by
    rw [hval_comp, hval_comp, hval_eqToHom, hval_eqToHom, one_mul, mul_one,
      hval_contractionHom, hval_homMk, hval_homMk]
    erw [hval_homOf]
    rw [one_mul]
    rfl)

/-- Test: for symmetric duals on `BG`, the class of the contraction is `[λ_Z] + [ev Y]`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20 (3),
pdf p. 67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hval_contract (S : SymmetricDualizabilityData BG μG) (X Y Z : BG _⦋0⦌) :
    hval (edgeHoHom (SSet.Edge.mk (S.contract X Y Z) (S.contract_src X Y Z)
      (S.contract_tgt X Y Z))) =
    hval (@MonoidalCategoryStruct.leftUnitor hB _ S.monoidal.toMonoidalCategoryStruct
      (vertexHoObj Z)).hom *
      hval (edgeHoHom (SSet.Edge.mk (S.ev Y) (S.ev_src Y) (S.ev_tgt Y))) := by
  rw [S.contract_eq X Y Z, hval_comp, hval_comp, hval_eqToHom, hval_eqToHom, one_mul, mul_one,
    hval_contractionHom]

/-- Non-example: the duals `dualizability 1 (ofAdd 1)` (evaluation of value `0`, contraction of
value `1` in `ℤ/3`) have no extension to `SymmetricDualizabilityData`: the contraction is not induced by the evaluation.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20 (3),
pdf p. 67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem not_exists_symmetric_extension :
    ¬ ∃ S : SymmetricDualizabilityData BG μG, S.toDualizabilityData =
      dualizability 1 (Multiplicative.ofAdd 1) := by
  rintro ⟨S, hS⟩
  have h := hval_contract S x₀ x₀ x₀
  obtain @⟨D, sym, ceq⟩ := S
  dsimp only at hS h
  subst hS
  rw [hval_homMk, hval_homMk] at h
  erw [hval_homOf] at h
  have h' : (Multiplicative.ofAdd (1 : ZMod 3) : G) = 1 * 1 := h
  exact absurd h' (by decide)

/-- Test: two symmetric duals on `BG` with the same monoidal
structure on `hB` and the same evaluations have contractions with the same class.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20 (3),
pdf p. 67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem contract_eq_determined (E E' : SymmetricDualizabilityData BG μG)
    (hmon : E.monoidal = E'.monoidal) (hev : E.ev = E'.ev) (X Y Z : BG _⦋0⦌) :
    edgeHoHom (SSet.Edge.mk (E.contract X Y Z) (E.contract_src X Y Z) (E.contract_tgt X Y Z)) =
      eqToHom (hB_eq _ _) ≫
        edgeHoHom (SSet.Edge.mk (E'.contract X Y Z) (E'.contract_src X Y Z)
          (E'.contract_tgt X Y Z)) ≫ eqToHom (hB_eq _ _) := by
  have hsym : ∀ (M : MonoidalCategory hB) (hM : E.monoidal = M)
      (S' : @SymmetricCategory hB _ M), HEq E.symmetric S' := by
    intro M hM
    subst hM
    intro S'
    exact heq_of_eq (symmetric_eq_of E.toDualizabilityData _ _)
  exact E.edgeHoHom_contract_eq E' (Subsingleton.elim _ _) (funext fun _ => Subsingleton.elim _ _)
    hev hmon (hsym _ hmon E'.symmetric) X Y Z

/-- Non-example for the standing `DualizabilityData`:
two duals on `BG` with the same monoidal structure on `hB` and the same evaluations, whose
contractions have the classes `0` and `1`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20 (3),
pdf p. 67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem contract_free_dualizability :
    (dualizability 1 1).monoidal = (dualizability 1 (Multiplicative.ofAdd 1)).monoidal ∧
    (dualizability 1 1).ev = (dualizability 1 (Multiplicative.ofAdd 1)).ev ∧
    edgeHoHom (SSet.Edge.mk ((dualizability 1 1).contract x₀ x₀ x₀)
      ((dualizability 1 1).contract_src x₀ x₀ x₀) ((dualizability 1 1).contract_tgt x₀ x₀ x₀)) ≠
    edgeHoHom (SSet.Edge.mk ((dualizability 1 (Multiplicative.ofAdd 1)).contract x₀ x₀ x₀)
      ((dualizability 1 (Multiplicative.ofAdd 1)).contract_src x₀ x₀ x₀)
      ((dualizability 1 (Multiplicative.ofAdd 1)).contract_tgt x₀ x₀ x₀)) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have h' := congrArg hval h
  have h'' : (1 : G) = Multiplicative.ofAdd (1 : ZMod 3) :=
    (hval_homMk _).symm.trans (h'.trans (hval_homMk _))
  exact absurd h'' (by decide)

/-- On `BG` the contraction edge of symmetric duals is the edge of value
`[λ_Z] + [ev Y]`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20 (3),
pdf p. 67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem contract_edge_eq (S : SymmetricDualizabilityData BG μG) (X Y Z : BG _⦋0⦌) :
    S.contract X Y Z = (edgeOf x₀ x₀
      (hval (@MonoidalCategoryStruct.leftUnitor hB _ S.monoidal.toMonoidalCategoryStruct
        (vertexHoObj Z)).hom *
      hval (edgeHoHom (SSet.Edge.mk (S.ev Y) (S.ev_src Y) (S.ev_tgt Y))))).edge := by
  have h := edge_eq_of_hval (e := SSet.Edge.mk (S.contract X Y Z) (S.contract_src X Y Z)
    (S.contract_tgt X Y Z)) (e' := SSet.Edge.mk (edgeOf x₀ x₀
      (hval (@MonoidalCategoryStruct.leftUnitor hB _ S.monoidal.toMonoidalCategoryStruct
        (vertexHoObj Z)).hom *
      hval (edgeHoHom (SSet.Edge.mk (S.ev Y) (S.ev_src Y) (S.ev_tgt Y))))).edge
      (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    ((hval_contract S X Y Z).trans (hval_mk_edgeOf _ _ _).symm)
  exact congrArg SSet.Edge.edge h

namespace Discrete

/-- Test value: the discrete simplicial set on a type.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev K (S : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- Test value: the homotopy category `h(K S)`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev hK (S : Type) := ((truncation 2).obj (K S)).HomotopyCategory

variable {S : Type}

/-- The morphisms of `h(K S)` that are identities.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def idProp : MorphismProperty (hK S) := fun X Y f => ∃ h : X = Y, f = eqToHom h

/-- Identities of `h(K S)` are closed under composition.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
instance isMultiplicative_idProp : (idProp (S := S)).IsMultiplicative where
  id_mem _ := ⟨rfl, rfl⟩
  comp_mem f g := by
    rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, by simp⟩

/-- Every morphism of `h(K S)` is an identity.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem idProp_eq_top : idProp (S := S) = ⊤ :=
  Truncated.HomotopyCategory.morphismProperty_eq_top fun {x y} e => by
    obtain rfl : x = y := e.src_eq.symm.trans e.tgt_eq
    obtain rfl : e = .id x := by cases e; subst_vars; rfl
    exact ⟨rfl, by simp⟩

/-- A morphism of `h(K S)` joins equal objects.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem eq_of_hom {X Y : hK S} (f : X ⟶ Y) : X = Y :=
  (show idProp f from idProp_eq_top.symm ▸ trivial).1

/-- The hom-sets of `h(K S)` are subsingletons.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
instance subsingleton_hom (X Y : hK S) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => by
    obtain ⟨rfl, rfl⟩ := (show idProp f from idProp_eq_top.symm ▸ trivial)
    obtain ⟨_, rfl⟩ := (show idProp g from idProp_eq_top.symm ▸ trivial)
    rfl⟩

/-- Test value: the constant tensor product `μ(a, b) = true` on `K Bool`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def constTrue : K Bool ⊗ K Bool ⟶ K Bool where
  app _ := TypeCat.ofHom fun _ => true

/-- Non-example: `(K Bool, const true)` has no symmetric duals: the left
unitor would give a morphism `true → false` in the discrete `hB`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem isEmpty_constTrue : IsEmpty (SymmetricDualizabilityData (K Bool) constTrue) := by
  refine ⟨fun D => ?_⟩
  let _ := D.monoidal
  have f : vertexHoObj (B := K Bool) true ⟶ vertexHoObj false :=
    eqToHom (D.tensorObj_mk D.unit false).symm ≫ (eqToHom (by rw [D.tensorUnit_eq]) ▷ _) ≫
      (λ_ _).hom
  have h := congrArg (fun X : hK Bool => (X.as.as : Bool)) (eq_of_hom f)
  exact Bool.noConfusion h

/-- Test value: the tensor product `μ(a, b) = a + b` on the discrete simplicial set of an abelian
group.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def Kadd (A : Type) [AddCommGroup A] : K A ⊗ K A ⟶ K A where
  app _ := TypeCat.ofHom fun p : A × A => p.1 + p.2

variable {A : Type}

/-- Test value: the vertex `a ∈ A` of an object of `h(K A)`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def val (X : hK A) : A := X.as.as

/-- Objects of `h(K A)` with the same vertex are equal.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem hK_ext {X Y : hK A} (h : val X = val Y) : X = Y :=
  Truncated.HomotopyCategory.ext h

variable [AddCommGroup A]

/-- Test value: the monoidal structure of `h(K A)`: `a ⊗ b = a + b`, unit `0`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev hKMonoidal : MonoidalCategory (hK A) where
  tensorObj X Y := Truncated.HomotopyCategory.mk (val X + val Y : A)
  whiskerLeft X _ _ f := eqToHom (by rw [eq_of_hom f])
  whiskerRight f Y := eqToHom (by rw [eq_of_hom f])
  tensorHom f g := eqToHom (by rw [eq_of_hom f, eq_of_hom g])
  tensorUnit := Truncated.HomotopyCategory.mk (0 : A)
  associator X Y Z := eqToIso (hK_ext (add_assoc (val X) (val Y) (val Z)))
  leftUnitor X := eqToIso (hK_ext (zero_add (val X)))
  rightUnitor X := eqToIso (hK_ext (add_zero (val X)))
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Test value: the symmetric structure of `h(K A)`, from `a + b = b + a`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev hKSymmetric : @SymmetricCategory (hK A) _ hKMonoidal :=
  letI := hKMonoidal (A := A)
  { braiding X Y := eqToIso (hK_ext (add_comm (val X) (val Y)))
    braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
    braiding_naturality_left _ _ := Subsingleton.elim _ _
    hexagon_forward _ _ _ := Subsingleton.elim _ _
    hexagon_reverse _ _ _ := Subsingleton.elim _ _
    symmetry _ _ := Subsingleton.elim _ _ }

/-- In `ℤ/2`, `a + a = 0`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem add_self_zmod_two (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- In `ℤ/2`, `a + c = (a + b) + (b + c)`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem contract_src_zmod_two : ∀ a b c : ZMod 2, a + c = a + b + (b + c) := by
  decide

/-- Guard: symmetric duals in `(K (ℤ/2), +)` with `a^∨ = a` and every
edge degenerate.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def symDualZMod2 : SymmetricDualizabilityData (K (ZMod 2)) (Kadd (ZMod 2)) where
  unit := (0 : ZMod 2)
  dual a := a
  ev _ := (0 : ZMod 2)
  ev_src a := (add_self_zmod_two (show ZMod 2 from a)).symm
  ev_tgt _ := rfl
  coev _ := (0 : ZMod 2)
  coev_src _ := rfl
  coev_tgt a := (add_self_zmod_two (show ZMod 2 from a)).symm
  contract a _ c := (show ZMod 2 from a) + (show ZMod 2 from c)
  contract_src a b c := contract_src_zmod_two a b c
  contract_tgt _ _ _ := rfl
  monoidal := hKMonoidal
  tensorObj_mk _ _ := rfl
  tensorHom_edgeHoHom _ _ := Subsingleton.elim _ _
  tensorUnit_eq := rfl
  exactPairing a :=
    letI := hKMonoidal (A := ZMod 2)
    { coevaluation' := eqToHom (hK_ext (add_self_zmod_two (show ZMod 2 from a)).symm)
      evaluation' := eqToHom (hK_ext (add_self_zmod_two (show ZMod 2 from a)))
      coevaluation_evaluation' := Subsingleton.elim _ _
      evaluation_coevaluation' := Subsingleton.elim _ _ }
  coevaluation_eq _ := Subsingleton.elim _ _
  evaluation_eq _ := Subsingleton.elim _ _
  symmetric := hKSymmetric
  contract_eq _ _ _ := Subsingleton.elim _ _

end Discrete

namespace Interval

open CartesianMonoidalCategory

/-- Test value: the homotopy category of `Δ¹ = {0 < 1}`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
abbrev hD := ((truncation 2).obj (Δ[1] : SSet.{0})).HomotopyCategory

/-- Test value: the functor `h(Δ¹) ⥤ Fin 2` sending a vertex to its value.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def toFin : hD ⥤ Fin 2 :=
  HomotopyCategory.lift (V := (truncation 2).obj Δ[1])
    (fun x => (show (Δ[1] : SSet.{0}) _⦋0⦌ from x) 0)
    (fun {x y} e => homOfLE (by
      have h₁ := congrArg (fun z => (show (Δ[1] : SSet.{0}) _⦋0⦌ from z) 0) e.src_eq
      have h₀ := congrArg (fun z => (show (Δ[1] : SSet.{0}) _⦋0⦌ from z) 0) e.tgt_eq
      rw [← h₁, ← h₀]
      exact stdSimplex.monotone_apply (show (Δ[1] : SSet.{0}) _⦋1⦌ from e.edge)
        (show (0 : Fin 2) ≤ 1 by decide)))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)

/-- Non-example on the duals with laws: `(Δ¹, μ = fst)` has no
`DualizabilityData`: the left unitor would give isomorphisms `1 ≅ 0 ≅ 1` in `h(Δ¹) ≃ {0 < 1}`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem isEmpty_dualizabilityData_fst :
    IsEmpty (DualizabilityData (Δ[1] : SSet.{0}) (fst _ _)) := by
  refine ⟨fun D => ?_⟩
  let _ := D.monoidal
  let v : Fin 2 → Δ[1] _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  have e : ∀ i, vertexHoObj (D.unit) ≅ vertexHoObj (v i) := fun i =>
    eqToIso ((D.tensorObj_mk D.unit (v i)).symm.trans (by rw [D.tensorUnit_eq])) ≪≫ λ_ _
  have h := leOfHom (toFin.map ((e 1).symm ≪≫ e 0).hom)
  simp only [toFin] at h
  exact absurd h (by decide)

/-- Non-example: `(Δ¹, μ = fst)` has no `SymmetricDualizabilityData`.
See more: Lurie, On the classification of topological field theories, Construction 3.3.20,
pdf pp. 66–67.

Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem isEmpty_symmetricDualizabilityData_fst :
    IsEmpty (SymmetricDualizabilityData (Δ[1] : SSet.{0}) (fst _ _)) :=
  ⟨fun S => isEmpty_dualizabilityData_fst.false S.toDualizabilityData⟩

end Interval

end EvaluationContractionSanity
