import Canon.HigherCat.Gamma.Witnesses.VectGamma
import Canon.HigherCat.Duals.Witnesses.GammaBar

/-!
# Morphisms of tuples of vector spaces inside the bar construction

The bar construction of the vector spaces over a field `K` under the tensor product
(`HigherCat.gammaBar (HigherCat.tensorFamilyGamma K)`) has as `n`-simplices the `n`-tuples of
vector spaces with all their tensor products, `HigherCat.TensorFamily K n`, realised inside a
commutative algebra. The edges and triangles of a simplex `Ω` are the tuples obtained from `Ω`
along maps of pointed sets (`HigherCat.TensorFamily.along`), all inside the same algebra, and
the arrows of the homotopy categories between them are morphisms of tuples. This file
translates equalities and composites of such arrows into statements about elements of the one
algebra: a morphism `f` is described by the relation `f.Maps S x y`, saying that `x` lies in
the tensor product over `S` and that `f` sends it to `y`.

## Main definitions

* `HigherCat.TensorFamily.Hom.Maps`: the graph of the component of a morphism at a set of
  labels, as a relation on the ambient algebras.
* `HigherCat.TensorFamily.along`, `HigherCat.TensorFamily.alongMap`: the tuple obtained along a
  map of pointed sets, and the action on morphisms.

## Main statements

* `HigherCat.TensorFamily.maps_iff_of_isoNerveArrow_eq`: equal arrows act in the same way on
  elements.
* `HigherCat.TensorFamily.maps_of_isComposite`: a composite of arrows acts as the composite on
  elements.
* `HigherCat.TensorFamily.triangleOf_gammaBar_isoNervePoint`,
  `HigherCat.TensorFamily.edgeOf_gammaBar_isoNervePoint`,
  `HigherCat.TensorFamily.map_gammaBar_isoNerveArrow_along`: triangles, edges and faces in the
  bar construction.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace TensorFamily

variable {K : Type u} [Field K] {m : ℕ}

section Maps

variable {X Y Z : TensorFamily K m}

/-- The graph of a morphism `f` of tuples of vector spaces at a set `S` of labels, as a
relation between the ambient algebras: `f.Maps S x y` says that `x` lies in the tensor product
over `S` of the source and that the component of `f` at `S` sends it to `y`. -/
def Hom.Maps (f : X ⟶ Y) (S : Set (Fin (m + 1))) (x : X.R) (y : Y.R) : Prop :=
  ∃ hx : x ∈ X.V S, (f.app S ⟨x, hx⟩ : Y.R) = y

/-- An element that a morphism sends somewhere at `S` lies in the tensor product over `S`. -/
theorem Hom.Maps.mem_left {f : X ⟶ Y} {S : Set (Fin (m + 1))} {x : X.R} {y : Y.R}
    (h : f.Maps S x y) : x ∈ X.V S := h.1

/-- The image of an element under a morphism at `S` lies in the tensor product over `S` of the
target. -/
theorem Hom.Maps.mem_right {f : X ⟶ Y} {S : Set (Fin (m + 1))} {x : X.R} {y : Y.R}
    (h : f.Maps S x y) : y ∈ Y.V S := by
  obtain ⟨hx, rfl⟩ := h
  exact (f.app S ⟨x, hx⟩).2

/-- A morphism sends every element of the tensor product over `S` to its image. -/
theorem Hom.maps_app (f : X ⟶ Y) (S : Set (Fin (m + 1))) (x : X.V S) :
    f.Maps S x (f.app S x) := ⟨x.2, rfl⟩

/-- Every element of the tensor product over `S` is sent somewhere by a morphism. -/
theorem Hom.exists_maps (f : X ⟶ Y) {S : Set (Fin (m + 1))} {x : X.R} (hx : x ∈ X.V S) :
    ∃ y, f.Maps S x y := ⟨_, hx, rfl⟩

/-- The image of an element under a morphism at `S` is unique. -/
theorem Hom.Maps.unique {f : X ⟶ Y} {S : Set (Fin (m + 1))} {x : X.R} {y y' : Y.R}
    (h : f.Maps S x y) (h' : f.Maps S x y') : y = y' := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hx', rfl⟩ := h'
  rfl

/-- A morphism is additive at every set of labels. -/
theorem Hom.Maps.add {f : X ⟶ Y} {S : Set (Fin (m + 1))} {x x' : X.R} {y y' : Y.R}
    (h : f.Maps S x y) (h' : f.Maps S x' y') : f.Maps S (x + x') (y + y') := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hx', rfl⟩ := h'
  exact ⟨add_mem hx hx', congrArg Subtype.val (map_add (f.app S) ⟨x, hx⟩ ⟨x', hx'⟩)⟩

/-- A morphism commutes with scalars at every set of labels. -/
theorem Hom.Maps.smul {f : X ⟶ Y} {S : Set (Fin (m + 1))} {x : X.R} {y : Y.R}
    (h : f.Maps S x y) (c : K) : f.Maps S (c • x) (c • y) := by
  obtain ⟨hx, rfl⟩ := h
  exact ⟨Submodule.smul_mem _ c hx, congrArg Subtype.val (map_smul (f.app S) c ⟨x, hx⟩)⟩

/-- A morphism sends a product of elements of the tensor products over disjoint sets of labels
to the product of the images. -/
theorem Hom.Maps.mul {f : X ⟶ Y} {S T : Set (Fin (m + 1))} (hS : 0 ∉ S) (hT : 0 ∉ T)
    (hd : Disjoint S T) {x x' : X.R} {y y' : Y.R}
    (h : f.Maps S x y) (h' : f.Maps T x' y') : f.Maps (S ∪ T) (x * x') (y * y') := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hx', rfl⟩ := h'
  exact ⟨X.mul_mem hS hT hd hx hx', f.app_mul S T hS hT hd ⟨x, hx⟩ ⟨x', hx'⟩⟩

/-- A morphism sends the unit of the empty tensor product to the unit. -/
theorem Hom.maps_one (f : X ⟶ Y) : f.Maps ∅ 1 1 := ⟨X.one_mem, f.app_one⟩

/-- The identity morphism sends every element of a tensor product to itself. -/
theorem Hom.maps_id {S : Set (Fin (m + 1))} {x y : X.R} :
    Hom.Maps (𝟙 X) S x y ↔ x ∈ X.V S ∧ x = y :=
  ⟨fun ⟨hx, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨hx, h⟩⟩

/-- A composite of morphisms sends `x` to `z` exactly when the first sends `x` to some `y`
that the second sends to `z`. -/
theorem Hom.maps_comp {f : X ⟶ Y} {g : Y ⟶ Z} {S : Set (Fin (m + 1))} {x : X.R} {z : Z.R} :
    Hom.Maps (f ≫ g) S x z ↔ ∃ y, f.Maps S x y ∧ g.Maps S y z := by
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨_, ⟨hx, rfl⟩, (f.app S ⟨x, hx⟩).2, rfl⟩
  · rintro ⟨y, ⟨hx, rfl⟩, hy, rfl⟩
    exact ⟨hx, rfl⟩

/-- Two morphisms are equal when the second sends every element of a factor where the first
sends it. -/
theorem Hom.ext_of_maps {f g : X ⟶ Y}
    (h : ∀ (β : Fin m) (x : X.R) (y : Y.R), f.Maps {β.succ} x y → g.Maps {β.succ} x y) :
    f = g := by
  refine Hom.ext_of_atoms (fun β => {β.succ}) (fun _ => rfl) fun β => ?_
  ext x
  exact (h β x _ (f.maps_app _ x)).unique (g.maps_app _ x) |>.symm ▸ rfl

end Maps

end TensorFamily

section Along

variable {K : Type u} [Field K]

/-- The map of pointed sets from `⟨n⟩` to `⟨k⟩` induced by a simplicial operator `θ` from
`⦋k⦌` to `⦋n⦌`: Segal's functor applied to `θ`. -/
abbrev cutHom {n k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) : @Quiver.Hom SegalGamma _ (n : ℕ) (k : ℕ) :=
  SegalGamma.ofSimplex.map θ.op

/-- Segal's functor turns an identity between simplicial operators into an identity between
the induced maps of pointed sets. -/
theorem cutHom_comp_eq {n k l : ℕ} {θ : ⦋k⦌ ⟶ ⦋n⦌} {ψ : ⦋l⦌ ⟶ ⦋k⦌} {χ : ⦋l⦌ ⟶ ⦋n⦌}
    (h : ψ ≫ θ = χ) : cutHom θ ≫ cutHom ψ = cutHom χ :=
  (SegalGamma.ofSimplex.map_comp θ.op ψ.op).symm.trans (congrArg cutHom h)

namespace TensorFamily

/-- The tuple of vector spaces obtained from a tuple `Ω` along a map `φ` of pointed sets: its
factors are the tensor products of the factors of `Ω` over the fibres of `φ`, inside the same
ambient algebra. -/
def along {m k : ℕ} (Ω : TensorFamily K m) (φ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)) :
    TensorFamily K k :=
  ((tensorFamilyGamma K).map φ).toFunctor.obj Ω

/-- The action of a further map `ψ` of pointed sets on a morphism between two tuples obtained
from `Ω`: the components at the preimages under `ψ`. -/
def alongMap {m k l : ℕ} (Ω : TensorFamily K m)
    {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    (ψ : @Quiver.Hom SegalGamma _ (k : ℕ) (l : ℕ)) (f : Ω.along φ₁ ⟶ Ω.along φ₂) :
    Ω.along (φ₁ ≫ ψ) ⟶ Ω.along (φ₂ ≫ ψ) :=
  ((tensorFamilyGamma K).map ψ).toFunctor.map f

/-- The image of a morphism along a map `ψ` of pointed sets acts at `S` as the morphism acts
at the preimage of `S`. -/
theorem alongMap_maps {m k l : ℕ} (Ω : TensorFamily K m)
    {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    (ψ : @Quiver.Hom SegalGamma _ (k : ℕ) (l : ℕ)) (f : Ω.along φ₁ ⟶ Ω.along φ₂)
    (S : Set (Fin (l + 1))) (x y : Ω.R) :
    (Ω.alongMap ψ f).Maps S x y ↔ f.Maps (ψ.hom.toFun ⁻¹' S) x y :=
  Iff.rfl

/-- The tensor products of the tuple obtained along `φ` are the tensor products of `Ω` over
the preimages under `φ`. -/
theorem V_along {m k : ℕ} (Ω : TensorFamily K m) (φ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ))
    (S : Set (Fin (k + 1))) : (Ω.along φ).V S = Ω.V (φ.hom.toFun ⁻¹' S) :=
  rfl

section Arrows

variable {m k : ℕ} (Ω : TensorFamily K m)

/-- Two morphisms between tuples obtained from `Ω` along equal maps of pointed sets that give
the same arrow of the homotopy category act in the same way on the elements of the ambient
algebra. -/
theorem maps_iff_of_isoNerveArrow_eq {φ₁ φ₂ φ₃ φ₄ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    {f : Ω.along φ₁ ⟶ Ω.along φ₂} {g : Ω.along φ₃ ⟶ Ω.along φ₄}
    (h : isoNerveArrow f = isoNerveArrow g) (e₁ : φ₁ = φ₃) (e₂ : φ₂ = φ₄)
    (S : Set (Fin (k + 1))) (x y : Ω.R) :
    f.Maps S x y ↔ g.Maps S x y := by
  subst e₁ e₂
  rw [isoNerveArrow_injective h]

/-- If the arrow of `w` is a composite of the arrows of `f` and `g`, morphisms between tuples
obtained from `Ω` along maps of pointed sets that match, then `w` sends `x` to `z` whenever
`f` sends `x` to `y` and `g` sends `y` to `z`. -/
theorem maps_of_isComposite {φ₁ φ₂ φ₃ φ₄ φ₅ φ₆ : @Quiver.Hom SegalGamma _ (m : ℕ) (k : ℕ)}
    {f : Ω.along φ₁ ⟶ Ω.along φ₂} {g : Ω.along φ₃ ⟶ Ω.along φ₄} {w : Ω.along φ₅ ⟶ Ω.along φ₆}
    (h : HoArrow.IsComposite (isoNerveArrow f) (isoNerveArrow g) (isoNerveArrow w))
    (e₁ : φ₂ = φ₃) (e₂ : φ₁ = φ₅) (e₃ : φ₄ = φ₆)
    {S : Set (Fin (k + 1))} {x y z : Ω.R} (hf : f.Maps S x y) (hg : g.Maps S y z) :
    w.Maps S x z := by
  subst e₁ e₂ e₃
  rw [isoNerveArrow_injective ((isComposite_isoNerveArrow_iff f g _).1 h)]
  exact Hom.maps_comp.2 ⟨y, hf, hg⟩

end Arrows

section Simplices

variable {n : ℕ} (Ω : TensorFamily K n)

/-- The triangle on three vertices of a simplex `Ω` of the bar construction of vector spaces
is the tuple obtained from `Ω` along the map of pointed sets induced by the inclusion of the
three vertices. -/
theorem triangleOf_gammaBar_isoNervePoint (a b c : Fin (n + 1)) :
    triangleOf (gammaBar (tensorFamilyGamma K)) (isoNervePoint Ω) a b c =
      isoNervePoint (Ω.along (cutHom
        (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left))) :=
  gammaBar_map_app_isoNervePoint (tensorFamilyGamma K)
    (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left).op Ω

/-- The edge between two vertices of a simplex `Ω` of the bar construction of vector spaces is
the tuple obtained from `Ω` along the map of pointed sets induced by the inclusion of the two
vertices. -/
theorem edgeOf_gammaBar_isoNervePoint (a b : Fin (n + 1)) :
    edgeOf (gammaBar (tensorFamilyGamma K)) (isoNervePoint Ω) a b =
      isoNervePoint (Ω.along (cutHom (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left))) :=
  gammaBar_map_app_isoNervePoint (tensorFamilyGamma K)
    (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op Ω

/-- A simplicial operator of the bar construction of vector spaces sends the arrow of a
morphism between two tuples obtained from `Ω` to the arrow of its image along the induced map
of pointed sets. -/
theorem map_gammaBar_isoNerveArrow_along {k l : ℕ}
    {φ₁ φ₂ : @Quiver.Hom SegalGamma _ (n : ℕ) (k : ℕ)} (θ : ⦋l⦌ ⟶ ⦋k⦌)
    (f : Ω.along φ₁ ⟶ Ω.along φ₂) :
    HoArrow.map ((gammaBar (tensorFamilyGamma K)).map θ.op) (isoNerveArrow f) =
      isoNerveArrow (Ω.alongMap (cutHom θ) f) :=
  map_gammaBar_map_isoNerveArrow (tensorFamilyGamma K) θ.op f

end Simplices

end TensorFamily

end Along

end HigherCat
