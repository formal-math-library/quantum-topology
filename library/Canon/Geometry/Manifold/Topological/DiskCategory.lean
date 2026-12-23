import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The category of finite disjoint unions of Euclidean spaces

For a natural number `n`, the category `Disk_n` of Ayala and Francis has as objects the topological
`n`-manifolds that are homeomorphic to a disjoint union of finitely many copies of `ℝⁿ`, and as
morphisms the open embeddings between them. It is the full subcategory on these objects of the
category of all topological `n`-manifolds and open embeddings, and like that category it is
symmetric monoidal under disjoint union.

## Main definitions

* `DiskCat.IsDiskUnion n X`: the space `X` is homeomorphic to `Σ _ : ι, EuclideanSpace ℝ (Fin n)`
  for some finite type `ι`.
* `DiskCat n`: the type of objects, the topological spaces `X` with `DiskCat.IsDiskUnion n X`.
* `DiskCat.IsHom`, `DiskCat.Hom`: the morphisms, the open embeddings of the underlying spaces; they
  form a category under composition of maps.
* `DiskCat.instMonoidalCategory`: the monoidal structure, disjoint union `M ⊕ N` with the empty
  space as unit.
* `DiskCat.instSymmetricCategory`: the symmetry, the exchange of the two summands.

## Implementation notes

A space homeomorphic to a finite disjoint union of copies of `ℝⁿ` is a topological `n`-manifold
(Hausdorff, second countable and locally Euclidean of dimension `n`), so no separate manifold
hypothesis is carried by the objects. The hom-types are plain types of maps, without a topology.
-/

open CategoryTheory MonoidalCategory Topology

/-- The space `X` is homeomorphic to the disjoint union of a finite family of copies of `ℝⁿ`. -/
def DiskCat.IsDiskUnion (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (ι : Type) (_ : Finite ι), Nonempty (X ≃ₜ (Σ _ : ι, EuclideanSpace ℝ (Fin n)))

/-- The objects of `Disk_n`: the topological spaces that admit a homeomorphism onto the disjoint
union of a finite family of copies of `ℝⁿ`. The homeomorphism is not part of the data. -/
def DiskCat (n : ℕ) : Type 1 :=
  {X : TopCat.{0} // DiskCat.IsDiskUnion n X}

namespace DiskCat

variable {n : ℕ}

instance : CoeSort (DiskCat n) Type := ⟨fun M => M.1⟩

/-- The object of `Disk_n` on a space that is homeomorphic to a disjoint union of finitely many
copies of `ℝⁿ`. -/
def of (X : Type) [TopologicalSpace X] (h : IsDiskUnion n X) : DiskCat n :=
  ⟨TopCat.of X, h⟩

theorem isDiskUnion (M : DiskCat n) : IsDiskUnion n M :=
  M.2

/-- The condition for a map between objects of `Disk_n` to be a morphism: it is an open
embedding. -/
def IsHom {M N : DiskCat n} (f : M → N) : Prop :=
  IsOpenEmbedding f

/-- The morphisms of `Disk_n`: the open embeddings of the underlying spaces. -/
def Hom (M N : DiskCat n) : Type :=
  {f : M → N // IsHom f}

theorem isHom_id (M : DiskCat n) : IsHom (id : M → M) :=
  IsOpenEmbedding.id

theorem IsHom.comp {M N P : DiskCat n} {g : N → P} {f : M → N} (hg : IsHom g) (hf : IsHom f) :
    IsHom (g ∘ f) :=
  IsOpenEmbedding.comp hg hf

/-- The category structure of `Disk_n`: identity maps and composition of maps. -/
instance instCategory : Category (DiskCat n) where
  Hom := Hom
  id M := ⟨id, isHom_id M⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩

instance instFunLike (M N : DiskCat n) : FunLike (M ⟶ N) M N where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext h

@[ext]
theorem hom_ext {M N : DiskCat n} {f g : M ⟶ N} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The morphism of `Disk_n` given by an open embedding. -/
def homMk {M N : DiskCat n} (f : M → N) (hf : IsHom f) : M ⟶ N :=
  ⟨f, hf⟩

@[simp]
theorem homMk_apply {M N : DiskCat n} (f : M → N) (hf : IsHom f) (x : M) : homMk f hf x = f x :=
  rfl

@[simp]
theorem id_apply (M : DiskCat n) (x : M) : (𝟙 M : M ⟶ M) x = x :=
  rfl

@[simp]
theorem comp_apply {M N P : DiskCat n} (f : M ⟶ N) (g : N ⟶ P) (x : M) : (f ≫ g) x = g (f x) :=
  rfl

theorem isHom_homeomorph {M N : DiskCat n} (e : M ≃ₜ N) : IsHom e :=
  e.isOpenEmbedding

/-- A homeomorphism of the underlying spaces is an isomorphism of `Disk_n`. -/
def isoMk {M N : DiskCat n} (e : M ≃ₜ N) : M ≅ N where
  hom := homMk e (isHom_homeomorph e)
  inv := homMk e.symm (isHom_homeomorph e.symm)
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

/-- Two disjoint unions of copies of a space `E`, indexed by `ι` and by `κ`, together make up the
disjoint union of copies of `E` indexed by `ι ⊕ κ`. -/
def sigmaSumHomeomorph (ι κ E : Type*) [TopologicalSpace E] :
    (Σ _ : ι, E) ⊕ (Σ _ : κ, E) ≃ₜ Σ _ : ι ⊕ κ, E where
  toFun := Sum.elim (fun p => ⟨.inl p.1, p.2⟩) fun p => ⟨.inr p.1, p.2⟩
  invFun p := Sum.elim (fun i => .inl ⟨i, p.2⟩) (fun j => .inr ⟨j, p.2⟩) p.1
  left_inv := by rintro (⟨i, x⟩ | ⟨j, x⟩) <;> rfl
  right_inv := by rintro ⟨i | j, x⟩ <;> rfl
  continuous_toFun := Continuous.sumElim
    (continuous_sigma fun i => continuous_sigmaMk (σ := fun _ : ι ⊕ κ => E) (i := .inl i))
    (continuous_sigma fun j => continuous_sigmaMk (σ := fun _ : ι ⊕ κ => E) (i := .inr j))
  continuous_invFun := continuous_sigma fun i => by
    rcases i with i | j
    · exact continuous_inl.comp (continuous_sigmaMk (σ := fun _ : ι => E) (i := i))
    · exact continuous_inr.comp (continuous_sigmaMk (σ := fun _ : κ => E) (i := j))

theorem IsDiskUnion.sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsDiskUnion n X) (hY : IsDiskUnion n Y) : IsDiskUnion n (X ⊕ Y) := by
  obtain ⟨ι, _, ⟨e⟩⟩ := hX
  obtain ⟨κ, _, ⟨f⟩⟩ := hY
  exact ⟨ι ⊕ κ, inferInstance, ⟨(e.sumCongr f).trans (sigmaSumHomeomorph ι κ _)⟩⟩

theorem isDiskUnion_pempty (n : ℕ) : IsDiskUnion n PEmpty.{1} :=
  ⟨PEmpty, inferInstance, ⟨Homeomorph.empty⟩⟩

/-- The disjoint union of two objects of `Disk_n`. -/
def sum (M N : DiskCat n) : DiskCat n :=
  of (M ⊕ N) (M.isDiskUnion.sum N.isDiskUnion)

/-- The empty object of `Disk_n`, the disjoint union of no copy of `ℝⁿ`. -/
def empty (n : ℕ) : DiskCat n :=
  of PEmpty (isDiskUnion_pempty n)

/-- The disjoint union of two morphisms of `Disk_n` is a morphism between the disjoint unions. -/
theorem isHom_sumMap {M₁ N₁ M₂ N₂ : DiskCat n} {f : M₁ → N₁} {g : M₂ → N₂} (hf : IsHom f)
    (hg : IsHom g) : IsHom (M := sum M₁ M₂) (N := sum N₁ N₂) (Sum.map f g) :=
  .of_continuous_injective_isOpenMap (hf.continuous.sumMap hg.continuous)
    (Sum.map_injective.2 ⟨hf.injective, hg.injective⟩) (hf.isOpenMap.sumMap hg.isOpenMap)

/-- The monoidal structure of `Disk_n`: the tensor product is the disjoint union, of objects and of
open embeddings, and the unit is the empty space. -/
instance instMonoidalCategory : MonoidalCategory (DiskCat n) where
  tensorObj := sum
  whiskerLeft M _ _ f := homMk (Sum.map id f) (isHom_sumMap (isHom_id M) f.2)
  whiskerRight f M := homMk (Sum.map f id) (isHom_sumMap f.2 (isHom_id M))
  tensorHom f g := homMk (Sum.map f g) (isHom_sumMap f.2 g.2)
  tensorUnit := empty n
  associator M N P := isoMk (Homeomorph.sumAssoc M N P)
  leftUnitor M := isoMk (Homeomorph.emptySum M PEmpty)
  rightUnitor M := isoMk (Homeomorph.sumEmpty M PEmpty)
  tensorHom_def _ _ := by ext (x | x) <;> rfl
  id_tensorHom_id _ _ := by ext (x | x) <;> rfl
  tensorHom_comp_tensorHom _ _ _ _ := by ext (x | x) <;> rfl
  whiskerLeft_id _ _ := by ext (x | x) <;> rfl
  id_whiskerRight _ _ := by ext (x | x) <;> rfl
  associator_naturality _ _ _ := by ext ((x | x) | x) <;> rfl
  leftUnitor_naturality _ := by ext (x | x) <;> first | rfl | exact x.elim
  rightUnitor_naturality _ := by ext (x | x) <;> first | rfl | exact x.elim
  pentagon _ _ _ _ := by ext (((x | x) | x) | x) <;> rfl
  triangle _ _ := by ext ((x | x) | x) <;> first | rfl | exact x.elim

/-- The category `Disk_n`, as a symmetric monoidal category: its objects are the spaces that are
homeomorphic to a disjoint union of finitely many copies of `ℝⁿ`, its morphisms are the open
embeddings, composed as maps, its tensor product is the disjoint union, with the empty space as
unit, and its symmetry `M ⊔ N ≅ N ⊔ M` exchanges the two summands.

See more: ayala-francis-factorization-homology p.12 -/
instance instSymmetricCategory : SymmetricCategory (DiskCat n) where
  braiding M N := isoMk (Homeomorph.sumComm M N)
  braiding_naturality_right _ _ _ _ := by ext (x | x) <;> rfl
  braiding_naturality_left _ _ := by ext (x | x) <;> rfl
  hexagon_forward _ _ _ := by ext ((x | x) | x) <;> rfl
  hexagon_reverse _ _ _ := by ext (x | x | x) <;> rfl
  symmetry _ _ := by ext (x | x) <;> rfl

end DiskCat
