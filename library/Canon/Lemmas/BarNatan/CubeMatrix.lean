import Canon.Lemmas.BarNatan.CubeReorder
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Matrices between the chain objects of formal complexes of cubes

The chain objects of the formal complex of a cube are formal direct sums indexed by the
positions of the listing of a layer.  This file describes morphisms between such objects,
possibly for cubes over different sets of coordinates, by their entries between *vertices*
(`BarNatan.cubeMatrix`), and computes composites of such morphisms as sums over the vertices of
the middle layer (`BarNatan.cubeMatrix_comp`).  The differential, the identity and the diagonal
matrices of the formal complex are of this form.

Three operations on cubes are then followed through the formal complex, each by an isomorphism
of complexes that is natural in the cube:

* renaming the coordinates by a bijection `f : ι ≃ ι'`, the coordinates being ordered
  correspondingly (`BarNatan.cubeComplexReindexIso`);
* raising the height shift by `k`, which amounts to Mathlib's shift of cochain complexes by `k`
  (`BarNatan.cubeComplexShiftIso`); as that shift multiplies the differential by `(-1)^k`, the
  isomorphism is `(-1)^(k j)` times the identity in degree `j`;
* applying an additive functor `G : C ⥤ C'` to the vertices and edges of the cube, which
  amounts to applying `G` entry by entry to the formal complex (`BarNatan.mapCubeComplexIso`).
-/

open CategoryTheory

namespace BarNatan

universe v u

section Matrix

variable {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] {C : Type u} [Category.{v} C] [Preadditive C]

/-- The morphism between chain objects of the formal complexes of two cubes whose matrix has
the entry `m s t` from the vertex `s` of the first cube to the vertex `t` of the second. -/
def cubeMatrix {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} (m : ∀ s t, X s ⟶ Y t)
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) (so' : LinearOrder (ι' → Bool))
    (shift' j' : ℤ) : cubeObj X so shift j ⟶ cubeObj Y so' shift' j' :=
  fun a b => m (cubeVertex so shift j a) (cubeVertex so' shift' j' b)

/-- The composite of two matrices given by their entries between vertices has as entries the
sums, over the vertices of the middle layer, of the composites of the entries. -/
theorem cubeMatrix_comp {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} {Z : (ι'' → Bool) → C}
    (m : ∀ s t, X s ⟶ Y t) (m' : ∀ t u, Y t ⟶ Z u) (so : LinearOrder (ι → Bool))
    (shift j : ℤ) (so' : LinearOrder (ι' → Bool)) (shift' j' : ℤ)
    (so'' : LinearOrder (ι'' → Bool)) (shift'' j'' : ℤ) :
    cubeMatrix m so shift j so' shift' j' ≫ cubeMatrix m' so' shift' j' so'' shift'' j''
      = cubeMatrix (fun s u => ∑ t ∈ cubeLayer ι' shift' j', m s t ≫ m' t u)
          so shift j so'' shift'' j'' := by
  ext a c
  exact sum_cubeVertex so' shift' j' (fun t => m (cubeVertex so shift j a) t ≫
    m' t (cubeVertex so'' shift'' j'' c))

/-- Two matrices given by their entries between vertices are equal as soon as the entries
between the vertices of the two layers concerned are equal. -/
theorem cubeMatrix_congr {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} {m m' : ∀ s t, X s ⟶ Y t}
    {so : LinearOrder (ι → Bool)} {shift j : ℤ} {so' : LinearOrder (ι' → Bool)}
    {shift' j' : ℤ}
    (h : ∀ s ∈ cubeLayer ι shift j, ∀ t ∈ cubeLayer ι' shift' j', m s t = m' s t) :
    cubeMatrix m so shift j so' shift' j' = cubeMatrix m' so shift j so' shift' j' := by
  ext a b
  exact h _ (cubeVertex_mem so shift j a) _ (cubeVertex_mem so' shift' j' b)

/-- The sum of two matrices given by their entries between vertices. -/
theorem cubeMatrix_add {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} (m m' : ∀ s t, X s ⟶ Y t)
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) (so' : LinearOrder (ι' → Bool))
    (shift' j' : ℤ) :
    cubeMatrix m so shift j so' shift' j' + cubeMatrix m' so shift j so' shift' j'
      = cubeMatrix (fun s t => m s t + m' s t) so shift j so' shift' j' :=
  rfl

/-- The difference of two matrices given by their entries between vertices. -/
theorem cubeMatrix_sub {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} (m m' : ∀ s t, X s ⟶ Y t)
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) (so' : LinearOrder (ι' → Bool))
    (shift' j' : ℤ) :
    cubeMatrix m so shift j so' shift' j' - cubeMatrix m' so shift j so' shift' j'
      = cubeMatrix (fun s t => m s t - m' s t) so shift j so' shift' j' :=
  rfl

/-- An integer multiple of a matrix given by its entries between vertices. -/
theorem cubeMatrix_zsmul {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} (z : ℤ)
    (m : ∀ s t, X s ⟶ Y t) (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (so' : LinearOrder (ι' → Bool)) (shift' j' : ℤ) :
    z • cubeMatrix m so shift j so' shift' j'
      = cubeMatrix (fun s t => z • m s t) so shift j so' shift' j' :=
  rfl

/-- The matrix with all entries zero is the zero morphism. -/
theorem cubeMatrix_zero {X : (ι → Bool) → C} {Y : (ι' → Bool) → C}
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) (so' : LinearOrder (ι' → Bool))
    (shift' j' : ℤ) :
    cubeMatrix (fun s t => (0 : X s ⟶ Y t)) so shift j so' shift' j' = 0 :=
  rfl

/-- The identity of a chain object of the formal complex of a cube is the matrix whose entries
are those of the identity matrix of the cube. -/
theorem cubeMatrix_cubeDelta (X : (ι → Bool) → C) (so : LinearOrder (ι → Bool)) (shift j : ℤ) :
    cubeMatrix (cubeDelta X) so shift j so shift j = 𝟙 (cubeObj X so shift j) := by
  ext a b
  exact cubeDelta_cubeVertex X so shift j a b

/-- The differential of the formal complex of a cube is the matrix of signed edge maps. -/
theorem cubeD_eq_cubeMatrix {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) :
    cubeD e lo so shift j = cubeMatrix (cubeEdge e lo) so shift j so shift (j + 1) :=
  rfl

/-- The diagonal matrix of a family of morphisms between the objects of two cubes, by its
entries between vertices. -/
theorem cubeObjMap_eq_cubeMatrix {X X' : (ι → Bool) → C} (α : ∀ s, X s ⟶ X' s)
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) :
    cubeObjMap α so shift j = cubeMatrix (fun s t => α s ≫ cubeDelta X' s t) so shift j so
      shift j :=
  rfl

/-- A vertex lies in the layer placed in degree `j` when its height is `j + shift`. -/
theorem mem_cubeLayer_iff (s : ι → Bool) (shift j : ℤ) :
    s ∈ cubeLayer ι shift j ↔ (cubeHeight s : ℤ) = j + shift := by
  simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The differential of the formal complex of a cube between two degrees `i` and `i'` with
`i + 1 = i'` is the matrix of signed edge maps. -/
theorem cubeComplex_d_eq_cubeMatrix {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ)
    {i i' : ℤ} (h : i + 1 = i') :
    (cubeComplex e he lo so shift).d i i' = cubeMatrix (cubeEdge e lo) so shift i so shift i' := by
  subst h
  exact cubeComplex_d e he lo so shift i

/-- Composing on the left with the matrix of the identity entries between two listings of
layers, the first contained in the second, does not change the entries of a matrix. -/
theorem cubeMatrix_cubeDelta_comp {X : (ι → Bool) → C} {Y : (ι' → Bool) → C}
    (m : ∀ s t, X s ⟶ Y t) (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (so₁ : LinearOrder (ι → Bool)) (shift₁ j₁ : ℤ) (so' : LinearOrder (ι' → Bool))
    (shift' j' : ℤ) (h : ∀ s ∈ cubeLayer ι shift j, s ∈ cubeLayer ι shift₁ j₁) :
    cubeMatrix (cubeDelta X) so shift j so₁ shift₁ j₁ ≫ cubeMatrix m so₁ shift₁ j₁ so' shift' j'
      = cubeMatrix m so shift j so' shift' j' := by
  rw [cubeMatrix_comp]
  refine cubeMatrix_congr fun s hs t _ => ?_
  exact sum_cubeDelta_comp X (h s hs) (fun u => m u t)

/-- Composing on the right with the matrix of the identity entries between two listings of
layers, the second contained in the first, does not change the entries of a matrix. -/
theorem cubeMatrix_comp_cubeDelta {X : (ι → Bool) → C} {Y : (ι' → Bool) → C}
    (m : ∀ s t, X s ⟶ Y t) (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (so₁ : LinearOrder (ι' → Bool)) (shift₁ j₁ : ℤ) (so' : LinearOrder (ι' → Bool))
    (shift' j' : ℤ) (h : ∀ t ∈ cubeLayer ι' shift' j', t ∈ cubeLayer ι' shift₁ j₁) :
    cubeMatrix m so shift j so₁ shift₁ j₁ ≫ cubeMatrix (cubeDelta Y) so₁ shift₁ j₁ so' shift' j'
      = cubeMatrix m so shift j so' shift' j' := by
  rw [cubeMatrix_comp]
  refine cubeMatrix_congr fun s _ t ht => ?_
  exact sum_comp_cubeDelta Y (h t ht) (fun u => m s u)

end Matrix

section Reindex

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {C : Type u} [Category.{v} C] [Preadditive C]

/-- The vertex of the cube `{0,1}^ι'` that corresponds to the vertex `s` of the cube `{0,1}^ι`
under a bijection `f : ι ≃ ι'` of the coordinates. -/
def cubeReindex (f : ι ≃ ι') (s : ι → Bool) : ι' → Bool :=
  fun i => s (f.symm i)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- The coordinates of a renamed vertex. -/
theorem cubeReindex_apply (f : ι ≃ ι') (s : ι → Bool) (i : ι) : cubeReindex f s (f i) = s i :=
  congrArg s (f.symm_apply_apply i)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- Renaming the coordinates is injective on vertices. -/
theorem cubeReindex_injective (f : ι ≃ ι') : Function.Injective (cubeReindex f) := by
  intro s t h
  funext i
  have := congrFun h (f i)
  rwa [cubeReindex_apply, cubeReindex_apply] at this

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- Every vertex is a renamed vertex. -/
theorem cubeReindex_surjective (f : ι ≃ ι') : Function.Surjective (cubeReindex f) := fun t =>
  ⟨fun i => t (f i), funext fun i => congrArg t (f.apply_symm_apply i)⟩

omit [DecidableEq ι] [DecidableEq ι'] in
/-- Renaming the coordinates preserves the height of a vertex. -/
theorem cubeHeight_cubeReindex (f : ι ≃ ι') (s : ι → Bool) :
    cubeHeight (cubeReindex f s) = cubeHeight s := by
  unfold cubeHeight
  refine (Finset.card_bij (fun i _ => f i) ?_ ?_ ?_).symm
  · intro i hi
    simpa [cubeReindex_apply] using hi
  · intro i _ j _ h
    exact f.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨f.symm j, hj, f.apply_symm_apply j⟩

omit [DecidableEq ι] [DecidableEq ι'] in
/-- Renaming the coordinates preserves the edges of the cube. -/
theorem isCubeEdge_cubeReindex (f : ι ≃ ι') {s t : ι → Bool} :
    IsCubeEdge (cubeReindex f s) (cubeReindex f t) ↔ IsCubeEdge s t := by
  unfold IsCubeEdge
  rw [cubeHeight_cubeReindex, cubeHeight_cubeReindex]
  refine and_congr ⟨fun h i hi => ?_, fun h i hi => h _ hi⟩ Iff.rfl
  have := h (f i)
  rw [cubeReindex_apply, cubeReindex_apply] at this
  exact this hi

omit [DecidableEq ι] [DecidableEq ι'] in
/-- Renaming the coordinates preserves the signs of the edges, for corresponding orders of the
coordinates. -/
theorem cubeSign_cubeReindex (f : ι ≃ ι') (lo : LinearOrder ι) (lo' : LinearOrder ι')
    (hlo : ∀ i j, lo.lt i j ↔ lo'.lt (f i) (f j)) (s t : ι → Bool) :
    cubeSign lo' (cubeReindex f s) (cubeReindex f t) = cubeSign lo s t := by
  unfold cubeSign
  congr 1
  refine (Finset.card_bij (fun i _ => f i) ?_ ?_ ?_).symm
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨hi, c, hlt, hc, hc'⟩ := hi
    exact ⟨by rwa [cubeReindex_apply], f c, (hlo i c).1 hlt, by rwa [cubeReindex_apply],
      by rwa [cubeReindex_apply]⟩
  · intro i _ j _ h
    exact f.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨hj, c, hlt, hc, hc'⟩ := hj
    refine ⟨f.symm j, ⟨hj, f.symm c, (hlo _ _).2 ?_, hc, hc'⟩, f.apply_symm_apply j⟩
    rwa [f.apply_symm_apply, f.apply_symm_apply]

omit [DecidableEq ι] [DecidableEq ι'] in
/-- Renaming the coordinates carries the signed edge maps of a cube to those of the renamed
cube, for corresponding orders of the coordinates. -/
theorem cubeEdge_cubeReindex (f : ι ≃ ι') {X : (ι' → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo : LinearOrder ι) (lo' : LinearOrder ι') (hlo : ∀ i j, lo.lt i j ↔ lo'.lt (f i) (f j))
    (s t : ι → Bool) :
    cubeEdge (X := fun s => X (cubeReindex f s))
        (fun s s' => e (cubeReindex f s) (cubeReindex f s')) lo s t
      = cubeEdge e lo' (cubeReindex f s) (cubeReindex f t) := by
  by_cases h : IsCubeEdge s t
  · rw [cubeEdge_eq _ lo h, cubeEdge_eq e lo' ((isCubeEdge_cubeReindex f).2 h),
      cubeSign_cubeReindex f lo lo' hlo]
  · rw [cubeEdge_eq_zero _ lo h,
      cubeEdge_eq_zero e lo' (fun h' => h ((isCubeEdge_cubeReindex f).1 h'))]

/-- Renaming the coordinates preserves the layers of the cube. -/
theorem cubeReindex_mem_cubeLayer (f : ι ≃ ι') (s : ι → Bool) (shift j : ℤ) :
    cubeReindex f s ∈ cubeLayer ι' shift j ↔ s ∈ cubeLayer ι shift j := by
  simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and, cubeHeight_cubeReindex]

omit [DecidableEq ι] [DecidableEq ι'] in
/-- The entries of the identity matrix of a cube between renamed vertices are the entries of
the identity matrix of the renamed cube. -/
theorem cubeDelta_cubeReindex (f : ι ≃ ι') (X : (ι' → Bool) → C) (s t : ι → Bool) :
    cubeDelta X (cubeReindex f s) (cubeReindex f t)
      = cubeDelta (fun s => X (cubeReindex f s)) s t := by
  by_cases h : s = t
  · subst h
    rw [cubeDelta_self, cubeDelta_self]
  · rw [cubeDelta_of_ne _ h, cubeDelta_of_ne _ (fun h' => h (cubeReindex_injective f h'))]

omit [DecidableEq ι] in
/-- A sum over a layer of the renamed cube is the sum over the corresponding layer of the
cube. -/
theorem sum_cubeLayer_cubeReindex [DecidableEq ι] (f : ι ≃ ι') (shift j : ℤ) {M : Type*}
    [AddCommMonoid M] (g : (ι' → Bool) → M) :
    ∑ s ∈ cubeLayer ι shift j, g (cubeReindex f s) = ∑ t ∈ cubeLayer ι' shift j, g t := by
  refine Finset.sum_bij (fun s _ => cubeReindex f s) ?_ ?_ ?_ ?_
  · intro s hs
    exact (cubeReindex_mem_cubeLayer f s shift j).2 hs
  · intro s _ t _ h
    exact cubeReindex_injective f h
  · intro t ht
    obtain ⟨s, rfl⟩ := cubeReindex_surjective f t
    exact ⟨s, (cubeReindex_mem_cubeLayer f s shift j).1 ht, rfl⟩
  · intro s _
    rfl

/-- The isomorphism between the chain objects of the formal complexes of a cube and of the
cube with renamed coordinates: the matrix matching the two listings of a layer. -/
noncomputable def cubeObjReindexIso (f : ι ≃ ι') (X : (ι' → Bool) → C)
    (so : LinearOrder (ι → Bool)) (so' : LinearOrder (ι' → Bool)) (shift j : ℤ) :
    cubeObj (fun s => X (cubeReindex f s)) so shift j ≅ cubeObj X so' shift j where
  hom := cubeMatrix (X := fun s => X (cubeReindex f s))
    (fun s t => cubeDelta X (cubeReindex f s) t) so shift j so' shift j
  inv := cubeMatrix (Y := fun s => X (cubeReindex f s))
    (fun t s => cubeDelta X t (cubeReindex f s)) so' shift j so shift j
  hom_inv_id := by
    rw [cubeMatrix_comp, ← cubeMatrix_cubeDelta]
    refine cubeMatrix_congr fun s hs t _ => ?_
    rw [sum_cubeDelta_comp X ((cubeReindex_mem_cubeLayer f s shift j).2 hs)
      (fun u => cubeDelta X u (cubeReindex f t)), cubeDelta_cubeReindex]
  inv_hom_id := by
    rw [cubeMatrix_comp, ← cubeMatrix_cubeDelta]
    refine cubeMatrix_congr fun s hs t _ => ?_
    rw [sum_cubeLayer_cubeReindex f shift j (fun u => cubeDelta X s u ≫ cubeDelta X u t),
      sum_cubeDelta_comp X hs (fun u => cubeDelta X u t)]

omit [DecidableEq ι] [DecidableEq ι'] [Preadditive C] in
/-- A commutative cube stays commutative when its coordinates are renamed. -/
theorem IsCommCube.reindex (f : ι ≃ ι') {X : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) :
    IsCommCube (X := fun s => X (cubeReindex f s))
      (fun s s' => e (cubeReindex f s) (cubeReindex f s')) :=
  fun _ _ _ _ h1 h2 h3 h4 => he _ _ _ _ ((isCubeEdge_cubeReindex f).2 h1)
    ((isCubeEdge_cubeReindex f).2 h2) ((isCubeEdge_cubeReindex f).2 h3)
    ((isCubeEdge_cubeReindex f).2 h4)

/-- The formal complex of a commutative cube over the coordinates `ι'` is isomorphic to the
formal complex of the same cube with its coordinates renamed along a bijection `f : ι ≃ ι'`,
for corresponding orders of the coordinates and any listings of the layers. -/
noncomputable def cubeComplexReindexIso (f : ι ≃ ι') {X : (ι' → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) (lo : LinearOrder ι) (lo' : LinearOrder ι')
    (hlo : ∀ i j, lo.lt i j ↔ lo'.lt (f i) (f j)) (so : LinearOrder (ι → Bool))
    (so' : LinearOrder (ι' → Bool)) (shift : ℤ) :
    cubeComplex _ (he.reindex f) lo so shift ≅ cubeComplex e he lo' so' shift :=
  HomologicalComplex.Hom.isoOfComponents (fun j => cubeObjReindexIso f X so so' shift j) (by
    rintro i j (rfl : i + 1 = j)
    rw [cubeComplex_d, cubeComplex_d, cubeD_eq_cubeMatrix, cubeD_eq_cubeMatrix]
    change cubeMatrix (X := fun s => X (cubeReindex f s))
        (fun s t => cubeDelta X (cubeReindex f s) t) so shift i so' shift i ≫ _
      = _ ≫ cubeMatrix (X := fun s => X (cubeReindex f s))
        (fun s t => cubeDelta X (cubeReindex f s) t) so shift (i + 1) so' shift (i + 1)
    rw [cubeMatrix_comp, cubeMatrix_comp]
    refine cubeMatrix_congr fun s hs t ht => ?_
    rw [sum_cubeDelta_comp X ((cubeReindex_mem_cubeLayer f s shift i).2 hs)
      (fun u => cubeEdge e lo' u t)]
    obtain ⟨t, rfl⟩ := cubeReindex_surjective f t
    simp only [cubeDelta_cubeReindex]
    rw [sum_comp_cubeDelta (fun s => X (cubeReindex f s))
      ((cubeReindex_mem_cubeLayer f t shift (i + 1)).1 ht)
      (fun u => cubeEdge (X := fun s => X (cubeReindex f s))
        (fun s s' => e (cubeReindex f s) (cubeReindex f s')) lo s u),
      cubeEdge_cubeReindex f e lo lo' hlo])

omit [DecidableEq ι] [DecidableEq ι'] [Preadditive C] in
/-- A morphism of cubes stays a morphism of cubes when the coordinates are renamed. -/
theorem IsCubeHom.reindex (f : ι ≃ ι') {X X' : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    {e' : ∀ s s', X' s ⟶ X' s'} {β : ∀ s, X s ⟶ X' s} (hβ : IsCubeHom e e' β) :
    IsCubeHom (X := fun s => X (cubeReindex f s)) (X' := fun s => X' (cubeReindex f s))
      (fun s s' => e (cubeReindex f s) (cubeReindex f s'))
      (fun s s' => e' (cubeReindex f s) (cubeReindex f s')) (fun s => β (cubeReindex f s)) :=
  fun _ _ h => hβ _ _ ((isCubeEdge_cubeReindex f).2 h)

/-- The isomorphism between the formal complexes of a cube and of the cube with renamed
coordinates is natural in the cube. -/
theorem cubeComplexReindexIso_hom_naturality (f : ι ≃ ι') {X X' : (ι' → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'}
    (he' : IsCommCube e') {β : ∀ s, X s ⟶ X' s} (hβ : IsCubeHom e e' β) (lo : LinearOrder ι)
    (lo' : LinearOrder ι') (hlo : ∀ i j, lo.lt i j ↔ lo'.lt (f i) (f j))
    (so : LinearOrder (ι → Bool)) (so' : LinearOrder (ι' → Bool)) (shift : ℤ) :
    cubeComplexMap (he.reindex f) (he'.reindex f) (hβ.reindex f) lo so shift ≫
        (cubeComplexReindexIso f he' lo lo' hlo so so' shift).hom
      = (cubeComplexReindexIso f he lo lo' hlo so so' shift).hom ≫
        cubeComplexMap he he' hβ lo' so' shift := by
  ext1 j
  change cubeObjMap (X := fun s => X (cubeReindex f s)) (X' := fun s => X' (cubeReindex f s))
        (fun s => β (cubeReindex f s)) so shift j ≫
      cubeMatrix (X := fun s => X' (cubeReindex f s))
        (fun s t => cubeDelta X' (cubeReindex f s) t) so shift j so' shift j
    = cubeMatrix (X := fun s => X (cubeReindex f s))
        (fun s t => cubeDelta X (cubeReindex f s) t) so shift j so' shift j ≫
      cubeObjMap β so' shift j
  rw [cubeObjMap_eq_cubeMatrix, cubeObjMap_eq_cubeMatrix, cubeMatrix_comp, cubeMatrix_comp]
  refine cubeMatrix_congr fun s hs t _ => ?_
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, sum_cubeDelta_comp (fun s => X' (cubeReindex f s)) hs
      (fun u => cubeDelta X' (cubeReindex f u) t),
    sum_cubeDelta_comp X ((cubeReindex_mem_cubeLayer f s shift j).2 hs)
      (fun u => β u ≫ cubeDelta X' u t)]

end Reindex

section Shift

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Type u} [Category.{v} C] [Preadditive C]

/-- The sign of the isomorphism `cubeComplexShiftIso` in degree `j`. -/
def cubeShiftSign (k j : ℤ) : ℤ :=
  ((k * j).negOnePow : ℤ)

/-- The sign `cubeShiftSign` squares to one. -/
theorem cubeShiftSign_mul_self (k j : ℤ) : cubeShiftSign k j * cubeShiftSign k j = 1 := by
  rw [cubeShiftSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- The sign `cubeShiftSign` in the next degree. -/
theorem cubeShiftSign_succ (k j : ℤ) :
    cubeShiftSign k (j + 1) = cubeShiftSign k j * (k.negOnePow : ℤ) := by
  rw [cubeShiftSign, cubeShiftSign, mul_add, mul_one, Int.negOnePow_add, Units.val_mul]

/-- The isomorphism between the chain object in degree `j` of the formal complex of a cube
with the height shift raised by `k` and the chain object in degree `j + k` of the formal complex
of the cube: the sign `cubeShiftSign k j` times the identity matrix. -/
noncomputable def cubeObjShiftIso (X : (ι → Bool) → C) (so : LinearOrder (ι → Bool))
    (shift k j : ℤ) : cubeObj X so (shift + k) j ≅ cubeObj X so shift (j + k) where
  hom := cubeShiftSign k j • cubeMatrix (cubeDelta X) so (shift + k) j so shift (j + k)
  inv := cubeShiftSign k j • cubeMatrix (cubeDelta X) so shift (j + k) so (shift + k) j
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, cubeShiftSign_mul_self,
      one_smul, cubeMatrix_cubeDelta_comp _ _ _ _ _ _ _ _ _ _
        (fun s hs => by rw [mem_cubeLayer_iff] at hs ⊢; omega)]
    exact cubeMatrix_cubeDelta X so (shift + k) j
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, cubeShiftSign_mul_self,
      one_smul, cubeMatrix_cubeDelta_comp _ _ _ _ _ _ _ _ _ _
        (fun s hs => by rw [mem_cubeLayer_iff] at hs ⊢; omega)]
    exact cubeMatrix_cubeDelta X so shift (j + k)

/-- The isomorphisms `cubeObjShiftIso` commute with the differentials, the differential of the
shifted complex being `(-1)^k` times the differential of the complex. -/
theorem cubeObjShiftIso_hom_comp {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift k i : ℤ) :
    (cubeObjShiftIso X so shift k i).hom ≫
        ((k.negOnePow : ℤ) • cubeMatrix (cubeEdge e lo) so shift (i + k) so shift (i + 1 + k))
      = cubeD e lo so (shift + k) i ≫ (cubeObjShiftIso X so shift k (i + 1)).hom := by
  change (cubeShiftSign k i • cubeMatrix (cubeDelta X) so (shift + k) i so shift (i + k)) ≫
      ((k.negOnePow : ℤ) • cubeMatrix (cubeEdge e lo) so shift (i + k) so shift (i + 1 + k))
    = cubeMatrix (cubeEdge e lo) so (shift + k) i so (shift + k) (i + 1) ≫
      (cubeShiftSign k (i + 1) •
        cubeMatrix (cubeDelta X) so (shift + k) (i + 1) so shift (i + 1 + k))
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul, smul_smul,
    cubeMatrix_cubeDelta_comp _ _ _ _ _ _ _ _ _ _
      (fun s hs => by rw [mem_cubeLayer_iff] at hs ⊢; omega),
    cubeMatrix_comp_cubeDelta _ _ _ _ _ _ _ _ _ _
      (fun s hs => by rw [mem_cubeLayer_iff] at hs ⊢; omega),
    cubeShiftSign_succ]

/-- The differential of the shifted formal complex of a cube. -/
theorem cubeComplex_shift_d {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift k i : ℤ) :
    ((cubeComplex e he lo so shift)⟦k⟧).d i (i + 1)
      = (k.negOnePow : ℤ) • cubeMatrix (cubeEdge e lo) so shift (i + k) so shift (i + 1 + k) := by
  refine (CochainComplex.shiftFunctor_obj_d' _ k i (i + 1)).trans ?_
  rw [cubeComplex_d_eq_cubeMatrix e he lo so shift (show i + k + 1 = i + 1 + k by omega)]
  rfl

/-- The formal complex of a commutative cube with the height shift raised by `k` is the formal
complex of the cube shifted by `k`. -/
noncomputable def cubeComplexShiftIso {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift k : ℤ) :
    cubeComplex e he lo so (shift + k) ≅ (cubeComplex e he lo so shift)⟦k⟧ :=
  HomologicalComplex.Hom.isoOfComponents (fun j => cubeObjShiftIso X so shift k j) (by
    rintro i j (rfl : i + 1 = j)
    rw [cubeComplex_shift_d, cubeComplex_d]
    exact cubeObjShiftIso_hom_comp e lo so shift k i)

/-- The isomorphism between the formal complex of a cube with a raised height shift and the
shifted formal complex is natural in the cube. -/
theorem cubeComplexShiftIso_hom_naturality {X X' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'} (he' : IsCommCube e')
    {β : ∀ s, X s ⟶ X' s} (hβ : IsCubeHom e e' β) (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift k : ℤ) :
    cubeComplexMap he he' hβ lo so (shift + k) ≫ (cubeComplexShiftIso e' he' lo so shift k).hom
      = (cubeComplexShiftIso e he lo so shift k).hom ≫
        (cubeComplexMap he he' hβ lo so shift)⟦k⟧' := by
  ext1 j
  change cubeObjMap β so (shift + k) j ≫
      (cubeShiftSign k j • cubeMatrix (cubeDelta X') so (shift + k) j so shift (j + k))
    = (cubeShiftSign k j • cubeMatrix (cubeDelta X) so (shift + k) j so shift (j + k)) ≫
      cubeObjMap β so shift (j + k)
  rw [cubeObjMap_eq_cubeMatrix, cubeObjMap_eq_cubeMatrix, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul,
    cubeMatrix_cubeDelta_comp _ _ _ _ _ _ _ _ _ _
      (fun s hs => by rw [mem_cubeLayer_iff] at hs ⊢; omega),
    cubeMatrix_comp_cubeDelta _ _ _ _ _ _ _ _ _ _
      (fun s hs => by rw [mem_cubeLayer_iff] at hs ⊢; omega)]

end Shift

section Functor

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Type u} [Category.{v} C] [Preadditive C]
  {C' : Type u} [Category.{v} C'] [Preadditive C']

/-- The entrywise extension of an additive functor to formal direct sums is additive. -/
instance instAdditiveMapMat (G : C ⥤ C') [G.Additive] : (G.mapMat_).Additive where
  map_add := by
    intros
    ext i j
    exact G.map_add

omit [DecidableEq ι] [Preadditive C] [Preadditive C'] in
/-- A functor carries a commutative cube to a commutative cube. -/
theorem IsCommCube.map {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e)
    (G : C ⥤ C') : IsCommCube (X := fun s => G.obj (X s)) (fun s s' => G.map (e s s')) :=
  fun s s₁ s₂ t h1 h2 h3 h4 => by
    rw [← G.map_comp, ← G.map_comp, he s s₁ s₂ t h1 h2 h3 h4]

omit [DecidableEq ι] [Preadditive C] [Preadditive C'] in
/-- A functor carries a morphism of cubes to a morphism of cubes. -/
theorem IsCubeHom.map {X X' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    {e' : ∀ s s', X' s ⟶ X' s'} {β : ∀ s, X s ⟶ X' s} (hβ : IsCubeHom e e' β) (G : C ⥤ C') :
    IsCubeHom (X := fun s => G.obj (X s)) (X' := fun s => G.obj (X' s))
      (fun s s' => G.map (e s s')) (fun s s' => G.map (e' s s')) (fun s => G.map (β s)) :=
  fun s t h => by
    rw [← G.map_comp, ← G.map_comp, hβ s t h]

omit [DecidableEq ι] in
/-- An additive functor carries the signed edge maps of a cube to those of its image. -/
theorem map_cubeEdge {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (G : C ⥤ C') [G.Additive]
    (lo : LinearOrder ι) (s t : ι → Bool) :
    G.map (cubeEdge e lo s t) =
      cubeEdge (X := fun s => G.obj (X s)) (fun s s' => G.map (e s s')) lo s t := by
  by_cases h : IsCubeEdge s t
  · rw [cubeEdge_eq e lo h, cubeEdge_eq _ lo h, G.map_zsmul]
  · rw [cubeEdge_eq_zero e lo h, cubeEdge_eq_zero _ lo h, G.map_zero]

omit [DecidableEq ι] in
/-- An additive functor carries the entries of the identity matrix of a cube to those of its
image. -/
theorem map_cubeDelta (X : (ι → Bool) → C) (G : C ⥤ C') [G.Additive] (s t : ι → Bool) :
    G.map (cubeDelta X s t) = cubeDelta (fun s => G.obj (X s)) s t := by
  by_cases h : s = t
  · subst h
    rw [cubeDelta_self, cubeDelta_self, G.map_id]
  · rw [cubeDelta_of_ne _ h, cubeDelta_of_ne _ h, G.map_zero]

/-- Applying an additive functor `G` entry by entry to the formal complex of a commutative cube
gives the formal complex of the image of the cube under `G`. -/
noncomputable def mapCubeComplexIso {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (G : C ⥤ C') [G.Additive] (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    ((G.mapMat_).mapHomologicalComplex (ComplexShape.up ℤ)).obj (cubeComplex e he lo so shift) ≅
      cubeComplex (X := fun s => G.obj (X s)) (fun s s' => G.map (e s s')) (he.map G) lo so
        shift :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i j (rfl : i + 1 = j)
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine (cubeComplex_d _ _ lo so shift i).trans (Eq.trans ?_
      (congrArg G.mapMat_.map (cubeComplex_d e he lo so shift i)).symm)
    ext a b
    exact (map_cubeEdge e G lo _ _).symm)

/-- The isomorphism between the image of the formal complex of a cube under an additive functor
and the formal complex of the image of the cube is natural in the cube. -/
theorem mapCubeComplexIso_hom_naturality {X X' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'} (he' : IsCommCube e')
    {β : ∀ s, X s ⟶ X' s} (hβ : IsCubeHom e e' β) (G : C ⥤ C') [G.Additive]
    (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    ((G.mapMat_).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (cubeComplexMap he he' hβ lo so shift) ≫
        (mapCubeComplexIso e' he' G lo so shift).hom
      = (mapCubeComplexIso e he G lo so shift).hom ≫
        cubeComplexMap (he.map G) (he'.map G) (hβ.map G) lo so shift := by
  ext1 j
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  ext a b
  change G.map (β _ ≫ cubeDelta X' _ _) = G.map (β _) ≫ cubeDelta (fun s => G.obj (X' s)) _ _
  rw [G.map_comp, map_cubeDelta]

end Functor

end BarNatan
