import Canon.Lemmas.BarNatan.CubeComplex
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Set.Card

/-!
# Reordering the formal complex of a cube, and morphisms of cubes

The formal complex `BarNatan.cubeComplex e h lo so shift` of a commutative cube depends on two
auxiliary choices: the linear order `so` in which the vertices of each layer are listed, and
the linear order `lo` of the coordinates that fixes the signs of the edges.  This file proves
that different choices give isomorphic complexes
(`BarNatan.nonempty_cubeComplex_iso`): the isomorphism is, in each degree, the
permutation matrix matching the two listings, with the entry at the vertex `s` multiplied by
the sign `(-1)^m`, where `m` is the number of pairs of ones of `s` that the two orders of the
coordinates put in opposite order.

## Morphisms of cubes

A morphism between two commutative cubes in a preadditive category is a family of morphisms
`α s : X s ⟶ X' s` between the objects at the vertices that commutes with the edge maps
(`BarNatan.IsCubeHom`).  Such a family induces a chain map between the formal complexes of the
two cubes, for the same auxiliary orders (`BarNatan.cubeComplexMap`): in each degree it is the
diagonal matrix of the `α s`.  The construction is compatible with identities and composition,
and a morphism of cubes that is an isomorphism at every vertex induces an isomorphism of
complexes (`BarNatan.cubeComplexMapIso`).
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {ι : Type} [Fintype ι] {C : Type u} [Category.{v} C] [Preadditive C]

/-- The entry of the identity matrix of a cube at a pair of vertices: the identity (as a
transport along the equality of the vertices) on the diagonal, and zero elsewhere. -/
def cubeDelta (X : (ι → Bool) → C) (s t : ι → Bool) : X s ⟶ X t :=
  if h : s = t then eqToHom (congrArg X h) else 0

/-- The diagonal entries of the identity matrix of a cube are identities. -/
theorem cubeDelta_self (X : (ι → Bool) → C) (s : ι → Bool) : cubeDelta X s s = 𝟙 _ := by
  simp [cubeDelta]

/-- The off-diagonal entries of the identity matrix of a cube are zero. -/
theorem cubeDelta_of_ne (X : (ι → Bool) → C) {s t : ι → Bool} (h : s ≠ t) :
    cubeDelta X s t = 0 := by
  simp [cubeDelta, h]

/-- Multiplying a row of morphisms out of the vertices of a cube by a row of the identity
matrix picks out one entry. -/
theorem sum_cubeDelta_comp [DecidableEq ι] (X : (ι → Bool) → C) {L : Finset (ι → Bool)}
    {s : ι → Bool} (hs : s ∈ L) {Y : C} (m : ∀ s', X s' ⟶ Y) :
    ∑ s' ∈ L, cubeDelta X s s' ≫ m s' = m s := by
  rw [Finset.sum_eq_single s]
  · rw [cubeDelta_self, Category.id_comp]
  · intro s' _ hne
    rw [cubeDelta_of_ne X (Ne.symm hne), Limits.zero_comp]
  · intro h; exact absurd hs h

/-- Multiplying a column of morphisms into the vertices of a cube by a column of the identity
matrix picks out one entry. -/
theorem sum_comp_cubeDelta [DecidableEq ι] (X : (ι → Bool) → C) {L : Finset (ι → Bool)}
    {t : ι → Bool} (ht : t ∈ L) {W : C} (m : ∀ s', W ⟶ X s') :
    ∑ s' ∈ L, m s' ≫ cubeDelta X s' t = m t := by
  rw [Finset.sum_eq_single t]
  · rw [cubeDelta_self, Category.comp_id]
  · intro s' _ hne
    rw [cubeDelta_of_ne X hne, Limits.comp_zero]
  · intro h; exact absurd ht h

variable [DecidableEq ι]

/-- The listing of a layer of the cube does not repeat a vertex. -/
theorem cubeVertex_injective (so : LinearOrder (ι → Bool)) (shift j : ℤ) :
    Function.Injective (cubeVertex (ι := ι) so shift j) := by
  let _ := so
  exact ((cubeLayer ι shift j).orderEmbOfFin rfl).injective

/-- The matrix of the identity of a chain object of the formal complex of a cube, written with
the entries of the identity matrix of the cube. -/
theorem cubeDelta_cubeVertex (X : (ι → Bool) → C) (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (a b : Fin (cubeLayer ι shift j).card) :
    cubeDelta X (cubeVertex so shift j a) (cubeVertex so shift j b)
      = (𝟙 (cubeObj X so shift j) : Mat_.Hom (cubeObj X so shift j) (cubeObj X so shift j))
          a b := by
  classical
  rw [Mat_.id_apply]
  by_cases h : a = b
  · subst h
    rw [cubeDelta_self, dif_pos rfl]
    rfl
  · rw [dif_neg h, cubeDelta_of_ne X (fun h' => h (cubeVertex_injective so shift j h'))]

/-- The isomorphism between the chain objects of the formal complexes of a cube for two
listings `so`, `so'` of the layers: the permutation matrix matching the two listings, the
entry at the vertex `s` being multiplied by a sign `ε s`. -/
noncomputable def cubeObjIso (X : (ι → Bool) → C) (so so' : LinearOrder (ι → Bool))
    (shift j : ℤ) (ε : (ι → Bool) → ℤ) (hε : ∀ s, ε s * ε s = 1) :
    cubeObj X so shift j ≅ cubeObj X so' shift j where
  hom := fun a b =>
    ε (cubeVertex so shift j a) •
      cubeDelta X (cubeVertex so shift j a) (cubeVertex so' shift j b)
  inv := fun a b =>
    ε (cubeVertex so' shift j a) •
      cubeDelta X (cubeVertex so' shift j a) (cubeVertex so shift j b)
  hom_inv_id := by
    ext a c
    change ∑ b : Fin (cubeLayer ι shift j).card,
      (ε (cubeVertex so shift j a) •
        cubeDelta X (cubeVertex so shift j a) (cubeVertex so' shift j b)) ≫
      (ε (cubeVertex so' shift j b) •
        cubeDelta X (cubeVertex so' shift j b) (cubeVertex so shift j c)) = _
    rw [sum_cubeVertex so' shift j (fun s' =>
      (ε (cubeVertex so shift j a) • cubeDelta X (cubeVertex so shift j a) s') ≫
        (ε s' • cubeDelta X s' (cubeVertex so shift j c)))]
    simp only [Preadditive.zsmul_comp]
    rw [← Finset.smul_sum, sum_cubeDelta_comp X (cubeVertex_mem so shift j a)
      (fun s' => ε s' • cubeDelta X s' (cubeVertex so shift j c)), smul_smul, hε, one_smul]
    exact cubeDelta_cubeVertex X so shift j a c
  inv_hom_id := by
    ext a c
    change ∑ b : Fin (cubeLayer ι shift j).card,
      (ε (cubeVertex so' shift j a) •
        cubeDelta X (cubeVertex so' shift j a) (cubeVertex so shift j b)) ≫
      (ε (cubeVertex so shift j b) •
        cubeDelta X (cubeVertex so shift j b) (cubeVertex so' shift j c)) = _
    rw [sum_cubeVertex so shift j (fun s' =>
      (ε (cubeVertex so' shift j a) • cubeDelta X (cubeVertex so' shift j a) s') ≫
        (ε s' • cubeDelta X s' (cubeVertex so' shift j c)))]
    simp only [Preadditive.zsmul_comp]
    rw [← Finset.smul_sum, sum_cubeDelta_comp X (cubeVertex_mem so' shift j a)
      (fun s' => ε s' • cubeDelta X s' (cubeVertex so' shift j c)), smul_smul, hε, one_smul]
    exact cubeDelta_cubeVertex X so' shift j a c

/-- The formal complexes of a cube for two orders `lo`, `lo'` of the coordinates and two
listings `so`, `so'` of the layers are isomorphic, provided a sign `ε s` is given at every
vertex such that the signs of the two orders on every edge differ by the quotient of the
signs `ε` at its ends. -/
noncomputable def cubeComplexIso {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo lo' : LinearOrder ι)
    (so so' : LinearOrder (ι → Bool)) (shift : ℤ) (ε : (ι → Bool) → ℤ)
    (hε : ∀ s, ε s * ε s = 1)
    (hcompat : ∀ s t, IsCubeEdge s t → ε s * cubeSign lo' s t = ε t * cubeSign lo s t) :
    cubeComplex e he lo so shift ≅ cubeComplex e he lo' so' shift :=
  HomologicalComplex.Hom.isoOfComponents (fun j => cubeObjIso X so so' shift j ε hε) (by
    rintro i j (rfl : i + 1 = j)
    have hedge : ∀ s t, ε s • cubeEdge e lo' s t = ε t • cubeEdge e lo s t := by
      intro s t
      by_cases h : IsCubeEdge s t
      · rw [cubeEdge_eq e lo' h, cubeEdge_eq e lo h, smul_smul, smul_smul, hcompat s t h]
      · rw [cubeEdge_eq_zero e lo' h, cubeEdge_eq_zero e lo h, smul_zero, smul_zero]
    rw [cubeComplex_d, cubeComplex_d]
    ext a c
    change ∑ b : Fin (cubeLayer ι shift i).card,
        (ε (cubeVertex so shift i a) •
          cubeDelta X (cubeVertex so shift i a) (cubeVertex so' shift i b)) ≫
        cubeEdge e lo' (cubeVertex so' shift i b) (cubeVertex so' shift (i + 1) c)
      = ∑ b : Fin (cubeLayer ι shift (i + 1)).card,
        cubeEdge e lo (cubeVertex so shift i a) (cubeVertex so shift (i + 1) b) ≫
        (ε (cubeVertex so shift (i + 1) b) •
          cubeDelta X (cubeVertex so shift (i + 1) b) (cubeVertex so' shift (i + 1) c))
    rw [sum_cubeVertex so' shift i (fun s' =>
        (ε (cubeVertex so shift i a) • cubeDelta X (cubeVertex so shift i a) s') ≫
        cubeEdge e lo' s' (cubeVertex so' shift (i + 1) c)),
      sum_cubeVertex so shift (i + 1) (fun s' =>
        cubeEdge e lo (cubeVertex so shift i a) s' ≫
        (ε s' • cubeDelta X s' (cubeVertex so' shift (i + 1) c)))]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    rw [← Finset.smul_sum, sum_cubeDelta_comp X (cubeVertex_mem so shift i a)
      (fun s' => cubeEdge e lo' s' (cubeVertex so' shift (i + 1) c))]
    have h2 := sum_comp_cubeDelta X (cubeVertex_mem so' shift (i + 1) c)
      (fun s' => ε s' • cubeEdge e lo (cubeVertex so shift i a) s')
    simp only [Preadditive.zsmul_comp] at h2
    rw [h2]
    exact hedge _ _)

omit [DecidableEq ι] in
/-- The number of elements of a finite type satisfying a decidable predicate, counted as the
cardinality of a set (which does not mention the decision procedure). -/
theorem card_filter_univ_eq_ncard (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Set.ncard {i | p i} := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- The number of pairs of ones of the vertex `s` that the orders `lo` and `lo'` of the
coordinates put in opposite order. -/
noncomputable def cubeInv (lo lo' : LinearOrder ι) (s : ι → Bool) : ℕ :=
  Set.ncard {p : ι × ι | s p.1 = true ∧ s p.2 = true ∧ lo.lt p.1 p.2 ∧ lo'.lt p.2 p.1}

/-- Changing the coordinate `c` of `s` from `0` to `1` adds to the discordant pairs of ones
those formed by `c` and a one of `s`. -/
theorem cubeInv_update (lo lo' : LinearOrder ι) {s : ι → Bool} {c : ι} (hc : s c = false) :
    cubeInv lo lo' (Function.update s c true) = cubeInv lo lo' s
      + Set.ncard {i | s i = true ∧ lo.lt i c ∧ lo'.lt c i}
      + Set.ncard {i | s i = true ∧ lo.lt c i ∧ lo'.lt i c} := by
  unfold cubeInv
  have hdec : {p : ι × ι | Function.update s c true p.1 = true ∧
        Function.update s c true p.2 = true ∧ lo.lt p.1 p.2 ∧ lo'.lt p.2 p.1}
      = ({p : ι × ι | s p.1 = true ∧ s p.2 = true ∧ lo.lt p.1 p.2 ∧ lo'.lt p.2 p.1}
        ∪ (fun i => (i, c)) '' {i | s i = true ∧ lo.lt i c ∧ lo'.lt c i})
        ∪ (fun i => (c, i)) '' {i | s i = true ∧ lo.lt c i ∧ lo'.lt i c} := by
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, hq, h1, h2⟩
      by_cases hpc : p = c
      · subst hpc
        have hqp : q ≠ p := fun h => by subst h; exact (@lt_irrefl _ lo.toPreorder q) h1
        rw [Function.update_of_ne hqp] at hq
        exact Or.inr ⟨q, ⟨hq, h1, h2⟩, rfl, rfl⟩
      · rw [Function.update_of_ne hpc] at hp
        by_cases hqc : q = c
        · subst hqc
          exact Or.inl (Or.inr ⟨p, ⟨hp, h1, h2⟩, rfl, rfl⟩)
        · rw [Function.update_of_ne hqc] at hq
          exact Or.inl (Or.inl ⟨hp, hq, h1, h2⟩)
    · rintro ((⟨hp, hq, h1, h2⟩ | ⟨i, ⟨hi, h1, h2⟩, rfl, rfl⟩) | ⟨i, ⟨hi, h1, h2⟩, rfl, rfl⟩)
      · have hpc : p ≠ c := fun h => by subst h; simp [hc] at hp
        have hqc : q ≠ c := fun h => by subst h; simp [hc] at hq
        rw [Function.update_of_ne hpc, Function.update_of_ne hqc]
        exact ⟨hp, hq, h1, h2⟩
      · have hic : i ≠ c := fun h => by subst h; simp [hc] at hi
        rw [Function.update_of_ne hic, Function.update_self]
        exact ⟨hi, rfl, h1, h2⟩
      · have hic : i ≠ c := fun h => by subst h; simp [hc] at hi
        rw [Function.update_of_ne hic, Function.update_self]
        exact ⟨rfl, hi, h1, h2⟩
  rw [hdec, Set.ncard_union_eq, Set.ncard_union_eq,
    Set.ncard_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    Set.ncard_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
  · rw [Set.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq] at h1 h2
    obtain ⟨i, -, -, rfl⟩ := h2
    simp [hc] at h1
  · rw [Set.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Set.mem_union] at h1 h2
    obtain ⟨i, ⟨hi, -, -⟩, rfl, rfl⟩ := h2
    rcases h1 with h1 | ⟨j, ⟨hj, -, -⟩, rfl, rfl⟩
    · simp [hc] at h1
    · simp [hc] at hi

omit [DecidableEq ι] in
/-- The ones of `s` before `c` in the order `lo` are those before `c` in both orders together
with those before `c` in `lo` and after `c` in `lo'`. -/
theorem ncard_ones_before (lo lo' : LinearOrder ι) {s : ι → Bool} {c : ι} (hc : s c = false) :
    Set.ncard {i | s i = true ∧ lo.lt i c}
      = Set.ncard {i | s i = true ∧ lo.lt i c ∧ lo'.lt i c}
        + Set.ncard {i | s i = true ∧ lo.lt i c ∧ lo'.lt c i} := by
  rw [← Set.ncard_union_eq]
  · congr 1
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hi, h1⟩
      have hic : i ≠ c := fun h => by subst h; simp [hc] at hi
      rcases @lt_or_gt_of_ne _ lo' i c hic with h | h
      · exact Or.inl ⟨hi, h1, h⟩
      · exact Or.inr ⟨hi, h1, h⟩
    · rintro (⟨hi, h1, -⟩ | ⟨hi, h1, -⟩) <;> exact ⟨hi, h1⟩
  · rw [Set.disjoint_left]
    intro i h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact @lt_asymm _ lo'.toPreorder _ _ h1.2.2 h2.2.2

/-- The sign `(-1)^m` at the vertex `s`, where `m` is the number of pairs of ones of `s` that
the orders `lo` and `lo'` put in opposite order. -/
noncomputable def cubeInvSign (lo lo' : LinearOrder ι) (s : ι → Bool) : ℤ :=
  (-1) ^ cubeInv lo lo' s

omit [Fintype ι] [DecidableEq ι] in
/-- The sign `cubeInvSign` squares to one. -/
theorem cubeInvSign_mul_self (lo lo' : LinearOrder ι) (s : ι → Bool) :
    cubeInvSign lo lo' s * cubeInvSign lo lo' s = 1 := by
  unfold cubeInvSign
  rw [← mul_pow]
  norm_num

/-- Along every edge of the cube, the edge signs for the two orders `lo` and `lo'` of the
coordinates differ by the quotient of the signs `cubeInvSign` at the two ends. -/
theorem cubeInvSign_mul_cubeSign (lo lo' : LinearOrder ι) {s t : ι → Bool}
    (h : IsCubeEdge s t) :
    cubeInvSign lo lo' s * cubeSign lo' s t = cubeInvSign lo lo' t * cubeSign lo s t := by
  obtain ⟨c, hc, rfl⟩ := h.exists_update
  rw [cubeSign_update lo hc, cubeSign_update lo' hc, card_filter_univ_eq_ncard,
    card_filter_univ_eq_ncard]
  unfold cubeInvSign
  rw [cubeInv_update lo lo' hc, ncard_ones_before lo lo' hc, ncard_ones_before lo' lo hc]
  have hB : {i | s i = true ∧ lo'.lt i c ∧ lo.lt i c}
      = {i | s i = true ∧ lo.lt i c ∧ lo'.lt i c} := by
    ext i; simp only [Set.mem_ofPred_eq]; tauto
  have hQ : {i | s i = true ∧ lo'.lt i c ∧ lo.lt c i}
      = {i | s i = true ∧ lo.lt c i ∧ lo'.lt i c} := by
    ext i; simp only [Set.mem_ofPred_eq]; tauto
  rw [hB, hQ]
  simp only [pow_add]
  have hP : ((-1 : ℤ) ^ Set.ncard {i | s i = true ∧ lo.lt i c ∧ lo'.lt c i}) *
      ((-1 : ℤ) ^ Set.ncard {i | s i = true ∧ lo.lt i c ∧ lo'.lt c i}) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (-((-1 : ℤ) ^ cubeInv lo lo' s *
    (-1 : ℤ) ^ Set.ncard {i | s i = true ∧ lo.lt i c ∧ lo'.lt i c} *
    (-1 : ℤ) ^ Set.ncard {i | s i = true ∧ lo.lt c i ∧ lo'.lt i c})) * hP

/-- **Independence of the auxiliary orders.**  The formal complexes of a cube for two orders
of the coordinates (which fix the signs of the edges) and two orders of the vertices (which
fix the listing of each layer as a column) are isomorphic complexes. -/
theorem nonempty_cubeComplex_iso {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo lo' : LinearOrder ι)
    (so so' : LinearOrder (ι → Bool)) (shift : ℤ) :
    Nonempty (cubeComplex e he lo so shift ≅ cubeComplex e he lo' so' shift) :=
  ⟨cubeComplexIso e he lo lo' so so' shift (cubeInvSign lo lo') (cubeInvSign_mul_self lo lo')
    (fun _ _ h => cubeInvSign_mul_cubeSign lo lo' h)⟩

end BarNatan

/-! ### Morphisms of cubes -/

namespace BarNatan

universe v u

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Type u} [Category.{v} C] [Preadditive C]

/-- A family of morphisms `α s : X s ⟶ X' s` between the objects of two cubes is a *morphism of
cubes* when it commutes with the maps along every edge. -/
def IsCubeHom {X X' : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (e' : ∀ s s', X' s ⟶ X' s')
    (α : ∀ s, X s ⟶ X' s) : Prop :=
  ∀ s t, IsCubeEdge s t → e s t ≫ α t = α s ≫ e' s t

omit [DecidableEq ι] in
/-- A morphism of cubes commutes with the signed edge maps, between any two vertices. -/
theorem IsCubeHom.cubeEdge_comp {X X' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    {e' : ∀ s s', X' s ⟶ X' s'} {α : ∀ s, X s ⟶ X' s} (hα : IsCubeHom e e' α)
    (lo : LinearOrder ι) (s t : ι → Bool) :
    cubeEdge e lo s t ≫ α t = α s ≫ cubeEdge e' lo s t := by
  by_cases h : IsCubeEdge s t
  · rw [cubeEdge_eq e lo h, cubeEdge_eq e' lo h, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, hα s t h]
  · rw [cubeEdge_eq_zero e lo h, cubeEdge_eq_zero e' lo h, Limits.zero_comp, Limits.comp_zero]

/-- The diagonal matrix of a family of morphisms between the objects of two cubes, between the
chain objects in degree `j` of their formal complexes. -/
noncomputable def cubeObjMap {X X' : (ι → Bool) → C} (α : ∀ s, X s ⟶ X' s)
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) :
    cubeObj X so shift j ⟶ cubeObj X' so shift j :=
  fun a b => α (cubeVertex so shift j a) ≫
    cubeDelta X' (cubeVertex so shift j a) (cubeVertex so shift j b)

/-- The chain map between the formal complexes of two commutative cubes induced by a morphism
of cubes: in each degree, the diagonal matrix of the morphisms at the vertices. -/
noncomputable def cubeComplexMap {X X' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'} (he' : IsCommCube e')
    {α : ∀ s, X s ⟶ X' s} (hα : IsCubeHom e e' α) (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    cubeComplex e he lo so shift ⟶ cubeComplex e' he' lo so shift where
  f j := cubeObjMap α so shift j
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [cubeComplex_d, cubeComplex_d]
    ext a c
    change ∑ b : Fin (cubeLayer ι shift i).card,
        (α (cubeVertex so shift i a) ≫
          cubeDelta X' (cubeVertex so shift i a) (cubeVertex so shift i b)) ≫
        cubeEdge e' lo (cubeVertex so shift i b) (cubeVertex so shift (i + 1) c)
      = ∑ b : Fin (cubeLayer ι shift (i + 1)).card,
        cubeEdge e lo (cubeVertex so shift i a) (cubeVertex so shift (i + 1) b) ≫
        (α (cubeVertex so shift (i + 1) b) ≫
          cubeDelta X' (cubeVertex so shift (i + 1) b) (cubeVertex so shift (i + 1) c))
    rw [sum_cubeVertex so shift i (fun s' =>
        (α (cubeVertex so shift i a) ≫ cubeDelta X' (cubeVertex so shift i a) s') ≫
        cubeEdge e' lo s' (cubeVertex so shift (i + 1) c)),
      sum_cubeVertex so shift (i + 1) (fun s' =>
        cubeEdge e lo (cubeVertex so shift i a) s' ≫
        (α s' ≫ cubeDelta X' s' (cubeVertex so shift (i + 1) c)))]
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, sum_cubeDelta_comp X' (cubeVertex_mem so shift i a)
      (fun s' => cubeEdge e' lo s' (cubeVertex so shift (i + 1) c))]
    have h2 := sum_comp_cubeDelta X' (cubeVertex_mem so shift (i + 1) c)
      (fun s' => cubeEdge e lo (cubeVertex so shift i a) s' ≫ α s')
    simp only [Category.assoc] at h2
    rw [h2]
    exact (hα.cubeEdge_comp lo _ _).symm

omit [Fintype ι] [DecidableEq ι] [Preadditive C] in
/-- The identities form a morphism of cubes. -/
theorem isCubeHom_id [Fintype ι] {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') :
    IsCubeHom e e (fun s => 𝟙 (X s)) := fun s t _ => by
  rw [Category.comp_id, Category.id_comp]

omit [DecidableEq ι] [Preadditive C] in
/-- Morphisms of cubes compose vertex by vertex. -/
theorem IsCubeHom.comp {X X' X'' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    {e' : ∀ s s', X' s ⟶ X' s'} {e'' : ∀ s s', X'' s ⟶ X'' s'} {α : ∀ s, X s ⟶ X' s}
    {β : ∀ s, X' s ⟶ X'' s} (hα : IsCubeHom e e' α) (hβ : IsCubeHom e' e'' β) :
    IsCubeHom e e'' (fun s => α s ≫ β s) := fun s t h => by
  rw [← Category.assoc, hα s t h, Category.assoc, hβ s t h, Category.assoc]

/-- The chain map induced by the identity morphism of a cube is the identity. -/
theorem cubeComplexMap_id {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e)
    (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    cubeComplexMap he he (isCubeHom_id e) lo so shift = 𝟙 _ := by
  ext j a c
  change 𝟙 _ ≫ cubeDelta X (cubeVertex so shift j a) (cubeVertex so shift j c) = _
  rw [Category.id_comp]
  exact cubeDelta_cubeVertex X so shift j a c

/-- The chain map induced by a composite of morphisms of cubes is the composite of the induced
chain maps. -/
theorem cubeComplexMap_comp {X X' X'' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'} (he' : IsCommCube e')
    {e'' : ∀ s s', X'' s ⟶ X'' s'} (he'' : IsCommCube e'') {α : ∀ s, X s ⟶ X' s}
    {β : ∀ s, X' s ⟶ X'' s} (hα : IsCubeHom e e' α) (hβ : IsCubeHom e' e'' β)
    (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    cubeComplexMap he he' hα lo so shift ≫ cubeComplexMap he' he'' hβ lo so shift
      = cubeComplexMap he he'' (hα.comp hβ) lo so shift := by
  ext j a c
  change ∑ b : Fin (cubeLayer ι shift j).card,
      (α (cubeVertex so shift j a) ≫
        cubeDelta X' (cubeVertex so shift j a) (cubeVertex so shift j b)) ≫
      (β (cubeVertex so shift j b) ≫
        cubeDelta X'' (cubeVertex so shift j b) (cubeVertex so shift j c))
    = (α (cubeVertex so shift j a) ≫ β (cubeVertex so shift j a)) ≫
        cubeDelta X'' (cubeVertex so shift j a) (cubeVertex so shift j c)
  rw [sum_cubeVertex so shift j (fun s' =>
      (α (cubeVertex so shift j a) ≫ cubeDelta X' (cubeVertex so shift j a) s') ≫
      (β s' ≫ cubeDelta X'' s' (cubeVertex so shift j c)))]
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, sum_cubeDelta_comp X' (cubeVertex_mem so shift j a)
    (fun s' => β s' ≫ cubeDelta X'' s' (cubeVertex so shift j c))]

omit [DecidableEq ι] [Preadditive C] in
/-- The inverses of a morphism of cubes made of isomorphisms form a morphism of cubes. -/
theorem IsCubeHom.inv {X X' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    {e' : ∀ s s', X' s ⟶ X' s'} (α : ∀ s, X s ≅ X' s)
    (hα : IsCubeHom e e' (fun s => (α s).hom)) : IsCubeHom e' e (fun s => (α s).inv) := by
  intro s t h
  have h1 : e s t ≫ (α t).hom = (α s).hom ≫ e' s t := hα s t h
  change e' s t ≫ (α t).inv = (α s).inv ≫ e s t
  rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]

/-- A morphism of cubes that is an isomorphism at every vertex induces an isomorphism between
the formal complexes of the two cubes. -/
noncomputable def cubeComplexMapIso {X X' : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'} (he' : IsCommCube e')
    (α : ∀ s, X s ≅ X' s) (hα : IsCubeHom e e' (fun s => (α s).hom)) (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    cubeComplex e he lo so shift ≅ cubeComplex e' he' lo so shift where
  hom := cubeComplexMap he he' hα lo so shift
  inv := cubeComplexMap he' he (IsCubeHom.inv α hα) lo so shift
  hom_inv_id := by
    refine (cubeComplexMap_comp he he' he hα (IsCubeHom.inv α hα) lo so shift).trans ?_
    ext j a c
    change ((α (cubeVertex so shift j a)).hom ≫ (α (cubeVertex so shift j a)).inv) ≫
      cubeDelta X (cubeVertex so shift j a) (cubeVertex so shift j c) = _
    rw [Iso.hom_inv_id, Category.id_comp]
    exact cubeDelta_cubeVertex X so shift j a c
  inv_hom_id := by
    refine (cubeComplexMap_comp he' he he' (IsCubeHom.inv α hα) hα lo so shift).trans ?_
    ext j a c
    change ((α (cubeVertex so shift j a)).inv ≫ (α (cubeVertex so shift j a)).hom) ≫
      cubeDelta X' (cubeVertex so shift j a) (cubeVertex so shift j c) = _
    rw [Iso.inv_hom_id, Category.id_comp]
    exact cubeDelta_cubeVertex X' so shift j a c

end BarNatan
