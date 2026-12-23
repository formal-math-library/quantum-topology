import Canon.Lemmas.BarNatan.CubeReorder
import Canon.Lemmas.BarNatan.BracketCube

/-!
# The reordering isomorphisms of the formal complex of a cube and of the bracket

The formal complex of a commutative cube depends on an order `lo` of the coordinates, which
fixes the signs of the edges, and on an order `so` of the vertices, which fixes the listing of
each layer.  The file `Canon.Lemmas.BarNatan.CubeReorder` shows that two choices give isomorphic
complexes.  Here the isomorphism is fixed once and for all:

* `BarNatan.cubeReorderIso`: in each degree the permutation matrix matching the two listings,
  the entry at the vertex `s` carrying the sign `(-1)^m`, where `m` is the number of pairs of
  ones of `s` that the two orders of the coordinates put in opposite order;
* `BarNatan.bracketReorderIso`: the resulting isomorphism between the brackets of an oriented
  tangle diagram for two choices of the orders of its crossings and of its states.

With this choice of signs the isomorphisms form a coherent system: the isomorphism between
equal orders is the identity (`BarNatan.cubeReorderIso_refl`), they compose
(`BarNatan.cubeReorderIso_trans`, from the cocycle relation
`BarNatan.cubeInvSign_mul_cubeInvSign` of the signs), and they commute with the chain maps
induced by morphisms of cubes (`BarNatan.cubeComplexMap_comp_cubeReorderIso_hom`).  So a chain
map between the formal complexes of two cubes may be written for any convenient orders and then
transported to any other orders, with no ambiguity.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Type u} [Category.{v} C] [Preadditive C]

omit [Fintype ι] [DecidableEq ι] in
/-- An order of the coordinates puts no pair of ones in the opposite order to itself. -/
theorem cubeInv_self (lo : LinearOrder ι) (s : ι → Bool) : cubeInv lo lo s = 0 := by
  unfold cubeInv
  have h : {p : ι × ι | s p.1 = true ∧ s p.2 = true ∧ lo.lt p.1 p.2 ∧ lo.lt p.2 p.1} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, h1, h2⟩
    exact @lt_asymm _ lo.toPreorder _ _ h1 h2
  rw [h, Set.ncard_empty]

omit [Fintype ι] [DecidableEq ι] in
/-- The sign `cubeInvSign` of an order of the coordinates against itself is `1`. -/
theorem cubeInvSign_self (lo : LinearOrder ι) (s : ι → Bool) : cubeInvSign lo lo s = 1 := by
  unfold cubeInvSign
  rw [cubeInv_self, pow_zero]

omit [DecidableEq ι] in
/-- The pairs of ones of a vertex that the second and third of three orders of the coordinates
put in opposite order are those that exactly one of the second and the third order puts in the
opposite order to the first. -/
theorem cubeInv_add_cubeInv (lo lo' lo'' : LinearOrder ι) (s : ι → Bool) :
    cubeInv lo lo' s + cubeInv lo' lo'' s = cubeInv lo lo'' s +
      2 * Set.ncard {p : ι × ι | s p.1 = true ∧ s p.2 = true ∧ lo.lt p.1 p.2 ∧
        lo'.lt p.2 p.1 ∧ lo''.lt p.1 p.2} := by
  set A : Set (ι × ι) :=
    {p | s p.1 = true ∧ s p.2 = true ∧ lo.lt p.1 p.2 ∧ lo'.lt p.2 p.1} with hA
  set B : Set (ι × ι) :=
    {p | s p.1 = true ∧ s p.2 = true ∧ lo.lt p.1 p.2 ∧ lo''.lt p.2 p.1} with hB
  set N : Set (ι × ι) :=
    {p | s p.1 = true ∧ s p.2 = true ∧ lo'.lt p.1 p.2 ∧ lo''.lt p.2 p.1} with hN
  set D : Set (ι × ι) :=
    {p | s p.1 = true ∧ s p.2 = true ∧ lo.lt p.1 p.2 ∧ lo'.lt p.2 p.1 ∧ lo''.lt p.1 p.2} with hD
  have hAD : A \ B = D := by
    ext p
    simp only [hA, hB, hD, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rcases @lt_trichotomy _ lo'' p.1 p.2 with h | h | h
      · exact h
      · exact absurd (h ▸ h3) (@lt_irrefl _ lo.toPreorder _)
      · exact absurd ⟨h1, h2, h3, h⟩ h5
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h2, h3, h4⟩, fun h => @lt_asymm _ lo''.toPreorder _ _ h5 h.2.2.2⟩
  have hNeq : N = (B \ A) ∪ Prod.swap '' D := by
    ext p
    simp only [hA, hB, hN, hD, Set.mem_union, Set.mem_sdiff, Set.mem_image, Set.mem_ofPred_eq,
      Prod.exists, Prod.swap_prod_mk]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases @lt_trichotomy _ lo p.1 p.2 with h | h | h
      · exact Or.inl ⟨⟨h1, h2, h, h4⟩, fun h' => @lt_asymm _ lo'.toPreorder _ _ h3 h'.2.2.2⟩
      · exact absurd (h ▸ h3) (@lt_irrefl _ lo'.toPreorder _)
      · exact Or.inr ⟨p.2, p.1, ⟨h2, h1, h, h3, h4⟩, rfl⟩
    · rintro (⟨⟨h1, h2, h3, h4⟩, h5⟩ | ⟨a, b, ⟨h1, h2, h3, h4, h5⟩, rfl⟩)
      · refine ⟨h1, h2, ?_, h4⟩
        rcases @lt_trichotomy _ lo' p.1 p.2 with h | h | h
        · exact h
        · exact absurd (h ▸ h3) (@lt_irrefl _ lo.toPreorder _)
        · exact absurd ⟨h1, h2, h3, h⟩ h5
      · exact ⟨h2, h1, h4, h5⟩
  have hdisj : Disjoint (B \ A) (Prod.swap '' D) := by
    rw [Set.disjoint_left]
    rintro p ⟨⟨-, -, h3, -⟩, -⟩ ⟨q, ⟨-, -, h3', -, -⟩, rfl⟩
    exact @lt_asymm _ lo.toPreorder _ _ h3 h3'
  have h1 : N.ncard = (B \ A).ncard + D.ncard := by
    rw [hNeq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Prod.swap_injective]
  have h2 : (A ∩ B).ncard + D.ncard = A.ncard := by
    rw [← hAD]; exact Set.ncard_inter_add_ncard_sdiff_eq_ncard A B (Set.toFinite _)
  have h3 : (B ∩ A).ncard + (B \ A).ncard = B.ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard B A (Set.toFinite _)
  rw [Set.inter_comm] at h3
  change A.ncard + N.ncard = B.ncard + 2 * D.ncard
  omega

omit [DecidableEq ι] in
/-- The signs `cubeInvSign` form a cocycle: the sign of the first order of the coordinates
against the third is the product of the signs of the first against the second and of the second
against the third. -/
theorem cubeInvSign_mul_cubeInvSign (lo lo' lo'' : LinearOrder ι) (s : ι → Bool) :
    cubeInvSign lo lo' s * cubeInvSign lo' lo'' s = cubeInvSign lo lo'' s := by
  unfold cubeInvSign
  rw [← pow_add, cubeInv_add_cubeInv, pow_add, pow_mul]
  norm_num


/-- The **reordering isomorphism** between the formal complexes of a commutative cube for two
orders `lo`, `lo'` of the coordinates and two listings `so`, `so'` of the layers: in each degree
the permutation matrix matching the two listings, the entry at the vertex `s` being multiplied
by the sign `cubeInvSign lo lo' s` of the pairs of ones of `s` that the two orders of the
coordinates put in opposite order. -/
noncomputable def cubeReorderIso {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo lo' : LinearOrder ι) (so so' : LinearOrder (ι → Bool)) (shift : ℤ) :
    cubeComplex e he lo so shift ≅ cubeComplex e he lo' so' shift :=
  cubeComplexIso e he lo lo' so so' shift (cubeInvSign lo lo') (cubeInvSign_mul_self lo lo')
    (fun _ _ h => cubeInvSign_mul_cubeSign lo lo' h)

/-- The entries of the reordering isomorphism. -/
theorem cubeReorderIso_hom_f {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo lo' : LinearOrder ι) (so so' : LinearOrder (ι → Bool)) (shift j : ℤ)
    (a : Fin (cubeLayer ι shift j).card) (b : Fin (cubeLayer ι shift j).card) :
    (cubeReorderIso e he lo lo' so so' shift).hom.f j a b =
      cubeInvSign lo lo' (cubeVertex so shift j a) •
        cubeDelta X (cubeVertex so shift j a) (cubeVertex so' shift j b) :=
  rfl

/-- The entries of the inverse of the reordering isomorphism. -/
theorem cubeReorderIso_inv_f {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo lo' : LinearOrder ι) (so so' : LinearOrder (ι → Bool)) (shift j : ℤ)
    (a : Fin (cubeLayer ι shift j).card) (b : Fin (cubeLayer ι shift j).card) :
    (cubeReorderIso e he lo lo' so so' shift).inv.f j a b =
      cubeInvSign lo lo' (cubeVertex so' shift j a) •
        cubeDelta X (cubeVertex so' shift j a) (cubeVertex so shift j b) :=
  rfl

/-- The reordering isomorphism between equal orders is the identity. -/
theorem cubeReorderIso_refl {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    cubeReorderIso e he lo lo so so shift = Iso.refl _ := by
  ext j a b
  change cubeInvSign lo lo (cubeVertex so shift j a) •
    cubeDelta X (cubeVertex so shift j a) (cubeVertex so shift j b) = _
  rw [cubeInvSign_self, one_smul]
  exact cubeDelta_cubeVertex X so shift j a b

/-- The reordering isomorphisms compose: reordering from the first orders to the second and
then to the third is reordering from the first to the third. -/
theorem cubeReorderIso_trans {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo lo' lo'' : LinearOrder ι) (so so' so'' : LinearOrder (ι → Bool))
    (shift : ℤ) :
    cubeReorderIso e he lo lo' so so' shift ≪≫ cubeReorderIso e he lo' lo'' so' so'' shift =
      cubeReorderIso e he lo lo'' so so'' shift := by
  ext j a c
  change ∑ b : Fin (cubeLayer ι shift j).card,
      (cubeInvSign lo lo' (cubeVertex so shift j a) •
        cubeDelta X (cubeVertex so shift j a) (cubeVertex so' shift j b)) ≫
      (cubeInvSign lo' lo'' (cubeVertex so' shift j b) •
        cubeDelta X (cubeVertex so' shift j b) (cubeVertex so'' shift j c)) =
    cubeInvSign lo lo'' (cubeVertex so shift j a) •
      cubeDelta X (cubeVertex so shift j a) (cubeVertex so'' shift j c)
  rw [sum_cubeVertex so' shift j (fun s' =>
    (cubeInvSign lo lo' (cubeVertex so shift j a) • cubeDelta X (cubeVertex so shift j a) s') ≫
      (cubeInvSign lo' lo'' s' • cubeDelta X s' (cubeVertex so'' shift j c)))]
  simp only [Preadditive.zsmul_comp]
  rw [← Finset.smul_sum, sum_cubeDelta_comp X (cubeVertex_mem so shift j a)
    (fun s' => cubeInvSign lo' lo'' s' • cubeDelta X s' (cubeVertex so'' shift j c)), smul_smul,
    cubeInvSign_mul_cubeInvSign]

/-- The inverse of a reordering isomorphism is the reordering isomorphism back. -/
theorem cubeReorderIso_symm {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo lo' : LinearOrder ι) (so so' : LinearOrder (ι → Bool)) (shift : ℤ) :
    (cubeReorderIso e he lo lo' so so' shift).symm = cubeReorderIso e he lo' lo so' so shift := by
  have h := cubeReorderIso_trans e he lo lo' lo so so' so shift
  rw [cubeReorderIso_refl] at h
  have h' : (cubeReorderIso e he lo lo' so so' shift).hom ≫
      (cubeReorderIso e he lo' lo so' so shift).hom = 𝟙 _ := congrArg Iso.hom h
  ext : 1
  change (cubeReorderIso e he lo lo' so so' shift).inv = _
  rw [← cancel_epi (cubeReorderIso e he lo lo' so so' shift).hom, Iso.hom_inv_id, h']

/-- The reordering isomorphisms are natural: they commute with the chain maps induced by a
morphism of cubes. -/
theorem cubeComplexMap_comp_cubeReorderIso_hom {X X' : (ι → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) {e' : ∀ s s', X' s ⟶ X' s'}
    (he' : IsCommCube e') {α : ∀ s, X s ⟶ X' s} (hα : IsCubeHom e e' α)
    (lo lo' : LinearOrder ι) (so so' : LinearOrder (ι → Bool)) (shift : ℤ) :
    cubeComplexMap he he' hα lo so shift ≫ (cubeReorderIso e' he' lo lo' so so' shift).hom =
      (cubeReorderIso e he lo lo' so so' shift).hom ≫ cubeComplexMap he he' hα lo' so' shift := by
  ext j a c
  change ∑ b : Fin (cubeLayer ι shift j).card,
      (α (cubeVertex so shift j a) ≫
        cubeDelta X' (cubeVertex so shift j a) (cubeVertex so shift j b)) ≫
      (cubeInvSign lo lo' (cubeVertex so shift j b) •
        cubeDelta X' (cubeVertex so shift j b) (cubeVertex so' shift j c))
    = ∑ b : Fin (cubeLayer ι shift j).card,
      (cubeInvSign lo lo' (cubeVertex so shift j a) •
        cubeDelta X (cubeVertex so shift j a) (cubeVertex so' shift j b)) ≫
      (α (cubeVertex so' shift j b) ≫
        cubeDelta X' (cubeVertex so' shift j b) (cubeVertex so' shift j c))
  rw [sum_cubeVertex so shift j (fun s' =>
      (α (cubeVertex so shift j a) ≫ cubeDelta X' (cubeVertex so shift j a) s') ≫
      (cubeInvSign lo lo' s' • cubeDelta X' s' (cubeVertex so' shift j c))),
    sum_cubeVertex so' shift j (fun s' =>
      (cubeInvSign lo lo' (cubeVertex so shift j a) •
        cubeDelta X (cubeVertex so shift j a) s') ≫
      (α s' ≫ cubeDelta X' s' (cubeVertex so' shift j c)))]
  simp only [Category.assoc, Preadditive.zsmul_comp]
  rw [← Preadditive.comp_sum, sum_cubeDelta_comp X' (cubeVertex_mem so shift j a)
    (fun s' => cubeInvSign lo lo' s' • cubeDelta X' s' (cubeVertex so' shift j c)),
    ← Finset.smul_sum, sum_cubeDelta_comp X (cubeVertex_mem so shift j a)
    (fun s' => α s' ≫ cubeDelta X' s' (cubeVertex so' shift j c)), Preadditive.comp_zsmul]


section Bracket

variable {s : List Bool}

open Classical in
/-- The **reordering isomorphism of the bracket**: the isomorphism between the brackets of an
oriented tangle diagram for two orders `lo`, `lo'` of the crossings and two orders `so`, `so'`
of the states, given by the reordering isomorphism of the cube of smoothings (and by the
identity of the zero complex when the cube does not commute). -/
noncomputable def bracketReorderIso (T : OrientedTangleDiagram s)
    (lo lo' : LinearOrder T.Crossing) (so so' : LinearOrder T.State) :
    bracket T lo so ≅ bracket T lo' so' :=
  if h : IsCommCube T.cubeEdgeMap then
    ObjectProperty.isoMk _ (eqToIso (bracket_obj_of_isCommCube T h lo so) ≪≫
      cubeReorderIso T.cubeEdgeMap h lo lo' so so' T.numNegative ≪≫
      eqToIso (bracket_obj_of_isCommCube T h lo' so').symm)
  else
    ObjectProperty.isoMk _ (eqToIso ((bracket_obj_of_not_isCommCube T h lo so).trans
      (bracket_obj_of_not_isCommCube T h lo' so').symm))

/-- When the cube of smoothings commutes, the reordering isomorphism of the bracket is the
reordering isomorphism of the formal complex of the cube. -/
theorem bracketReorderIso_of_isCommCube (T : OrientedTangleDiagram s)
    (h : IsCommCube T.cubeEdgeMap) (lo lo' : LinearOrder T.Crossing)
    (so so' : LinearOrder T.State) :
    bracketReorderIso T lo lo' so so' =
      ObjectProperty.isoMk _ (eqToIso (bracket_obj_of_isCommCube T h lo so) ≪≫
        cubeReorderIso T.cubeEdgeMap h lo lo' so so' T.numNegative ≪≫
        eqToIso (bracket_obj_of_isCommCube T h lo' so').symm) := by
  unfold bracketReorderIso
  rw [dif_pos h]

/-- When the cube of smoothings does not commute, the reordering isomorphism of the bracket is
the identity of the zero complex. -/
theorem bracketReorderIso_of_not_isCommCube (T : OrientedTangleDiagram s)
    (h : ¬ IsCommCube T.cubeEdgeMap) (lo lo' : LinearOrder T.Crossing)
    (so so' : LinearOrder T.State) :
    bracketReorderIso T lo lo' so so' =
      ObjectProperty.isoMk _ (eqToIso ((bracket_obj_of_not_isCommCube T h lo so).trans
        (bracket_obj_of_not_isCommCube T h lo' so').symm)) := by
  unfold bracketReorderIso
  rw [dif_neg h]

/-- The reordering isomorphism of the bracket between equal orders is the identity. -/
theorem bracketReorderIso_refl (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) : bracketReorderIso T lo lo so so = Iso.refl _ := by
  by_cases h : IsCommCube T.cubeEdgeMap
  · rw [bracketReorderIso_of_isCommCube T h, cubeReorderIso_refl]
    ext : 2
    simp
  · rw [bracketReorderIso_of_not_isCommCube T h]
    ext : 2
    simp

/-- The reordering isomorphisms of the bracket compose. -/
theorem bracketReorderIso_trans (T : OrientedTangleDiagram s)
    (lo lo' lo'' : LinearOrder T.Crossing) (so so' so'' : LinearOrder T.State) :
    bracketReorderIso T lo lo' so so' ≪≫ bracketReorderIso T lo' lo'' so' so'' =
      bracketReorderIso T lo lo'' so so'' := by
  by_cases h : IsCommCube T.cubeEdgeMap
  · rw [bracketReorderIso_of_isCommCube T h, bracketReorderIso_of_isCommCube T h,
      bracketReorderIso_of_isCommCube T h, ← cubeReorderIso_trans _ h lo lo' lo'' so so' so'']
    ext : 2
    simp
  · rw [bracketReorderIso_of_not_isCommCube T h, bracketReorderIso_of_not_isCommCube T h,
      bracketReorderIso_of_not_isCommCube T h]
    ext : 2
    simp

/-- The inverse of a reordering isomorphism of the bracket is the reordering isomorphism
back. -/
theorem bracketReorderIso_symm (T : OrientedTangleDiagram s)
    (lo lo' : LinearOrder T.Crossing) (so so' : LinearOrder T.State) :
    (bracketReorderIso T lo lo' so so').symm = bracketReorderIso T lo' lo so' so := by
  have h := bracketReorderIso_trans T lo lo' lo so so' so
  rw [bracketReorderIso_refl] at h
  have h' : (bracketReorderIso T lo lo' so so').hom ≫ (bracketReorderIso T lo' lo so' so).hom =
      𝟙 _ := congrArg Iso.hom h
  ext : 1
  change (bracketReorderIso T lo lo' so so').inv = _
  rw [← cancel_epi (bracketReorderIso T lo lo' so so').hom, Iso.hom_inv_id, h']

end Bracket

end BarNatan
