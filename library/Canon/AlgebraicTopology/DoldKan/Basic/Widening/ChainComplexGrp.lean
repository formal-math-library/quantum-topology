import Canon.AlgebraicTopology.DoldKan.Basic
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Preadditive.Biproducts

open CategoryTheory Limits

namespace DoldKanBasicWidening

section Groups

attribute [local instance] HasZeroObject.zeroMorphismsOfZeroObject

/-- The trivial homomorphism of groups is the zero morphism of `GrpCat`.

See more: Lurie, Higher Algebra, Definition 1.2.3.1, pdf p. 54.
Catalogue: ht-def-chain-complex-3. -/
theorem grp_ofHom_one_eq_zero (G H : GrpCat.{0}) : GrpCat.ofHom (1 : G →* H) = 0 := by
  have hT : IsZero (GrpCat.of PUnit.{1}) := GrpCat.isZero_of_subsingleton _
  have h : GrpCat.ofHom (1 : G →* H) =
      GrpCat.ofHom (1 : G →* PUnit.{1}) ≫ GrpCat.ofHom (1 : PUnit.{1} →* H) := by
    ext
    rfl
  rw [h, hT.eq_zero_of_src (GrpCat.ofHom (1 : PUnit.{1} →* H)), comp_zero]

/-- The zero morphism of `GrpCat` sends every element to `1`.

See more: Lurie, Higher Algebra, Definition 1.2.3.1, pdf p. 54.
Catalogue: ht-def-chain-complex-3. -/
theorem grp_zero_apply {G H : GrpCat.{0}} (x : G) : (0 : G ⟶ H).hom x = 1 := by
  rw [← grp_ofHom_one_eq_zero]
  rfl

/-- The assumption that is dropped fails: `GrpCat` has no finite biproducts, so it is not an
additive category. Were `S₃ ⊞ S₃` a biproduct, `inl a` and `inr b` would commute in it (both
products have the same projections), and the codiagonal would make `a` and `b` commute in `S₃`.
See more: Lurie, Higher Algebra, Definition 1.2.3.1, pdf p. 54.
Catalogue: ht-def-chain-complex-3. -/
theorem grp_not_hasFiniteBiproducts : ¬ HasFiniteBiproducts GrpCat.{0} := by
  intro hB
  have := hasBinaryBiproducts_of_finite_biproducts GrpCat.{0}
  let G : GrpCat.{0} := GrpCat.of (Equiv.Perm (Fin 3))
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let inl : G ⟶ G ⊞ G := biprod.inl
  let inr : G ⟶ G ⊞ G := biprod.inr
  let fst : G ⊞ G ⟶ G := biprod.fst
  let snd : G ⊞ G ⟶ G := biprod.snd
  let x : ↑(G ⊞ G) := inl.hom a * inr.hom b
  let y : ↑(G ⊞ G) := inr.hom b * inl.hom a
  have h11 : fst.hom (inl.hom a) = a :=
    congrArg (fun f : G ⟶ G => f.hom a) (biprod.inl_fst (X := G) (Y := G))
  have h12 : fst.hom (inr.hom b) = 1 :=
    (congrArg (fun f : G ⟶ G => f.hom b) (biprod.inr_fst (X := G) (Y := G))).trans
      (grp_zero_apply (G := G) (H := G) b)
  have h21 : snd.hom (inl.hom a) = 1 :=
    (congrArg (fun f : G ⟶ G => f.hom a) (biprod.inl_snd (X := G) (Y := G))).trans
      (grp_zero_apply (G := G) (H := G) a)
  have h22 : snd.hom (inr.hom b) = b :=
    congrArg (fun f : G ⟶ G => f.hom b) (biprod.inr_snd (X := G) (Y := G))
  have hfst : fst.hom x = fst.hom y := by
    simp only [x, y, map_mul, h11, h12, mul_one, one_mul]
  have hsnd : snd.hom x = snd.hom y := by
    simp only [x, y, map_mul, h21, h22, mul_one, one_mul]
  let φ : ↑(G ⊞ G) → (GrpCat.of (Multiplicative ℤ) ⟶ G ⊞ G) :=
    fun z => GrpCat.ofHom (zpowersHom _ z)
  have hφ : φ x = φ y := by
    refine biprod.hom_ext _ _ ?_ ?_
    · refine GrpCat.hom_ext (MonoidHom.ext_mint ?_)
      change fst.hom (x ^ (1 : ℤ)) = fst.hom (y ^ (1 : ℤ))
      rw [zpow_one, zpow_one, hfst]
    · refine GrpCat.hom_ext (MonoidHom.ext_mint ?_)
      change snd.hom (x ^ (1 : ℤ)) = snd.hom (y ^ (1 : ℤ))
      rw [zpow_one, zpow_one, hsnd]
  have hxy : x = y := by
    have h := congrArg (fun f => f.hom (Multiplicative.ofAdd (1 : ℤ))) hφ
    change x ^ (1 : ℤ) = y ^ (1 : ℤ) at h
    rwa [zpow_one, zpow_one] at h
  let d : G ⊞ G ⟶ G := biprod.desc (𝟙 G) (𝟙 G)
  have hd1 : d.hom (inl.hom a) = a :=
    congrArg (fun f : G ⟶ G => f.hom a) (biprod.inl_desc (𝟙 G) (𝟙 G))
  have hd2 : d.hom (inr.hom b) = b :=
    congrArg (fun f : G ⟶ G => f.hom b) (biprod.inr_desc (𝟙 G) (𝟙 G))
  have hab : a * b = b * a := by
    have h := congrArg d.hom hxy
    simp only [x, y, map_mul, hd1, hd2] at h
    exact h
  exact absurd hab (by decide)

/-- The complex with the symmetric group `S₃` in degree `0` and the trivial group elsewhere.
See more: Lurie, Higher Algebra, Definition 1.2.3.1, pdf p. 54.
Catalogue: ht-def-chain-complex-3. -/
noncomputable abbrev permSingle : ChainComplex GrpCat.{0} ℤ :=
  (HomologicalComplex.single GrpCat.{0} (ComplexShape.down ℤ) 0).obj
    (GrpCat.of (Equiv.Perm (Fin 3)))

/-- Over `GrpCat`, `permSingle` satisfies `isStrictlyGE GrpCat 0` and `isStrictlyLE GrpCat 0`,
and its degree `0` is not a zero object, so the witness is not degenerate.
See more: Lurie, Higher Algebra, Definition 1.2.3.1, pdf p. 54.
Catalogue: ht-def-chain-complex-3. -/
theorem permSingle_isStrictlyGE_isStrictlyLE :
    ChainComplex.isStrictlyGE GrpCat.{0} 0 permSingle ∧
      ChainComplex.isStrictlyLE GrpCat.{0} 0 permSingle ∧ ¬ IsZero (permSingle.X 0) := by
  refine ⟨fun k hk => HomologicalComplex.isZero_single_obj_X _ _ _ _ hk.ne,
    fun k hk => HomologicalComplex.isZero_single_obj_X _ _ _ _ hk.ne', fun h => ?_⟩
  have hG : IsZero (GrpCat.of (Equiv.Perm (Fin 3))) :=
    h.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm
  have hs := GrpCat.isZero_iff_subsingleton.1 hG
  exact absurd (Subsingleton.elim (Equiv.swap (0 : Fin 3) 1) 1) (by decide)

/-- Over `GrpCat`, which is not additive, a complex satisfies `isStrictlyGE GrpCat 0` and
`isStrictlyLE GrpCat 0`: the
declarations admit an instance that the source's standing assumption excludes.
See more: Lurie, Higher Algebra, Definition 1.2.3.1, pdf p. 54.
Catalogue: ht-def-chain-complex-3. -/
theorem isStrictly_grp_not_additive :
    ¬ HasFiniteBiproducts GrpCat.{0} ∧ ChainComplex.isStrictlyGE GrpCat.{0} 0 permSingle ∧
      ChainComplex.isStrictlyLE GrpCat.{0} 0 permSingle :=
  ⟨grp_not_hasFiniteBiproducts, permSingle_isStrictlyGE_isStrictlyLE.1,
    permSingle_isStrictlyGE_isStrictlyLE.2.1⟩

end Groups

/-- The printed case back: the category of abelian groups has finite biproducts, a Mathlib instance
restated; it lies in the source's additive regime.
See more: Lurie, Higher Algebra, Definition 1.2.3.1, pdf p. 54.
Catalogue: ht-def-chain-complex-3. -/
theorem addCommGrp_hasFiniteBiproducts : HasFiniteBiproducts AddCommGrpCat.{0} :=
  inferInstance

end DoldKanBasicWidening
