import Canon.AlgebraicTopology.Spectrum.CellDiagram
import Canon.AlgebraicTopology.Spectrum.CellDiagram.Sanity
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

open CategoryTheory Limits

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.CellDiagram

/-- The field `𝔽₂` as a vector space over itself. -/
abbrev F2 : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

/-- The homotopy category `K(𝔽₂)` of cochain complexes of `𝔽₂`-vector spaces. -/
abbrev KF2 : Type 1 := HomotopyCategory (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ)

/-- `𝔽₂` placed in cochain degree `0`, as a complex. -/
abbrev sphereComplex : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F2

/-- The sphere `𝕊 = 𝔽₂[0]` of `K(𝔽₂)`. -/
abbrev sphere : KF2 := (HomotopyCategory.quotient _ _).obj sphereComplex

/-- Cochain homology `H^i` on `K(𝔽₂)`, as `𝔽₂`-vector spaces. -/
abbrev cohomologyF2 (i : ℤ) : KF2 ⥤ ModuleCat.{0} (ZMod 2) :=
  HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ) i

/-- Homology `H_k X = H^{-k}(X)` of `K(𝔽₂)`, as abelian groups. -/
abbrev homology (k : ℤ) : KF2 ⥤ AddCommGrpCat.{0} :=
  cohomologyF2 (-k) ⋙ forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat

/-- `H_k 𝕊` is the `(-k)`-th homology of the complex `𝔽₂[0]`. -/
def homologySphereIso (k : ℤ) :
    (cohomologyF2 (-k)).obj sphere ≅ sphereComplex.homology (-k) :=
  (HomotopyCategory.homologyFunctorFactors _ _ (-k)).app sphereComplex

/-- `H_0 𝕊 ≃ 𝔽₂`, `𝔽₂`-linearly. -/
def homologySphereZeroEquiv :
    (cohomologyF2 (-0)).obj sphere ≃ₗ[ZMod 2] ZMod 2 :=
  ((homologySphereIso 0).trans
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 F2)).toLinearEquiv

/-- `H_k 𝕊 = 0` for `k ≠ 0`. -/
theorem subsingleton_homology_sphere {k : ℤ} (hk : k ≠ 0) :
    Subsingleton ((homology k).obj sphere) :=
  ModuleCat.subsingleton_of_isZero <| (homologySphereIso k).isZero_iff.2 <|
    HomologicalComplex.isZero_single_obj_homology _ _ _ _ (neg_ne_zero.2 hk)

/-- The generator of `H_0 𝕊 = 𝔽₂`. -/
def generator : (homology 0).obj sphere := (homologySphereZeroEquiv.symm 1 :)

/-- The nodes of the one-cell diagram: a single node, in dimension `0`. -/
abbrev SphereNode (k : ℤ) : Type := PLift (k = 0)

/-- The class of the node: the generator of `H_0 𝕊`. -/
def sphereClass (k : ℤ) (x : SphereNode k) : (homology k).obj sphere :=
  x.down.symm ▸ generator

theorem sphere_basis (k : ℤ) :
    Function.Bijective fun c : SphereNode k → ZMod 2 => ∑ x, (c x).val • sphereClass k x := by
  by_cases hk : k = 0
  · subst hk
    have hf : (fun c : SphereNode 0 → ZMod 2 => ∑ x, (c x).val • sphereClass 0 x) =
        homologySphereZeroEquiv.symm ∘ fun c => c ⟨rfl⟩ := by
      funext c
      have : Unique (SphereNode 0) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
      rw [Fintype.sum_unique]
      change (c ⟨rfl⟩).val • homologySphereZeroEquiv.symm (1 : ZMod 2) =
        homologySphereZeroEquiv.symm (c ⟨rfl⟩)
      rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hf]
    exact homologySphereZeroEquiv.symm.bijective.comp
      ⟨fun c c' h => funext fun x => h, fun a => ⟨fun _ => a, rfl⟩⟩
  · have := subsingleton_homology_sphere hk
    have : IsEmpty (SphereNode k) := ⟨fun x => hk x.down⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨isEmptyElim, Subsingleton.elim _ _⟩⟩

/-- The cell diagram of the sphere `𝕊 = 𝔽₂[0]` in the stable category `K(𝔽₂) = D(𝔽₂)` of
`HF₂`-modules with `H_k = H^{-k}`: one node, in dimension `0`, whose class generates
`H_0(𝕊) = 𝔽₂`, and no edges (the sphere is a one-cell complex, `S⁰ = e⁰`).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Definition B.1 (pdf p. 112). -/
def sphereCellDiagram : StableHomotopy.CellDiagram homology sphere sphere where
  Node := SphereNode
  finite := Finite.of_equiv Unit
    { toFun := fun _ => ⟨0, ⟨rfl⟩⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨k, ⟨hk⟩⟩ => by subst hk; rfl }
  cls := sphereClass
  basis := sphere_basis
  edge := fun _ _ => False
  dim_lt := fun _ _ h => h.elim
  attachingMap := fun _ _ h => h.elim
  attachingMap_ne_zero := fun _ _ h => h.elim
  edgeCells := fun _ _ h => h.elim
  wedge := fun x y hxy _ => absurd hxy (by rw [x.2.down, y.2.down]; exact lt_irrefl 0)

/-- The cell diagram of the sphere has exactly one node, in dimension `0`. -/
theorem sphereCellDiagram_node_unique :
    ∀ x y : Σ k, sphereCellDiagram.Node k, x = y := by
  rintro ⟨k, ⟨hk⟩⟩ ⟨l, ⟨hl⟩⟩
  subst hk hl
  rfl

/-- A node set `N` and an `𝔽₂`-linear isomorphism `M ≃ (N → 𝔽₂)` give an `𝔽₂`-basis of
`M` in the sense of `CellDiagram.basis`, the class of `x` being the preimage of `δₓ`. -/
theorem basis_of_linearEquiv {M : ModuleCat.{0} (ZMod 2)} {N : Type} [Fintype N] [DecidableEq N]
    (E : M ≃ₗ[ZMod 2] (N → ZMod 2)) :
    Function.Bijective fun c : N → ZMod 2 => ∑ x, (c x).val • E.symm (Pi.single x 1) := by
  have hf : (fun c : N → ZMod 2 => ∑ x, (c x).val • E.symm (Pi.single x 1)) = E.symm := by
    funext c
    simp_rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val, ← map_smul, ← map_sum]
    congr 1
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  exact E.symm.bijective

/-- `H^i 𝕊 ≃ (PLift (i = 0) → 𝔽₂)`: `𝔽₂` in degree `0`, zero elsewhere. -/
def sphereCohomologyEquiv (i : ℤ) :
    (cohomologyF2 i).obj sphere ≃ₗ[ZMod 2] (PLift (i = 0) → ZMod 2) := by
  by_cases h : i = 0
  · subst h
    have : Unique (PLift ((0 : ℤ) = 0)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
    exact (((HomotopyCategory.homologyFunctorFactors _ _ 0).app sphereComplex) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 F2).toLinearEquiv.trans
        (LinearEquiv.funUnique (PLift ((0 : ℤ) = 0)) (ZMod 2) (ZMod 2)).symm
  · have : Subsingleton ((cohomologyF2 i).obj sphere) :=
      ModuleCat.subsingleton_of_isZero <|
        ((HomotopyCategory.homologyFunctorFactors _ _ i).app sphereComplex).isZero_iff.2 <|
          HomologicalComplex.isZero_single_obj_homology _ _ _ _ h
    have : IsEmpty (PLift (i = 0)) := ⟨fun x => h x.down⟩
    exact LinearEquiv.ofSubsingleton _ _

/-- `H^i(𝕊⟦n⟧) ≃ H^{n+i}(𝕊)` (Mathlib's shift sequence of homology on `K(𝔽₂)`). -/
def shiftCohomologyEquiv (n i : ℤ) :
    (cohomologyF2 i).obj (sphere⟦n⟧) ≃ₗ[ZMod 2] (cohomologyF2 (n + i)).obj sphere :=
  (((HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ) 0).shiftIso
    n i (n + i) rfl).app sphere).toLinearEquiv

/-- `PLift p ≃ PLift q` for equivalent propositions. -/
def pliftEquiv {p q : Prop} (h : p ↔ q) : PLift p ≃ PLift q :=
  ⟨fun x => ⟨h.1 x.down⟩, fun y => ⟨h.2 y.down⟩, fun _ => rfl, fun _ => rfl⟩

/-- `H_k(Sⁿ) = H^{-k}(𝕊⟦n⟧) ≃ (PLift (k = n) → 𝔽₂)`. -/
def shiftSphereEquiv (n k : ℤ) :
    (cohomologyF2 (-k)).obj (sphere⟦n⟧) ≃ₗ[ZMod 2] (PLift (k = n) → ZMod 2) :=
  (shiftCohomologyEquiv n (-k)).trans <| (sphereCohomologyEquiv (n + -k)).trans <|
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (pliftEquiv (by omega))

/-- The wedge `S⁰ ∨ S¹ = 𝕊⟦0⟧ ⊞ 𝕊⟦1⟧` of `K(𝔽₂)`. -/
abbrev wedge01 : KF2 := sphere⟦(0 : ℤ)⟧ ⊞ sphere⟦(1 : ℤ)⟧

/-- The nodes of the cell diagram of `S⁰ ∨ S¹`: one in dimension `0`, one in dimension `1`. -/
abbrev WedgeNode (k : ℤ) : Type := PLift (k = 0) ⊕ PLift (k = 1)

/-- `H_k(S⁰ ∨ S¹) ≃ (WedgeNode k → 𝔽₂)`: homology takes the biproduct to the product. -/
def wedgeHomologyEquiv (k : ℤ) :
    (cohomologyF2 (-k)).obj wedge01 ≃ₗ[ZMod 2] (WedgeNode k → ZMod 2) :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (cohomologyF2 (-k))
  (((cohomologyF2 (-k)).mapBiprod (sphere⟦(0 : ℤ)⟧) (sphere⟦(1 : ℤ)⟧)) ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans <|
    ((shiftSphereEquiv 0 k).prodCongr (shiftSphereEquiv 1 k)).trans <|
      (LinearEquiv.sumArrowLequivProdArrow _ _ (ZMod 2) (ZMod 2)).symm

/-- The class of a node of `S⁰ ∨ S¹`: the generator of the summand `H_k(Sᵏ) = 𝔽₂`. -/
def wedgeClass (k : ℤ) (x : WedgeNode k) : (homology k).obj wedge01 :=
  (wedgeHomologyEquiv k).symm (Pi.single x 1)

/-- The components of `H_k(S⁰ ∨ S¹) ≃ (WedgeNode k → 𝔽₂)` are read off the two projections. -/
theorem wedgeHomologyEquiv_apply (k : ℤ) (w : (cohomologyF2 (-k)).obj wedge01) :
    wedgeHomologyEquiv k w = Sum.elim (shiftSphereEquiv 0 k ((cohomologyF2 (-k)).map biprod.fst w))
      (shiftSphereEquiv 1 k ((cohomologyF2 (-k)).map biprod.snd w)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (cohomologyF2 (-k))
  have h1 : ((cohomologyF2 (-k)).mapBiprod (sphere⟦(0 : ℤ)⟧) (sphere⟦(1 : ℤ)⟧) ≪≫
      ModuleCat.biprodIsoProd _ _).hom ≫ ModuleCat.ofHom (LinearMap.fst _ _ _) =
      (cohomologyF2 (-k)).map biprod.fst := by
    rw [Iso.trans_hom, Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_fst,
      Iso.hom_inv_id_assoc, Functor.mapBiprod_hom, biprod.lift_fst]
  have h2 : ((cohomologyF2 (-k)).mapBiprod (sphere⟦(0 : ℤ)⟧) (sphere⟦(1 : ℤ)⟧) ≪≫
      ModuleCat.biprodIsoProd _ _).hom ≫ ModuleCat.ofHom (LinearMap.snd _ _ _) =
      (cohomologyF2 (-k)).map biprod.snd := by
    rw [Iso.trans_hom, Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_snd,
      Iso.hom_inv_id_assoc, Functor.mapBiprod_hom, biprod.lift_snd]
  funext z
  rcases z with z | z
  · exact congrArg (fun v => shiftSphereEquiv 0 k v z) (congrArg (fun f => f.hom w) h1)
  · exact congrArg (fun v => shiftSphereEquiv 1 k v z) (congrArg (fun f => f.hom w) h2)

/-- The bottom cell of `S⁰ ∨ S¹`: the class of `S⁰`, pushed in along `inl`, is the node class. -/
theorem map_inl_wedge :
    (cohomologyF2 (-0)).map (biprod.inl : sphere⟦(0 : ℤ)⟧ ⟶ wedge01)
      ((shiftSphereEquiv 0 0).symm fun _ => 1) = wedgeClass 0 (.inl ⟨rfl⟩) := by
  apply (wedgeHomologyEquiv 0).injective
  rw [wedgeHomologyEquiv_apply, wedgeClass, LinearEquiv.apply_symm_apply]
  funext z
  rcases z with ⟨hz⟩ | ⟨hz⟩
  · simp only [Sum.elim_inl, ← ModuleCat.comp_apply, ← Functor.map_comp, biprod.inl_fst,
      CategoryTheory.Functor.map_id, ModuleCat.id_apply, LinearEquiv.apply_symm_apply]
    rfl
  · exact absurd hz.down (by decide)

/-- The node classes of `S⁰ ∨ S¹` are nonzero. -/
theorem wedgeClass_ne_zero (k : ℤ) (x : WedgeNode k) : wedgeClass k x ≠ 0 := by
  rw [wedgeClass, ne_eq, LinearEquiv.map_eq_zero_iff]
  exact Pi.single_ne_zero_iff.2 one_ne_zero

/-- The top cell of `S⁰ ∨ S¹`: the node class in degree `1` is detected by `snd`. -/
theorem map_snd_wedge_ne_zero :
    (cohomologyF2 (-1)).map (biprod.snd : wedge01 ⟶ sphere⟦(1 : ℤ)⟧)
      (wedgeClass 1 (.inr ⟨rfl⟩)) ≠ 0 := by
  intro h0
  have h := congrFun (wedgeHomologyEquiv_apply 1 (wedgeClass 1 (.inr ⟨rfl⟩))) (.inr ⟨rfl⟩)
  rw [wedgeClass, LinearEquiv.apply_symm_apply] at h
  rw [wedgeClass] at h0
  simp only [Pi.single_eq_same, Sum.elim_inr] at h
  rw [h0, map_zero] at h
  exact one_ne_zero h

/-- The cell diagram of the wedge `S⁰ ∨ S¹ = 𝕊⟦0⟧ ⊞ 𝕊⟦1⟧` in the stable category
`K(𝔽₂) = D(𝔽₂)` of `HF₂`-modules with `H_k = H^{-k}`: two nodes, in dimensions `0` and `1`, whose
classes generate `H_0 = 𝔽₂` and `H_1 = 𝔽₂`; no edge (the attaching map of the wedge is null), and
the two nodes, not joined by a chain of edges, span the `H`-subquotient `S⁰ ∨ S¹` (the whole),
with bottom cell `inl` and top cell `snd`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Definition B.1 (pdf p. 112). -/
def wedgeCellDiagram : StableHomotopy.CellDiagram homology sphere wedge01 where
  Node := WedgeNode
  finite := Finite.of_equiv Bool
    { toFun := fun b => if b then ⟨1, .inr ⟨rfl⟩⟩ else ⟨0, .inl ⟨rfl⟩⟩
      invFun := fun x => x.2.isRight
      left_inv := fun b => by cases b <;> rfl
      right_inv := by
        rintro ⟨k, hk | hk⟩ <;> obtain ⟨hk⟩ := hk <;> subst hk <;> rfl }
  cls := wedgeClass
  basis := fun k => basis_of_linearEquiv (wedgeHomologyEquiv k)
  edge := fun _ _ => False
  dim_lt := fun _ _ h => h.elim
  attachingMap := fun _ _ h => h.elim
  attachingMap_ne_zero := fun _ _ h => h.elim
  edgeCells := fun _ _ h => h.elim
  wedge := by
    rintro ⟨k, hk | hk⟩ ⟨l, hl | hl⟩ hkl - <;> obtain ⟨hk⟩ := hk <;> obtain ⟨hl⟩ := hl <;>
      subst hk hl
    · exact absurd hkl (lt_irrefl _)
    · refine Or.inr ⟨wedge01, 𝟙 _, 𝟙 _, fun k x y hxy => ?_, fun k w => ⟨w, ?_⟩,
        ⟨wedgeClass 0 (.inl ⟨rfl⟩), (shiftSphereEquiv 0 0).symm fun _ => 1, ?_, ?_, ?_⟩,
        wedgeClass 1 (.inr ⟨rfl⟩), ?_, ?_⟩
      · rwa [CategoryTheory.Functor.map_id] at hxy
      · rw [CategoryTheory.Functor.map_id]; rfl
      · rw [CategoryTheory.Functor.map_id]; rfl
      · rw [CategoryTheory.Functor.map_id]; exact map_inl_wedge.symm
      · exact map_inl_wedge.trans_ne (wedgeClass_ne_zero _ _)
      · rw [CategoryTheory.Functor.map_id]; rfl
      · rw [CategoryTheory.Functor.map_id]; exact map_snd_wedge_ne_zero
    · exact absurd hkl (by decide)
    · exact absurd hkl (lt_irrefl _)

section Moore

open Pretriangulated MonoidalCategory

/-- The homotopy category `K(ℤ)` of cochain complexes of abelian groups. -/
abbrev KZ : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- `𝔽₂` as an abelian group. -/
abbrev F2Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- Reduction mod 2 of abelian groups, `M ↦ 𝔽₂ ⊗ M`. -/
abbrev reduce : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorLeft F2Z

/-- Reduction mod 2 on `K(ℤ)`, `X ↦ 𝔽₂ ⊗ X` (a triangulated functor). -/
abbrev reduceK : KZ ⥤ KZ := reduce.mapHomotopyCategory (ComplexShape.up ℤ)

/-- Mod 2 cochain homology `H^i(𝔽₂ ⊗ X)` on `K(ℤ)`. -/
abbrev modTwoCoh (i : ℤ) : KZ ⥤ ModuleCat.{0} ℤ :=
  reduceK ⋙ HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) i

/-- Mod 2 homology `H_k(X; 𝔽₂) = H^{-k}(𝔽₂ ⊗ X)` on `K(ℤ)`, as abelian groups. -/
abbrev modTwo (k : ℤ) : KZ ⥤ AddCommGrpCat.{0} := modTwoCoh (-k) ⋙ forget₂ _ AddCommGrpCat

/-- `ℤ` placed in cochain degree `0`. -/
abbrev sphereZComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (𝟙_ (ModuleCat.{0} ℤ))

/-- The sphere `𝕊 = ℤ[0]` of `K(ℤ)`. -/
abbrev sphereZ : KZ := (HomotopyCategory.quotient _ _).obj sphereZComplex

/-- `2 = 0` on `𝔽₂ ⊗ M`. -/
theorem two_nsmul_id_reduce (M : ModuleCat.{0} ℤ) : (2 : ℕ) • 𝟙 (reduce.obj M) = 0 := by
  have h : 𝟙 F2Z + 𝟙 F2Z = 0 := by
    ext x
    change x + x = 0
    fin_cases x <;> rfl
  change (2 : ℕ) • 𝟙 (F2Z ⊗ M) = 0
  rw [two_nsmul, ← id_whiskerRight, ← MonoidalPreadditive.add_whiskerRight, h,
    MonoidalPreadditive.zero_whiskerRight]

/-- `2 = 0` on `𝔽₂ ⊗ X` in `K(ℤ)`. -/
theorem two_nsmul_id_reduceK (X : KZ) : (2 : ℕ) • 𝟙 (reduceK.obj X) = 0 := by
  obtain ⟨K⟩ := X
  change (2 : ℕ) • 𝟙 (reduceK.obj ((HomotopyCategory.quotient _ _).obj K)) = 0
  let e : reduceK.obj ((HomotopyCategory.quotient _ _).obj K) ≅ (HomotopyCategory.quotient _ _).obj
      ((reduce.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    (reduce.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K
  have hK : (2 : ℕ) • 𝟙 ((reduce.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    rw [HomologicalComplex.nsmul_f_apply, HomologicalComplex.zero_f]
    exact two_nsmul_id_reduce (K.X i)
  have : (2 : ℕ) • 𝟙 ((HomotopyCategory.quotient _ _).obj
      ((reduce.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hK, Functor.map_zero]
  calc (2 : ℕ) • 𝟙 _ = e.hom ≫ ((2 : ℕ) • 𝟙 _) ≫ e.inv := by
        simp
    _ = 0 := by rw [this]; simp

/-- Mod 2 homology kills twice any map. -/
theorem modTwoCoh_map_two_nsmul (i : ℤ) {X Y : KZ} (f : X ⟶ Y) :
    (modTwoCoh i).map ((2 : ℕ) • f) = 0 := by
  have h : (2 : ℕ) • 𝟙 ((modTwoCoh i).obj Y) = 0 := by
    change (2 : ℕ) • 𝟙 ((HomotopyCategory.homologyFunctor _ _ i).obj (reduceK.obj Y)) = 0
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, two_nsmul_id_reduceK,
      Functor.map_zero]
  rw [Functor.map_nsmul, ← Category.comp_id ((modTwoCoh i).map f), ← Preadditive.comp_nsmul, h,
    comp_zero]

/-- `H^i(𝔽₂ ⊗ X⟦n⟧) ≅ H^{n+i}(𝔽₂ ⊗ X)`. -/
def modTwoCohShiftIso (X : KZ) (n i : ℤ) :
    (modTwoCoh i).obj (X⟦n⟧) ≅ (modTwoCoh (n + i)).obj X :=
  (HomotopyCategory.homologyFunctor _ _ i).mapIso ((reduceK.commShiftIso n).app X) ≪≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).shiftIso
      n i (n + i) rfl).app (reduceK.obj X)

/-- `𝔽₂ ⊗ 𝕊` is the complex `𝔽₂ ⊗ ℤ` in degree `0`. -/
def reduceSphereIso : reduceK.obj sphereZ ≅ (HomotopyCategory.quotient _ _).obj
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (reduce.obj (𝟙_ (ModuleCat.{0} ℤ)))) :=
  (reduce.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app sphereZComplex ≪≫
    (HomotopyCategory.quotient _ _).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex reduce (ComplexShape.up ℤ) 0).app _)

/-- `H^0(𝔽₂ ⊗ 𝕊) ≅ 𝔽₂`. -/
def modTwoCohSphereIso : (modTwoCoh 0).obj sphereZ ≅ F2Z :=
  (HomotopyCategory.homologyFunctor _ _ 0).mapIso reduceSphereIso ≪≫
    (HomotopyCategory.homologyFunctorFactors _ _ 0).app _ ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _ ≪≫ ρ_ F2Z

/-- `H^i(𝔽₂ ⊗ 𝕊) = 0` for `i ≠ 0`. -/
theorem isZero_modTwoCoh_sphere {i : ℤ} (hi : i ≠ 0) : IsZero ((modTwoCoh i).obj sphereZ) :=
  ((HomotopyCategory.homologyFunctor _ _ i).mapIso reduceSphereIso ≪≫
    (HomotopyCategory.homologyFunctorFactors _ _ i).app _).isZero_iff.2 <|
      HomologicalComplex.isZero_single_obj_homology _ _ _ _ hi

/-- `H^i(𝔽₂ ⊗ Sⁿ) ≅ 𝔽₂` when `n + i = 0`. -/
def modTwoCohShiftSphereIso {n i : ℤ} (h : n + i = 0) : (modTwoCoh i).obj (sphereZ⟦n⟧) ≅ F2Z :=
  modTwoCohShiftIso sphereZ n i ≪≫ eqToIso (by rw [h]) ≪≫ modTwoCohSphereIso

/-- `H^i(𝔽₂ ⊗ Sⁿ) = 0` when `n + i ≠ 0`. -/
theorem isZero_modTwoCoh_shiftSphere {n i : ℤ} (h : n + i ≠ 0) :
    IsZero ((modTwoCoh i).obj (sphereZ⟦n⟧)) :=
  (modTwoCohShiftIso sphereZ n i).isZero_iff.2 (isZero_modTwoCoh_sphere h)

/-- Every element of a zero module is `0`. -/
theorem eq_zero_of_isZero {M : ModuleCat.{0} ℤ} (h : IsZero M) (x : M) : x = 0 :=
  (ModuleCat.subsingleton_of_isZero h).elim _ _

/-- The attaching map `2 : S⁰ → S⁰` of the Moore object, on `𝕊⟦n⟧ ≅ 𝕊` for `n = 0`. -/
def twoMap (n : ℤ) (hn : n = 0) : sphereZ⟦n⟧ ⟶ sphereZ :=
  (2 : ℕ) • ((shiftFunctorZero' KZ n hn).app sphereZ).hom

/-- The attaching map `2 ∈ π₀ 𝕊` is not null (it is detected by `H^0(-; ℤ)`). -/
theorem twoMap_ne_zero (n : ℤ) (hn : n = 0) : twoMap n hn ≠ 0 := by
  intro h0
  let e := (shiftFunctorZero' KZ n hn).app sphereZ
  have h2 : (2 : ℕ) • 𝟙 sphereZ = 0 := by
    calc (2 : ℕ) • 𝟙 sphereZ = e.inv ≫ twoMap n hn := by simp [twoMap, e]
      _ = 0 := by rw [h0, comp_zero]
  let E : (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj sphereZ ≅
      𝟙_ (ModuleCat.{0} ℤ) :=
    (HomotopyCategory.homologyFunctorFactors _ _ 0).app _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _
  have h3 : (2 : ℕ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) = 0 := by
    calc (2 : ℕ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) =
        E.inv ≫ (HomotopyCategory.homologyFunctor _ _ 0).map ((2 : ℕ) • 𝟙 sphereZ) ≫ E.hom := by
          simp
      _ = 0 := by rw [h2]; simp
  have h4 := congrArg (fun f => f.hom (1 : ℤ)) h3
  simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h4
  exact absurd (show (2 : ℤ) • (1 : ℤ) = 0 from h4) (by decide)

/-- The Moore object `𝕊/2`: a cofibre of `2 : S⁰ → S⁰`. -/
def moore : KZ :=
  (distinguished_cocone_triangle ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧')).choose

/-- The bottom cell `S⁰ → 𝕊/2`. -/
def mooreIn : sphereZ⟦(0 : ℤ)⟧ ⟶ moore :=
  (distinguished_cocone_triangle ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧')).choose_spec
    |>.choose

/-- The top cell `𝕊/2 → S¹`. -/
def mooreOut : moore ⟶ (sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧⟦(1 : ℤ)⟧ :=
  (distinguished_cocone_triangle ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧')).choose_spec
    |>.choose_spec.choose

/-- `S⁰ →2 S⁰ → 𝕊/2 → S¹` is distinguished. -/
theorem moore_distinguished :
    Triangle.mk ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧') mooreIn mooreOut ∈
      distTriang KZ :=
  (distinguished_cocone_triangle ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧')).choose_spec
    |>.choose_spec.choose_spec

/-- The map `Σ⁰2 : S⁰ → S⁰` whose cofibre is the Moore object. -/
abbrev mooreTwo : (sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧ ⟶ sphereZ⟦(0 : ℤ)⟧ :=
  (twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧'

/-- `2 : S⁰ → S⁰` is zero in mod 2 homology. -/
theorem modTwoCoh_map_mooreTwo (i : ℤ) : (modTwoCoh i).map mooreTwo = 0 := by
  rw [mooreTwo, twoMap, Functor.map_nsmul]
  exact modTwoCoh_map_two_nsmul i _

/-- `-Σ2 : S¹ → S¹` is zero in mod 2 homology. -/
theorem modTwoCoh_map_neg_shift_mooreTwo (i : ℤ) :
    (modTwoCoh i).map (-(mooreTwo⟦(1 : ℤ)⟧')) = 0 := by
  rw [mooreTwo, twoMap, Functor.map_nsmul, Functor.map_nsmul, ← smul_neg]
  exact modTwoCoh_map_two_nsmul i _

/-- Exactness of `H(S⁰) → H(S⁰) → H(𝕊/2)` in mod 2 homology. -/
theorem moore_exact₂ (i : ℤ) (b : (modTwoCoh i).obj (sphereZ⟦(0 : ℤ)⟧))
    (hb : (modTwoCoh i).map mooreIn b = 0) : ∃ a, (modTwoCoh i).map mooreTwo a = b :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((modTwoCoh i).map_distinguished_exact _ moore_distinguished) b hb

/-- Exactness of `H(S⁰) → H(𝕊/2) → H(S¹)` in mod 2 homology. -/
theorem moore_exact₃ (i : ℤ) (c : (modTwoCoh i).obj moore)
    (hc : (modTwoCoh i).map mooreOut c = 0) : ∃ b, (modTwoCoh i).map mooreIn b = c :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((modTwoCoh i).map_distinguished_exact _ (rot_of_distTriang _ moore_distinguished)) c hc

/-- Exactness of `H(𝕊/2) → H(S¹) → H(S¹)` in mod 2 homology. -/
theorem moore_exact₄ (i : ℤ) (a : (modTwoCoh i).obj ((sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧⟦(1 : ℤ)⟧))
    (ha : (modTwoCoh i).map (-(mooreTwo⟦(1 : ℤ)⟧')) a = 0) :
    ∃ c, (modTwoCoh i).map mooreOut c = a :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((modTwoCoh i).map_distinguished_exact _
      (rot_of_distTriang _ (rot_of_distTriang _ moore_distinguished))) a ha

/-- `H^i(𝔽₂ ⊗ S¹) = 0` for `i ≠ -1` (the top cell). -/
theorem isZero_modTwoCoh_top {i : ℤ} (hi : i ≠ -1) :
    IsZero ((modTwoCoh i).obj ((sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧⟦(1 : ℤ)⟧)) :=
  (modTwoCohShiftIso _ 1 i ≪≫ modTwoCohShiftIso _ 0 (1 + i)).isZero_iff.2
    (isZero_modTwoCoh_shiftSphere (by omega))

/-- `H^{-1}(𝔽₂ ⊗ S¹) ≅ 𝔽₂`. -/
def modTwoCohTopIso {i : ℤ} (hi : i = -1) :
    (modTwoCoh i).obj ((sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧⟦(1 : ℤ)⟧) ≅ F2Z :=
  modTwoCohShiftIso _ 1 i ≪≫ modTwoCohShiftIso _ 0 (1 + i) ≪≫
    modTwoCohShiftSphereIso (by omega)

/-- The bottom cell `S⁰ → 𝕊/2` is an isomorphism on `H_0(-; 𝔽₂)` (as `2 = 0` mod 2). -/
theorem mooreIn_bijective {i : ℤ} (hi : i = 0) :
    Function.Bijective ((modTwoCoh i).map mooreIn) := by
  refine ⟨(injective_iff_map_eq_zero ((modTwoCoh i).map mooreIn).hom).2 fun b hb => ?_,
    fun c => moore_exact₃ i c (eq_zero_of_isZero (isZero_modTwoCoh_top (i := i) (by omega)) _)⟩
  obtain ⟨a, rfl⟩ := moore_exact₂ i b hb
  rw [modTwoCoh_map_mooreTwo]
  rfl

/-- The top cell `𝕊/2 → S¹` is an isomorphism on `H_1(-; 𝔽₂)` (as `2 = 0` mod 2). -/
theorem mooreOut_bijective {i : ℤ} (hi : i = -1) :
    Function.Bijective ((modTwoCoh i).map mooreOut) := by
  refine ⟨(injective_iff_map_eq_zero ((modTwoCoh i).map mooreOut).hom).2 fun c hc => ?_,
    fun a => moore_exact₄ i a (by rw [modTwoCoh_map_neg_shift_mooreTwo]; rfl)⟩
  obtain ⟨b, rfl⟩ := moore_exact₃ i c hc
  rw [eq_zero_of_isZero (isZero_modTwoCoh_shiftSphere (n := 0) (i := i) (by omega)) b, map_zero]

/-- `H_k(𝕊/2; 𝔽₂) = 0` for `k ≠ 0, 1`. -/
theorem subsingleton_modTwoCoh_moore {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ -1) :
    Subsingleton ((modTwoCoh i).obj moore) := by
  refine ⟨fun c c' => ?_⟩
  have key : ∀ c : (modTwoCoh i).obj moore, c = 0 := fun c => by
    obtain ⟨b, rfl⟩ := moore_exact₃ i c
      (eq_zero_of_isZero (isZero_modTwoCoh_top h1) _)
    rw [eq_zero_of_isZero (isZero_modTwoCoh_shiftSphere (n := 0) (i := i) (by omega)) b, map_zero]
  rw [key c, key c']

/-- `H^0(𝔽₂ ⊗ 𝕊/2) ≃ 𝔽₂` (through the bottom cell) and `H^{-1}(𝔽₂ ⊗ 𝕊/2) ≃ 𝔽₂` (through the
top cell). -/
theorem moore_addEquiv {i : ℤ} (hi : i = 0 ∨ i = -1) :
    Nonempty (ZMod 2 ≃+ (modTwoCoh i).obj moore) := by
  rcases hi with hi | hi
  · exact ⟨((AddEquiv.refl (ZMod 2)).trans
      (modTwoCohShiftSphereIso (n := 0) (i := i) (by omega)).symm.toLinearEquiv.toAddEquiv).trans
      (AddEquiv.ofBijective ((modTwoCoh i).map mooreIn).hom.toAddMonoidHom
        (mooreIn_bijective hi))⟩
  · exact ⟨((AddEquiv.refl (ZMod 2)).trans
      (modTwoCohTopIso hi).symm.toLinearEquiv.toAddEquiv).trans
      (AddEquiv.ofBijective ((modTwoCoh i).map mooreOut).hom.toAddMonoidHom
        (mooreOut_bijective hi)).symm⟩

/-- On a one-element node set, the image of `1` under `𝔽₂ ≃ M` is an `𝔽₂`-basis of `M`
in the sense of `CellDiagram.basis`. -/
theorem basis_of_subsingleton {N : Type} [Fintype N] [Subsingleton N] {M : Type}
    [AddCommGroup M] (x₀ : N) (e : ZMod 2 ≃+ M) :
    Function.Bijective fun c : N → ZMod 2 => ∑ x, (c x).val • e 1 := by
  have : Unique N := uniqueOfSubsingleton x₀
  have hf : (fun c : N → ZMod 2 => ∑ x, (c x).val • e 1) = e ∘ fun c => c default := by
    funext c
    rw [Fintype.sum_unique, Function.comp_apply, ← map_nsmul, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val]
  rw [hf]
  exact e.bijective.comp (Equiv.funUnique N (ZMod 2)).bijective

/-- The nodes of the cell diagram of `𝕊/2`: one in dimension `0`, one in dimension `1`. -/
abbrev MooreNode (k : ℤ) : Type := PLift (k = 0 ∨ k = 1)

/-- The class of a node of `𝕊/2`: the nonzero class of `H_k(𝕊/2; 𝔽₂) = 𝔽₂`, `k = 0, 1`. -/
def mooreClass (k : ℤ) (x : MooreNode k) : (modTwo k).obj moore :=
  (Classical.choice (moore_addEquiv (i := -k) (by have := x.down; omega))) 1

/-- The node classes of `𝕊/2` are nonzero. -/
theorem mooreClass_ne_zero (k : ℤ) (x : MooreNode k) : mooreClass k x ≠ 0 :=
  AddEquivClass.map_ne_zero_iff.2 one_ne_zero

/-- The node classes of `𝕊/2` form an `𝔽₂`-basis of `H_k(𝕊/2; 𝔽₂)` in every degree. -/
theorem moore_basis (k : ℤ) :
    Function.Bijective fun c : MooreNode k → ZMod 2 => ∑ x, (c x).val • mooreClass k x := by
  by_cases hk : k = 0 ∨ k = 1
  · exact basis_of_subsingleton (M := (modTwoCoh (-k)).obj moore) ⟨hk⟩
      (Classical.choice (moore_addEquiv (i := -k) (by omega)))
  · have : Subsingleton ((modTwo k).obj moore) :=
      subsingleton_modTwoCoh_moore (by omega) (by omega)
    have : IsEmpty (MooreNode k) := ⟨fun x => hk x.down⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨isEmptyElim, Subsingleton.elim _ _⟩⟩

/-- The edge `0 — 1` of `𝕊/2` is the two-cell subquotient `𝕊/2` itself: its bottom cell carries
the node of dimension `0`, its top cell the node of dimension `1`. -/
theorem moore_isTwoCellSubquotient (x : MooreNode 0) (y : MooreNode 1) :
    StableHomotopy.IsTwoCellSubquotient modTwo sphereZ mooreIn mooreOut (mooreClass 0 x)
      (mooreClass 1 y) := by
  obtain ⟨u, hu⟩ := (mooreIn_bijective (i := -0) (by omega)).2 (mooreClass 0 x)
  refine Or.inl ⟨moore, 𝟙 _, 𝟙 _, fun k w => ⟨w, ?_⟩, fun k w w' h => ?_, ⟨u, ?_, ?_⟩,
    mooreClass 1 y, ?_, ?_⟩
  · rw [CategoryTheory.Functor.map_id]; rfl
  · rwa [CategoryTheory.Functor.map_id] at h
  · exact hu.trans_ne (mooreClass_ne_zero 0 x)
  · rw [CategoryTheory.Functor.map_id]; exact hu
  · intro h
    refine mooreClass_ne_zero 1 y ((mooreOut_bijective (i := -1) rfl).1 ?_)
    exact h.trans (map_zero _).symm
  · rfl

/-- The cell diagram of the mod 2 Moore spectrum `𝕊/2 = S⁰ ∪₂ e¹`, the cofibre of
`2 : S⁰ → S⁰`, in the stable category `K(ℤ)` of `HZ`-modules with `𝕊 = ℤ[0]` and mod 2 homology
`H_k(X; 𝔽₂) = H^{-k}(𝔽₂ ⊗ X)`: two nodes, in dimensions `0` and `1`, whose classes are the
generators of `H_0 = 𝔽₂` and `H_1 = 𝔽₂`, joined by one edge labelled by the attaching map
`2 ∈ π₀ 𝕊` (nonzero: it is detected by `H^0(-; ℤ)`), whose subquotient is `𝕊/2` itself.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Definition B.1 (pdf p. 112). -/
def mooreCellDiagram : StableHomotopy.CellDiagram modTwo sphereZ moore where
  Node := MooreNode
  finite := Finite.of_surjective
    (fun b : Bool => if b then (⟨1, ⟨Or.inr rfl⟩⟩ : Σ k, MooreNode k) else ⟨0, ⟨Or.inl rfl⟩⟩)
    (by rintro ⟨k, ⟨hk | hk⟩⟩ <;> subst hk
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩)
  cls := mooreClass
  basis := moore_basis
  edge x y := x.1 = 0 ∧ y.1 = 1
  dim_lt x y h := by rw [h.1, h.2]; exact one_pos
  attachingMap x y h := twoMap (y.1 - x.1 - 1) (by rw [h.1, h.2]; rfl)
  attachingMap_ne_zero x y h := twoMap_ne_zero _ _
  edgeCells := by
    rintro ⟨k, x⟩ ⟨l, y⟩ ⟨hk, hl⟩
    dsimp only at hk hl
    subst hk hl
    exact ⟨moore, mooreIn, mooreOut, moore_distinguished, moore_isTwoCellSubquotient x y⟩
  wedge := by
    rintro ⟨k, ⟨hk⟩⟩ ⟨l, ⟨hl⟩⟩ hkl hne
    dsimp only at hkl
    exact (hne (Relation.TransGen.single (show k = 0 ∧ l = 1 by omega))).elim

end Moore

end HT.Witnesses.AlgebraicTopology.Spectrum.CellDiagram
