/-
The composite of two homotopy equivalences of degree zero between brackets.
-/
import Canon.Lemmas.BarNatan.CubeEntries
import Canon.Lemmas.BarNatan.KhSimple

/-!
# Composites of homotopy equivalences of degree zero

A homotopy equivalence of degree `0` between two brackets is given by its entries, which vanish
between states of different homological degrees.  So the composite of two of them has as entries
the products of the matrices of entries (`BarNatan.LocalEquiv.comp`), and its chain map is the
composite of their chain maps (`BarNatan.LocalEquiv.bracketHom_comp_entry`).
-/

open CategoryTheory

namespace BarNatan

variable {s : List Bool} {X Y Z : OrientedTangleDiagram s}

/-- The composite chain map between the formal complexes of the cubes has the entries of the
product of the matrices of entries, the first of which vanishes between different homological
degrees. -/
theorem cubeComplexHom_comp_f (hX : IsCommCube X.cubeFreeMap) (hY : IsCommCube Y.cubeFreeMap)
    (hZ : IsCommCube Z.cubeFreeMap) (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (so'' : LinearOrder Z.State) (φ : LocalEquiv X Y) (ψ : LocalEquiv Y Z) (j : ℤ) :
    (cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
        (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative inferInstance
        so' Y.numNegative φ.entry φ.comm ≫
      cubeComplexHom (hY.map_functor (Cob3l.quotient s.length))
        (hZ.map_functor (Cob3l.quotient s.length)) inferInstance so' Y.numNegative inferInstance
        so'' Z.numNegative ψ.entry ψ.comm).f j =
      cubeMatrix (fun a c => ∑ b, φ.entry a b ≫ ψ.entry b c) so X.numNegative j so''
        Z.numNegative j :=
  (cubeMatrix_comp φ.entry ψ.entry so X.numNegative j so' Y.numNegative j so''
    Z.numNegative j).trans (cubeMatrix_congr fun a ha c _ =>
      Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by
        rw [φ.support a b fun e => hb ?_, Limits.zero_comp]
        rw [mem_cubeLayer_iff] at ha ⊢
        omega)

/-- The product of the matrices of entries of two homotopy equivalences of degree `0` commutes
with the differentials. -/
theorem LocalEquiv.isChainMap_comp (φ : LocalEquiv X Y) (ψ : LocalEquiv Y Z) :
    IsChainMap X Z fun a c => ∑ b, φ.entry a b ≫ ψ.entry b c := by
  intro j a ha c hc
  exact comm_of_cubeMatrix_eq _ _
    (cubeComplexHom_comp_f (TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _)
      (TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _)
      (TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _)
      (LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective)
      (LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective)
      (LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective) φ ψ) j ha hc

/-- The chain maps of two homotopy equivalences of degree `0` compose to the chain map of the
product of their matrices of entries. -/
theorem LocalEquiv.bracketHom_comp_entry (φ : LocalEquiv X Y) (ψ : LocalEquiv Y Z)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State) (so'' : LinearOrder Z.State) :
    bracketHom X Y so so' φ.entry ≫ bracketHom Y Z so' so'' ψ.entry =
      bracketHom X Z so so'' fun a c => ∑ b, φ.entry a b ≫ ψ.entry b c := by
  have hX := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable X.toTangleDiagram
  have hY := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable Y.toTangleDiagram
  have hZ := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable Z.toTangleDiagram
  unfold bracketHom
  rw [dif_pos ⟨hX, hY, φ.comm⟩, dif_pos ⟨hY, hZ, ψ.comm⟩,
    dif_pos ⟨hX, hZ, φ.isChainMap_comp ψ⟩]
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  refine ObjectProperty.hom_ext _ ?_
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  ext j : 1
  exact cubeComplexHom_comp_f hX hY hZ so so' so'' φ ψ j

/-- **The composite of two homotopy equivalences of degree `0`.**  Its entries are the products
of the matrices of entries of the two. -/
noncomputable def LocalEquiv.comp (φ : LocalEquiv X Y) (ψ : LocalEquiv Y Z) : LocalEquiv X Z where
  entry a c := ∑ b, φ.entry a b ≫ ψ.entry b c
  comm := φ.isChainMap_comp ψ
  degree a c := sum_mem fun b _ => by
    have h := Cob3l.comp_mem_homogeneous (φ.degree a b) (ψ.degree b c)
    rwa [sub_add_sub_cancel] at h
  support a c h := Finset.sum_eq_zero fun b _ => by
    by_cases h' : (cubeHeight a : ℤ) - X.numNegative = cubeHeight b - Y.numNegative
    · rw [ψ.support b c (h' ▸ h), Limits.comp_zero]
    · rw [φ.support a b h', Limits.zero_comp]
  isEquiv so so'' := by
    let so' : LinearOrder Y.State :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    refine (isIso_quotient_map_bracketMap_iff so so'' (φ.isChainMap_comp ψ)).2 ?_
    rw [← φ.bracketHom_comp_entry ψ so so' so'', Functor.map_comp]
    have := φ.isIso_bracketHom so so'
    have := ψ.isIso_bracketHom so' so''
    infer_instance

end BarNatan
