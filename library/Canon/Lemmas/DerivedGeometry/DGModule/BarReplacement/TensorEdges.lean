import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorLift
import Canon.Lemmas.DerivedGeometry.DG.TupleTensorEdges
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.BaseChange

/-!
# Replacements of maps that are universal up to quasi-isomorphism

Over a connective algebra, let a map of tuples of semifree modules over the identity induce, over
each position, a quasi-isomorphism out of the tensor product of the modules over it.  Then the
semifree tuples replacing it give a coCartesian edge of the family of modules.

## Main results

* `DerivedGeometry.ModuleTuple.isCoCartesianEdge_toSemifreeTuples_map_of_tensor`
-/

noncomputable section

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleTuple

variable {k : Type u} [Field k] [CharZero k] {A : CommDGAlgCat.{u} k} {p m : ℕ}
  {M : Fin p → SemifreeModule A.obj} {N : Fin m → SemifreeModule A.obj}

/-- **The replacement of a map that is universal up to quasi-isomorphism** gives a coCartesian
edge of the family of modules. -/
theorem isCoCartesianEdge_toSemifreeTuples_map_of_tensor
    (T : (⟨A, FinPtd.of p, fun a => (M a).toDGModule⟩ : ModuleTuple.{u} k) ⟶
      ⟨A, FinPtd.of m, fun a => (N a).toDGModule⟩)
    (hA : ∀ d < 0, ∀ a ∈ A.obj.deg d, a = 0) (hT : T.algHom = 𝟙 A)
    (h : ∀ j, (semifreeTensor (𝟙 A.obj) M (fibre T.indexHom j)).toDGModule ⟶ (N j).toDGModule)
    (hq : ∀ j, DGModule.quasiIsomorphisms A.obj (h j))
    (hh : ∀ j x, (T.maps j).toFun x =
      (h j).toLinearMap ((semifreeTensorMap (𝟙 A.obj) M (fibre T.indexHom j)).toFun x)) :
    IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreeTuples.edge ((toSemifreeTuples k).map T)) := by
  classical
  obtain ⟨φ, α, G⟩ := T
  obtain rfl : φ = 𝟙 A := hT
  let X : ModuleTuple.{u} k := ⟨A, FinPtd.of p, fun a => (M a).toDGModule⟩
  let Y : ModuleTuple.{u} k := ⟨A, FinPtd.of m, fun a => (N a).toDGModule⟩
  let T : X ⟶ Y := ⟨𝟙 A, α, G⟩
  let F := (toSemifreeTuples k).map T
  let π : (semifreeResolution A).obj ⟶ A.obj := (resolutionProj A).hom
  have hs := CellExtension.Factorization.exists_proj_eq (fromGround A) hA
  have hk : ∀ (d : ℤ) (a : (semifreeResolution A).obj.carrier),
      a ∈ (semifreeResolution A).obj.deg (d - 1) → π.toAlgHom a = 0 →
        (semifreeResolution A).obj.d a = 0 → ∃ c ∈ (semifreeResolution A).obj.deg d,
          π.toAlgHom c = 0 ∧ (semifreeResolution A).obj.d c = a := by
    intro d a ha h₀ hd
    obtain ⟨c, hc, hc₀, hdc⟩ := CellExtension.Factorization.exists_primitive (fromGround A)
      groundAlgebra_deg_eq_zero (d - 1) a ha h₀ hd
    exact ⟨c, (sub_add_cancel d 1) ▸ hc, hc₀, hdc⟩
  let RA := restrictObj (resolutionProjNat k) X
  let RB := restrictObj (resolutionProjNat k) Y
  let Q : Fin p → SemifreeModule (semifreeResolution A).obj := fun a => replacementModule RA a
  let rA : ∀ a, (Q a).toDGModule ⟶ (M a).toDGModule.restrictScalars π :=
    fun a => (memberResolution RA a).map
  let rB : ∀ j : Fin m, (replacementModule RB j).toDGModule ⟶
      (N j).toDGModule.restrictScalars π := fun j => (memberResolution RB j).map
  let P : Fin p → SemifreeModule A.obj := fun a => (Q a).baseChange π
  let ρ : ∀ a, (P a).toDGModule ⟶ (M a).toDGModule := fun a => DGModule.baseChangeLift π (rA a)
  have hρ : ∀ a, DGModule.quasiIsomorphisms _ (ρ a) := fun a =>
    DGModule.quasiIsomorphisms_baseChangeLift_of_kernel π hs hk
      (memberResolution RA a).quasiIsomorphisms_map
  choose g hg using fun j => exists_semifreeTensor_liftAlong (M := Q) (F.hom.maps j)
  refine SemifreeTuples.isCoCartesianEdge_edge_of_tensor
    (R := ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩)
    (S := ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩) (n := p) (m := m) Q
    (fun j : Fin m => replacementModule RB j) F g (fun j => ?_) fun j x => (hg j x).symm
  let S := fibre α j
  have sq : F.hom.algHom.hom ≫ π = π ≫ 𝟙 A.obj :=
    congrArg InducedCategory.Hom.hom ((resolutionProjNat k).naturality T.algHom)
  obtain ⟨e, he, heq⟩ := exists_tensorBaseChangeComparison (S := S) sq Q
  obtain ⟨f, hf⟩ := exists_multilinearMap_homTuple ρ (semifreeTensorMap (𝟙 A.obj) M S)
  obtain ⟨L, hL⟩ := exists_semifreeTensor_lift f
  have hLq : DGModule.quasiIsomorphisms A.obj L :=
    quasiIsomorphisms_semifreeTensor ρ (fun a _ => hρ a) L fun x => (hL x).trans (hf x)
  let q := g j ≫ rB j
  have hqL : DGModule.baseChangeLift π q = e ≫ L ≫ h j := by
    refine ((semifreeTensor F.hom.algHom.hom Q S).baseChange π).hom_ext fun i => ?_
    refine (DGModule.baseChangeLift_gen π q i).trans
      (Eq.trans ?_ (congrArg (fun v => (h j).toLinearMap (L.toLinearMap v)) (he i)).symm)
    refine Eq.trans ?_ (congrArg (fun v => (h j).toLinearMap (L.toLinearMap v))
      (semifreeTensorMap_genTuple (𝟙 A.obj) P S i))
    refine Eq.trans ?_ (((congrArg (h j).toLinearMap ((hL _).trans (hf _))).trans
      (hh j _).symm)).symm
    refine (congrArg (fun v => (rB j).toLinearMap ((g j).toLinearMap v))
      (semifreeTensorMap_genTuple F.hom.algHom.hom Q S i).symm).trans ?_
    refine ((congrArg (rB j).toLinearMap (hg j _)).trans
      ((isLift_replacementHom (restrictHom (resolutionProjNat k) T) j).map_apply
        (genTuple i))).trans ((T.maps j).congr' fun a ha => ?_)
    have ha' : a ∈ S := ha
    have h₀ := genTuple_of_mem (M := P) i ha'
    have h₁ := genTuple_of_mem (M := Q) i ha'
    refine DGModule.Homog.ext ?_ ?_
    · exact (congrArg DGModule.Homog.degree h₁).trans (congrArg DGModule.Homog.degree h₀).symm
    · refine Eq.trans ?_ (congrArg (ρ a).toLinearMap (congrArg DGModule.Homog.val h₀)).symm
      exact (congrArg (rA a).toLinearMap (congrArg DGModule.Homog.val h₁)).trans
        (DGModule.baseChangeLift_gen π (rA a) _).symm
  let W := DGModule.quasiIsomorphisms (semifreeResolution A).obj
  have hq' : W q := by
    rw [← DGModule.toBaseChangeHom_baseChangeLift π q, hqL]
    exact W.comp_mem _ _
      (DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel π hs hk _).quasiIsomorphisms
      (DGModule.quasiIsomorphisms_restrictHom π ((DGModule.quasiIsomorphisms _).comp_mem _ _ heq
        ((DGModule.quasiIsomorphisms _).comp_mem _ _ hLq (hq j))))
  exact W.of_postcomp (W' := W) (g j) (rB j) (memberResolution RB j).quasiIsomorphisms_map hq'

end DerivedGeometry.ModuleTuple

end
