import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Tuples
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary
import Canon.Lemmas.DerivedGeometry.DGModule.ReplacementBaseChange

/-!
# Replacements of maps that extend to quasi-isomorphisms out of base changes

Let the natural map `π` of algebras be surjective with acyclic kernel at `A` and at `B`, and let a
map of tuples of semifree modules over `A → B` keep the positions and extend to
quasi-isomorphisms out of the base changes.  Then so does its replacement along `π`.

## Main results

* `DerivedGeometry.MultilinearMap.exists_semilinear_hom_eq`;
* `DerivedGeometry.ModuleTuple.exists_replacementAlong_baseChangeLift`;
* `DerivedGeometry.ModuleTuple.isCoCartesianEdge_toSemifreeTuples_map`: over connective algebras
  the semifree resolution turns such a map into a coCartesian edge of the family of modules.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

/-- A semilinear map with one input is a map of modules into the restriction of scalars. -/
theorem MultilinearMap.exists_semilinear_hom_eq {k : Type u} [CommRing k] {R S : DGAlgCat.{u} k}
    {φ : R ⟶ S} {p : ℕ} {M : Fin p → DGModule R} {T : Finset (Fin p)} {N : DGModule S}
    (f : MultilinearMap φ M T N) {a : Fin p} (hT : T = {a}) :
    ∃ g : M a ⟶ N.restrictScalars φ, ∀ x, f.toFun x = g.toLinearMap (x a).val :=
  MultilinearMap.exists_hom_eq (N := N.restrictScalars φ)
    { toFun := f.toFun
      mem' := f.mem'
      congr' := f.congr'
      map_add' := f.map_add'
      map_smul' := f.map_smul'
      d_apply' := f.d_apply' } hT

/-- The map of a contracted resolution is a quasi-isomorphism. -/
theorem ContractedResolution.quasiIsomorphisms_map {k : Type u} [Field k] {A : DGAlgCat.{u} k}
    {M : DGModule A} (R : ContractedResolution M) : DGModule.quasiIsomorphisms A R.map :=
  fun n => ⟨fun y hy => by
    obtain ⟨x, hx, hdx, rfl⟩ := R.exists_cycle_preimage hy.1 hy.2
    exact ⟨x, ⟨hx, hdx⟩, by rw [sub_self]; exact zero_mem _⟩,
  fun x hx hb => by
    obtain ⟨w, hw, hdw⟩ := hb
    obtain ⟨z, hz, hdz⟩ := R.exists_primitive hx.1 hx.2 hw hdw
    exact ⟨z, hz, hdz⟩⟩

namespace ModuleTuple

variable {k : Type u} [Field k] {F : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k}
  (π : F ⟶ 𝟭 (CommDGAlgCat.{u} k)) {A B : CommDGAlgCat.{u} k} {n : FinPtd.{u}}
  {M : Fin n.card → SemifreeModule A.obj} {N : Fin n.card → SemifreeModule B.obj}
  (T : (⟨A, n, fun a => (M a).toDGModule⟩ : ModuleTuple.{u} k) ⟶
    ⟨B, n, fun a => (N a).toDGModule⟩)

variable
  (hAs : ∀ (d : ℤ) (b : A.obj.carrier), b ∈ A.obj.deg d →
    ∃ a ∈ (F.obj A).obj.deg d, (π.app A).hom.toAlgHom a = b)
  (hAk : ∀ (m : ℤ) (a : (F.obj A).obj.carrier), a ∈ (F.obj A).obj.deg (m - 1) →
    (π.app A).hom.toAlgHom a = 0 → (F.obj A).obj.d a = 0 →
      ∃ c ∈ (F.obj A).obj.deg m, (π.app A).hom.toAlgHom c = 0 ∧ (F.obj A).obj.d c = a)
  (hBs : ∀ (d : ℤ) (b : B.obj.carrier), b ∈ B.obj.deg d →
    ∃ a ∈ (F.obj B).obj.deg d, (π.app B).hom.toAlgHom a = b)
  (hBk : ∀ (m : ℤ) (a : (F.obj B).obj.carrier), a ∈ (F.obj B).obj.deg (m - 1) →
    (π.app B).hom.toAlgHom a = 0 → (F.obj B).obj.d a = 0 →
      ∃ c ∈ (F.obj B).obj.deg m, (π.app B).hom.toAlgHom c = 0 ∧ (F.obj B).obj.d c = a)
  (hI : T.indexHom = 𝟙 n)
  (h : ∀ a, (M a).toDGModule ⟶ (N a).toDGModule.restrictScalars T.algHom.hom)
  (hT : ∀ a (x : ∀ b, (M b).toDGModule.Homog), (T.maps a).toFun x = (h a).toLinearMap (x a).val)
  (hh : ∀ a, DGModule.quasiIsomorphisms B.obj (DGModule.baseChangeLift T.algHom.hom (h a)))

include hAs hAk hBs hBk hI hT hh in
/-- The replacement extends to quasi-isomorphisms out of the base changes. -/
theorem exists_replacementAlong_baseChangeLift (a : Fin n.card) :
    ∃ g : (replacementModule (restrictObj π ⟨A, n, fun b => (M b).toDGModule⟩) a).toDGModule ⟶
        (replacementModule (restrictObj π ⟨B, n, fun b => (N b).toDGModule⟩) a).toDGModule
          |>.restrictScalars (F.map T.algHom).hom,
      (∀ x, (((replacementAlong π).map T).maps a).toFun x = g.toLinearMap (x a).val) ∧
      DGModule.quasiIsomorphisms _ (DGModule.baseChangeLift (F.map T.algHom).hom g) := by
  let RA := restrictObj π ⟨A, n, fun b => (M b).toDGModule⟩
  let RB := restrictObj π ⟨B, n, fun b => (N b).toDGModule⟩
  have hS : fibre T.indexHom a = {a} := by rw [hI]; exact fibre_id a
  obtain ⟨g, hg⟩ := MultilinearMap.exists_semilinear_hom_eq
    (((replacementAlong π).map T).maps a) (a := a) hS
  refine ⟨g, hg, ?_⟩
  refine DGModule.quasiIsomorphisms_baseChangeLift_of_square
    (φ := (F.map T.algHom).hom) (f := T.algHom.hom) (α := (π.app A).hom) (β := (π.app B).hom)
    (congrArg InducedCategory.Hom.hom (π.naturality T.algHom)) hAs hAk hBs hBk
    (M := M a) (N := (N a).toDGModule)
    (memberResolution RA a).quasiIsomorphisms_map (memberResolution RB a).quasiIsomorphisms_map
    (h := h a) (fun i => ?_) (hh a)
  let x : ∀ b, (replacementModule RA b).toDGModule.Homog :=
    DGModule.slot (fun b => (replacementModule RA b).toDGModule.zeroHomog) a
      ((replacementModule RA a).gen i)
  have hx : (x a).val = ((memberResolution RA a).Q.gen i).val := by simp [x]
  have h₁ := (isLift_replacementHom (restrictHom π T) a).map_apply x
  refine (congrArg (fun v => (memberResolution RB a).map.toLinearMap (g.toLinearMap v))
    hx.symm).trans ?_
  refine ((congrArg (memberResolution RB a).map.toLinearMap (hg x).symm).trans h₁).trans
    ((hT a _).trans ?_)
  exact congrArg (fun v => (h a).toLinearMap ((memberResolution RA a).map.toLinearMap v)) hx

variable [CharZero k] in
include hI hT hh in
/-- Over connective algebras the semifree tuples replacing such a map give a coCartesian edge of
the family of modules. -/
theorem isCoCartesianEdge_toSemifreeTuples_map (hA : ∀ m < 0, ∀ a ∈ A.obj.deg m, a = 0)
    (hB : ∀ m < 0, ∀ a ∈ B.obj.deg m, a = 0) :
    IsCoCartesianEdge (moduleFamilyProj k)
      (SemifreeTuples.edge ((toSemifreeTuples k).map T)) := by
  have hk : ∀ (C : CommDGAlgCat.{u} k) (m : ℤ) (a : (semifreeResolution C).obj.carrier),
      a ∈ (semifreeResolution C).obj.deg (m - 1) → (resolutionProj C).hom.toAlgHom a = 0 →
        (semifreeResolution C).obj.d a = 0 → ∃ c ∈ (semifreeResolution C).obj.deg m,
          (resolutionProj C).hom.toAlgHom c = 0 ∧ (semifreeResolution C).obj.d c = a := by
    intro C m a ha h₀ hd
    obtain ⟨c, hc, hc₀, hdc⟩ := CellExtension.Factorization.exists_primitive (fromGround C)
      groundAlgebra_deg_eq_zero (m - 1) a ha h₀ hd
    exact ⟨c, (sub_add_cancel m 1) ▸ hc, hc₀, hdc⟩
  choose g hg hq using exists_replacementAlong_baseChangeLift (resolutionProjNat k) T
    (CellExtension.Factorization.exists_proj_eq (fromGround A) hA) (hk A)
    (CellExtension.Factorization.exists_proj_eq (fromGround B) hB) (hk B) hI h hT hh
  exact SemifreeTuples.isCoCartesianEdge_edge (n := n.card)
    (R := ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩)
    (S := ⟨semifreeResolution B, isSemifree_semifreeResolution B⟩)
    (fun a => replacementModule (restrictObj (resolutionProjNat k) ⟨A, n, fun b => (M b).toDGModule⟩) a)
    (fun a => replacementModule (restrictObj (resolutionProjNat k) ⟨B, n, fun b => (N b).toDGModule⟩) a)
    ((toSemifreeTuples k).map T) hI
    (fun a => DGModule.baseChangeLift _ (g a)) hq fun a x => (hg a x).trans
      (congrArg (fun e => e.toLinearMap (x a).val)
        (DGModule.toBaseChangeHom_baseChangeLift _ (g a))).symm

end ModuleTuple

end DerivedGeometry
