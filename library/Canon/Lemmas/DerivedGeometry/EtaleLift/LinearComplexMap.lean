import Canon.Lemmas.DerivedGeometry.EtaleLift.CellDifferentials

/-!
# Maps of cell extensions on the linear complexes

A map of cell extensions that sends cells to cells gives a map of the free modules on the cells,
over a map of the augmentations.  It commutes with the universal derivations and the differentials.

## Main definitions

* `DerivedGeometry.CellExtension.cellsMap`: the map of the free modules on the cells.

## Main results

* `DerivedGeometry.CellExtension.cellsMap_differentialD`
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R R' : CommDGAlgCat.{u} k} {E : CellExtension R}
  {E' : CellExtension R'} {T T' : Type u} [CommRing T] [CommRing T']

/-- The map of the free modules on the cells. -/
def cellsMap (g : E.Index → E'.Index) (χ : T →+* T') : (E.Index →₀ T) →+ (E'.Index →₀ T') :=
  (Finsupp.mapDomain.addMonoidHom g).comp (Finsupp.mapRange.addMonoidHom χ.toAddMonoidHom)

variable {g : E.Index → E'.Index} {χ : T →+* T'}

theorem cellsMap_single (i : E.Index) (t : T) :
    cellsMap g χ (Finsupp.single i t) = Finsupp.single (g i) (χ t) := by
  simp [cellsMap]

theorem cellsMap_smul (t : T) (x : E.Index →₀ T) :
    cellsMap g χ (t • x) = χ t • cellsMap g χ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | single i a => simp [cellsMap_single]

theorem injective_cellsMap (hg : Function.Injective g) (hχ : Function.Injective χ) :
    Function.Injective (cellsMap g χ) :=
  (Finsupp.mapDomain_injective hg).comp (Finsupp.mapRange_injective _ (map_zero χ) hχ)

theorem exists_cellsMap_eq {x : E'.Index →₀ T'}
    (hx : ∀ i ∈ x.support, i ∈ Set.range g ∧ x i ∈ Set.range χ) : ∃ y, cellsMap g χ y = x := by
  change x ∈ (cellsMap g χ).range
  rw [← x.sum_single]
  refine sum_mem fun i hi => ?_
  obtain ⟨⟨l, rfl⟩, t, ht⟩ := hx i hi
  exact ⟨Finsupp.single l t, (cellsMap_single l t).trans (congrArg _ ht)⟩

theorem cellsMap_degreeProj (hg : ∀ i, E'.degree (g i) = E.degree i) (m : ℤ) (x : E.Index →₀ T) :
    cellsMap g χ (E.degreeProj T m x) = E'.degreeProj T' m (cellsMap g χ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i a =>
    rw [degreeProj_single, cellsMap_single, degreeProj_single, hg]
    split_ifs
    · exact cellsMap_single i a
    · exact map_zero _

variable [Algebra k T] [Algebra k T'] {ε : E.total.obj.carrier →ₐ[k] T}
  {ε' : E'.total.obj.carrier →ₐ[k] T'} (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ E.total.obj.deg n, ε x = 0)
  (hε₀' : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ E'.total.obj.deg n, ε' x = 0) {φ : R ⟶ R'}
  {F : E.total ⟶ E'.total} (hF : E.incl ≫ F = φ ≫ E'.incl)
  (hFg : ∀ i, F.hom.toAlgHom (E.gen i) = E'.gen (g i))
  (hχ : ∀ x, χ (ε x) = ε' (F.hom.toAlgHom x))

include hF hFg hχ in
/-- The map commutes with the universal derivations. -/
theorem cellsMap_differential (x : E.total.obj.carrier) :
    cellsMap g χ (E.differential ε hε₀ x) = E'.differential ε' hε₀' (F.hom.toAlgHom x) := by
  have hincl : ∀ a, F.hom.toAlgHom (E.incl.hom.toAlgHom a) =
      E'.incl.hom.toAlgHom (φ.hom.toAlgHom a) :=
    fun a => congrArg (fun G : R ⟶ E'.total => G.hom.toAlgHom a) hF
  induction x using E.induction_generators with
  | one =>
    rw [← map_one E.incl.hom.toAlgHom, differential_incl, hincl, differential_incl, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | incl_mul a p hp =>
    rw [map_mul F.hom.toAlgHom, differential_mul, differential_mul, map_add, cellsMap_smul,
      cellsMap_smul, hp,
      hincl, differential_incl, differential_incl, hχ, map_zero, smul_zero, smul_zero, hincl]
  | gen_mul i p hp =>
    rw [map_mul F.hom.toAlgHom, differential_mul, differential_mul, map_add, cellsMap_smul,
      cellsMap_smul, hp,
      differential_gen, hFg, differential_gen, cellsMap_single, hχ, hχ, hFg, map_one]

include hF hFg hχ in
/-- **The map of the free modules on the cells commutes with the differentials.** -/
theorem cellsMap_differentialD (x : E.Index →₀ T) :
    cellsMap g χ (E.differentialD ε hε₀ x) = E'.differentialD ε' hε₀' (cellsMap g χ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i a =>
    have h : ∀ {E : CellExtension R} {T : Type u} [CommRing T] (i : E.Index) (a : T),
        Finsupp.single i a = a • Finsupp.single i (1 : T) := fun i a => by simp
    rw [h i a, map_smul, differentialD_single, cellsMap_smul, cellsMap_smul, map_smul,
      cellsMap_differential hε₀ hε₀' hF hFg hχ, F.hom.map_d, hFg, cellsMap_single, map_one,
      differentialD_single]

include hF hFg hχ in
/-- Cycles that come from an exact linear complex are boundaries. -/
theorem cellsMap_mem_range_differentialD (hg : Function.Injective g) (hχ' : Function.Injective χ)
    (hdeg : ∀ i, E'.degree (g i) = E.degree i) {j : ℤ}
    (hex : ∀ y, E.degreeProj T j y = y → E.differentialD ε hε₀ y = 0 →
      y ∈ LinearMap.range (E.differentialD ε hε₀)) {y : E.Index →₀ T}
    (hy : E'.degreeProj T' j (cellsMap g χ y) = cellsMap g χ y)
    (hdy : E'.differentialD ε' hε₀' (cellsMap g χ y) = 0) :
    cellsMap g χ y ∈ LinearMap.range (E'.differentialD ε' hε₀') := by
  have hd := cellsMap_differentialD hε₀ hε₀' hF hFg hχ
  have hinj := injective_cellsMap (E := E) (E' := E') hg hχ'
  obtain ⟨w, rfl⟩ := hex y (hinj ((cellsMap_degreeProj hdeg _ _).trans hy))
    (hinj ((hd y).trans (hdy.trans (map_zero _).symm)))
  exact ⟨_, (hd w).symm⟩

end DerivedGeometry.CellExtension

end
