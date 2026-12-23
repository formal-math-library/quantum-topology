import Canon.Lemmas.DerivedGeometry.ClosedSupport.Duality
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Levels

/-!
# Dual pairs on mapping spaces

For a square `R → R'`, `A → A'` of commutative dg algebras over which a matrix `a` is dual at
every level of forms, the mapping space from `D ⊗ R'` to `N` is that from `x ⊗ A'` to `N ⊗ A'`,
for every semifree `R'`-module `N`, and the matrix gives a map `x → D ⊗ A`.

* `DerivedGeometry.SemifreeModule.dualUnit`: the map `x → D ⊗ A`.
* `DerivedGeometry.SemifreeModule.dualLevel`: the operation on simplices of maps.
* `DerivedGeometry.SemifreeModule.dualLevel_bijective`: it is bijective.
* `DerivedGeometry.SemifreeModule.dualLevel_pullbackMap`: it is simplicial.
* `DerivedGeometry.SemifreeModule.bijective_dualUnit_comp`: the unit is universal.
-/

universe u v

open CategoryTheory Opposite CommDGAlgCat

namespace DerivedGeometry.SemifreeModule

open DGModule (LevelHom levelMod levelAlg levelAlgMap pullbackMap restrictLevel)

section Unit

variable {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k} {x : SemifreeModule A}
  {D : SemifreeModule R} {a : x.basis → D.basis →₀ A.carrier} {i : R ⟶ A}

theorem dualValues_gen :
    dualValues a i (𝟙 A) (fun s => Finsupp.single s (1 : R.carrier)) = a := by
  funext j
  have h : (fun s : D.basis => (Finsupp.single s (1 : R.carrier)).mapRange i.toAlgHom (map_zero _)) =
      fun s => Finsupp.single s (1 : A.carrier) := funext fun s => by
    rw [Finsupp.mapRange_single, map_one]
  rw [dualValues, h, show (a j).mapRange (𝟙 A : A ⟶ A).toAlgHom (map_zero _) = a j from
    Finsupp.ext fun _ => rfl]
  refine (Finsupp.linearCombination_apply _ _).trans ?_
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single _

theorem mapRange_id (z : x.basis →₀ A.carrier) :
    z.mapRange (𝟙 A : A ⟶ A).toAlgHom (map_zero _) = z :=
  Finsupp.ext fun _ => rfl

variable (hd : IsDualOver x D a (𝟙 R) i (𝟙 A))

include hd in
/-- The matrix has values compatible with the differentials. -/
theorem IsDualOver.isValues_unit :
    IsValues x.degree x.differential D.degree (D.baseChange i).differential a := by
  have hδ : ∀ s, (D.differential s).mapRange (𝟙 R : R ⟶ R).toAlgHom (map_zero _) = D.differential s :=
    fun s => Finsupp.ext fun _ => rfl
  have hv : IsValues D.degree
      (fun s => (D.differential s).mapRange (𝟙 R : R ⟶ R).toAlgHom (map_zero _))
      D.degree D.differential fun s => Finsupp.single s (1 : R.carrier) := fun s =>
    ⟨fun j => D.gen_mem s j, (D.d_gen s).trans (by
      show D.differential s = Finsupp.linearCombination R.carrier
        (fun t => Finsupp.single t (1 : R.carrier))
        ((D.differential s).mapRange (𝟙 R : R ⟶ R).toAlgHom (map_zero _))
      rw [hδ, Finsupp.linearCombination_apply]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single])⟩
  intro j
  obtain ⟨h₁, h₂⟩ := (hd D).mapsTo hv j
  simp only [dualValues_gen, mapRange_id] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The map `x → D ⊗ A` of a dual pair. -/
noncomputable def dualUnit : x.toDGModule ⟶ (D.baseChange i).toDGModule :=
  x.lift (N := (D.baseChange i).toDGModule) a (fun j => (hd.isValues_unit j).1)
    fun j => (hd.isValues_unit j).2

theorem dualUnit_gen (j : x.basis) : (dualUnit hd).toLinearMap (x.gen j).val = a j :=
  x.lift_gen (N := (D.baseChange i).toDGModule) a _ _ j

/-- **The unit of a dual pair is universal.** -/
theorem bijective_dualUnit_comp (N : SemifreeModule R) :
    Function.Bijective fun g : D.toDGModule ⟶ N.toDGModule =>
      dualUnit hd ≫ baseChangeHom i g := by
  have hid : (fun s => (D.differential s).mapRange (𝟙 R : R ⟶ R).toAlgHom (map_zero _)) =
      D.differential := funext fun s => Finsupp.ext fun _ => rfl
  have hid' : (fun j => (x.differential j).mapRange (𝟙 A : A ⟶ A).toAlgHom (map_zero _)) =
      x.differential := funext fun s => Finsupp.ext fun _ => rfl
  have hN := hd N
  rw [hid, hid'] at hN
  have key : ∀ (g : D.toDGModule ⟶ N.toDGModule) (j : x.basis),
      (dualUnit hd ≫ baseChangeHom i g).toLinearMap (x.gen j).val =
        dualValues a i (𝟙 A) (fun s => g.toLinearMap (D.gen s).val) j := fun g j => by
    rw [DGModule.comp_apply, dualUnit_gen]
    refine ((D.baseChange i).apply_eq_extend (baseChangeHom i g) (a j)).trans ?_
    exact congrArg₂ (fun w z => Finsupp.linearCombination A.carrier w z)
      (funext (baseChangeHom_gen i g)) (Finsupp.ext fun _ => rfl)
  refine ⟨fun g g' hg => D.hom_ext fun s => congrFun (hN.injOn (isValues_hom D N g)
    (isValues_hom D N g') (funext fun j => (key g j).symm.trans
      ((congrArg (fun F => F.toLinearMap (x.gen j).val) hg).trans (key g' j)))) s, fun F => ?_⟩
  obtain ⟨u, hu, huw⟩ := hN.surjOn (isValues_hom x (N.baseChange i) F)
  refine ⟨D.lift (N := N.toDGModule) u (fun s => (hu s).1) (fun s => (hu s).2),
    x.hom_ext fun j => (key _ j).trans ?_⟩
  exact (congrArg (fun u => dualValues a i (𝟙 A) u j) (funext fun s => D.lift_gen
    (N := N.toDGModule) u (fun s => (hu s).1) (fun s => (hu s).2) s)).trans (congrFun huw j)

end Unit

section Levels

variable {k : Type u} [CommRing k] {R A R' A' : CommDGAlgCat.{u} k} {x : SemifreeModule A.obj}
  {D : SemifreeModule R.obj} (a : x.basis → D.basis →₀ A.obj.carrier) {ψ : R ⟶ R'} {χ : A ⟶ A'}
  {i : R' ⟶ A'}
  (hd : ∀ T : CommDGAlgCat.{u} k, IsDualOver x D a (ψ ≫ tensorLeft R' T).hom
    (tensorMap i (𝟙 T)).hom (χ ≫ tensorLeft A' T).hom)
  {N : SemifreeModule R'.obj} {d : SimplexCategoryᵒᵖ}

/-- The map from `A` to a level of `A'`. -/
noncomputable abbrev toLevel (χ : A ⟶ A') (d : SimplexCategoryᵒᵖ) : A.obj ⟶ levelAlg A' d :=
  (χ ≫ tensorLeft A' ((polynomialForms k).obj d)).hom

/-- The values of a simplex of maps out of `D ⊗ R'`. -/
noncomputable def levelValues (g : LevelHom (D.baseChange ψ.hom) N d) :
    D.basis → N.basis →₀ (levelAlg R' d).carrier :=
  fun s => g.toLinearMap ((levelMod (D.baseChange ψ.hom) d).gen s).val

theorem isValues_levelValues (g : LevelHom (D.baseChange ψ.hom) N d) :
    IsValues D.degree
      (fun s => (D.differential s).mapRange (toLevel ψ d).toAlgHom (map_zero _))
      N.degree (levelMod N d).differential (levelValues g) := fun s =>
  ⟨g.map_mem ((levelMod (D.baseChange ψ.hom) d).gen_mem s),
    ((levelMod (D.baseChange ψ.hom) d).d_apply_gen g s).trans
      (congrArg (Finsupp.linearCombination _ _) (Finsupp.ext fun _ => rfl))⟩

theorem baseChange_level_differential (j : N.basis) :
    ((levelMod N d).differential j).mapRange
        (IsOddCell.levelCellMap i d).toAlgHom (map_zero _) =
      (levelMod (N.baseChange i.hom) d).differential j :=
  Finsupp.ext fun l => congrArg (fun g : R'.obj ⟶ levelAlg A' d => g.toAlgHom (N.differential j l))
    (IsOddCell.constIncl_levelCellMap (φ := i) d).symm

include hd in
theorem isValues_dualValues (g : LevelHom (D.baseChange ψ.hom) N d) :
    IsValues x.degree (levelMod (x.baseChange χ.hom) d).differential N.degree
      (levelMod (N.baseChange i.hom) d).differential
      (dualValues a (IsOddCell.levelCellMap i d) (toLevel χ d) (levelValues g)) := by
  intro j
  obtain ⟨h₁, h₂⟩ :=
    (hd ((polynomialForms k).obj d) (levelMod N d)).mapsTo (isValues_levelValues g) j
  refine ⟨h₁, ((congrArg (fun δ => extendD (levelAlg A' d) δ
    (dualValues a (IsOddCell.levelCellMap i d) (toLevel χ d) (levelValues g) j))
      (funext fun l => (baseChange_level_differential (i := i) l).symm))).trans (h₂.trans ?_)⟩
  exact congrArg (Finsupp.linearCombination _ _) (Finsupp.ext fun _ => rfl)

/-- The simplex of maps from `x ⊗ A'` to `N ⊗ A'` of one from `D ⊗ R'` to `N`. -/
noncomputable def dualLevel (g : LevelHom (D.baseChange ψ.hom) N d) :
    LevelHom (x.baseChange χ.hom) (N.baseChange i.hom) d :=
  (levelMod (x.baseChange χ.hom) d).lift (N := (levelMod (N.baseChange i.hom) d).toDGModule)
    (dualValues a (IsOddCell.levelCellMap i d) (toLevel χ d) (levelValues g))
    (fun j => (isValues_dualValues a hd g j).1) (fun j => (isValues_dualValues a hd g j).2)

theorem dualLevel_gen (g : LevelHom (D.baseChange ψ.hom) N d) (j : x.basis) :
    (dualLevel a hd g).toLinearMap ((levelMod (x.baseChange χ.hom) d).gen j).val =
      dualValues a (IsOddCell.levelCellMap i d) (toLevel χ d) (levelValues g) j :=
  (levelMod (x.baseChange χ.hom) d).lift_gen
    (N := (levelMod (N.baseChange i.hom) d).toDGModule) _ _ _ j

/-- **A dual pair gives a bijection on simplices of maps.** -/
theorem dualLevel_bijective : Function.Bijective (dualLevel a hd (N := N) (d := d)) := by
  have h := hd ((polynomialForms k).obj d) (levelMod N d)
  refine ⟨fun g g' hg => (levelMod (D.baseChange ψ.hom) d).hom_ext fun s => congrFun
    (h.injOn (isValues_levelValues g) (isValues_levelValues g') (funext fun j =>
      (dualLevel_gen a hd g j).symm.trans ((congrArg (fun F => F.toLinearMap
        ((levelMod (x.baseChange χ.hom) d).gen j).val) hg).trans (dualLevel_gen a hd g' j)))) s,
    fun F => ?_⟩
  have hF : IsValues x.degree
      (fun j => (x.differential j).mapRange (toLevel χ d).toAlgHom (map_zero _)) N.degree
      (fun l => ((levelMod N d).differential l).mapRange
        (IsOddCell.levelCellMap i d).toAlgHom (map_zero _))
      fun j => F.toLinearMap ((levelMod (x.baseChange χ.hom) d).gen j).val := fun j => ⟨F.map_mem ((levelMod (x.baseChange χ.hom) d).gen_mem j),
      (congrArg (fun δ => extendD (levelAlg A' d) δ
        (F.toLinearMap ((levelMod (x.baseChange χ.hom) d).gen j).val))
          (funext fun l => baseChange_level_differential (i := i) l)).trans
        (((levelMod (x.baseChange χ.hom) d).d_apply_gen F j).trans
          (congrArg (Finsupp.linearCombination _ _) (Finsupp.ext fun _ => rfl)))⟩
  obtain ⟨u, hu, huw⟩ := h.surjOn hF
  refine ⟨(levelMod (D.baseChange ψ.hom) d).lift (N := (levelMod N d).toDGModule) u
    (fun s => (hu s).1) (fun s => (hu s).2.trans
      (congrArg (Finsupp.linearCombination _ _) (Finsupp.ext fun _ => rfl))),
    (levelMod (x.baseChange χ.hom) d).hom_ext fun j => (dualLevel_gen a hd _ j).trans ?_⟩
  refine (congrArg (fun u => dualValues a (IsOddCell.levelCellMap i d) (toLevel χ d) u j)
    (funext fun s => (levelMod (D.baseChange ψ.hom) d).lift_gen
      (N := (levelMod N d).toDGModule) u _ _ s)).trans ?_
  exact congrFun huw j

theorem restrictLevel_eq_mapRange {M : SemifreeModule A'.obj} {d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') (z : M.basis →₀ (levelAlg A' d).carrier) :
    restrictLevel θ M z = z.mapRange (levelAlgMap A' θ).toAlgHom (map_zero _) :=
  Finsupp.ext fun _ => rfl

/-- The operation is simplicial. -/
theorem dualLevel_pullbackMap {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (g : LevelHom (D.baseChange ψ.hom) N d) :
    dualLevel a hd (pullbackMap θ g) = pullbackMap θ (dualLevel a hd g) := by
  refine (levelMod (x.baseChange χ.hom) d').hom_ext fun j => ?_
  refine (dualLevel_gen a hd _ j).trans (Eq.trans ?_
    ((DGModule.pullbackMap_gen θ (dualLevel a hd g) j).trans
      (congrArg (restrictLevel θ (N.baseChange i.hom)) (dualLevel_gen a hd g j))).symm)
  refine Eq.trans ?_ (restrictLevel_eq_mapRange (M := N.baseChange i.hom) θ
    (dualValues a (IsOddCell.levelCellMap i d) (toLevel χ d) (levelValues g) j)).symm
  show Finsupp.linearCombination (levelAlg A' d').carrier
      (fun s => (levelValues (pullbackMap θ g) s).mapRange
        (IsOddCell.levelCellMap i d').toAlgHom (map_zero _))
      ((a j).mapRange (toLevel χ d').toAlgHom (map_zero _)) =
    (Finsupp.linearCombination (levelAlg A' d).carrier
      (fun s => (levelValues g s).mapRange (IsOddCell.levelCellMap i d).toAlgHom (map_zero _))
      ((a j).mapRange (toLevel χ d).toAlgHom (map_zero _))).mapRange
        (levelAlgMap A' θ).toAlgHom (map_zero _)
  rw [mapRange_linearCombination, mapRange_mapRange]
  refine congrArg₂ (fun w z => Finsupp.linearCombination _ w z) (funext fun s => ?_) ?_
  · show (levelValues (pullbackMap θ g) s).mapRange _ _ = _
    rw [show levelValues (pullbackMap θ g) s = (levelValues g s).mapRange
      (levelAlgMap R' θ).toAlgHom (map_zero _) from (DGModule.pullbackMap_gen θ g s).trans
        (Finsupp.ext fun _ => rfl), mapRange_mapRange, mapRange_mapRange,
      IsOddCell.levelAlgMap_levelCellMap]
  · refine Finsupp.ext fun s => ?_
    exact congrArg (fun t : A'.obj ⟶ levelAlg A' d' => t.toAlgHom (χ.hom.toAlgHom (a j s)))
      (DGModule.constIncl_levelAlgMap (R := A') θ).symm

end Levels

end DerivedGeometry.SemifreeModule
