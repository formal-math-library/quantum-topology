import Canon.DerivedGeometry.DG.OperatorCategory
import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearMaps
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Unary

/-!
# Semilinear maps as maps of tuples with one position

A module over a commutative dg algebra is a tuple with one position, and a semilinear map out
of it is a map of tuples to any tuple with one position.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.single R M`, `singleTo e f`, `singleHom f`.
* `DerivedGeometry.ModuleTuple.single_hom_ext`: maps out are known on elements.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

namespace MultilinearMap

variable {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A}
  {N : DGModule B} {a : Fin p} {S : Finset (Fin p)}

/-- The additive map of a semilinear map is that map. -/
theorem extend_ofSemilinear (hS : S = {a}) (ha : a ∈ S) (f : (M a).carrier →+ N.carrier)
    (hmem : ∀ {n : ℤ} {u : (M a).carrier}, u ∈ (M a).deg n → f u ∈ N.deg n)
    (hsmul : ∀ (r : A.carrier) (u : (M a).carrier), f (r • u) = φ.toAlgHom r • f u)
    (hd : ∀ u, f ((M a).d u) = N.d (f u)) (x : (M a).carrier) :
    (ofSemilinear φ M a hS N f hmem hsmul hd).extend ha x = f x := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd u v hu hv => simp [hu, hv]
  | hmem n u hu =>
    rw [extend_apply_mem _ ha n u hu]
    simp [MultilinearMap.single, ofSemilinear]

end MultilinearMap

namespace ModuleTuple

variable {R S T : CommDGAlgCat.{u} k} {M : DGModule R.obj} {N : DGModule S.obj}
  {P : DGModule T.obj} {Y : ModuleTuple.{u} k}

/-- A module, as a tuple with one position. -/
abbrev single (R : CommDGAlgCat.{u} k) (M : DGModule R.obj) : ModuleTuple.{u} k :=
  ⟨R, FinPtd.of 1, fun _ => M⟩

/-- The position of a tuple with one position. -/
abbrev onlyIndex (e : Y.index = FinPtd.of 1) : Fin Y.index.card :=
  Fin.cast (congrArg FinPtd.card e).symm (0 : Fin 1)

theorem eq_onlyIndex (e : Y.index = FinPtd.of 1) (j : Fin Y.index.card) : j = onlyIndex e :=
  Fin.ext (by
    have h : (j : ℕ) < 1 := j.isLt.trans_eq (congrArg FinPtd.card e)
    simp only [Fin.val_cast, Fin.val_zero]
    omega)

theorem fibre_eqToHom_onlyIndex (e : Y.index = FinPtd.of 1) :
    fibre (eqToHom e.symm : FinPtd.of 1 ⟶ Y.index) (onlyIndex e) = {(0 : Fin 1)} := by
  ext c
  rw [mem_fibre, Finset.mem_singleton]
  refine ⟨fun _ => Fin.fin_one_eq_zero c, ?_⟩
  rintro rfl
  have key : ∀ {m : FinPtd.{u}} (h : FinPtd.of 1 = m),
      (eqToHom h : FinPtd.of 1 ⟶ m) (0 : Fin 1) = some (Fin.cast (congrArg FinPtd.card h) 0) := by
    rintro _ rfl
    rfl
  exact key e.symm

/-- A semilinear map to the only module of a tuple, as a map of tuples. -/
noncomputable def singleTo (e : Y.index = FinPtd.of 1)
    (f : (⟨R.obj, M⟩ : DGModuleOver.{u} k) ⟶ ⟨Y.alg.obj, Y.obj (onlyIndex e)⟩) :
    single R M ⟶ Y where
  algHom := ObjectProperty.homMk f.algHom
  indexHom := eqToHom e.symm
  maps j := (eq_onlyIndex e j).symm ▸
    MultilinearMap.ofSemilinear (p := (single R M).index.card) _ (single R M).obj (0 : Fin 1)
      (fibre_eqToHom_onlyIndex e) (Y.obj (onlyIndex e))
      (AddMonoidHom.mk' f.apply f.apply_add) f.apply_mem f.apply_smul f.apply_d

/-- The values of the map of a semilinear map. -/
theorem extend_singleTo (e : Y.index = FinPtd.of 1)
    (f : (⟨R.obj, M⟩ : DGModuleOver.{u} k) ⟶ ⟨Y.alg.obj, Y.obj (onlyIndex e)⟩) {a : Fin 1}
    (ha : a ∈ fibre (singleTo e f).indexHom (onlyIndex e)) (x : M.carrier) :
    ((singleTo e f).maps (onlyIndex e)).extend ha x = f.apply x := by
  obtain rfl := Fin.fin_one_eq_zero a
  exact MultilinearMap.extend_ofSemilinear (M := (single R M).obj) (fibre_eqToHom_onlyIndex e) ha
    (AddMonoidHom.mk' f.apply f.apply_add) f.apply_mem f.apply_smul f.apply_d x

/-- Maps out of a tuple with one position are equal when they are on elements. -/
theorem single_hom_ext {f g : single R M ⟶ Y} (e : Y.index = FinPtd.of 1)
    (h : f.algHom = g.algHom) (hf : fibre f.indexHom (onlyIndex e) = {(0 : Fin 1)})
    (hg : fibre g.indexHom (onlyIndex e) = {(0 : Fin 1)})
    (hx : ∀ x : M.carrier,
      (f.maps (onlyIndex e)).extend (hf ▸ Finset.mem_singleton_self _) x =
        (g.maps (onlyIndex e)).extend (hg ▸ Finset.mem_singleton_self _) x) : f = g := by
  refine Hom.ext h (funext fun c => ?_) fun j x => ?_
  · obtain rfl := Fin.fin_one_eq_zero c
    exact (mem_fibre.1 (hf ▸ Finset.mem_singleton_self _)).trans
      (mem_fibre.1 (hg ▸ Finset.mem_singleton_self _)).symm
  · obtain rfl := eq_onlyIndex e j
    exact (MultilinearMap.toFun_eq_extend _ hf x).trans ((hx _).trans
      (MultilinearMap.toFun_eq_extend _ hg x).symm)

/-- A composite of maps with one position over a position has one position over it. -/
theorem fibre_comp_onlyIndex {Z : ModuleTuple.{u} k} (f : single R M ⟶ Y) (g : Y ⟶ Z)
    {i : Fin Y.index.card} {l : Fin Z.index.card} (hf : fibre f.indexHom i = {(0 : Fin 1)})
    (hg : fibre g.indexHom l = {i}) : fibre (f ≫ g).indexHom l = {(0 : Fin 1)} := by
  ext c
  rw [mem_fibre, Finset.mem_singleton]
  refine ⟨fun _ => Fin.fin_one_eq_zero c, ?_⟩
  rintro rfl
  change (f.indexHom (0 : Fin 1)).bind g.indexHom = some l
  have h₀ : f.indexHom (0 : Fin 1) = some i :=
    mem_fibre.1 (hf ▸ Finset.mem_singleton_self (0 : Fin 1))
  rw [h₀, Option.bind_some]
  exact mem_fibre.1 (hg ▸ Finset.mem_singleton_self i)

/-- A semilinear map, as a map of tuples with one position. -/
noncomputable def singleHom (f : (⟨R.obj, M⟩ : DGModuleOver.{u} k) ⟶ ⟨S.obj, N⟩) :
    single R M ⟶ single S N :=
  singleTo (Y := single S N) rfl f

theorem fibre_singleHom (f : (⟨R.obj, M⟩ : DGModuleOver.{u} k) ⟶ ⟨S.obj, N⟩) (j : Fin 1) :
    fibre (singleHom f).indexHom j = {(0 : Fin 1)} := by
  obtain rfl := Fin.fin_one_eq_zero j
  exact fibre_eqToHom_onlyIndex (Y := single S N) rfl

/-- The values of a map of tuples with one position. -/
theorem extend_singleHom (f : (⟨R.obj, M⟩ : DGModuleOver.{u} k) ⟶ ⟨S.obj, N⟩) {a j : Fin 1}
    (ha : a ∈ fibre (singleHom f).indexHom j) (x : M.carrier) :
    ((singleHom f).maps j).extend ha x = f.apply x := by
  obtain rfl := Fin.fin_one_eq_zero j
  exact extend_singleTo (Y := single S N) rfl f ha x

@[simp]
theorem singleHom_id :
    singleHom (𝟙 (⟨R.obj, M⟩ : DGModuleOver.{u} k)) = 𝟙 (single R M) := by
  refine single_hom_ext (Y := single R M) rfl rfl (fibre_singleHom _ _) (fibre_id (n := FinPtd.of.{u} 1) _) fun x => ?_
  refine (extend_singleHom _ _ x).trans ?_
  exact (MultilinearMap.extend_ofSemilinear (M := (single R M).obj)
    (fibre_id (n := FinPtd.of.{u} 1) (0 : Fin 1)) _
    (AddMonoidHom.id _) id (fun _ _ => rfl) (fun _ => rfl) x).symm

theorem singleHom_comp (f : (⟨R.obj, M⟩ : DGModuleOver.{u} k) ⟶ ⟨S.obj, N⟩)
    (g : (⟨S.obj, N⟩ : DGModuleOver.{u} k) ⟶ ⟨T.obj, P⟩) :
    singleHom (f ≫ g) = singleHom f ≫ singleHom g := by
  have hf := fibre_singleHom f 0
  have hg := fibre_singleHom g 0
  have hfg := fibre_comp_onlyIndex (singleHom f) (singleHom g) hf hg
  refine single_hom_ext (Y := single T P) rfl rfl (fibre_singleHom _ _) hfg fun x => ?_
  refine (extend_singleHom _ _ x).trans (Eq.trans ?_
    (extend_comp_maps (singleHom f) (singleHom g) hf hg hfg x).symm)
  exact ((extend_singleHom g _ _).trans (congrArg g.apply (extend_singleHom f _ x))).symm

end ModuleTuple

end DerivedGeometry
