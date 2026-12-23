import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Fibration
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TotalQuasiIso

/-!
# Isomorphisms and composites of total quasi-isomorphisms

Isomorphisms of tuples are total quasi-isomorphisms and total quasi-isomorphisms compose.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isTotalQuasiIso_iff_isHomologyEquiv`.
* `DerivedGeometry.SimplicialModuleTuple.isTotalQuasiIso_of_isIso`, `isTotalQuasiIso_comp`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul
  SimplicialDifferential

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {X Y Z : SimplicialModuleTuple k}
  {a : Fin (X.obj.obj (op ⦋0⦌)).index.card} {b : Fin (Y.obj.obj (op ⦋0⦌)).index.card}
  {c : Fin (Z.obj.obj (op ⦋0⦌)).index.card}

/-- The map of totalizations of a map of tuples at a position. -/
noncomputable abbrev totalHomAt (h : X ⟶ Y)
    (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a}) : X.Totalization a →+ Y.Totalization b :=
  totalHom (X.moduleAt a) (homAt h ha)

/-- The total differential at a position. -/
noncomputable abbrev totalDifferential (X : SimplicialModuleTuple k)
    (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) : X.Totalization a →+ X.Totalization a :=
  totalMap (X.moduleAt a) (X.differentialAt a)

variable (h : X ⟶ Y) (h' : Y ⟶ Z)

theorem totalHomAt_totalDifferential (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a})
    (x : X.Totalization a) :
    totalHomAt h ha (X.totalDifferential a x) = Y.totalDifferential b (totalHomAt h ha x) :=
  totalHom_totalMap (X.moduleAt a) (homAt h ha) (X.differentialAt a) (restrictDifferential h b)
    (differentialAt_comp_homAt h ha) x

theorem isTotalQuasiIsoAt_iff (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a}) :
    IsTotalQuasiIsoAt h a b ↔
      IsHomologyEquiv (X.totalDifferential a) (Y.totalDifferential b) (totalHomAt h ha) :=
  (isTotalEquiv_homAt_iff h ha).symm

/-- A bijection of positions has one position over each. -/
theorem fibre_eq_singleton_of_isIso [IsIso (h.hom.app (op ⦋0⦌)).indexHom]
    (e : (h.hom.app (op ⦋0⦌)).indexHom a = some b) :
    fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a} := by
  obtain ⟨a', ha'⟩ := ModuleTuple.exists_fibre_eq_singleton (h.hom.app (op ⦋0⦌)).indexHom b
  obtain rfl : a = a' := by
    rw [← Finset.mem_singleton, ← ha', mem_fibre]
    exact e
  exact ha'

/-- A total quasi-isomorphism is a bijection of positions with isomorphisms on the homology of
the totalizations. -/
theorem isTotalQuasiIso_iff_isHomologyEquiv :
    IsTotalQuasiIso h ↔ IsIso (h.hom.app (op ⦋0⦌)).indexHom ∧
      ∀ a b (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a}),
        IsHomologyEquiv (X.totalDifferential a) (Y.totalDifferential b) (totalHomAt h ha) := by
  rw [isTotalQuasiIso_iff]
  refine and_congr_right fun hi => forall_congr' fun a => forall_congr' fun b => ?_
  have := hi
  exact ⟨fun H ha => (isTotalQuasiIsoAt_iff h ha).1 (H (mem_fibre.1 (ha.symm ▸
      Finset.mem_singleton_self a))),
    fun H e => (isTotalQuasiIsoAt_iff h (fibre_eq_singleton_of_isIso h e)).2
      (H (fibre_eq_singleton_of_isIso h e))⟩

/-- The maps at positions of a composite. -/
theorem levelHom_comp (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a})
    (hb : fibre (h'.hom.app (op ⦋0⦌)).indexHom c = {b})
    (hc : fibre ((h ≫ h').hom.app (op ⦋0⦌)).indexHom c = {a}) (n : SimplexCategoryᵒᵖ)
    (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) :
    levelHom (h ≫ h') hc n x = levelHom h' hb n (levelHom h ha n x) :=
  ModuleTuple.extend_comp_maps (h.hom.app n) (h'.hom.app n) (fibre_app_positionAt h ha n)
    (fibre_app_positionAt h' hb n) (fibre_app_positionAt (h ≫ h') hc n) x

theorem totalHomAt_comp (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a})
    (hb : fibre (h'.hom.app (op ⦋0⦌)).indexHom c = {b})
    (hc : fibre ((h ≫ h').hom.app (op ⦋0⦌)).indexHom c = {a}) :
    totalHomAt (h ≫ h') hc = (totalHomAt h' hb).comp (totalHomAt h ha) := by
  refine AddMonoidHom.ext fun x => DFinsupp.ext fun p => ?_
  refine (totalHom_apply _ _ x p).trans ((levelHom_comp h h' ha hb hc _ _).trans ?_)
  refine Eq.trans ?_ (totalHom_apply (Y.moduleAt b) (homAt h' hb) (totalHomAt h ha x) p).symm
  exact congrArg (levelHom h' hb (op ⦋p⦌)) (totalHom_apply (X.moduleAt a) (homAt h ha) x p).symm

/-- The identity is the identity at every position. -/
theorem levelHom_id (ha : fibre ((𝟙 X : X ⟶ X).hom.app (op ⦋0⦌)).indexHom a = {a})
    (n : SimplexCategoryᵒᵖ) (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) :
    levelHom (𝟙 X) ha n x = x := by
  rw [levelHom]
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hadd u v hu hv => rw [map_add, hu, hv]
  | hmem i u hu =>
    rw [MultilinearMap.extend_apply_mem _ _ i u hu]
    change (DGModule.slot _ _ _ _).val = u
    simp

variable {h h'}

/-- Total quasi-isomorphisms compose. -/
theorem isTotalQuasiIso_comp (hh : IsTotalQuasiIso h) (hh' : IsTotalQuasiIso h') :
    IsTotalQuasiIso (h ≫ h') := by
  rw [isTotalQuasiIso_iff_isHomologyEquiv] at hh hh' ⊢
  have := hh.1
  have := hh'.1
  refine ⟨inferInstanceAs (IsIso ((h.hom.app (op ⦋0⦌)).indexHom ≫
    (h'.hom.app (op ⦋0⦌)).indexHom)), fun a c hc => ?_⟩
  have e : ((h.hom.app (op ⦋0⦌)).indexHom a).bind (h'.hom.app (op ⦋0⦌)).indexHom = some c :=
    (mem_fibre (α := ((h ≫ h').hom.app (op ⦋0⦌)).indexHom)).1
      (hc.symm ▸ Finset.mem_singleton_self a)
  obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 e
  have ha := fibre_eq_singleton_of_isIso h hb
  have hb'' := fibre_eq_singleton_of_isIso h' hb'
  rw [totalHomAt_comp h h' ha hb'' hc]
  exact (hh.2 a b ha).comp (totalHomAt_totalDifferential h ha)
    (totalHomAt_totalDifferential h' hb'') (hh'.2 b c hb'')

variable (h)

/-- Isomorphisms are total quasi-isomorphisms. -/
theorem isTotalQuasiIso_of_isIso [IsIso h] : IsTotalQuasiIso h := by
  rw [isTotalQuasiIso_iff_isHomologyEquiv]
  have hi : IsIso (h.hom.app (op ⦋0⦌)).indexHom :=
    ((ObjectProperty.ι _ ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ ModuleTuple.toFinPtd).map_isIso h :)
  refine ⟨hi, fun a b ha => .of_bijective (totalHomAt_totalDifferential h ha) ?_⟩
  have e : (h.hom.app (op ⦋0⦌)).indexHom a = some b :=
    mem_fibre.1 (ha.symm ▸ Finset.mem_singleton_self a)
  have e' : ((inv h).hom.app (op ⦋0⦌)).indexHom b = some a := by
    have e₁ : ((h.hom.app (op ⦋0⦌)).indexHom a).bind ((inv h).hom.app (op ⦋0⦌)).indexHom = some a :=
      congrFun (congrArg (fun g : X ⟶ X => (g.hom.app (op ⦋0⦌)).indexHom) (IsIso.hom_inv_id h)) a
    rwa [e, Option.bind_some] at e₁
  have : IsIso ((inv h).hom.app (op ⦋0⦌)).indexHom :=
    ((ObjectProperty.ι _ ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ ModuleTuple.toFinPtd).map_isIso (inv h) :)
  have hb := fibre_eq_singleton_of_isIso (inv h) e'
  have key : ∀ {T : SimplicialModuleTuple k} (g : T ⟶ T) (_ : g = 𝟙 T)
      (t : Fin (T.obj.obj (op ⦋0⦌)).index.card)
      (hg : fibre (g.hom.app (op ⦋0⦌)).indexHom t = {t}),
      totalHomAt g hg = AddMonoidHom.id _ := by
    rintro T g rfl t hg
    exact AddMonoidHom.ext fun x => DFinsupp.ext fun p =>
      (totalHom_apply _ _ x p).trans (levelHom_id hg _ _)
  have h₁ : fibre ((h ≫ inv h).hom.app (op ⦋0⦌)).indexHom a = {a} := by
    rw [IsIso.hom_inv_id]
    exact ModuleTuple.fibre_id a
  have h₂ : fibre ((inv h ≫ h).hom.app (op ⦋0⦌)).indexHom b = {b} := by
    rw [IsIso.inv_hom_id]
    exact ModuleTuple.fibre_id b
  have i₁ := (key _ (IsIso.hom_inv_id h) a h₁).symm.trans (totalHomAt_comp h (inv h) ha hb h₁)
  have i₂ := (key _ (IsIso.inv_hom_id h) b h₂).symm.trans (totalHomAt_comp (inv h) h hb ha h₂)
  exact Function.bijective_iff_has_inverse.2
    ⟨totalHomAt (inv h) hb, fun x => (DFunLike.congr_fun i₁ x).symm,
      fun x => (DFunLike.congr_fun i₂ x).symm⟩

end DerivedGeometry.SimplicialModuleTuple
