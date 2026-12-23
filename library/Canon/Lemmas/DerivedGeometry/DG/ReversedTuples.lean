import Canon.DerivedGeometry.DG.SemifreeOperators

/-!
# Tuples of semifree modules in the opposite order

Listing the modules of a tuple from the last position to the first is an endofunctor of the
operator category: a multilinear map is taken to the same map with its inputs in the opposite order,
with the Koszul sign of that permutation.

## Main definitions

* `DerivedGeometry.Koszul.reversal R`: the endofunctor.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.Koszul

variable {k : Type u} [CommRing k]

section Relist

variable {A : CommDGAlgCat.{u} k} {n : FinPtd.{u}} (M : Fin n.card → DGModule A.obj)
  (σ τ : Equiv.Perm (Fin n.card))

lemma fibre_symm (j : Fin n.card) :
    fibre (fun a : Fin n.card => some (σ.symm a)) j = {σ j} := by
  ext a
  rw [mem_fibre, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq]

/-- The map from a tuple of modules to the tuple whose module at `j` is the one at `σ j`. -/
def relist : (⟨A, n, M⟩ : ModuleTuple.{u} k) ⟶ ⟨A, n, fun j => M (σ j)⟩ where
  algHom := 𝟙 A
  indexHom := fun a => some (σ.symm a)
  maps j := MultilinearMap.proj M (σ j) _ (fibre_symm σ j)

lemma relist_comp :
    relist M σ ≫ relist (fun j => M (σ j)) τ = relist M (τ.trans σ) := by
  refine ModuleTuple.Hom.ext (Category.id_comp _) rfl fun j x => ?_
  change ((crossing _ _ _).negOnePow : ℤ) • (x (σ (τ j))).val = (x (σ (τ j))).val
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  intro a ha b hb h
  have e : fibre (fun a : Fin n.card => some ((τ.trans σ).symm a)) j = {σ (τ j)} :=
    fibre_symm (τ.trans σ) j
  have ha' : a = σ (τ j) := Finset.mem_singleton.1 (e ▸ ha)
  have hb' : b = σ (τ j) := Finset.mem_singleton.1 (e ▸ hb)
  exact h.1.ne (ha'.trans hb'.symm)

lemma relist_eqToHom (h : σ = 1) (e : (⟨A, n, fun j => M (σ j)⟩ : ModuleTuple.{u} k) = ⟨A, n, M⟩) :
    relist M σ ≫ eqToHom e = 𝟙 _ := by
  subst h
  exact (Category.comp_id _).trans (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)

/-- Listing the modules in another order loses nothing. -/
lemma exists_relist_comp :
    ∃ g, relist M σ ≫ relist (fun j => M (σ j)) σ.symm ≫ g = 𝟙 _ ∧ IsIso g := by
  have e : (⟨A, n, fun j => M (σ (σ.symm j))⟩ : ModuleTuple.{u} k) = ⟨A, n, M⟩ := by
    simp only [Equiv.apply_symm_apply]
  refine ⟨eqToHom e, ?_, inferInstance⟩
  rw [← Category.assoc, relist_comp]
  exact relist_eqToHom M (σ.symm.trans σ) (Equiv.symm_trans_self σ) e

instance : IsIso (relist M σ) := by
  let f := relist M σ
  let f' := relist (fun j => M (σ j)) σ.symm
  obtain ⟨g, hg, _⟩ := exists_relist_comp M σ
  obtain ⟨g', hg', _⟩ := exists_relist_comp (fun j => M (σ j)) σ.symm
  have h : f ≫ f' = inv g := IsIso.eq_inv_of_inv_hom_id ((Category.assoc _ _ _).trans hg)
  have : IsSplitEpi f' := ⟨⟨g ≫ f, by rw [Category.assoc, h, IsIso.hom_inv_id]⟩⟩
  have : IsSplitMono f' := ⟨⟨_, hg'⟩⟩
  have : IsIso f' := isIso_of_mono_of_isSplitEpi f'
  have : IsIso (f ≫ f') := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right f f'

end Relist

/-- A tuple of semifree modules listed from the last position to the first. -/
def reversed {R : CommDGAlgCat.{u} k} (X : SemifreeOperators R) : SemifreeOperators R :=
  ⟨X.index, fun a => X.obj (Fin.revPerm a)⟩

/-- The map from a tuple to the same modules in the opposite order. -/
noncomputable def toReversed {R : CommDGAlgCat.{u} k} (X : SemifreeOperators R) :
    X.toModuleTuple ⟶ (reversed X).toModuleTuple :=
  relist (fun a => (X.obj a).toDGModule) Fin.revPerm

instance {R : CommDGAlgCat.{u} k} (X : SemifreeOperators R) : IsIso (toReversed X) :=
  inferInstanceAs (IsIso (relist _ _))

/-- The endofunctor that lists the modules of a tuple from the last position to the first. -/
noncomputable def reversal (R : CommDGAlgCat.{u} k) :
    SemifreeOperators R ⥤ SemifreeOperators R where
  obj := reversed
  map {X Y} F := ⟨inv (toReversed X) ≫ F.1 ≫ toReversed Y, by
    have h : 𝟙 R ≫ (inv (toReversed X)).algHom = 𝟙 R :=
      congrArg ModuleTuple.Hom.algHom (IsIso.hom_inv_id (toReversed X))
    show (inv (toReversed X)).algHom ≫ F.1.algHom ≫ 𝟙 R = 𝟙 R
    rw [F.2]
    exact (congrArg ((inv (toReversed X)).algHom ≫ ·) (Category.comp_id (𝟙 R))).trans
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans h))⟩
  map_id X := Subtype.ext (by
    show inv (toReversed X) ≫ 𝟙 _ ≫ toReversed X = 𝟙 _
    simp)
  map_comp {X Y Z} F G := Subtype.ext (by
    show inv (toReversed X) ≫ (F.1 ≫ G.1) ≫ toReversed Z =
      (inv (toReversed X) ≫ F.1 ≫ toReversed Y) ≫ inv (toReversed Y) ≫ G.1 ≫ toReversed Z
    simp)

end DerivedGeometry.Koszul
