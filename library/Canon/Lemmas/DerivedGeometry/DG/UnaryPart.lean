import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.OperatorCategory
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DG.MultilinearUnary
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# The semilinear map of a map of tuples at a position with one input

If one position of the source lies over a position of the target, a map of tuples gives there a
map of dg modules into the restriction of scalars.  These compose, and they are quasi-isomorphisms
when the map of tuples is one there.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.unaryPart`, with `unaryPart_spec`;
* `DerivedGeometry.ModuleTuple.unaryPart_comp`;
* `DerivedGeometry.ModuleTuple.quasiIsomorphisms_unaryPart`,
  `quasiIsomorphisms_unaryPart_comp_iso`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ModuleTuple

variable {k : Type u} [CommRing k] {X Y Z : ModuleTuple.{u} k} (F : X ⟶ Y) {φ : X.alg ⟶ Y.alg}
  (hφ : F.algHom = φ) {a : Fin X.index.card} {j : Fin Y.index.card}
  (ha : fibre F.indexHom j = {a})

include hφ ha in
/-- The map of tuples is semilinear at the position. -/
theorem exists_unaryPart :
    ∃ g : X.obj a ⟶ (Y.obj j).restrictScalars φ.hom,
      ∀ x, (F.maps j).toFun x = g.toLinearMap (x a).val := by
  subst hφ
  obtain ⟨g, hmem, hsmul, hd, hg⟩ := (F.maps j).exists_eq_ofSemilinear ha
  exact ⟨{ toLinearMap := { toFun := g, map_add' := g.map_add, map_smul' := hsmul }
           map_mem := fun h => hmem h
           map_d := hd }, fun x => by rw [hg]; rfl⟩

/-- The semilinear map of a map of tuples at a position with one input. -/
def unaryPart : X.obj a ⟶ (Y.obj j).restrictScalars φ.hom :=
  (exists_unaryPart F hφ ha).choose

/-- It gives the values. -/
theorem unaryPart_spec (x : ∀ b, (X.obj b).Homog) :
    (F.maps j).toFun x = (unaryPart F hφ ha).toLinearMap (x a).val :=
  (exists_unaryPart F hφ ha).choose_spec x

/-- Its values on homogeneous elements are those of the map of tuples. -/
theorem unaryPart_homog {n : ℤ} (v : (X.obj a).carrier) (hv : v ∈ (X.obj a).deg n) :
    (unaryPart F hφ ha).toLinearMap v = (F.maps j).single a n v hv := by
  refine Eq.trans ?_ (unaryPart_spec F hφ ha
    (DGModule.slot (fun b => (X.obj b).zeroHomog) a ⟨n, v, hv⟩)).symm
  rw [DGModule.slot, Function.update_self]

variable (G : Y ⟶ Z) {ψ : Y.alg ⟶ Z.alg} (hψ : G.algHom = ψ) {l : Fin Z.index.card}
  (hj : fibre G.indexHom l = {j})

/-- The semilinear map of a composite is the composite. -/
theorem unaryPart_comp {χ : X.alg ⟶ Z.alg} (hχ : (F ≫ G).algHom = χ)
    (hl : fibre (F ≫ G).indexHom l = {a}) (v : (X.obj a).carrier) :
    (unaryPart (F ≫ G) hχ hl).toLinearMap v =
      (unaryPart G hψ hj).toLinearMap ((unaryPart F hφ ha).toLinearMap v) := by
  induction v using (X.obj a).induction_deg with
  | zero =>
    exact (map_zero _).trans ((congrArg (unaryPart G hψ hj).toLinearMap (map_zero _)).trans
      (map_zero (unaryPart G hψ hj).toLinearMap)).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans ((map_add
      (unaryPart G hψ hj).toLinearMap _ _).symm.trans (congrArg (unaryPart G hψ hj).toLinearMap
        (map_add _ x y).symm)))
  | homog n v hv =>
    let x : ∀ b, (X.obj b).Homog := DGModule.slot (fun b => (X.obj b).zeroHomog) a ⟨n, v, hv⟩
    have hx : (x a).val = v := by simp [x, DGModule.slot]
    have h := unaryPart_spec (F ≫ G) hχ hl x
    rw [hx] at h
    refine h.symm.trans ?_
    change ((crossing F.indexHom (fibre (F ≫ G).indexHom l) _).negOnePow : ℤ) •
      (G.maps l).toFun (MultilinearMap.values F.maps x) = _
    rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul,
      unaryPart_spec G hψ hj]
    · refine congrArg (unaryPart G hψ hj).toLinearMap ?_
      exact (unaryPart_spec F hφ ha x).trans (congrArg (unaryPart F hφ ha).toLinearMap hx)
    · rintro b hb b' hb' ⟨hlt, -⟩
      rw [hl, Finset.mem_singleton] at hb hb'
      exact absurd (hb.trans hb'.symm) (ne_of_lt hlt)

/-- The semilinear map of a quasi-isomorphism is one. -/
theorem quasiIsomorphisms_unaryPart (hF : (F.maps j).IsQuasiIsoAt a) :
    DGModule.quasiIsomorphisms X.alg.obj (unaryPart F hφ ha) := by
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb => (hF n).2 x hx ?_⟩
  · obtain ⟨x, hx, hxy⟩ := (hF n).1 y hy
    exact ⟨x, hx, by rwa [unaryPart_homog F hφ ha x hx.1]⟩
  · rwa [unaryPart_homog F hφ ha x hx.1] at hb

/-- The semilinear map does not depend on how the map of tuples is given. -/
theorem unaryPart_congr {F' : X ⟶ Y} (e : F = F') {φ' : X.alg ⟶ Y.alg} (hφ' : F'.algHom = φ')
    (ha' : fibre F'.indexHom j = {a}) (v : (X.obj a).carrier) :
    (unaryPart F hφ ha).toLinearMap v = (unaryPart F' hφ' ha').toLinearMap v := by
  subst e
  obtain rfl : φ = φ' := hφ.symm.trans hφ'
  rfl

variable (X) in
/-- The semilinear map of the identity is the identity. -/
theorem unaryPart_id {φ : X.alg ⟶ X.alg} (hφ : (𝟙 X : X ⟶ X).algHom = φ) {i : Fin X.index.card}
    (ha : fibre (𝟙 X : X ⟶ X).indexHom i = {i}) (v : (X.obj i).carrier) :
    (unaryPart (𝟙 X) hφ ha).toLinearMap v = v := by
  induction v using (X.obj i).induction_deg with
  | zero => exact map_zero _
  | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  | homog n v hv =>
    refine (unaryPart_homog _ hφ ha v hv).trans ?_
    change (DGModule.slot (fun b => (X.obj b).zeroHomog) i ⟨n, v, hv⟩ i).val = v
    simp [DGModule.slot]

/-- An isomorphism of tuples at a position is bijective there, also on each degree. -/
theorem quasiIsomorphisms_unaryPart_iso (e : X ≅ Y) {φ : X.alg ⟶ Y.alg} (hφ : e.hom.algHom = φ)
    {a : Fin X.index.card} {j : Fin Y.index.card} (ha : fibre e.hom.indexHom j = {a})
    (hj : fibre e.inv.indexHom a = {j}) :
    DGModule.quasiIsomorphisms X.alg.obj (unaryPart e.hom hφ ha) := by
  have hl : fibre (e.hom ≫ e.inv).indexHom a = {a} :=
    e.hom_inv_id ▸ fibre_id a
  have hr : fibre (e.inv ≫ e.hom).indexHom j = {j} :=
    e.inv_hom_id ▸ fibre_id j
  have h₁ : ∀ v, (unaryPart e.inv rfl hj).toLinearMap ((unaryPart e.hom hφ ha).toLinearMap v) = v :=
    fun v => (unaryPart_comp e.hom hφ ha e.inv rfl hj rfl hl v).symm.trans
      ((unaryPart_congr _ rfl hl e.hom_inv_id rfl (fibre_id a) v).trans (unaryPart_id X rfl _ v))
  have h₂ : ∀ w, (unaryPart e.hom hφ ha).toLinearMap ((unaryPart e.inv rfl hj).toLinearMap w) = w :=
    fun w => (unaryPart_comp e.inv rfl hj e.hom hφ ha rfl hr w).symm.trans
      ((unaryPart_congr _ rfl hr e.inv_hom_id rfl (fibre_id j) w).trans (unaryPart_id Y rfl _ w))
  exact DGModule.quasiIsomorphisms_of_bijective
    (Function.bijective_iff_has_inverse.2 ⟨_, h₁, h₂⟩)
    fun n y hy => ⟨_, (unaryPart e.inv rfl hj).map_mem hy, h₂ y⟩

/-- A map of tuples that is a quasi-isomorphism at the position, followed by an isomorphism. -/
theorem quasiIsomorphisms_unaryPart_comp_iso (hF : (F.maps j).IsQuasiIsoAt a)
    (ha₀ : fibre F.indexHom j = {a}) (e : Y ≅ Z) {l : Fin Z.index.card}
    (he : fibre e.hom.indexHom l = {j}) (he' : fibre e.inv.indexHom j = {l})
    {χ : X.alg ⟶ Z.alg} (hχ : (F ≫ e.hom).algHom = χ)
    (hl : fibre (F ≫ e.hom).indexHom l = {a}) :
    DGModule.quasiIsomorphisms X.alg.obj (unaryPart (F ≫ e.hom) hχ hl) := by
  have hg := quasiIsomorphisms_unaryPart F (φ := F.algHom) rfl ha₀ hF
  have hu := quasiIsomorphisms_unaryPart_iso e rfl he he'
  intro n
  refine ⟨fun z hz => ?_, fun x hx hb => ?_⟩
  · obtain ⟨y, hy, hyz⟩ := (hu n).1 z hz
    obtain ⟨x, hx, hxy⟩ := (hg n).1 y hy
    refine ⟨x, hx, ?_⟩
    rw [unaryPart_comp F rfl ha₀ e.hom rfl he]
    have h := add_mem (DGModule.map_mem_boundaries (unaryPart e.hom rfl he) hxy) hyz
    erw [map_sub, sub_add_sub_cancel] at h
    exact h
  · refine (hg n).2 x hx ((hu n).2 ((unaryPart F rfl ha₀).toLinearMap x)
      (DGModule.map_mem_cycles (unaryPart F rfl ha₀) hx) ?_)
    rwa [← unaryPart_comp F rfl ha₀ e.hom rfl he hχ hl]

end DerivedGeometry.ModuleTuple

end
