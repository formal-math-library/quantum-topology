/-
Disjoint union with a fixed cobordism, on combinations of cobordisms.
-/
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.CobordismOperation
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.RecordUnion

/-!
# Disjoint union with a fixed cobordism

Putting a fixed cobordism beside descends to a homomorphism between the groups of morphisms of
`Cob³/l(∅)`, for it is the planar operation of the disk with two holes and no arcs.

## Main results

* `BarNatan.Cob3l.exists_disjointUnion_hom`: the homomorphism.
* `BarNatan.Cob3l.map_mapDomain`: its value on a combination of cobordisms.
-/

open CategoryTheory

namespace BarNatan

/-- On cobordisms, the operation of an arc diagram places them into the holes. -/
theorem ArcDiagram.coblMap_homMk {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O O' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (O i) (O' i)) :
    D.coblMap hD (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i))
      (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.map C) :=
  (D.coblMap_eq_cobLift_map hD _).trans
    (multiLift_map_embedding (fun i => localRel (ks i)) (D.cobQuot hD) (D.killsRel_cobQuot hD)
      (fun i => Cob3.of (O i)) (fun i => Cob3.of (O' i)) (fun i => Cob3.homMk (C i)))

/-- A cobordism with renamed ends is the cobordism between product cobordisms. -/
theorem Cobordism.transport_eq_comp {k : ℕ} {O O' P P' : Smoothing k} (a : O.Iso P) (b : O'.Iso P')
    (C : Cobordism O O') :
    C.transport a b = (Cobordism.ofIso a.symm).comp (C.comp (Cobordism.ofIso b)) := by
  rw [comp_ofIso, ofIso_comp, transport_transport, Smoothing.Iso.refl_trans,
    Smoothing.Iso.trans_refl]
  rfl

namespace Cob3l

/-- Renamed ends as composites. -/
theorem homMk_transport {k : ℕ} {O O' P P' : Smoothing k} (a : O.Iso P) (b : O'.Iso P')
    (C : Cobordism O O') :
    Cob3l.homMk (C.transport a b) = Cob3l.homMk (Cobordism.ofIso a.symm) ≫
      Cob3l.homMk C ≫ Cob3l.homMk (Cobordism.ofIso b) := by
  rw [Cobordism.transport_eq_comp, ← Cob3l.homMk_comp, ← Cob3l.homMk_comp]

variable {A A' B B' P P' : Smoothing 0}

/-- The disk with two holes is made of two disks with one hole each. -/
noncomputable def twoHolesSplitting :
    ArcDiagram.Splitting OrientedTangleDiagram.twoHoles.toPlanarArcCode.toArcDiagram
      (ArcDiagram.radial 0) (ArcDiagram.radial 0) where
  hole := finSumFinEquiv
  left _ := Equiv.refl _
  right _ := Equiv.refl _
  pair_eq := by
    rintro ((q | ⟨_, p⟩) | (q | ⟨_, p⟩)) <;> first | exact q.elim0 | exact p.elim0
  loop := @Equiv.equivOfIsEmpty _ (Fin OrientedTangleDiagram.twoHoles.toPlanarArcCode.toArcDiagram.loops)
    (inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0))) (inferInstanceAs (IsEmpty (Fin 0)))

/-- **Putting a fixed cobordism beside is linear.** -/
theorem exists_disjointUnion_hom (E : Cobordism B B') (a : (A.union B).Iso P)
    (b : (A'.union B').Iso P') :
    ∃ Φ : (Cob3l.of A ⟶ Cob3l.of A') →+ (Cob3l.of P ⟶ Cob3l.of P'),
      ∀ C : Cobordism A A', Φ (Cob3l.homMk C) =
        Cob3l.homMk ((C.disjointUnion E).transport a b) := by
  classical
  let G : ArcDiagram (Fin 2) (fun _ => 0) 0 :=
    OrientedTangleDiagram.twoHoles.toPlanarArcCode.toArcDiagram
  have hG : G.IsDrawable := OrientedTangleDiagram.twoHoles.toPlanarArcCode.isRegions.1
  let O : Fin 2 → Smoothing 0 := Fin.cons A fun _ => B
  let O' : Fin 2 → Smoothing 0 := Fin.cons A' fun _ => B'
  let fam : (Cob3l.of A ⟶ Cob3l.of A') → ∀ i, Cob3l.of (O i) ⟶ Cob3l.of (O' i) := fun f =>
    Fin.cases (motive := fun i => Cob3l.of (O i) ⟶ Cob3l.of (O' i)) f fun _ => Cob3l.homMk E
  let famC : Cobordism A A' → ∀ i, Cobordism (O i) (O' i) := fun C =>
    Fin.cases (motive := fun i => Cobordism (O i) (O' i)) C fun _ => E
  have hadd : ∀ f g, G.coblMap hG (fam (f + g)) = G.coblMap hG (fam f) + G.coblMap hG (fam g) := by
    intro f g
    have hu : ∀ h, Function.update (fam 0) 0 h = fam h := fun h => funext fun i => by
      cases i using Fin.cases with
      | zero => exact Function.update_self _ _ _
      | succ j => exact Function.update_of_ne (Fin.succ_ne_zero j) _ _
    have h := G.isSlotAdditive_coblOp hG (fun i => Cob3l.of (O i)) (fun i => Cob3l.of (O' i))
      (fam 0) 0 f g
    exact ((congrArg (G.coblMap hG) (hu (f + g))).symm.trans h).trans
      (congrArg₂ (· + ·) (congrArg (G.coblMap hG) (hu f)) (congrArg (G.coblMap hG) (hu g)))
  let s := twoHolesSplitting.smoothingIso (O := O) (OA := fun _ => A) (OB := fun _ => B)
    (fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact Smoothing.Reading.refl A)
    fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact Smoothing.Reading.refl B
  let s' := twoHolesSplitting.smoothingIso (O := O') (OA := fun _ => A') (OB := fun _ => B')
    (fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact Smoothing.Reading.refl A')
    fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact Smoothing.Reading.refl B'
  have hmap : ∀ C : Cobordism A A', G.map (famC C) = (((ArcDiagram.radial 0).map fun _ => C).disjointUnion
      ((ArcDiagram.radial 0).map fun _ => E)).transport s s' := fun C =>
    twoHolesSplitting.map_eq_transport _ _ _ _
      (fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact Cobordism.IsReading.refl C)
      fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact Cobordism.IsReading.refl E
  let e := (((ArcDiagram.radialIso A).symm.union (ArcDiagram.radialIso B).symm).trans s)
  let e' := (((ArcDiagram.radialIso A').symm.union (ArcDiagram.radialIso B').symm).trans s')
  refine ⟨AddMonoidHom.mk' (fun f => Cob3l.homMk (Cobordism.ofIso (a.symm.trans e)) ≫
      G.coblMap hG (fam f) ≫ Cob3l.homMk (Cobordism.ofIso (e'.symm.trans b))) (fun f g => ?_),
    fun C => ?_⟩
  · exact ((congrArg (fun x => _ ≫ x ≫ _) (hadd f g)).trans
      ((congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
        (Preadditive.comp_add _ _ _ _ _ _)))
  · have h1 : fam (Cob3l.homMk C) = fun i => Cob3l.homMk (famC C i) :=
      funext fun i => by cases i using Fin.cases <;> rfl
    have h2 : (C.disjointUnion E).transport a b =
        (G.map (famC C)).transport (e.symm.trans a) (e'.symm.trans b) := by
      conv_lhs => rw [ArcDiagram.radial_map_eq_transport C, ArcDiagram.radial_map_eq_transport E,
        ← Cobordism.transport_disjointUnion, Cobordism.transport_transport]
      rw [hmap, Cobordism.transport_transport]
      congr 1 <;>
        exact Smoothing.Iso.ext (Equiv.ext fun x => by
          simp only [e, e', Smoothing.Iso.trans, Smoothing.Iso.symm, Equiv.symm_trans_apply,
            Equiv.trans_apply, Equiv.symm_apply_apply]
          rcases x with x | x <;> rfl)
    have h3 : G.coblMap hG (fam (Cob3l.homMk C)) = Cob3l.homMk (G.map (famC C)) :=
      (congrArg (G.coblMap hG) h1).trans (G.coblMap_homMk hG (famC C))
    exact (congrArg (fun x => Cob3l.homMk (Cobordism.ofIso (a.symm.trans e)) ≫ x ≫
      Cob3l.homMk (Cobordism.ofIso (e'.symm.trans b))) h3).trans
        ((Cob3l.homMk_transport (e.symm.trans a) (e'.symm.trans b) _).symm.trans
          (congrArg Cob3l.homMk h2.symm))

/-- A homomorphism that is a map of cobordisms, on a combination of cobordisms. -/
theorem map_mapDomain {k l : ℕ} {O O' : Smoothing k} {Q Q' : Smoothing l}
    (Φ : (Cob3l.of O ⟶ Cob3l.of O') →+ (Cob3l.of Q ⟶ Cob3l.of Q'))
    (F : Cobordism O O' → Cobordism Q Q') (hΦ : ∀ C, Φ (Cob3l.homMk C) = Cob3l.homMk (F C))
    (z : Cobordism O O' →₀ ℤ) :
    (CategoryTheory.Quotient.functor (localRel l)).map (X := Cob3.freeOf Q) (Y := Cob3.freeOf Q')
        (z.mapDomain F) =
      Φ ((CategoryTheory.Quotient.functor (localRel k)).map (X := Cob3.freeOf O)
        (Y := Cob3.freeOf O') z) := by
  refine (map_eq_sum_homMk (z.mapDomain F)).trans
    (Eq.trans ?_ (congrArg Φ (map_eq_sum_homMk z)).symm)
  refine (Finsupp.sum_mapDomain_index (h := fun C n => n • Cob3l.homMk C)
    (fun _ => zero_smul ℤ _) fun _ _ _ => add_smul _ _ _).trans (Eq.trans ?_ (map_finsuppSum Φ z _).symm)
  exact Finsupp.sum_congr fun C _ => by rw [map_zsmul, hΦ]

end Cob3l

end BarNatan
