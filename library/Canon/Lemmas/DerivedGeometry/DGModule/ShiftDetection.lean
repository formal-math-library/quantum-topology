import Canon.Lemmas.DerivedGeometry.DGModule.HeartObstruction
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModulePowers
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection

/-!
# The shifts of the unit detect equivalences of modules

Maps out of the shift by `n` of the free module on one generator are the cycles of degree `n`, and
homotopic maps give homologous cycles.  So an edge of modules over which the slices under all the
shifts have extensions of sections is a quasi-isomorphism, hence invertible.

## Main results

* `DerivedGeometry.SemifreeModule.exists_hom_unitShift`: cycles give maps out of a shift.
* `DerivedGeometry.SemifreeModule.homClass_eq_iff_unitShift`: homotopic maps are the homologous
  cycles.
* `DerivedGeometry.homology_bijective_of_unitShift`: unique lifts out of one shift and the
  homology of that degree.
* `DerivedGeometry.detectsInvertible_unitShifts`: the shifts detect invertible edges.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

open DGModule (homClass homCycleOfHom)
open SSet (edgeClass)

namespace SemifreeModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {n : ℤ} {N : DGModule A}

/-- The generator of a shift of the unit is a cycle. -/
theorem d_gen_unitShift (i : ((unit A).shift n).basis) :
    ((unit A).shift n).differential i = 0 := by
  show (n.negOnePow : ℤ) • (unit A).suspend n 0 = 0
  rw [map_zero, smul_zero]

/-- The degree of the generator of a shift of the unit. -/
theorem degree_unitShift (i : ((unit A).shift n).basis) : ((unit A).shift n).degree i = n :=
  zero_add n

/-- The generator of a shift of the unit is a cycle of degree `n`. -/
theorem gen_mem_cycles_unitShift (i : ((unit A).shift n).basis) :
    (((unit A).shift n).gen i).val ∈ ((unit A).shift n).toDGModule.cycles n :=
  ⟨by have h := ((unit A).shift n).gen_mem i; rwa [degree_unitShift] at h,
    (((unit A).shift n).d_gen i).trans (d_gen_unitShift i)⟩

/-- A cycle of degree `n` is the value at the generator of a map out of the shift by `n` of the
unit. -/
theorem exists_hom_unitShift {z : N.carrier} (hz : z ∈ N.cycles n) :
    ∃ f : ((unit A).shift n).toDGModule ⟶ N,
      ∀ i, f.toLinearMap (((unit A).shift n).gen i).val = z :=
  ⟨((unit A).shift n).lift (fun _ => z)
    (fun i => (degree_unitShift (A := A) (n := n) i).symm ▸ hz.1)
    fun i => by rw [d_gen_unitShift, map_zero]; exact hz.2, fun i => lift_gen _ _ _ _ i⟩

/-- Two maps out of a shift of the unit are homotopic exactly when their values at the generator
are homologous. -/
theorem homClass_eq_iff_unitShift (f g : ((unit A).shift n).toDGModule ⟶ N)
    (i₀ : ((unit A).shift n).basis) :
    homClass (homCycleOfHom f) = homClass (homCycleOfHom g) ↔
      f.toLinearMap (((unit A).shift n).gen i₀).val -
        g.toLinearMap (((unit A).shift n).gen i₀).val ∈ N.boundaries n := by
  rw [← sub_eq_zero, ← show homClass (homCycleOfHom (f - g)) =
      homClass (homCycleOfHom f) - homClass (homCycleOfHom g) from
    (congrArg homClass (show homCycleOfHom (f - g) = homCycleOfHom f - homCycleOfHom g from
      Subtype.ext rfl)).trans (QuotientAddGroup.mk_sub _ _ _)]
  refine (DGModule.homClass_eq_zero_iff _).trans ⟨fun ⟨w, hw, hdw⟩ => ?_, fun ⟨y, hy, hyd⟩ => ?_⟩
  · refine ⟨w (((unit A).shift n).gen i₀).val,
      degree_unitShift (A := A) (n := n) i₀ ▸ hw.1 (((unit A).shift n).gen_mem _), ?_⟩
    have h := congrArg (fun t : _ →+ N.carrier => t (((unit A).shift n).gen i₀).val) hdw
    simp only [DGModule.homD_apply] at h
    rw [(gen_mem_cycles_unitShift (A := A) (n := n) i₀).2, map_zero, smul_zero,
      sub_zero] at h
    exact h
  · have hv : ∀ i, y ∈ N.deg (((unit A).shift n).degree i + (0 + 1)) := fun i => by
      rwa [degree_unitShift, zero_add]
    have hw := gradedExtend_mem (M := (unit A).shift n) (N := N) (v := fun _ => y) hv
    refine ⟨_, hw, AddMonoidHom.ext fun x => ?_⟩
    have h1 : DGModule.homD _ N (0 + 1) (((unit A).shift n).gradedExtend N (0 + 1) fun _ => y) ∈
        DGModule.gradedHom _ N (0 + 1 - 1) := DGModule.homD_mem _ _ hw
    refine apply_eq_of_support (n := 0 + 1 - 1) h1
      (show (homCycleOfHom (f - g)).1 ∈ DGModule.gradedHom _ N (0 + 1 - 1) by
        rw [add_sub_cancel_right]; exact (homCycleOfHom (f - g)).2.1) x fun i _ => ?_
    rw [DGModule.homD_apply, gradedExtend_gen, (gen_mem_cycles_unitShift (A := A) (n := n) i).2,
      map_zero, smul_zero, sub_zero, hyd]
    obtain rfl : i = i₀ := Subsingleton.elim (α := PUnit.{u + 1}) i i₀
    exact (DGModule.sub_apply f g _).symm

end SemifreeModule

open SemifreeModule

variable {k : Type u} [Field k] [CharZero k]

/-- A map of modules along which the homotopy classes of maps out of a shift of the unit lift
uniquely is bijective on the homology of that degree. -/
theorem homology_bijective_of_unitShift {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {P Q : SemifreeModule R.1.obj} {n : ℤ} (g : P.toDGModule ⟶ Q.toDGModule)
    (hlift : ∀ b : SSet.Edge (moduleObject R ((unit R.1.obj).shift n)) (moduleObject R Q),
      ∃ a : SSet.Edge (moduleObject R ((unit R.1.obj).shift n)) (moduleObject R P),
        edgeClass a ≫ edgeClass (chainMapEdge (R := R) (homCycleOfHom g)) = edgeClass b)
    (hinj : ∀ a₁ a₂ : SSet.Edge (moduleObject R ((unit R.1.obj).shift n)) (moduleObject R P),
      edgeClass a₁ ≫ edgeClass (chainMapEdge (R := R) (homCycleOfHom g)) =
        edgeClass a₂ ≫ edgeClass (chainMapEdge (R := R) (homCycleOfHom g)) →
          edgeClass a₁ = edgeClass a₂) :
    (∀ y ∈ Q.toDGModule.cycles n, ∃ x ∈ P.toDGModule.cycles n,
      g.toLinearMap x - y ∈ Q.toDGModule.boundaries n) ∧
      ∀ x ∈ P.toDGModule.cycles n, g.toLinearMap x ∈ Q.toDGModule.boundaries n →
        x ∈ P.toDGModule.boundaries n := by
  have := quasicategory_moduleCategory R
  let u₀ : ((unit R.1.obj).shift n).basis := PUnit.unit
  have comp : ∀ f : ((unit R.1.obj).shift n).toDGModule ⟶ P.toDGModule,
      edgeClass (chainMapEdge (R := R) (homCycleOfHom f)) ≫
        edgeClass (chainMapEdge (R := R) (homCycleOfHom g)) =
          edgeClass (chainMapEdge (R := R) (homCycleOfHom (f ≫ g))) := fun f =>
    (homMk_chainMapEdge_comp _ _).trans (congrArg (fun c => edgeClass (chainMapEdge (R := R) c))
      (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨f, hf⟩ := exists_hom_unitShift hy
    obtain ⟨a, ha⟩ := hlift (chainMapEdge (homCycleOfHom f))
    obtain ⟨c, rfl⟩ := exists_chainMapEdge_eq a
    obtain ⟨f', rfl⟩ := exists_homCycleOfHom_eq c
    rw [comp] at ha
    have h := (homClass_eq_iff_unitShift _ _ u₀).1 (homMk_chainMapEdge_eq_iff.1 ha)
    rw [DGModule.comp_apply, hf] at h
    exact ⟨_, DGModule.map_mem_cycles f' (gen_mem_cycles_unitShift _), h⟩
  · obtain ⟨f, hf⟩ := exists_hom_unitShift hx
    have h0 : edgeClass (chainMapEdge (R := R) (homCycleOfHom (f ≫ g))) =
        edgeClass (chainMapEdge (R := R)
          (homCycleOfHom ((0 : _ ⟶ P.toDGModule) ≫ g))) := by
      refine homMk_chainMapEdge_eq_iff.2 ((homClass_eq_iff_unitShift _ _ u₀).2 ?_)
      rw [DGModule.comp_apply, hf, DGModule.comp_apply, DGModule.zero_apply, map_zero, sub_zero]
      exact hb
    rw [← comp, ← comp] at h0
    have h := (homClass_eq_iff_unitShift _ _ u₀).1
      (homMk_chainMapEdge_eq_iff.1 (hinj _ _ h0))
    rwa [hf, DGModule.zero_apply, sub_zero] at h

/-- **The shifts of the unit detect invertible edges of modules.** -/
theorem detectsInvertible_unitShifts (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    DetectsInvertible
      (Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := by
  have := quasicategory_moduleCategory R
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  intro a b e he
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject a
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject b
  obtain ⟨c, rfl⟩ := exists_chainMapEdge_eq e
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c
  have hq : DGModule.quasiIsomorphisms R.1.obj g := fun n =>
    homology_bijective_of_unitShift g (exists_lift_of_solvesBoxes _ (he _ ⟨n, rfl⟩))
      (edgeClass_eq_of_solvesBoxes _ (he _ ⟨n, rfl⟩))
  have hinv := invertsEdge_of_moduleQuasiIsos (R := R)
    (f := moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g)
    ((moduleQuasiIsos_moduleHom_iff g).2 hq)
  exact InfinityCat.isInvertibleEdge_of_edge_eq
    (show ((SSet.Edge.mk' _).map (toModuleCategory R)).edge = _ from toModuleCategory_edge g)
    (InfinityCat.IsInvertibleEdge.map hinv (toModuleCategory R))

end DerivedGeometry
