import Canon.DerivedGeometry.QuasiSmooth.DerivedFibre
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyLifting
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Cell
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.CellComplement
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.CoordinateRegular
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Cells bounding coordinates

For cycles `t₁, …, t_m` among the free generators of degree zero of a semifree algebra `U`, the
algebra `U[e₁, …, e_m]` with `d eᵢ = tᵢ` computes `U ⧸ (t₁, …, t_m)`: a map out of it that kills
the cells is bijective on homology exactly when its restriction to `U` induces a bijection from
the homology of `U ⧸ (t₁, …, t_m)`.  So a presentation of a derived fibre gives such a map.

* `DerivedGeometry.coordinateCells`: the cells;
* `DerivedGeometry.exists_isCellComplement_coordinateCells`: the acyclic complement;
* `DerivedGeometry.isHomologyBijective_coordinateCells_iff`: the comparison;
* `DerivedGeometry.DerivedFibrePresentation.isHomologyBijective_cellMap`: the fibre.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {U A : CommDGAlgCat.{u} k} {m : ℕ}

/-- Cells of degree one bounding cycles of degree zero. -/
noncomputable abbrev coordinateCells (t : Fin m → zeroCycles U) : CellExtension U :=
  CellExtension.ofCycles U (ι := ULift.{u} (Fin m)) (fun _ => 1) (fun j => (t j.down).1)
    (fun j => by simpa using (t j.down).2.1) fun j => (t j.down).2.2

theorem d_gen_coordinateCells (t : Fin m → zeroCycles U) (j : Fin m) :
    (coordinateCells t).total.obj.d ((coordinateCells t).gen (ULift.up j)) =
      (coordinateCells t).incl.hom.toAlgHom (t j).1 :=
  CellExtension.ofCycles_d_gen _ _ _ _ (ULift.up j)

/-- Without cycles there are no cells. -/
noncomputable def coordinateCellsZero (t : Fin 0 → zeroCycles U) :
    U ≅ (coordinateCells t).total where
  hom := (coordinateCells t).incl
  inv := CellExtension.liftCycles _ _ _ _ (𝟙 U) (y := fun j => j.down.elim0)
    (fun j => j.down.elim0) fun j => j.down.elim0
  hom_inv_id := CellExtension.incl_liftCycles _ _ _ _ _ _ _
  inv_hom_id := CellExtension.hom_ext
    (by rw [← Category.assoc, CellExtension.incl_liftCycles, Category.id_comp, Category.comp_id])
    fun j => j.down.elim0

section Succ

variable (t : Fin (m + 1) → zeroCycles U)

/-- The last cycle, in the cells of the others. -/
noncomputable abbrev lastCycle : zeroCycles (coordinateCells (Fin.init t)).total :=
  zeroCyclesMap (coordinateCells (Fin.init t)).incl (t (Fin.last m))

omit [Algebra ℚ k] in
theorem mem_deg_sub_one {B : CommDGAlgCat.{u} k} (z : zeroCycles B) (_ : PUnit.{u + 1}) :
    z.1 ∈ B.obj.deg (((1 : ℕ) : ℤ) - 1) := by
  simpa using z.2.1

/-- The cell of the last cycle over the cells of the others. -/
noncomputable abbrev lastCell : CellExtension (coordinateCells (Fin.init t)).total :=
  oneCell (lastCycle t).2.1 (lastCycle t).2.2

/-- The cells of the first cycles among all cells. -/
noncomputable def initCellsMap : (coordinateCells (Fin.init t)).total ⟶ (coordinateCells t).total :=
  CellExtension.liftCycles _ _ _ _ (coordinateCells t).incl
    (y := fun j => (coordinateCells t).gen (ULift.up j.down.castSucc))
    (fun _ => (coordinateCells t).gen_mem _) fun j => d_gen_coordinateCells t j.down.castSucc

theorem incl_initCellsMap :
    (coordinateCells (Fin.init t)).incl ≫ initCellsMap t = (coordinateCells t).incl :=
  CellExtension.incl_liftCycles _ _ _ _ _ _ _

theorem initCellsMap_gen (j : ULift.{u} (Fin m)) :
    (initCellsMap t).hom.toAlgHom ((coordinateCells (Fin.init t)).gen j) =
      (coordinateCells t).gen (ULift.up j.down.castSucc) :=
  CellExtension.liftCycles_gen _ _ _ _ _ _ _ j

/-- The cells in the order of the cycles. -/
noncomputable def stackedGen : Fin (m + 1) → (lastCell t).total.obj.carrier :=
  Fin.lastCases ((lastCell t).gen PUnit.unit)
    fun j => (lastCell t).incl.hom.toAlgHom ((coordinateCells (Fin.init t)).gen (ULift.up j))

theorem stackedGen_last : stackedGen t (Fin.last m) = (lastCell t).gen PUnit.unit :=
  Fin.lastCases_last

theorem stackedGen_castSucc (j : Fin m) :
    stackedGen t j.castSucc =
      (lastCell t).incl.hom.toAlgHom ((coordinateCells (Fin.init t)).gen (ULift.up j)) :=
  Fin.lastCases_castSucc j

theorem stackedGen_mem (j : Fin (m + 1)) : stackedGen t j ∈ (lastCell t).total.obj.deg 1 := by
  induction j using Fin.lastCases with
  | last => rw [stackedGen_last]; exact oneCellGen_mem _ _
  | cast j =>
    rw [stackedGen_castSucc]
    exact (lastCell t).incl.hom.map_mem
      (by simpa using (coordinateCells (Fin.init t)).gen_mem (ULift.up j))

theorem d_stackedGen (j : Fin (m + 1)) :
    (lastCell t).total.obj.d (stackedGen t j) =
      ((coordinateCells (Fin.init t)).incl ≫ (lastCell t).incl).hom.toAlgHom (t j).1 := by
  induction j using Fin.lastCases with
  | last => rw [stackedGen_last]; exact d_oneCellGen _ _
  | cast j =>
    rw [stackedGen_castSucc, ← (lastCell t).incl.hom.map_d, d_gen_coordinateCells]
    rfl

/-- All cells from the stack. -/
noncomputable def unstackCells : (lastCell t).total ⟶ (coordinateCells t).total :=
  CellExtension.liftCycles (fun _ : PUnit.{u + 1} => 1) (fun _ => (lastCycle t).1)
    (mem_deg_sub_one (lastCycle t)) (fun _ => (lastCycle t).2.2) (initCellsMap t)
    (y := fun _ => (coordinateCells t).gen (ULift.up (Fin.last m)))
    (fun _ => (coordinateCells t).gen_mem _) fun _ =>
      (d_gen_coordinateCells t _).trans
        (congrArg (fun g : U ⟶ (coordinateCells t).total => g.hom.toAlgHom (t (Fin.last m)).1)
          (incl_initCellsMap t)).symm

/-- The stack from all cells. -/
noncomputable def stackCells : (coordinateCells t).total ⟶ (lastCell t).total :=
  CellExtension.liftCycles _ _ _ _ ((coordinateCells (Fin.init t)).incl ≫ (lastCell t).incl)
    (y := fun j => stackedGen t j.down) (fun j => by simpa using stackedGen_mem t j.down)
    fun j => d_stackedGen t j.down

theorem incl_unstackCells : (lastCell t).incl ≫ unstackCells t = initCellsMap t :=
  CellExtension.incl_liftCycles (fun _ : PUnit.{u + 1} => 1) (fun _ => (lastCycle t).1)
    (mem_deg_sub_one (lastCycle t)) (fun _ => (lastCycle t).2.2) (initCellsMap t) _ _

theorem unstackCells_gen (p : PUnit.{u + 1}) :
    (unstackCells t).hom.toAlgHom ((lastCell t).gen p) =
      (coordinateCells t).gen (ULift.up (Fin.last m)) :=
  CellExtension.liftCycles_gen (fun _ : PUnit.{u + 1} => 1) (fun _ => (lastCycle t).1)
    (mem_deg_sub_one (lastCycle t)) (fun _ => (lastCycle t).2.2) (initCellsMap t) _ _ p

theorem unstackCells_incl_gen (j : ULift.{u} (Fin m)) :
    (unstackCells t).hom.toAlgHom
        ((lastCell t).incl.hom.toAlgHom ((coordinateCells (Fin.init t)).gen j)) =
      (coordinateCells t).gen (ULift.up j.down.castSucc) :=
  (congrArg (fun g : (coordinateCells (Fin.init t)).total ⟶ (coordinateCells t).total =>
    g.hom.toAlgHom ((coordinateCells (Fin.init t)).gen j)) (incl_unstackCells t)).trans
      (initCellsMap_gen t j)

theorem incl_stackCells : (coordinateCells t).incl ≫ stackCells t =
    (coordinateCells (Fin.init t)).incl ≫ (lastCell t).incl :=
  CellExtension.incl_liftCycles _ _ _ _ _ _ _

theorem stackCells_gen (j : ULift.{u} (Fin (m + 1))) :
    (stackCells t).hom.toAlgHom ((coordinateCells t).gen j) = stackedGen t j.down :=
  CellExtension.liftCycles_gen _ _ _ _ _ _ _ j

/-- Cells may be attached one at a time. -/
noncomputable def coordinateCellsSucc : (lastCell t).total ≅ (coordinateCells t).total where
  hom := unstackCells t
  inv := stackCells t
  hom_inv_id := by
    refine CellExtension.hom_ext ?_ fun p => ?_
    · rw [← Category.assoc, incl_unstackCells, Category.comp_id]
      refine CellExtension.hom_ext ?_ fun j => ?_
      · rw [← Category.assoc, incl_initCellsMap, incl_stackCells]
      · show (stackCells t).hom.toAlgHom ((initCellsMap t).hom.toAlgHom _) = _
        rw [initCellsMap_gen, stackCells_gen, stackedGen_castSucc]
    · show (stackCells t).hom.toAlgHom ((unstackCells t).hom.toAlgHom _) = _
      rw [unstackCells_gen, stackCells_gen, stackedGen_last]
      rfl
  inv_hom_id := by
    refine CellExtension.hom_ext ?_ fun ⟨j⟩ => ?_
    · rw [← Category.assoc, incl_stackCells, Category.assoc, incl_unstackCells, incl_initCellsMap,
        Category.comp_id]
    · show (unstackCells t).hom.toAlgHom ((stackCells t).hom.toAlgHom _) = _
      rw [stackCells_gen]
      induction j using Fin.lastCases with
      | last => rw [stackedGen_last, unstackCells_gen]; rfl
      | cast j => rw [stackedGen_castSucc, unstackCells_incl_gen]; rfl

end Succ

/-- **The Koszul complex of coordinates.** The cells bounding generators of degree zero have an
acyclic complement modulo the ideal of these generators. -/
theorem exists_isCellComplement_coordinateCells (G : FreeGenerators U) :
    ∀ {m : ℕ} (t : Fin m → zeroCycles U) (σ : Fin m → G.Index), Function.Injective σ →
      (∀ l, G.gen (σ l) = (t l).1 ∧ G.degree (σ l) = 0) →
      ∃ M, IsCellComplement (coordinateCells t).incl (Ideal.span (Set.range fun l => (t l).1))
        (Set.range (coordinateCells t).gen) M
  | 0, t, _, _, _ => by
    have h₀ : IsCellComplement (𝟙 U) (Ideal.span (Set.range fun l => (t l).1)) ∅ ⊥ := by
      refine ⟨fun x hx => ?_, fun a x hx => ?_, fun a => ?_, fun x => ⟨x, ?_⟩,
        fun x hx _ => ⟨0, zero_mem _, ?_⟩, fun T _ _ x hx => ?_⟩
      · rw [(Submodule.mem_bot k).1 hx, map_zero]
        exact zero_mem _
      · rw [(Submodule.mem_bot k).1 hx, mul_zero]
        exact zero_mem _
      · rw [Set.range_eq_empty, Ideal.span_empty]
        rfl
      · exact (Submodule.mem_bot k).2 (sub_self x)
      · rw [map_zero, (Submodule.mem_bot k).1 hx]
      · rw [(Submodule.mem_bot k).1 hx, map_zero]
    exact ⟨_, h₀.of_iso (coordinateCellsZero t) (by simp)⟩
  | m + 1, t, σ, hσ, hgen => by
    obtain ⟨M, hM⟩ := exists_isCellComplement_coordinateCells G (Fin.init t) (σ ∘ Fin.castSucc)
      (hσ.comp (Fin.castSucc_injective m)) fun l => hgen l.castSucc
    have hI : Ideal.span (Set.range fun l => (Fin.init t l).1) =
        Ideal.span (G.gen '' Set.range (σ ∘ Fin.castSucc)) := by
      rw [← Set.range_comp]
      exact congrArg (fun g => Ideal.span (Set.range g)) (funext fun l => (hgen l.castSucc).1.symm)
    have hreg : ∀ a, (t (Fin.last m)).1 * a ∈ Ideal.span (Set.range fun l => (Fin.init t l).1) →
        a ∈ Ideal.span (Set.range fun l => (Fin.init t l).1) := by
      rw [hI, ← (hgen _).1]
      refine fun a => G.mem_span_of_gen_mul_mem (hgen _).2 ?_ ?_
      · rintro _ ⟨l, rfl⟩
        exact (hgen l.castSucc).2
      · rintro ⟨l, hl⟩
        exact l.castSucc_lt_last.ne (hσ hl)
    obtain ⟨M', hM'⟩ := hM.oddCell
      (ψ := (lastCell t).incl) (oneCell_isOddCell _ _)
      (t (Fin.last m)).2.2 (t (Fin.last m)).2.1
      (fun a => (mul_comm_of_deg_zero (t (Fin.last m)).2.1 a).symm) hreg
    have hspan : Ideal.span {(t (Fin.last m)).1} ⊔
        Ideal.span (Set.range fun l => (Fin.init t l).1) =
        Ideal.span (Set.range fun l => (t l).1) := by
      rw [← Ideal.span_union]
      refine congrArg Ideal.span (Set.ext fun x => ?_)
      simp [Fin.exists_fin_succ', Fin.init, eq_comm, or_comm]
    have hincl : ((coordinateCells (Fin.init t)).incl ≫ (lastCell t).incl) ≫
        (coordinateCellsSucc t).hom = (coordinateCells t).incl := by
      rw [Category.assoc]
      exact (congrArg (_ ≫ ·) (incl_unstackCells t)).trans (incl_initCellsMap t)
    replace hM' : IsCellComplement _ (Ideal.span (Set.range fun l => (t l).1)) _ M' := hspan ▸ hM'
    refine ⟨_, hincl ▸ hM'.of_iso (coordinateCellsSucc t) ?_⟩
    rintro _ ⟨_, rfl | ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, (unstackCells_gen t _).symm⟩
    · exact ⟨_, (unstackCells_incl_gen t j).symm⟩

omit [Algebra ℚ k] in
/-- A map that kills some elements kills their ideal. -/
theorem map_eq_zero_of_mem_span {g : U ⟶ A} {t : Set U.obj.carrier}
    (hg : ∀ x ∈ t, g.hom.toAlgHom x = 0) {a : U.obj.carrier} (ha : a ∈ Ideal.span t) :
    g.hom.toAlgHom a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hg x hx
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul b x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- The conditions under which `g` computes the homology of `U ⧸ (t)` and those under which a
map out of the cells that extends `g` by zero is bijective on homology agree. -/
theorem isHomologyBijective_coordinateCells_iff (t : Fin m → zeroCycles U)
    (ht : IsPartOfGenerators U fun i => (t i).1) (g : U ⟶ A)
    (T : (coordinateCells t).total ⟶ A) (hT : (coordinateCells t).incl ≫ T = g)
    (hgen : ∀ j, T.hom.toAlgHom ((coordinateCells t).gen j) = 0) :
    IsHomologyBijective T ↔
      (∀ n : ℤ, ∀ y : A.obj.carrier, y ∈ (DGModule.self A.obj).cycles n →
        ∃ x ∈ U.obj.deg n, U.obj.d x ∈ Ideal.span (Set.range fun i => (t i).1) ∧
          g.hom.toAlgHom x - y ∈ (DGModule.self A.obj).boundaries n) ∧
      ∀ n : ℤ, ∀ x ∈ U.obj.deg n, U.obj.d x ∈ Ideal.span (Set.range fun i => (t i).1) →
        g.hom.toAlgHom x ∈ (DGModule.self A.obj).boundaries n →
        ∃ w ∈ U.obj.deg (n + 1), x - U.obj.d w ∈ Ideal.span (Set.range fun i => (t i).1) := by
  classical
  obtain ⟨ι, o, v, deg, hv, ⟨b, hb⟩, σ, hσ, hval⟩ := ht
  let G : FreeGenerators U := ⟨ι, o, v, deg, hv, b, hb⟩
  obtain ⟨M, hM⟩ := exists_isCellComplement_coordinateCells G t σ hσ hval
  let I := Ideal.span (Set.range fun i => (t i).1)
  let φ := (coordinateCells t).incl
  have hTφ : ∀ a, T.hom.toAlgHom (φ.hom.toAlgHom a) = g.hom.toAlgHom a := fun a =>
    congrArg (fun f : U ⟶ A => f.hom.toAlgHom a) hT
  have hgt : ∀ x ∈ Set.range (fun i => (t i).1), g.hom.toAlgHom x = 0 := by
    rintro _ ⟨i, rfl⟩
    rw [← hTφ, ← d_gen_coordinateCells, T.hom.map_d, hgen, map_zero]
  have hTM : ∀ x ∈ M, T.hom.toAlgHom x = 0 :=
    hM.killed T (fun a ha => (hTφ a).trans (map_eq_zero_of_mem_span hgt ha))
      (by rintro _ ⟨j, rfl⟩; exact hgen j)
  have hhom : I.IsHomogeneous U.obj.deg :=
    Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨0, (t i).2.1⟩)
  have hd : ∀ a, φ.hom.toAlgHom (U.obj.d a) ∈ M ↔ U.obj.d a ∈ I := fun a => hM.map_mem_iff _
  constructor
  · rintro ⟨hsurj, hinj⟩
    refine ⟨fun n y hy => ?_, fun n x hx hdx hgx => ?_⟩
    · obtain ⟨a, c, ha, hac⟩ := hsurj y hy.2
      obtain ⟨x, hx⟩ := hM.exists_sub_mem a
      have hgx : g.hom.toAlgHom x = T.hom.toAlgHom a := by
        rw [← hTφ, ← sub_eq_zero, ← map_sub, ← neg_sub a, map_neg, hTM _ hx, neg_zero]
      have hdI : U.obj.d x ∈ I := by
        rw [← hd, φ.hom.map_d]
        simpa [ha] using neg_mem (hM.d_mem _ hx)
      refine ⟨_, SetLike.coe_mem (decompose U.obj.deg x n), ?_, ?_⟩
      · rw [d_decompose]
        exact hhom _ hdI
      · refine ⟨_, SetLike.coe_mem (decompose A.obj.deg (-c) (n + 1)), ?_⟩
        change A.obj.d _ = g.hom.toAlgHom _ - y
        rw [d_decompose, map_decompose, hgx, add_sub_cancel_right,
          ← decompose_of_mem_same A.obj.deg (show y ∈ A.obj.deg n from hy.1), ← hac, map_neg,
          decompose_add, DirectSum.add_apply, AddMemClass.coe_add, decompose_neg]
        simp only [sub_add_cancel_left]
        rfl
    · obtain ⟨m', hm', hdm⟩ := hM.exists_bound _ ((hd x).2 hdx)
        (by rw [← φ.hom.map_d, U.obj.d_d, map_zero])
      obtain ⟨c, -, hc⟩ := hgx
      obtain ⟨e, he⟩ := hinj (φ.hom.toAlgHom x - m')
        (by rw [map_sub, ← φ.hom.map_d, hdm, sub_self])
        ⟨c, hc.trans (by rw [map_sub, hTM _ hm', sub_zero, hTφ])⟩
      obtain ⟨w, hw⟩ := hM.exists_sub_mem e
      have hxw : x - U.obj.d w ∈ I := by
        rw [← hM.map_mem_iff, map_sub, φ.hom.map_d]
        convert add_mem hm' (hM.d_mem _ hw) using 1
        rw [map_sub, he]
        abel
      refine ⟨_, SetLike.coe_mem (decompose U.obj.deg w (n + 1)), ?_⟩
      have h := hhom n hxw
      have hdw := d_decompose w (n + 1)
      rw [add_sub_cancel_right] at hdw
      rwa [decompose_sub, DFinsupp.sub_apply, AddSubgroupClass.coe_sub,
        decompose_of_mem_same _ hx, ← hdw] at h
  · rintro ⟨hsurj, hinj⟩
    refine ⟨fun y hy => ?_, fun a ha => ?_⟩
    · have hcomp : ∀ n, ∃ a c, (coordinateCells t).total.obj.d a = 0 ∧
          T.hom.toAlgHom a + A.obj.d c = decompose A.obj.deg y n := by
        intro n
        obtain ⟨x, -, hdx, c, -, hc⟩ := hsurj n (decompose A.obj.deg y n)
          ⟨SetLike.coe_mem _, show A.obj.d _ = 0 by rw [d_decompose, hy, decompose_zero]; rfl⟩
        obtain ⟨c, rfl⟩ : ∃ c' : A.obj.carrier, c' = c := ⟨c, rfl⟩
        obtain ⟨m', hm', hdm⟩ := hM.exists_bound _ ((hd x).2 hdx)
          (by rw [← φ.hom.map_d, U.obj.d_d, map_zero])
        refine ⟨φ.hom.toAlgHom x - m', -c, by rw [map_sub, ← φ.hom.map_d, hdm, sub_self], ?_⟩
        change A.obj.d c = _ at hc
        rw [map_neg, hc, map_sub, hTM _ hm', sub_zero, hTφ]
        abel
      choose a c ha hac using hcomp
      refine ⟨∑ n ∈ (decompose A.obj.deg y).support, a n,
        ∑ n ∈ (decompose A.obj.deg y).support, c n, ?_, ?_⟩
      · rw [map_sum]
        exact Finset.sum_eq_zero fun n _ => ha n
      · rw [map_sum, map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun n _ => hac n,
          sum_support_decompose]
    · rintro ⟨c, hc⟩
      obtain ⟨x, hx⟩ := hM.exists_sub_mem a
      have hdI : U.obj.d x ∈ I := by
        rw [← hd, φ.hom.map_d]
        simpa [ha] using neg_mem (hM.d_mem _ hx)
      have hgx : g.hom.toAlgHom x = A.obj.d c := by
        rw [hc, ← hTφ, ← sub_eq_zero, ← map_sub, ← neg_sub a, map_neg, hTM _ hx, neg_zero]
      have hcomp : ∀ n, ∃ w, (decompose U.obj.deg x n : U.obj.carrier) - U.obj.d w ∈ I := by
        intro n
        obtain ⟨w, -, hw⟩ := hinj n _ (SetLike.coe_mem (decompose U.obj.deg x n))
          (by rw [d_decompose]; exact hhom _ hdI)
          ⟨_, SetLike.coe_mem (decompose A.obj.deg c (n + 1)), by
            change A.obj.d _ = _
            rw [d_decompose, add_sub_cancel_right, map_decompose, hgx]⟩
        exact ⟨w, hw⟩
      choose w hw using hcomp
      let w' := ∑ n ∈ (decompose U.obj.deg x).support, w n
      have hxw : x - U.obj.d w' ∈ I := by
        nth_rewrite 1 [← sum_support_decompose U.obj.deg x]
        rw [map_sum, ← Finset.sum_sub_distrib]
        exact Submodule.sum_mem _ fun n _ => hw n
      obtain ⟨q, -, hq⟩ := hM.exists_bound (a - (coordinateCells t).total.obj.d (φ.hom.toAlgHom w'))
        (by
          have h := add_mem hx ((hM.map_mem_iff _).2 hxw)
          rwa [map_sub, φ.hom.map_d, sub_add_sub_cancel] at h)
        (by rw [map_sub, ha, (coordinateCells t).total.obj.d_d, sub_zero])
      exact ⟨φ.hom.toAlgHom w' + q, by rw [map_add, hq, add_sub_cancel]⟩

namespace DerivedFibrePresentation

variable {R : Type u} [CommRing R] [Algebra k R] {φ : Fin m → R}
  {A : {A : CommDGAlgCat.{u} k // IsSemifree A}} {θ : R →ₐ[k] A.1.zeroHomology}
  (P : DerivedFibrePresentation φ A θ)

/-- The coordinates of a presentation, as cycles. -/
noncomputable abbrev coordinates (i : Fin m) : zeroCycles P.model.1 :=
  zeroCyclesMap P.equations (polynomialCycle i)

/-- The map from the cells bounding the coordinates to the algebra of the fibre. -/
noncomputable def cellMap : (coordinateCells P.coordinates).total ⟶ A.1 :=
  CellExtension.liftCycles _ _ _ _ P.map (y := fun _ => 0) (fun _ => zero_mem _)
    fun j => (map_zero _).trans (P.map_equations j.down).symm

theorem incl_cellMap : (coordinateCells P.coordinates).incl ≫ P.cellMap = P.map :=
  CellExtension.incl_liftCycles _ _ _ _ _ _ _

theorem cellMap_gen (j : ULift.{u} (Fin m)) :
    P.cellMap.hom.toAlgHom ((coordinateCells P.coordinates).gen j) = 0 :=
  CellExtension.liftCycles_gen _ _ _ _ _ _ _ j

/-- **The algebra of a derived fibre is the model with cells bounding the coordinates.** -/
theorem isHomologyBijective_cellMap : IsHomologyBijective P.cellMap :=
  (isHomologyBijective_coordinateCells_iff P.coordinates P.equations_free P.map P.cellMap
    P.incl_cellMap P.cellMap_gen).2 ⟨P.map_surjective, P.map_injective⟩

end DerivedFibrePresentation

end DerivedGeometry
