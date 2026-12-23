import Canon.Lemmas.DerivedGeometry.DGHom.RestrictGenerators
import Canon.Lemmas.DerivedGeometry.DGModule.TopCell

/-!
# The sequence of maps out of a semifree module with a cell on top

If a semifree module `M` has one cell, of degree `d`, more than `M'`, the classes of maps out of
`M` and out of `M'` into a module `W` form an exact sequence
`Hom(M', W)_{n+1} → H_{d+n}(W) → Hom(M, W)_n → Hom(M', W)_n → H_{d-1+n}(W)`
of modules over `H₀`, whose outer maps evaluate at the differential of the cell.

## Main definitions and results

* `DerivedGeometry.DGModule.evalClass`: evaluation of classes of maps at a cycle.
* `DerivedGeometry.SemifreeModule.TopCell.cellClass`: the map from the homology at the cell.
* `DerivedGeometry.SemifreeModule.TopCell.exact_eval_cellClass`,
  `DerivedGeometry.SemifreeModule.TopCell.exact_cellClass_restrict`,
  `DerivedGeometry.SemifreeModule.TopCell.exact_restrict_eval`: exactness.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

/-- The value of a cycle of maps at a cycle of the source. -/
noncomputable def DGModule.evalCycle {M N : DGModule A.obj} {m n l : ℤ} (z : M.cycles m)
    (h : m + n = l) : homCycles M N n →+ N.cycles l :=
  AddMonoidHom.mk' (fun f => ⟨f.1 z.1, h ▸ f.2.1.1 z.2.1, by
      show N.d (f.1 z.1) = 0
      have e := DFunLike.congr_fun (show homD M N n f.1 = 0 from f.2.2) z.1
      rw [homD_apply, show M.d z.1 = 0 from z.2.2, map_zero, smul_zero, sub_zero] at e
      exact e⟩)
    fun _ _ => Subtype.ext rfl

/-- The class of the value at a cycle of a null-homotopic map is zero. -/
theorem DGModule.evalCycle_eq_zero {M N : DGModule A.obj} {m n l : ℤ} (z : M.cycles m)
    (h : m + n = l) {f : homCycles M N n} (hf : f.1 ∈ homBoundaries M N n) :
    (QuotientAddGroup.mk (evalCycle z h f) : N.homology l) = 0 := by
  obtain ⟨g, hg, e⟩ := AddSubgroup.mem_map.1 hf
  refine (mk_eq_zero_iff _).2 ⟨g z.1, ?_, ?_⟩
  · have := hg.1 z.2.1
    rwa [← add_assoc, h] at this
  · show N.d (g z.1) = f.1 z.1
    rw [← show homD M N (n + 1) g = f.1 from e, homD_apply, show M.d z.1 = 0 from z.2.2,
      map_zero, smul_zero, sub_zero]

/-- Evaluation of classes of maps at a cycle of the source. -/
noncomputable def DGModule.evalClass {M N : DGModule A.obj} {m n l : ℤ} (z : M.cycles m)
    (h : m + n = l) :
    homHomology M N n →ₗ[CommDGAlgCat.zeroHomology A] N.homology l where
  toFun := QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (evalCycle z h))
    fun _ hf => evalCycle_eq_zero z h (AddSubgroup.mem_addSubgroupOf.1 hf)
  map_add' := map_add _
  map_smul' r y := by
    obtain ⟨a, rfl⟩ : ∃ b, CommDGAlgCat.toZeroHomology A b = r := Ideal.Quotient.mk_surjective r
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (congrArg (QuotientAddGroup.lift _ _ _) (mk_smul_homClass M N n a f)).trans ?_
    exact congrArg QuotientAddGroup.mk (Subtype.ext rfl)

/-- The value of evaluation on the class of a map. -/
theorem DGModule.evalClass_homClass {M N : DGModule A.obj} {m n l : ℤ} (z : M.cycles m)
    (h : m + n = l) (f : homCycles M N n) :
    ∃ hz, evalClass z h (homClass f) = QuotientAddGroup.mk (⟨f.1 z.1, hz⟩ : N.cycles l) :=
  ⟨_, rfl⟩

namespace SemifreeModule.TopCell

variable {M' M : SemifreeModule A.obj} (T : TopCell M' M) {W : DGModule A.obj} {n : ℤ}

/-- The differential of maps at the cell. -/
theorem homD_cell (n : ℤ) (G : M.toDGModule.carrier →+ W.carrier) :
    homD M.toDGModule W n G (M.gen T.cell).val = W.d (G (M.gen T.cell).val) -
      (n.negOnePow : ℤ) • G.comp (toHomCycle T.inclHom).1 T.cellCycle.1 := by
  rw [homD_apply, M.d_gen]
  exact congrArg (fun t => _ - (n.negOnePow : ℤ) • G t)
    (T.mapDomain_boundary.symm.trans (T.inclHom_apply _).symm)

/-- Maps of one degree that agree on the smaller module and at the cell agree. -/
theorem hom_ext {f g : M.toDGModule.carrier →+ W.carrier} (hf : f ∈ gradedHom M.toDGModule W n)
    (hg : g ∈ gradedHom M.toDGModule W n)
    (h : f.comp (toHomCycle T.inclHom).1 = g.comp (toHomCycle T.inclHom).1)
    (hc : f (M.gen T.cell).val = g (M.gen T.cell).val) : f = g :=
  AddMonoidHom.ext fun x => apply_congr hf hg x fun i _ => by
    rcases eq_or_ne i T.cell with rfl | hi
    · exact hc
    · obtain ⟨j, rfl⟩ := (T.range_incl i).2 hi
      exact (comp_mapBasis_gen T.incl T.degree_incl T.differential_incl f j).symm.trans
        ((DFunLike.congr_fun h _).trans
          (comp_mapBasis_gen T.incl T.degree_incl T.differential_incl g j))

/-- A map is a cycle when its restriction is one and its differential vanishes at the cell. -/
theorem mem_homCycles {G : M.toDGModule.carrier →+ W.carrier}
    (hG : G ∈ gradedHom M.toDGModule W n)
    (h : homD M'.toDGModule W n (G.comp (toHomCycle T.inclHom).1) = 0)
    (hc : homD M.toDGModule W n G (M.gen T.cell).val = 0) : G ∈ homCycles M.toDGModule W n :=
  ⟨hG, T.hom_ext (homD_mem _ _ hG) (zero_mem _)
    ((homD_comp_cycle _ n G).symm.trans (h.trans (AddMonoidHom.zero_comp _).symm)) hc⟩

/-- The map from the homology at the cell to classes of maps. -/
noncomputable def cellClass (n : ℤ) :
    W.homology (M.degree T.cell + n) →ₗ[CommDGAlgCat.zeroHomology A]
      homHomology M.toDGModule W n where
  toFun := QuotientAddGroup.lift _ (singleValue T.cell T.differential_apply_cell n) fun v hv =>
    singleValue_eq_zero T.cell T.differential_apply_cell v hv
  map_add' := map_add _
  map_smul' r c := by
    obtain ⟨a, rfl⟩ : ∃ b, CommDGAlgCat.toZeroHomology A b = r := Ideal.Quotient.mk_surjective r
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact singleValue_smul T.cell T.differential_apply_cell a v _

/-- A representative of the image of a class at the cell. -/
theorem exists_cellClass_eq (v : W.cycles (M.degree T.cell + n)) :
    ∃ f : homCycles M.toDGModule W n, f.1.comp (toHomCycle T.inclHom).1 = 0 ∧
      f.1 (M.gen T.cell).val = v.1 ∧ homClass f = T.cellClass n (QuotientAddGroup.mk v) := by
  classical
  have hval : ∀ i, (Pi.single T.cell v.1 : M.basis → W.carrier) i ∈ W.deg (M.degree i + n) :=
    fun i => by
      rcases eq_or_ne i T.cell with rfl | h
      · simpa using v.2.1
      · simp [h]
  have hz : (M.extendDeg n (Pi.single T.cell v.1)).comp (toHomCycle T.inclHom).1 = 0 :=
    AddMonoidHom.ext fun x =>
      apply_congr (comp_mapBasis_mem _ _ _ (extendDeg_mem n hval)) (zero_mem _) x fun j _ => by
        refine (comp_mapBasis_gen T.incl T.degree_incl T.differential_incl _ j).trans ?_
        rw [extendDeg_gen]
        exact Pi.single_eq_of_ne ((T.range_incl _).1 ⟨j, rfl⟩) _
  refine ⟨⟨_, T.mem_homCycles (extendDeg_mem n hval) (by rw [hz, map_zero]) ?_⟩, hz,
    (extendDeg_gen n _ T.cell).trans (Pi.single_eq_same _ _), rfl⟩
  rw [T.homD_cell, hz, AddMonoidHom.zero_apply, smul_zero, sub_zero, extendDeg_gen,
    Pi.single_eq_same]
  exact v.2.2

/-- Exactness at the homology at the cell. -/
theorem exact_eval_cellClass (n : ℤ)
    (h : M.degree T.cell - 1 + (n + 1) = M.degree T.cell + n) :
    Function.Exact (evalClass (N := W) T.cellCycle h) (T.cellClass n) := by
  intro c
  constructor
  · intro hc
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨F, hF, hFv, hFc⟩ := T.exists_cellClass_eq v
    obtain ⟨G, hG, hGd⟩ := (homClass_eq_zero_iff F).1 (hFc.trans hc)
    have hres : G.comp (toHomCycle T.inclHom).1 ∈ homCycles M'.toDGModule W (n + 1) :=
      ⟨comp_mapBasis_mem _ _ _ hG,
        (homD_comp_cycle _ _ G).trans ((congrArg
          (fun t : M.toDGModule.carrier →+ W.carrier => t.comp (toHomCycle T.inclHom).1)
          hGd).trans hF)⟩
    let g : homCycles M'.toDGModule W (n + 1) :=
      ⟨_, AddSubgroup.zsmul_mem _ hres (-((n + 1).negOnePow : ℤ))⟩
    obtain ⟨hz, e⟩ := evalClass_homClass T.cellCycle h g
    refine ⟨homClass g, e.trans (QuotientAddGroup.eq_iff_sub_mem.2 ?_)⟩
    refine AddSubgroup.mem_addSubgroupOf.2 ⟨-(G (M.gen T.cell).val), ?_, ?_⟩
    · have := hG.1 (M.gen T.cell).mem
      rw [← add_assoc] at this
      exact neg_mem this
    · have e' := DFunLike.congr_fun hGd (M.gen T.cell).val
      rw [T.homD_cell, hFv, sub_eq_iff_eq_add] at e'
      show W.d (-(G _)) =
        -((n + 1).negOnePow : ℤ) • G.comp (toHomCycle T.inclHom).1 T.cellCycle.1 - v.1
      rw [map_neg, e', neg_smul]
      abel
  · rintro ⟨y, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨hz, e⟩ := evalClass_homClass T.cellCycle h g
    obtain ⟨F, hF, hFv, hFc⟩ := T.exists_cellClass_eq ⟨_, hz⟩
    refine (congrArg (T.cellClass n) e).trans (hFc.symm.trans ((homClass_eq_zero_iff F).2 ?_))
    obtain ⟨G, hG, hGι, hGc⟩ := exists_comp_mapBasis T.incl T.degree_incl T.differential_incl
      T.incl_injective (AddSubgroup.zsmul_mem _ g.2.1 (-((n + 1).negOnePow : ℤ))) 0
      fun _ => zero_mem _
    refine ⟨G, hG, T.hom_ext (by simpa using homD_mem _ _ hG) F.2.1 ?_ ?_⟩
    · rw [hF, ← homD_comp_cycle]
      refine (congrArg _ hGι).trans ?_
      rw [map_zsmul, show homD M'.toDGModule W (n + 1) g.1 = 0 from g.2.2, smul_zero]
    · rw [T.homD_cell, hGc _ T.cell_notMem_range, hFv]
      refine (congrArg (fun t : M'.toDGModule.carrier →+ W.carrier =>
        W.d ((0 : M.basis → W.carrier) T.cell) -
          ((n + 1).negOnePow : ℤ) • t T.cellCycle.1) hGι).trans ?_
      rw [Pi.zero_apply, map_zero, zero_sub, AddMonoidHom.smul_apply, smul_smul, mul_neg,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, neg_smul, one_smul, neg_neg]

/-- Exactness at the maps out of the larger module. -/
theorem exact_cellClass_restrict (n : ℤ) :
    Function.Exact (T.cellClass (W := W) n) (precompClass (toHomCycle T.inclHom) n) := by
  intro c
  constructor
  · intro hc
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨g, hg, hgd⟩ := (homClass_eq_zero_iff _).1 hc
    obtain ⟨G, hG, hGι, -⟩ := exists_comp_mapBasis T.incl T.degree_incl T.differential_incl
      T.incl_injective hg 0 fun _ => zero_mem _
    let f' : homCycles M.toDGModule W n := f - ⟨_, homBoundaries_le_homCycles n ⟨G, hG, rfl⟩⟩
    have hf' : f'.1.comp (toHomCycle T.inclHom).1 = 0 := by
      show (f.1 - homD _ _ (n + 1) G).comp _ = 0
      rw [AddMonoidHom.sub_comp, ← homD_comp_cycle]
      exact sub_eq_zero.2 (((congrArg _ hGι).trans hgd).symm)
    have hv : f'.1 (M.gen T.cell).val ∈ W.cycles (M.degree T.cell + n) := by
      refine ⟨f'.2.1.1 (M.gen T.cell).mem, ?_⟩
      show W.d (f'.1 (M.gen T.cell).val) = 0
      have e := DFunLike.congr_fun (show homD _ _ n f'.1 = 0 from f'.2.2) (M.gen T.cell).val
      rwa [T.homD_cell, hf', AddMonoidHom.zero_apply, smul_zero, sub_zero] at e
    obtain ⟨F, hF, hFv, hFc⟩ := T.exists_cellClass_eq ⟨_, hv⟩
    refine ⟨QuotientAddGroup.mk ⟨_, hv⟩, hFc.symm.trans ?_⟩
    rw [show F = f' from Subtype.ext (T.hom_ext F.2.1 f'.2.1 (hF.trans hf'.symm) hFv)]
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
    exact ⟨-G, neg_mem hG, by simp [f']⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨F, hF, -, hFc⟩ := T.exists_cellClass_eq v
    rw [← hFc]
    exact congrArg homClass (Subtype.ext hF)

/-- Exactness at the maps out of the smaller module. -/
theorem exact_restrict_eval (n : ℤ) {l : ℤ} (h : M.degree T.cell - 1 + n = l) :
    Function.Exact (precompClass (N := W) (toHomCycle T.inclHom) n)
      (evalClass T.cellCycle h) := by
  intro c
  constructor
  · intro hc
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨w, hw, hwd⟩ := (mk_eq_zero_iff _).1 hc
    obtain ⟨G, hG, hGι, hGc⟩ := exists_comp_mapBasis T.incl T.degree_incl T.differential_incl
      T.incl_injective f.2.1
      (fun i => if M.degree i + n = l + 1 then (n.negOnePow : ℤ) • w else 0)
      fun i => by
        split_ifs with hi
        · exact hi ▸ zsmul_mem hw _
        · exact zero_mem _
    have hd : homD M.toDGModule W n G (M.gen T.cell).val = 0 := by
      rw [T.homD_cell, hGc _ T.cell_notMem_range, if_pos (by omega)]
      refine (congrArg (fun t : M'.toDGModule.carrier →+ W.carrier =>
        W.d ((n.negOnePow : ℤ) • w) - (n.negOnePow : ℤ) • t T.cellCycle.1) hGι).trans ?_
      rw [map_zsmul, hwd]
      exact sub_self _
    exact ⟨homClass ⟨G, T.mem_homCycles hG ((congrArg _ hGι).trans f.2.2) hd⟩,
      congrArg homClass (Subtype.ext hGι)⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (mk_eq_zero_iff _).2 ⟨(n.negOnePow : ℤ) • f.1 (M.gen T.cell).val, ?_, ?_⟩
    · rw [show l + 1 = M.degree T.cell + n by omega]
      exact zsmul_mem (f.2.1.1 (M.gen T.cell).mem) _
    · have e := DFunLike.congr_fun (show homD _ _ n f.1 = 0 from f.2.2) (M.gen T.cell).val
      rw [T.homD_cell, AddMonoidHom.zero_apply, sub_eq_zero] at e
      rw [map_zsmul, e, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      rfl

end SemifreeModule.TopCell

end DerivedGeometry
