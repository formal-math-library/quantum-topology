import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCell
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.DGModule.Shift

/-!
# The homology sequence of a semifree module with a cell on top

If a semifree module `M` has one generator, of degree `d`, more than `M'` and this generator
occurs in no differential, then the homology of `M'` and of `M` and that of the algebra form an
exact sequence `H_{n+1-d}(A) → Hₙ(M') → Hₙ(M) → H_{n-d}(A) → H_{n-1}(M')`, whose outer maps
multiply with the differential of the generator.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.TopCell M' M`: the data, with `TopCell.baseChange`;
* `DerivedGeometry.SemifreeModule.TopCell.attach`, `DerivedGeometry.SemifreeModule.TopCell.coeff`;
* `DerivedGeometry.SemifreeModule.TopCell.exact_attach_incl`,
  `DerivedGeometry.SemifreeModule.TopCell.exact_incl_coeff`,
  `DerivedGeometry.SemifreeModule.TopCell.exact_coeff_attach`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- A semifree module with one cell more than another, occurring in no differential. -/
structure TopCell (M' M : SemifreeModule A.obj) where
  /-- The map of generators. -/
  incl : M'.basis → M.basis
  /-- It is injective. -/
  incl_injective : Function.Injective incl
  /-- The cell on top. -/
  cell : M.basis
  /-- All other generators come from the smaller module. -/
  range_incl : ∀ l, l ∈ Set.range incl ↔ l ≠ cell
  /-- The degrees agree. -/
  degree_incl : ∀ l, M.degree (incl l) = M'.degree l
  /-- The differentials agree. -/
  differential_incl : ∀ l, M.differential (incl l) = Finsupp.mapDomain incl (M'.differential l)
  /-- The differential of the cell. -/
  boundary : M'.basis →₀ A.obj.carrier
  /-- It is the differential of the cell. -/
  mapDomain_boundary : Finsupp.mapDomain incl boundary = M.differential cell

namespace TopCell

variable {M' M : SemifreeModule A.obj} (T : TopCell M' M)

/-- The cell is no image. -/
theorem cell_notMem_range : T.cell ∉ Set.range T.incl :=
  fun h => (T.range_incl _).1 h rfl

/-- The coefficient at the cell of an element of the smaller module is zero. -/
theorem mapDomain_apply_cell (y : M'.basis →₀ A.obj.carrier) :
    Finsupp.mapDomain T.incl y T.cell = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ T.cell_notMem_range

/-- The cell does not occur in differentials. -/
theorem differential_apply_cell (l : M.basis) : M.differential l T.cell = 0 := by
  by_cases h : l = T.cell
  · subst h
    exact not_not.1 fun h => lt_irrefl _ (M.rank_lt _ _ h)
  · obtain ⟨l', rfl⟩ := (T.range_incl l).2 h
    rw [T.differential_incl]
    exact T.mapDomain_apply_cell _

/-- The coefficient at the cell commutes with the differentials. -/
theorem extendD_apply_cell (x : M.basis →₀ A.obj.carrier) :
    extendD A.obj M.differential x T.cell = A.obj.d (x T.cell) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | single l a =>
    rw [extendD_single, Finsupp.add_apply, Finsupp.smul_apply, T.differential_apply_cell,
      smul_zero, add_zero, Finsupp.single_apply, Finsupp.single_apply]
    split <;> simp

/-- The part of an element away from the cell. -/
noncomputable def rest (x : M.basis →₀ A.obj.carrier) : M'.basis →₀ A.obj.carrier :=
  x.comapDomain T.incl T.incl_injective.injOn

/-- An element is the sum of its parts. -/
theorem mapDomain_rest_add_single (x : M.basis →₀ A.obj.carrier) :
    Finsupp.mapDomain T.incl (T.rest x) + Finsupp.single T.cell (x T.cell) = x := by
  refine Finsupp.ext fun l => ?_
  by_cases h : l = T.cell
  · subst h
    rw [Finsupp.add_apply, T.mapDomain_apply_cell, Finsupp.single_eq_same, zero_add]
  · obtain ⟨l', rfl⟩ := (T.range_incl l).2 h
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply T.incl_injective, Finsupp.single_eq_of_ne h,
      add_zero]
    rfl

/-- The part away from the cell of a homogeneous element is homogeneous. -/
theorem rest_mem {n : ℤ} {x : M.basis →₀ A.obj.carrier} (hx : x ∈ M.degSubgroup n) :
    T.rest x ∈ M'.degSubgroup n := fun l => T.degree_incl l ▸ hx (T.incl l)

/-- Elements of the smaller module are homogeneous when their images are. -/
theorem mem_of_mapDomain_mem {n : ℤ} {y : M'.basis →₀ A.obj.carrier}
    (hy : Finsupp.mapDomain T.incl y ∈ M.degSubgroup n) : y ∈ M'.degSubgroup n := fun l => by
  have h := hy (T.incl l)
  rwa [Finsupp.mapDomain_apply T.incl_injective, T.degree_incl] at h

/-- The inclusion commutes with the differentials. -/
theorem mapDomain_extendD (y : M'.basis →₀ A.obj.carrier) :
    Finsupp.mapDomain T.incl (extendD A.obj M'.differential y) =
      extendD A.obj M.differential (Finsupp.mapDomain T.incl y) :=
  (extendD_mapDomain T.incl _ _ T.differential_incl y).symm

/-- The differential of a multiple of the cell. -/
theorem extendD_single_cell (a : A.obj.carrier) :
    extendD A.obj M.differential (Finsupp.single T.cell a) =
      Finsupp.single T.cell (A.obj.d a) +
        Finsupp.mapDomain T.incl (Twist.twist A.obj a • T.boundary) := by
  rw [extendD_single, Finsupp.mapDomain_smul, T.mapDomain_boundary]

/-- The inclusion of the smaller module. -/
noncomputable def inclHom : M'.toDGModule ⟶ M.toDGModule :=
  mapBasis T.incl T.degree_incl T.differential_incl

/-- The inclusion on an element. -/
theorem inclHom_apply (y : M'.basis →₀ A.obj.carrier) :
    (T.inclHom.toLinearMap y : M.basis →₀ A.obj.carrier) = Finsupp.mapDomain T.incl y :=
  mapBasis_apply _ _ _ y

/-- The differential of the cell, as a cycle of the smaller module. -/
noncomputable def cellCycle : M'.toDGModule.cycles (M.degree T.cell - 1) :=
  ⟨T.boundary, T.mem_of_mapDomain_mem (T.mapDomain_boundary ▸ M.differential_mem T.cell),
    Finsupp.mapDomain_injective T.incl_injective ((T.mapDomain_extendD T.boundary).trans
      ((congrArg (extendD A.obj M.differential) T.mapDomain_boundary).trans
        ((M.differential_sq T.cell).trans Finsupp.mapDomain_zero.symm)))⟩

/-- Multiplication with the differential of the cell. -/
noncomputable def attach {m n : ℤ} (h : m + (M.degree T.cell - 1) = n) :
    (DGModule.self A.obj).homology m →ₗ[CommDGAlgCat.zeroHomology A] M'.toDGModule.homology n :=
  DGModule.cycleMul M'.toDGModule T.cellCycle h

/-- The coefficient at the cell of a cycle is a cycle of the algebra. -/
noncomputable def cyclesCoeff {m n : ℤ} (h : m + M.degree T.cell = n) :
    M.toDGModule.cycles n →+ (DGModule.self A.obj).cycles m :=
  AddMonoidHom.mk' (fun x => ⟨(show M.basis →₀ A.obj.carrier from x.1) T.cell,
    (eq_sub_of_add_eq h).symm ▸ (show (show M.basis →₀ A.obj.carrier from x.1) ∈
      M.degSubgroup n from x.2.1) T.cell,
    (T.extendD_apply_cell _).symm.trans
      (congrArg (fun y : M.basis →₀ A.obj.carrier => y T.cell)
        (show extendD A.obj M.differential x.1 = 0 from x.2.2))⟩)
    fun _ _ => Subtype.ext (Finsupp.add_apply _ _ _)

/-- The coefficient at the cell on homology. -/
noncomputable def coeff {m n : ℤ} (h : m + M.degree T.cell = n) :
    M.toDGModule.homology n →ₗ[CommDGAlgCat.zeroHomology A] (DGModule.self A.obj).homology m where
  toFun := QuotientAddGroup.map _ _ (T.cyclesCoeff h) fun x hx => by
    obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hx
    refine AddSubgroup.mem_map.2 ⟨(show M.basis →₀ A.obj.carrier from y) T.cell, ?_, ?_⟩
    · have h' := hy T.cell
      rwa [show n + 1 - M.degree T.cell = m + 1 by omega] at h'
    · exact (T.extendD_apply_cell _).symm.trans
        (congrArg (fun z : M.basis →₀ A.obj.carrier => z T.cell) e)
  map_add' := map_add _
  map_smul' r c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext
      (Finsupp.smul_apply (a.1 : A.obj.carrier) (show M.basis →₀ A.obj.carrier from x.1) T.cell))

/-- Exactness at the homology of the smaller module. -/
theorem exact_attach_incl {m n : ℤ} (h : m + (M.degree T.cell - 1) = n) :
    Function.Exact (T.attach h) (DGModule.homologyMapDegree T.inclHom n) := by
  intro c
  constructor
  · intro hc
    obtain ⟨⟨y, hy, hdy⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨x, hx, e⟩ := (DGModule.mk_eq_zero_iff _).1 hc
    change M.basis →₀ A.obj.carrier at x
    change M'.basis →₀ A.obj.carrier at y
    have e₁ : extendD A.obj M.differential x = Finsupp.mapDomain T.incl y :=
      e.trans (T.inclHom_apply y)
    have ha : A.obj.d (x T.cell) = 0 := by
      rw [← T.extendD_apply_cell, e₁, T.mapDomain_apply_cell]
    have hm : x T.cell ∈ A.obj.deg m := by
      have h' := hx T.cell
      rwa [show n + 1 - M.degree T.cell = m by omega] at h'
    have key : extendD A.obj M'.differential (T.rest x) +
        Twist.twist A.obj (x T.cell) • T.boundary = y := by
      refine Finsupp.mapDomain_injective T.incl_injective ?_
      rw [Finsupp.mapDomain_add, T.mapDomain_extendD, ← e₁]
      conv_rhs => rw [← T.mapDomain_rest_add_single x]
      rw [map_add, T.extendD_single_cell, ha, Finsupp.single_zero, zero_add]
    refine ⟨QuotientAddGroup.mk ⟨Twist.twist A.obj (x T.cell),
      Twist.twist_mem hm, show A.obj.d (Twist.twist A.obj _) = 0 by
        rw [Twist.d_twist, ha, map_zero, neg_zero]⟩, ?_⟩
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_map.2 ⟨T.rest x, T.rest_mem hx, ?_⟩)
    exact eq_neg_add_of_add_eq ((add_comm _ _).trans key)
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨a, ha, hda⟩, rfl⟩ := QuotientAddGroup.mk_surjective a
    change A.obj.carrier at a
    refine (DGModule.mk_eq_zero_iff _).2 ⟨Finsupp.single T.cell (Twist.twist A.obj a),
      M.single_mem (Twist.twist_mem ha) (by omega), ?_⟩
    refine (T.extendD_single_cell _).trans (Eq.trans ?_ (T.inclHom_apply _).symm)
    rw [Twist.d_twist, show A.obj.d a = 0 from hda, map_zero, neg_zero, Finsupp.single_zero,
      zero_add, Twist.twist_eq_twistPow, Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self]
    rfl

/-- Exactness at the homology of the larger module. -/
theorem exact_incl_coeff {m n : ℤ} (h : m + M.degree T.cell = n) :
    Function.Exact (DGModule.homologyMapDegree T.inclHom n) (T.coeff h) := by
  intro c
  constructor
  · intro hc
    obtain ⟨⟨x, hx, hdx⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
    change M.basis →₀ A.obj.carrier at x
    obtain ⟨a, ha, e⟩ := (DGModule.mk_eq_zero_iff _).1 hc
    change A.obj.carrier at a
    let w : M.basis →₀ A.obj.carrier := Finsupp.single T.cell a
    have hw : w ∈ M.degSubgroup (n + 1) := M.single_mem ha (by omega)
    let x' : M.basis →₀ A.obj.carrier := x - extendD A.obj M.differential w
    have hx' : x' T.cell = 0 := by
      show x T.cell - _ = 0
      rw [T.extendD_apply_cell, Finsupp.single_eq_same, sub_eq_zero]
      exact e.symm
    have hx'' : Finsupp.mapDomain T.incl (T.rest x') = x' := by
      have h' := T.mapDomain_rest_add_single x'
      rwa [hx', Finsupp.single_zero, add_zero] at h'
    have hdeg : x' ∈ M.degSubgroup n :=
      sub_mem (H := M.degSubgroup n) hx (by simpa using M.extendD_mem hw)
    have hcyc : extendD A.obj M'.differential (T.rest x') = 0 := by
      refine Finsupp.mapDomain_injective T.incl_injective ?_
      rw [T.mapDomain_extendD, hx'', Finsupp.mapDomain_zero, map_sub, M.extendD_extendD, sub_zero]
      exact hdx
    refine ⟨QuotientAddGroup.mk ⟨T.rest x', T.rest_mem hdeg, hcyc⟩, ?_⟩
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_map.2 ⟨w, hw, ?_⟩)
    refine eq_neg_add_of_add_eq ?_
    refine (congrArg (· + extendD A.obj M.differential w)
      ((T.inclHom_apply _).trans hx'')).trans ?_
    exact sub_add_cancel x _
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (DGModule.mk_eq_zero_iff _).2 ⟨0, zero_mem _, ?_⟩
    refine (map_zero _).trans
      (Eq.trans (T.mapDomain_apply_cell (show M'.basis →₀ A.obj.carrier from y.1)).symm ?_)
    exact congrArg (fun z : M.basis →₀ A.obj.carrier => z T.cell) (T.inclHom_apply y.1).symm

/-- Exactness at the homology of the algebra. -/
theorem exact_coeff_attach {m n n' : ℤ} (h : m + M.degree T.cell = n)
    (h' : m + (M.degree T.cell - 1) = n') :
    Function.Exact (T.coeff h) (T.attach h') := by
  intro c
  constructor
  · intro hc
    obtain ⟨⟨a, ha, hda⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨w, hw, e⟩ := (DGModule.mk_eq_zero_iff _).1 hc
    change A.obj.carrier at a
    change M'.basis →₀ A.obj.carrier at w
    have e₁ : extendD A.obj M'.differential w = a • T.boundary := e
    let x : M.basis →₀ A.obj.carrier := Finsupp.single T.cell a -
      Finsupp.mapDomain T.incl ((m.negOnePow : ℤ) • w)
    have hx : x ∈ M.degSubgroup n := by
      refine sub_mem (M.single_mem ha h) ?_
      have h'' := T.inclHom.map_mem (zsmul_mem hw (m.negOnePow : ℤ))
      rw [show n' + 1 = n by omega] at h''
      exact (T.inclHom_apply _) ▸ h''
    have hdx : extendD A.obj M.differential x = 0 := by
      rw [map_sub, T.extendD_single_cell, ← T.mapDomain_extendD, map_zsmul, e₁,
        show A.obj.d a = 0 from hda, Finsupp.single_zero, zero_add,
        Twist.twist_apply (show a ∈ A.obj.deg m from ha),
        smul_assoc, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨x, hx, hdx⟩, congrArg QuotientAddGroup.mk (Subtype.ext ?_)⟩
    show x T.cell = a
    rw [Finsupp.sub_apply, Finsupp.single_eq_same, T.mapDomain_apply_cell, sub_zero]
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨x, hx, hdx⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    change M.basis →₀ A.obj.carrier at x
    have hc : x T.cell ∈ A.obj.deg m :=
      (eq_sub_of_add_eq h).symm ▸ hx T.cell
    have key : extendD A.obj M'.differential (T.rest x) +
        Twist.twist A.obj (x T.cell) • T.boundary = 0 := by
      refine Finsupp.mapDomain_injective T.incl_injective ?_
      have hd : extendD A.obj M.differential x = 0 := hdx
      have ha : A.obj.d (x T.cell) = 0 := by
        rw [← T.extendD_apply_cell, hd, Finsupp.zero_apply]
      rw [← T.mapDomain_rest_add_single x, map_add, T.extendD_single_cell, ha,
        Finsupp.single_zero, zero_add, ← T.mapDomain_extendD, ← Finsupp.mapDomain_add] at hd
      exact hd.trans Finsupp.mapDomain_zero.symm
    refine (DGModule.mk_eq_zero_iff _).2
      ⟨-((m.negOnePow : ℤ) • T.rest x), neg_mem (zsmul_mem ?_ _), ?_⟩
    · rw [show n' + 1 = n by omega]
      exact T.rest_mem hx
    · show extendD A.obj M'.differential (-((m.negOnePow : ℤ) • T.rest x)) =
        x T.cell • T.boundary
      rw [map_neg, map_zsmul, eq_neg_of_add_eq_zero_left key, smul_neg, neg_neg,
        Twist.twist_apply hc, smul_assoc, smul_smul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_smul]

/-- The base change of the data. -/
noncomputable def baseChange (φ : A.obj ⟶ B.obj) :
    TopCell (A := B) (M'.baseChange φ) (M.baseChange φ) where
  incl := T.incl
  incl_injective := T.incl_injective
  cell := T.cell
  range_incl := T.range_incl
  degree_incl := T.degree_incl
  differential_incl l :=
    (congrArg (fun v : M.basis →₀ A.obj.carrier => v.mapRange φ.toAlgHom (map_zero _))
      (T.differential_incl l)).trans
      (Finsupp.mapDomain_mapRange _ _ _ _ (map_add φ.toAlgHom)).symm
  boundary := M'.toBaseChange φ T.boundary
  mapDomain_boundary :=
    (Finsupp.mapDomain_mapRange _ _ _ _ (map_add φ.toAlgHom)).trans
      (congrArg (fun v : M.basis →₀ A.obj.carrier => v.mapRange φ.toAlgHom (map_zero _))
        T.mapDomain_boundary)

end TopCell

end DerivedGeometry.SemifreeModule
