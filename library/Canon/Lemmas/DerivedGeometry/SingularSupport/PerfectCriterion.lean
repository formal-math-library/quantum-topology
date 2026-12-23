import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCell
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.SingularSupport.ResidueExactness

/-!
# Perfect modules from vanishing at the closed points

A semifree module over a connective algebra whose cocycles lift in degrees above `N`, with
finitely many generators of degree at most `N`, is a retract up to homotopy of the module on
these generators: the projection to the quotient by them is null-homotopic.  By lifting of
cocycles this holds when the base changes to the residue fields of `H₀` have no homology above
`N`, the generators of each degree being finitely many.

* `DerivedGeometry.SemifreeModule.isRetractOfFinite_of_liftsCocycles`: the retraction.
* `DerivedGeometry.SemifreeModule.isRetractOfFinite_of_residue_vanishing`: the criterion.
-/

universe u v

open CategoryTheory DerivedGeometry.DGModule

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {F : SemifreeModule A} {S : Set F.basis}

/-- The differential of the quotient by a closed set of generators commutes with the projection. -/
theorem subtypeDomain_extendD (hS : F.IsCellClosed S) (x : F.basis →₀ A.carrier) :
    (extendD A F.differential x).subtypeDomain (· ∉ S) =
      extendD A (fun i : {i : F.basis // i ∉ S} => (F.differential i.1).subtypeDomain (· ∉ S))
        (x.subtypeDomain (· ∉ S)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Finsupp.subtypeDomain_add, hx, hy]
  | single i c =>
    classical
    rw [extendD_single]
    rw [Finsupp.subtypeDomain_add]
    by_cases hi : i ∈ S
    · have h₁ : ∀ a : A.carrier, (Finsupp.single i a).subtypeDomain (· ∉ S) = 0 := fun a =>
        Finsupp.ext fun j => Finsupp.single_eq_of_ne fun e : (j : F.basis) = i => j.2 (e ▸ hi)
      have h₂ : (F.differential i).subtypeDomain (· ∉ S) = 0 :=
        Finsupp.ext fun j => not_not.1 fun h => j.2 (hS hi h)
      rw [h₁, h₁, zero_add]
      refine Eq.trans ?_ (map_zero _).symm
      refine Finsupp.ext fun j => ?_
      change Twist.twist A c * F.differential i j = 0
      rw [show F.differential i j = 0 from DFunLike.congr_fun h₂ j, mul_zero]
    · have h₁ : ∀ a : A.carrier, (Finsupp.single i a).subtypeDomain (· ∉ S) =
          Finsupp.single (⟨i, hi⟩ : {i : F.basis // i ∉ S}) a := fun a => Finsupp.ext fun j => by
        change Finsupp.single i a j.1 = _
        rw [Finsupp.single_apply, Finsupp.single_apply]
        exact if_congr ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩ rfl rfl
      rw [h₁, h₁, extendD_single]
      exact congrArg (_ + ·) (Finsupp.ext fun j => rfl)

variable (F S) in
/-- The quotient by a closed set of generators. -/
@[reducible] noncomputable def cellQuotient (hS : F.IsCellClosed S) : SemifreeModule A where
  basis := {i : F.basis // i ∉ S}
  degree i := F.degree i.1
  rank i := F.rank i.1
  differential i := (F.differential i.1).subtypeDomain (· ∉ S)
  differential_mem i j := F.differential_mem i.1 j.1
  rank_lt i j h := F.rank_lt i.1 j.1 h
  differential_sq i := by
    refine (subtypeDomain_extendD hS _).symm.trans ?_
    rw [F.differential_sq]
    exact Finsupp.subtypeDomain_zero

/-- The projection to the quotient by a closed set of generators. -/
noncomputable def cellProj (hS : F.IsCellClosed S) :
    homCycles F.toDGModule (cellQuotient F S hS).toDGModule 0 :=
  let p : (F.basis →₀ A.carrier) →+ ({i : F.basis // i ∉ S} →₀ A.carrier) :=
    Finsupp.subtypeDomainAddMonoidHom
  ⟨p, ⟨fun {m} {x} hx => by
      rw [add_zero]
      exact fun j => hx j.1,
    fun {e} {a} _ x => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact Finsupp.ext fun j => rfl⟩, AddMonoidHom.ext fun (x : F.basis →₀ A.carrier) => by
    change extendD A (cellQuotient F S hS).differential (p x) - ((0 : ℤ).negOnePow : ℤ) •
      p (extendD A F.differential x) = 0
    rw [Int.negOnePow_zero, Units.val_one, one_smul]
    exact sub_eq_zero.2 (subtypeDomain_extendD hS x).symm⟩

/-- If the projection to the quotient by a finite closed set of generators is null-homotopic, the
module is a retract of the submodule they span. -/
theorem isRetractOfFinite_of_cellProj (hS : F.IsCellClosed S) (hfin : S.Finite)
    {h : F.toDGModule.carrier →+ (cellQuotient F S hS).toDGModule.carrier}
    (hh : h ∈ gradedHom F.toDGModule (cellQuotient F S hS).toDGModule 1)
    (hhD : homD F.toDGModule (cellQuotient F S hS).toDGModule 1 h = (cellProj hS).1) :
    F.IsRetractOfFinite := by
  classical
  let s : ({i : F.basis // i ∉ S} →₀ A.carrier) →+ F.basis →₀ A.carrier :=
    Finsupp.mapDomain.addMonoidHom Subtype.val
  let hv : (i : F.basis) → {i : F.basis // i ∉ S} →₀ A.carrier := fun i => h (F.gen i).val
  let v : F.basis → F.toDGModule.carrier := fun i => s (hv i)
  have hv_mem : ∀ i, v i ∈ F.toDGModule.deg (F.degree i + 1) := fun i j => by
    by_cases hj : j ∉ S
    · change Finsupp.mapDomain Subtype.val (hv i) j ∈ _
      rw [show j = ((⟨j, hj⟩ : {i : F.basis // i ∉ S}) : F.basis) from rfl,
        Finsupp.mapDomain_apply Subtype.val_injective]
      exact hh.1 (F.gen i).mem ⟨j, hj⟩
    · change Finsupp.mapDomain Subtype.val (hv i) j ∈ _
      rw [Finsupp.mapDomain_of_notMem_range]
      · exact zero_mem _
      · rintro ⟨a, rfl⟩
        exact hj a.2
  let H := F.extendDeg 1 v
  have hH : H ∈ gradedHom F.toDGModule F.toDGModule 1 := extendDeg_mem _ hv_mem
  let e := AddMonoidHom.id F.toDGModule.carrier - homD F.toDGModule F.toDGModule 1 H
  have he : e ∈ homCycles F.toDGModule F.toDGModule 0 := by
    refine sub_mem (toHomCycle (𝟙 F.toDGModule)).2 ⟨by simpa using homD_mem _ _ hH, ?_⟩
    simpa using homD_homD F.toDGModule F.toDGModule 1 H
  let π := cellProj hS
  have hπH : π.1.comp H = h := AddMonoidHom.ext fun x =>
    apply_congr (by simpa using comp_mem_gradedHom π.2.1 hH) hh x fun i _ => by
      change Finsupp.subtypeDomain (· ∉ S) (H (F.gen i).val : F.basis →₀ A.carrier) = _
      rw [show H (F.gen i).val = v i from extendDeg_gen 1 v i]
      exact Finsupp.ext fun j => Finsupp.mapDomain_apply Subtype.val_injective (hv i) j
  have hπe : π.1.comp e = 0 := by
    have h₁ := homD_comp (M := F.toDGModule) (P := (cellQuotient F S hS).toDGModule) 0 1 π.1 H
    rw [show homD F.toDGModule (cellQuotient F S hS).toDGModule 0 π.1 = 0 from π.2.2,
      AddMonoidHom.zero_comp, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, hπH,
      show (1 : ℤ) + 0 = 1 from rfl, hhD] at h₁
    rw [AddMonoidHom.comp_sub, ← h₁]
    exact (congrArg (· - π.1) (AddMonoidHom.comp_id _)).trans (sub_self _)
  let u : F.toDGModule.carrier →+ (F.cellSub S hS).toDGModule.carrier :=
    (Finsupp.subtypeDomainAddMonoidHom : (F.basis →₀ A.carrier) →+ (S →₀ A.carrier)).comp e
  have hue : ∀ x, Finsupp.mapDomain Subtype.val (u x : S →₀ A.carrier) = e x := fun x =>
    Finsupp.ext fun j => by
      let y : S →₀ A.carrier := u x
      change Finsupp.mapDomain Subtype.val y j = _
      by_cases hj : j ∈ S
      · exact Finsupp.mapDomain_apply Subtype.val_injective y (⟨j, hj⟩ : S)
      · refine (Finsupp.mapDomain_of_notMem_range _ _ ?_).trans ?_
        · rintro ⟨a, rfl⟩
          exact hj a.2
        · have hz : (π.1.comp e) x = 0 := by rw [hπe]; rfl
          let z : {i : F.basis // i ∉ S} →₀ A.carrier := π.1 (e x)
          exact (DFunLike.congr_fun (show z = 0 from hz) ⟨j, hj⟩).symm
  have : Finite S := hfin.to_subtype
  have hi : u ∈ homCycles F.toDGModule (F.cellSub S hS).toDGModule 0 := by
    refine ⟨⟨fun {m} {x} hx j => ?_, fun {d} {a} ha x => ?_⟩, AddMonoidHom.ext fun x => ?_⟩
    · exact he.1.1 hx j.1
    · refine cellIncl_injective hS ?_
      refine ((cellIncl_apply hS _).trans ((hue _).trans (he.1.2 ha x))).trans
        (Eq.symm ((map_zsmul (cellIncl hS).toLinearMap _ _).trans (congrArg _ ?_)))
      exact ((cellIncl hS).toLinearMap.map_smul a _).trans
        (congrArg (a • ·) ((cellIncl_apply hS _).trans (hue x)))
    · refine cellIncl_injective hS (Eq.trans ?_ (map_zero _).symm)
      refine (map_sub (cellIncl hS).toLinearMap _ _).trans ?_
      change (cellIncl hS).toLinearMap ((F.cellSub S hS).toDGModule.d (u x)) -
        (cellIncl hS).toLinearMap (((0 : ℤ).negOnePow : ℤ) • u (F.toDGModule.d x)) = 0
      rw [show (cellIncl hS).toLinearMap ((F.cellSub S hS).toDGModule.d (u x)) =
          F.toDGModule.d (e x) from ((cellIncl hS).map_d _).trans
            (congrArg F.toDGModule.d ((cellIncl_apply hS _).trans (hue x))),
        show (cellIncl hS).toLinearMap (((0 : ℤ).negOnePow : ℤ) • u (F.toDGModule.d x)) =
          ((0 : ℤ).negOnePow : ℤ) • e (F.toDGModule.d x) from (map_zsmul _ _ _).trans
            (congrArg _ ((cellIncl_apply hS _).trans (hue _)))]
      exact DFunLike.congr_fun (show homD F.toDGModule F.toDGModule 0 e = 0 from he.2) x
  refine ⟨F.cellSub S hS, this, u, hi, (toHomCycle (cellIncl hS)).1, (toHomCycle (cellIncl hS)).2,
    H, by simpa using hH, ?_⟩
  refine AddMonoidHom.ext fun x => ?_
  change homD F.toDGModule F.toDGModule 1 H x = x - (cellIncl hS).toLinearMap (u x)
  exact ((congrArg (x - ·) ((cellIncl_apply hS _).trans (hue x))).trans (sub_sub_cancel _ _)).symm

variable (hA : ∀ e < 0, A.deg e = ⊥)
include hA

/-- A module with finitely many generators of degree at most `N` whose cocycles lift above `N`
is a retract of the module on these generators. -/
theorem isRetractOfFinite_of_liftsCocycles (N : ℤ) (hfin : {i | F.degree i ≤ N}.Finite)
    (hq : ∀ (W : DGModule A) (q : ℤ), N < q → F.LiftsCocycles W 0 q) : F.IsRetractOfFinite := by
  have hS : F.IsCellClosed {i | F.degree i ≤ N} := fun i j (hi : F.degree i ≤ N) h => by
    have := degree_lt_of_differential hA h
    show F.degree j ≤ N
    omega
  obtain ⟨h, hh, hhD, -⟩ := exists_homD_eq (a := cellProj hS) hA (fun q h => hq _ q h)
    (h₀ := 0) (zero_mem _) fun i hi => by
      rw [map_zero, AddMonoidHom.zero_apply]
      refine Finsupp.ext fun j => ?_
      exact (Finsupp.single_eq_of_ne fun e : (j : F.basis) = i => j.2 (e ▸ hi)).symm
  exact isRetractOfFinite_of_cellProj hS hfin (by simpa using hh) (by simpa using hhD)

omit hA

/-- **Vanishing at the closed points gives perfection.** -/
theorem isRetractOfFinite_of_residue_vanishing {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ R.obj.deg e, a = 0) {F : SemifreeModule R.obj} {a N : ℤ}
    (hfin : ∀ q, {i | F.degree i = q}.Finite) (hbelow : ∀ i, a ≤ F.degree i)
    (hvan : ∀ m : Ideal R.zeroHomology, m.IsMaximal → ∀ q, N < q →
      (F.baseChange (residueMap hR m).hom).toDGModule.HomologyVanishes q) :
    F.IsRetractOfFinite := by
  refine isRetractOfFinite_of_liftsCocycles (fun e he => eq_bot_iff.2 fun x hx => hR e he x hx) N
    (((Set.finite_Icc a N).biUnion fun q _ => hfin q).subset fun i hi =>
      Set.mem_biUnion (x := F.degree i) ⟨hbelow i, hi⟩ rfl) fun W q hq => liftsCocycles_of_residue_vanishing hR (hfin q)
      fun m hm => hvan m hm q hq

end DerivedGeometry.SemifreeModule
