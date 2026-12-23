import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.DGHom.TorsionClasses
import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects

/-!
# Maps into modules in degree zero

A module over `H₀(R)` is a dg module over the connective algebra `R`, concentrated in degree zero.
Its maps are maps of dg modules, finite modules are coherent, and each semifree module with homology
in degree zero alone is quasi-isomorphic to its homology.

## Main definitions

* `DerivedGeometry.DGModule.zeroHomologyCycle`: a map of modules, as a cycle of maps.

## Main results

* `DerivedGeometry.DGModule.isCoherent_ofZeroHomology`
* `DerivedGeometry.SemifreeModule.exists_zeroHomologyCycle_comp_eq`: exactness in the target.
* `DerivedGeometry.SemifreeModule.exists_isQuasiIsoMap_ofZeroHomology`
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (hA : ∀ m < 0, R.obj.deg m = ⊥)
  {U V W : Type u} [AddCommGroup U] [Module R.zeroHomology U] [AddCommGroup V]
  [Module R.zeroHomology V] [AddCommGroup W] [Module R.zeroHomology W]

/-- A finite module in degree zero is coherent. -/
theorem DGModule.isCoherent_ofZeroHomology [Module.Finite R.zeroHomology V] :
    (ofZeroHomology hA V).IsCoherent := by
  let N := ofZeroHomology hA V
  have h0 {n : ℤ} (hn : n ≠ 0) : N.HomologyVanishes n := fun v hv =>
    (congrArg (· ∈ N.boundaries n) (eq_zero_of_mem_zeroDeg V hn hv.1)).mpr (zero_mem _)
  refine ⟨⟨0, 0, fun n hn => h0 (by omega)⟩, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R.zeroHomology) (M := V)
    let s' : Finset N.carrier := s
    have key (v : V) : (show N.carrier from v) ∈ AddSubgroup.closure
        {y : N.carrier | ∃ a ∈ R.obj.deg 0, R.obj.d a = 0 ∧ ∃ x ∈ s', a • x = y} := by
      have hv : v ∈ Submodule.span R.zeroHomology (s : Set V) := hs ▸ Submodule.mem_top
      induction hv using Submodule.closure_induction with
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul_mem r x hx =>
        obtain ⟨a, rfl⟩ : ∃ a, CommDGAlgCat.toZeroHomology R a = r :=
          Ideal.Quotient.mk_surjective r
        exact AddSubgroup.subset_closure ⟨a.1, a.2.1, a.2.2, x, hx,
          congrArg (fun r : R.zeroHomology => r • x) (toZeroHomology_coe hA a)⟩
    exact ⟨s', fun x _ => ⟨mem_zeroDeg_zero V x, rfl⟩, fun v _ => AddSubgroup.mem_sup_left (key v)⟩
  · exact ⟨∅, by simp, (h0 hn).trans le_sup_right⟩

/-- A map of modules over `H₀(R)`, as a cycle of maps of the dg modules in degree zero. -/
noncomputable def DGModule.zeroHomologyCycle (f : V →ₗ[R.zeroHomology] W) :
    homCycles (ofZeroHomology hA V) (ofZeroHomology hA W) 0 :=
  ⟨f.toAddMonoidHom, ⟨fun {n x} hx => by
    rw [add_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · exact mem_zeroDeg_zero W _
    · exact (congrArg (· ∈ zeroDeg W n) ((congrArg f (eq_zero_of_mem_zeroDeg V hn hx)).trans
        (map_zero f))).mpr (zero_mem _),
    fun _ x => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact f.map_smul _ x⟩, AddMonoidHom.ext fun x => by
        change (0 : W) - ((0 : ℤ).negOnePow : ℤ) • f 0 = 0
        rw [map_zero, smul_zero, sub_zero]⟩

/-- `H₀(R)` acts on the classes of maps into a module in degree zero through the module. -/
theorem DGModule.smul_eq_zeroHomologyCycle_comp (a : R.zeroHomology) {M : DGModule R.obj} {n : ℤ}
    (w : homHomology M (ofZeroHomology hA V) n) :
    a • w = homComp (add_zero n)
      (homClass (zeroHomologyCycle hA (a • LinearMap.id : V →ₗ[R.zeroHomology] V))) w := by
  obtain ⟨a, rfl⟩ : ∃ b, CommDGAlgCat.toZeroHomology R b = a := Ideal.Quotient.mk_surjective a
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective w
  exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
    congrArg (fun r : R.zeroHomology => r • (show V from w.1 x)) (toZeroHomology_coe hA a)))

/-- Classes of maps into modules in degree zero are exact in the module. -/
theorem SemifreeModule.exists_zeroHomologyCycle_comp_eq {P : SemifreeModule R.obj}
    {f : U →ₗ[R.zeroHomology] V} {g : V →ₗ[R.zeroHomology] W} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) {n : ℤ}
    {y : homHomology P.toDGModule (ofZeroHomology hA V) n}
    (hy : homComp (add_zero n) (homClass (zeroHomologyCycle hA g)) y = 0) :
    ∃ x : homHomology P.toDGModule (ofZeroHomology hA U) n,
      homComp (add_zero n) (homClass (zeroHomologyCycle hA f)) x = y := by
  refine exists_homComp_eq_of_exact (f := zeroHomologyCycle hA f)
    (g := zeroHomologyCycle hA g) hf (fun n z hz => ?_) (fun n y hy h0 => ?_) hy
  · rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨y, hy⟩ := hg z
      exact ⟨y, mem_zeroDeg_zero V y, hy⟩
    · exact ⟨0, zero_mem _, (map_zero _).trans (eq_zero_of_mem_zeroDeg W hn hz).symm⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨x, hx⟩ := (hfg y).1 h0
      exact ⟨x, mem_zeroDeg_zero U x, hx⟩
    · exact ⟨0, zero_mem _, (map_zero _).trans (eq_zero_of_mem_zeroDeg V hn hy).symm⟩

/-- A semifree module with homology in degree zero alone is quasi-isomorphic to its homology. -/
theorem SemifreeModule.exists_isQuasiIsoMap_ofZeroHomology {M : SemifreeModule R.obj}
    (hM : ∀ i ≠ 0, M.toDGModule.HomologyVanishes i) :
    ∃ p : homCycles M.toDGModule (ofZeroHomology hA (M.toDGModule.homology 0)) 0,
      IsQuasiIsoMap p := by
  let V := M.toDGModule.homology 0
  let N := ofZeroHomology hA V
  have hN {i : ℤ} (hi : i ≠ 0) {y : N.carrier} (hy : y ∈ N.deg i) : y = 0 :=
    eq_zero_of_mem_zeroDeg V hi hy
  have hb {i : ℤ} {y : N.carrier} (hy : y ∈ N.boundaries i) : y = 0 := by
    obtain ⟨_, -, h⟩ := hy
    exact h.symm
  let φ : V →ₗ[R.zeroHomology] N.homology 0 :=
    { toFun := fun v => QuotientAddGroup.mk (⟨v, mem_zeroDeg_zero V v, rfl⟩ : N.cycles 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun r v => by
        obtain ⟨a, rfl⟩ : ∃ a, CommDGAlgCat.toZeroHomology R a = r := Ideal.Quotient.mk_surjective r
        refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
        exact congrArg (· • v) (toZeroHomology_coe hA a).symm }
  obtain ⟨c, hc⟩ := (SemifreeModule.homologyZeroMap_bijective (M := M) (N := N) hA
    (fun m hm => hM m hm.ne) fun m hm y hy => by
      rw [hN hm.ne' hy.1]
      exact zero_mem _).2 φ
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hp (x : M.toDGModule.cycles 0) : p.1 x.1 = (QuotientAddGroup.mk x : V) := by
    have h := (QuotientAddGroup.eq_iff_sub_mem).1
      (LinearMap.congr_fun hc (QuotientAddGroup.mk x))
    exact sub_eq_zero.1 (hb (AddSubgroup.mem_addSubgroupOf.1 h))
  refine ⟨p, isQuasiIsoMap_of_homology p (fun n y hy => ?_) fun n x hx hpx => ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (show V from y)
      refine ⟨x.1, x.2, ?_⟩
      rw [hp, hx]
      exact (sub_self (y : N.carrier)).symm ▸ zero_mem _
    · refine ⟨0, zero_mem _, ?_⟩
      rw [hN hn hy.1, map_zero, sub_zero]
      exact zero_mem _
  · rcases eq_or_ne n 0 with rfl | hn
    · exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1
        ((hp ⟨x, hx⟩).symm.trans (hb hpx)))
    · exact hM n hn hx

variable {P : SemifreeModule R.obj} {d : ℤ} {τ : homHomology P.toDGModule P.toDGModule d}

/-- The zero module in degree zero is a torsion target. -/
theorem DGModule.IsTorsionTarget.ofZeroHomology_of_subsingleton [Subsingleton V] :
    IsTorsionTarget τ (ofZeroHomology hA V) := fun n y => by
  obtain rfl : y = 0 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => Subsingleton.elim (α := V) _ _))
  exact .zero n

/-- Torsion targets in degree zero are closed under extensions of modules. -/
theorem DGModule.IsTorsionTarget.ofZeroHomology_of_exact {f : U →ₗ[R.zeroHomology] V}
    {g : V →ₗ[R.zeroHomology] W} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hU : IsTorsionTarget τ (ofZeroHomology hA U))
    (hW : IsTorsionTarget τ (ofZeroHomology hA W)) : IsTorsionTarget τ (ofZeroHomology hA V) :=
  fun n y => .of_postcomp (homClass (zeroHomologyCycle hA g)) (fun {n} y hy => by
    obtain ⟨x, rfl⟩ := SemifreeModule.exists_zeroHomologyCycle_comp_eq hA hf hg hfg hy
    exact (hU n x).postcomp _ _) y (hW n _)

end DerivedGeometry
