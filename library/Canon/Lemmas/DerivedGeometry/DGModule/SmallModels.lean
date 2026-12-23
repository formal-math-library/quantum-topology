import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCell
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Small models of modules with small homology

Let `A` be a dg algebra and `F` a semifree module whose homology is finitely generated in each
degree.  Starting from the generators that occur in representatives of generators of the homology,
one adds, countably many times, the generators that occur in the differentials and in elements
bounding the boundaries that have been formed.  The result is a closed set of at most
`max #A ℵ₀` generators whose submodule has the homology of `F`.  So up to quasi-isomorphism such
modules form a set.

## Main results

* `DerivedGeometry.SemifreeModule.exists_isCellClosed_card_le`: the closed set.
* `DerivedGeometry.SemifreeModule.exists_small_models`: the set of models.
-/

universe u v

open CategoryTheory Cardinal

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (F : SemifreeModule A)

/-- Every module with finitely generated homology is quasi-isomorphic to the submodule on a
closed set of few generators. -/
theorem exists_isCellClosed_card_le (hF : ∀ n, F.toDGModule.HasFiniteHomology n) :
    ∃ (U : Set F.basis) (hU : F.IsCellClosed U), Cardinal.mk U ≤ max (Cardinal.mk A.carrier) ℵ₀ ∧
      DGModule.quasiIsomorphisms A (cellIncl hU) := by
  classical
  let κ : Cardinal.{u} := max (Cardinal.mk A.carrier) ℵ₀
  have hκ : ℵ₀ ≤ κ := le_max_right _ _
  have hfin : ∀ x : F.basis →₀ A.carrier, #(x.support : Set F.basis) ≤ κ := fun x =>
    (Cardinal.lt_aleph0_of_finite _).le.trans hκ
  -- a bounding element for each boundary
  let W : ℤ → (F.basis →₀ A.carrier) → (F.basis →₀ A.carrier) := fun n x =>
    if h : ∃ w ∈ F.degSubgroup (n + 1), extendD A F.differential w = x then h.choose else 0
  let step : Set F.basis → Set F.basis := fun U => (U ∪ ⋃ i : U, ↑(F.differential i.1).support) ∪
    ⋃ p : ULift.{u} ℤ × (U →₀ A.carrier), ↑(W p.1.down (Finsupp.mapDomain Subtype.val p.2)).support
  have hstep : ∀ U : Set F.basis, Cardinal.mk U ≤ κ → #(step U) ≤ κ := by
    intro U hU
    have hA : Cardinal.mk A.carrier ≤ κ := le_max_left _ _
    have hUA : #(U →₀ A.carrier) ≤ κ := by
      refine (Cardinal.mk_le_of_injective (f := fun x : U →₀ A.carrier => x.graph.toList)
        (fun x y h => Finsupp.graph_injective U A.carrier ?_)).trans
          ((Cardinal.mk_list_le_max _).trans (max_le hκ ?_))
      · rw [← Finset.toList_toFinset x.graph, ← Finset.toList_toFinset y.graph]
        exact congrArg List.toFinset h
      · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact (mul_le_mul' hU hA).trans (Cardinal.mul_eq_self hκ).le
    have hP : #(ULift.{u} ℤ × (U →₀ A.carrier)) ≤ κ := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact (mul_le_mul' (Cardinal.mk_le_aleph0.trans hκ) hUA).trans
        (Cardinal.mul_eq_self hκ).le
    have hadd : κ + κ ≤ κ := (Cardinal.add_eq_self hκ).le
    refine ((Cardinal.mk_union_le _ _).trans (add_le_add
      ((Cardinal.mk_union_le _ _).trans (add_le_add hU ?_)) ?_)).trans
        ((add_le_add hadd le_rfl).trans hadd)
    · exact ((Cardinal.mk_iUnion_le _).trans
        (mul_le_mul' hU (ciSup_le' fun i => hfin _))).trans (Cardinal.mul_eq_self hκ).le
    · exact ((Cardinal.mk_iUnion_le _).trans
        (mul_le_mul' hP (ciSup_le' fun i => hfin _))).trans (Cardinal.mul_eq_self hκ).le
  choose s hs hgen using hF
  let U₀ : Set F.basis := ⋃ p : Σ n : ULift.{u} ℤ, s n.down,
    ↑((show F.basis →₀ A.carrier from p.2.1).support)
  let St : ℕ → Set F.basis := fun m => step^[m] U₀
  have hSt : ∀ m, St (m + 1) = step (St m) := fun m => Function.iterate_succ_apply' step m U₀
  have hmono : Monotone St := monotone_nat_of_le_succ fun m =>
    (Set.subset_union_left.trans Set.subset_union_left).trans (hSt m).ge
  have hcard : ∀ m, #(St m) ≤ κ := by
    intro m
    induction m with
    | zero =>
      exact ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' (Cardinal.mk_le_aleph0.trans hκ)
        (ciSup_le' fun p => hfin _))).trans (Cardinal.mul_eq_self hκ).le
    | succ m ih =>
      rw [hSt]
      exact hstep _ ih
  let U : Set F.basis := ⋃ m : ULift.{u} ℕ, St m.down
  have hsub : ∀ m, St m ⊆ U := fun m => Set.subset_iUnion (fun m : ULift.{u} ℕ => St m.down) ⟨m⟩
  have hU : F.IsCellClosed U := by
    intro i j hi hij
    obtain ⟨⟨m⟩, hm⟩ := Set.mem_iUnion.1 hi
    refine hsub (m + 1) ?_
    rw [hSt]
    exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨i, hm⟩, Finsupp.mem_support_iff.2 hij⟩))
  refine ⟨U, hU, ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' (Cardinal.mk_le_aleph0.trans hκ)
    (ciSup_le' fun m : ULift.{u} ℕ => hcard m.down))).trans (Cardinal.mul_eq_self hκ).le,
    fun n => ?_⟩
  -- combinations of generators in the set
  have hback : ∀ y : F.basis →₀ A.carrier, (↑y.support : Set F.basis) ⊆ U →
      ∀ {m : ℤ}, y ∈ F.degSubgroup m → ∃ x : (F.cellSub U hU).basis →₀ A.carrier,
        x ∈ (F.cellSub U hU).degSubgroup m ∧ Finsupp.mapDomain Subtype.val x = y := by
    intro y hy m hm
    refine ⟨y.subtypeDomain (· ∈ U), fun i => hm i.1, Finsupp.ext fun i => ?_⟩
    by_cases hi : i ∈ U
    · exact Finsupp.mapDomain_apply Subtype.val_injective (y.subtypeDomain (· ∈ U)) ⟨i, hi⟩
    · refine (Finsupp.mapDomain_of_notMem_range _ _ ?_).trans
        (not_not.1 fun h => hi (hy (Finsupp.mem_support_iff.2 (Ne.symm h))))
      rintro ⟨l, rfl⟩
      exact hi l.2
  have hinj := cellIncl_injective hU
  refine ⟨fun z hz => ?_, fun x hx hb => ?_⟩
  · obtain ⟨y, hy, b, hb, hyb⟩ := AddSubgroup.mem_sup.1 (hgen n hz)
    have hyc : y ∈ F.toDGModule.cycles n := by
      rw [eq_sub_of_add_eq hyb]
      exact sub_mem hz (F.toDGModule.boundaries_le_cycles n hb)
    have hyU : (show F.basis →₀ A.carrier from y) ∈ Finsupp.supported A.carrier A.carrier U := by
      refine (AddSubgroup.closure_le
        (K := (Finsupp.supported A.carrier A.carrier U).toAddSubgroup)).2 ?_ hy
      rintro _ ⟨a, -, -, g, hg, rfl⟩
      refine Submodule.smul_mem (Finsupp.supported A.carrier A.carrier U) a ?_
      exact fun i hi => hsub 0 (Set.mem_iUnion.2 ⟨⟨⟨n⟩, g, hg⟩, hi⟩)
    obtain ⟨x, hx, hxy⟩ := hback y hyU hyc.1
    have hxy' : (cellIncl hU).toLinearMap x = y := (cellIncl_apply hU x).trans hxy
    refine ⟨x, ⟨hx, hinj ?_⟩, ?_⟩
    · exact ((cellIncl hU).map_d x).trans ((congrArg F.toDGModule.d hxy').trans
        (hyc.2.trans (map_zero _).symm))
    · rw [hxy', ← hyb, sub_add_cancel_left]
      exact neg_mem hb
  · obtain ⟨w₀, hw₀, hwx⟩ := hb
    replace hwx := hwx.trans (cellIncl_apply hU x)
    -- the boundary is formed at some stage
    have hx' : ∃ m, ∀ i ∈ (show (F.cellSub U hU).basis →₀ A.carrier from x).support,
        i.1 ∈ St m := by
      choose m hm using fun i : (F.cellSub U hU).basis => Set.mem_iUnion.1 i.2
      exact ⟨(show (F.cellSub U hU).basis →₀ A.carrier from x).support.sup fun i => (m i).down,
        fun i hi => hmono (Finset.le_sup (f := fun i => (m i).down) hi) (hm i)⟩
    obtain ⟨m, hm⟩ := hx'
    let y : F.basis →₀ A.carrier :=
      Finsupp.mapDomain Subtype.val (show (F.cellSub U hU).basis →₀ A.carrier from x)
    obtain ⟨p, hp⟩ : ∃ p : St m →₀ A.carrier, Finsupp.mapDomain Subtype.val p = y := by
      refine ⟨y.subtypeDomain (· ∈ St m), Finsupp.ext fun i => ?_⟩
      by_cases hi : i ∈ St m
      · exact Finsupp.mapDomain_apply Subtype.val_injective (y.subtypeDomain (· ∈ St m)) ⟨i, hi⟩
      · refine (Finsupp.mapDomain_of_notMem_range _ _ ?_).trans (not_not.1 fun h => hi ?_)
        · rintro ⟨l, rfl⟩
          exact hi l.2
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1
            (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 (Ne.symm h)))
          exact hm l hl
    have hex : ∃ w ∈ F.degSubgroup (n + 1), extendD A F.differential w = y := ⟨w₀, hw₀, hwx⟩
    have hW : W n y = hex.choose := dif_pos hex
    obtain ⟨v, hv, hvw⟩ := hback (W n y) (fun i hi => hsub (m + 1) (by
      rw [hSt]
      exact Or.inr (Set.mem_iUnion.2 ⟨(⟨n⟩, p), by rwa [hp]⟩)))
      (m := n + 1) (by rw [hW]; exact hex.choose_spec.1)
    refine ⟨v, hv, hinj ?_⟩
    refine ((cellIncl hU).map_d v).trans ((congrArg F.toDGModule.d ?_).trans
      (hex.choose_spec.2.trans (cellIncl_apply hU x).symm))
    exact ((cellIncl_apply hU v).trans hvw).trans hW

/-- A module with the same generators up to renaming. -/
theorem exists_quasiIsomorphisms_reindex {B : Type u} (σ : F.basis ≃ B) :
    ∃ (G : SemifreeModule A) (_ : G.basis = B) (g : F.toDGModule ⟶ G.toDGModule),
      DGModule.quasiIsomorphisms A g := by
  let G : SemifreeModule A :=
    { basis := B
      degree := fun b => F.degree (σ.symm b)
      rank := fun b => F.rank (σ.symm b)
      differential := fun b => Finsupp.mapDomain σ (F.differential (σ.symm b))
      differential_mem := fun b c => by
        rw [Finsupp.mapDomain_equiv_apply]
        exact F.differential_mem _ _
      rank_lt := fun b c h => by
        rw [Finsupp.mapDomain_equiv_apply] at h
        exact F.rank_lt _ _ h
      differential_sq := fun b => by
        rw [extendD_mapDomain σ F.differential _ (fun i => by rw [σ.symm_apply_apply]),
          F.differential_sq, Finsupp.mapDomain_zero] }
  have hδ : ∀ i, G.differential (σ i) = Finsupp.mapDomain σ (F.differential i) := fun i => by
    show Finsupp.mapDomain σ (F.differential (σ.symm (σ i))) = _
    rw [σ.symm_apply_apply]
  refine ⟨G, rfl, mapBasis (M := F) (M' := G) σ
    (fun i => congrArg F.degree (σ.symm_apply_apply i)) hδ,
    DGModule.quasiIsomorphisms_of_bijective ?_ fun n (y : B →₀ A.carrier) hy => ?_⟩
  · have happly : ∀ x : F.basis →₀ A.carrier, (mapBasis (M := F) (M' := G) σ
        (fun i => congrArg F.degree (σ.symm_apply_apply i)) hδ).toLinearMap x =
          Finsupp.mapDomain σ x := fun x => mapBasis_apply _ _ _ x
    refine ⟨fun (x y : F.basis →₀ A.carrier) h => ?_,
      fun (y : B →₀ A.carrier) => ⟨Finsupp.mapDomain σ.symm y, ?_⟩⟩
    · exact Finsupp.mapDomain_injective σ.injective ((happly x).symm.trans (h.trans (happly y)))
    · exact (happly _).trans
        (by rw [← Finsupp.mapDomain_comp, σ.self_comp_symm, Finsupp.mapDomain_id])
  · refine ⟨Finsupp.mapDomain σ.symm y, fun i => ?_, (mapBasis_apply _ _ _ _).trans ?_⟩
    · have h : y (σ i) ∈ A.deg (n - F.degree (σ.symm (σ i))) := hy (σ i)
      rw [σ.symm_apply_apply] at h
      have e : Finsupp.mapDomain σ.symm y i = y (σ i) :=
        (Finsupp.mapDomain_equiv_apply y i).trans (congrArg y (by rw [Equiv.symm_symm]))
      exact Eq.mpr (congrArg (· ∈ A.deg (n - F.degree i)) e) h
    · exact (Finsupp.mapDomain_comp (v := y) (f := σ.symm) (g := σ)).symm.trans
        (by rw [σ.self_comp_symm, Finsupp.mapDomain_id])

variable (A) in
/-- Up to quasi-isomorphism the modules with finitely generated homology form a small set. -/
theorem exists_small_models : ∃ S : Set (SemifreeModule A), Small.{u} S ∧
    ∀ F : SemifreeModule A, (∀ n, F.toDGModule.HasFiniteHomology n) →
      ∃ G ∈ S, ∃ (H : SemifreeModule A) (f : H.toDGModule ⟶ F.toDGModule)
        (g : H.toDGModule ⟶ G.toDGModule),
          DGModule.quasiIsomorphisms A f ∧ DGModule.quasiIsomorphisms A g := by
  let T : Type u := (max (Cardinal.mk A.carrier) ℵ₀).out
  let D : Type u := Σ C : Set T, {d : (C → ℤ) × (C → ℕ) × (C → (C →₀ A.carrier)) //
    (∀ i j, d.2.2 i j ∈ A.deg (d.1 i - 1 - d.1 j)) ∧ (∀ i j, d.2.2 i j ≠ 0 → d.2.1 j < d.2.1 i) ∧
      ∀ i, extendD A d.2.2 (d.2.2 i) = 0}
  let mk : D → SemifreeModule A := fun d =>
    ⟨d.1, d.2.1.1, d.2.1.2.1, d.2.1.2.2, d.2.2.1, d.2.2.2.1, d.2.2.2.2⟩
  refine ⟨Set.range mk, small_range mk, fun F hF => ?_⟩
  obtain ⟨U, hU, hcard, hq⟩ := F.exists_isCellClosed_card_le hF
  obtain ⟨j⟩ : Nonempty (U ↪ T) := (Cardinal.le_def _ _).1 (hcard.trans (Cardinal.mk_out _).ge)
  obtain ⟨G, hG, g, hg⟩ :=
    (F.cellSub U hU).exists_quasiIsomorphisms_reindex (Equiv.ofInjective j j.injective)
  obtain ⟨B, deg, rk, δ, h₁, h₂, h₃⟩ := G
  obtain rfl : B = ↥(Set.range j) := hG
  exact ⟨_, ⟨⟨Set.range j, ⟨(deg, rk, δ), h₁, h₂, h₃⟩⟩, rfl⟩, _, _, g, hq, hg⟩

end DerivedGeometry.SemifreeModule
