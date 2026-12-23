import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Torsion
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCell

import Mathlib.RingTheory.Noetherian.Basic

/-!
# The homology of semifree modules with finitely many generators in each degree

Let `R` be a connective commutative dg algebra such that `H₀(R)` is Noetherian and every `Hₙ(R)`
is finitely generated over it.  A semifree module with finitely many generators in each degree and
none below some degree has finitely generated homology: a generator of largest rank contributes a
submodule of the homology of `R`.

## Main results

* `DerivedGeometry.DGModule.exists_finset_generators`: Noetherian selection of generators;
* `DerivedGeometry.SemifreeModule.exists_finset_cycles`: finitely many generators;
* `DerivedGeometry.SemifreeModule.hasFiniteHomology_of_finite_degree`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

open SemifreeModule Twist

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

namespace DGModule

variable {M : DGModule R.obj}

/-- The combinations of some elements with cycles of degree zero as coefficients. -/
abbrev zeroSpan (M : DGModule R.obj) (s : Finset M.carrier) : AddSubgroup M.carrier :=
  AddSubgroup.closure {y | ∃ c ∈ R.obj.deg 0, R.obj.d c = 0 ∧ ∃ x ∈ s, c • x = y}

/-- The combinations of cycles are cycles. -/
theorem zeroSpan_le_cycles {n : ℤ} {s : Finset M.carrier}
    (hs : (s : Set M.carrier) ⊆ M.cycles n) : M.zeroSpan s ≤ M.cycles n := by
  rw [zeroSpan, AddSubgroup.closure_le]
  rintro _ ⟨c, hc, hc', x, hx, rfl⟩
  exact smul_mem_cycles hc hc' (hs hx)

/-- The combinations are stable under the cycles of degree zero. -/
theorem smul_mem_zeroSpan {s : Finset M.carrier} {c : R.obj.carrier} (hc : c ∈ R.obj.deg 0)
    (hc' : R.obj.d c = 0) {x : M.carrier} (hx : x ∈ M.zeroSpan s) : c • x ∈ M.zeroSpan s := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨e, he, he', z, hz, rfl⟩ := hy
    refine AddSubgroup.subset_closure
      ⟨c * e, by simpa using SetLike.mul_mem_graded hc he, ?_, z, hz, mul_smul c e z⟩
    rw [R.obj.d_mul e hc, hc', he', zero_mul, mul_zero, smul_zero, add_zero]
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg y _ hy => rw [smul_neg]; exact neg_mem hy

/-- **Noetherian selection.** If a group of cycles stable under the cycles of degree zero is
contained, up to boundaries, in the combinations of finitely many cycles, then finitely many of
its own elements generate it up to boundaries. -/
theorem exists_finset_generators [IsNoetherianRing (CommDGAlgCat.zeroHomology R)] {n : ℤ}
    {s : Finset M.carrier} (hs : (s : Set M.carrier) ⊆ M.cycles n) {K : AddSubgroup M.carrier}
    (hK : K ≤ M.cycles n)
    (hsmul : ∀ c ∈ R.obj.deg 0, R.obj.d c = 0 → ∀ x ∈ K, c • x ∈ K)
    (hgen : K ≤ M.zeroSpan s ⊔ M.boundaries n) :
    ∃ t : Finset M.carrier, (t : Set M.carrier) ⊆ K ∧ K ≤ M.zeroSpan t ⊔ M.boundaries n := by
  classical
  let cls : M.cycles n →+ M.homology n := QuotientAddGroup.mk' _
  have hcls : ∀ x : M.cycles n, cls x = 0 ↔ x.1 ∈ M.boundaries n := fun x =>
    (QuotientAddGroup.eq_zero_iff x).trans AddSubgroup.mem_addSubgroupOf
  let S : Submodule (CommDGAlgCat.zeroHomology R) (M.homology n) :=
    Submodule.span _ (Set.range fun x : s => cls ⟨x.1, hs x.2⟩)
  let N : Submodule (CommDGAlgCat.zeroHomology R) (M.homology n) :=
    { carrier := cls '' {x | x.1 ∈ K}
      zero_mem' := ⟨0, K.zero_mem, map_zero cls⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, K.add_mem hx hy, map_add cls x y⟩
      smul_mem' := by
        rintro h _ ⟨x, hx, rfl⟩
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective h
        exact ⟨⟨c.1 • x.1, smul_mem_cycles c.2.1 c.2.2 x.2⟩, hsmul c.1 c.2.1 c.2.2 x.1 hx, rfl⟩ }
  have hNS : N ≤ S := by
    rintro _ ⟨x, hx, rfl⟩
    have key : M.zeroSpan s ⊔ M.boundaries n ≤
        (S.toAddSubgroup.comap cls).map (M.cycles n).subtype := by
      refine sup_le ((AddSubgroup.closure_le _).2 ?_) fun y hy => ?_
      · rintro _ ⟨c, hc, hc', z, hz, rfl⟩
        exact ⟨⟨c • z, smul_mem_cycles hc hc' (hs hz)⟩,
          S.smul_mem (CommDGAlgCat.toZeroHomology R ⟨c, hc, hc'⟩)
            (Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩), rfl⟩
      · refine ⟨⟨y, M.boundaries_le_cycles n hy⟩, ?_, rfl⟩
        show cls _ ∈ S
        rw [(hcls _).2 hy]
        exact zero_mem _
    obtain ⟨y, hy, hyx⟩ := key (hgen hx)
    rwa [← Subtype.ext hyx]
  have : IsNoetherian (CommDGAlgCat.zeroHomology R) S :=
    isNoetherian_span_of_finite _ (Set.finite_range _)
  obtain ⟨g, hg⟩ := Submodule.FG.of_le_of_isNoetherian hNS
  choose rep hrep hrep' using fun h : g => (show (h : M.homology n) ∈ N from
    hg ▸ Submodule.subset_span h.2)
  refine ⟨Finset.univ.image fun h : g => (rep h).1, ?_, fun x hx => ?_⟩
  · intro y hy
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hrep h
  · have hmem : cls ⟨x, hK hx⟩ ∈ Submodule.span (CommDGAlgCat.zeroHomology R) (g : Set _) := by
      rw [hg]
      exact ⟨⟨x, hK hx⟩, hx, rfl⟩
    suffices H : ∀ h ∈ Submodule.span (CommDGAlgCat.zeroHomology R) (g : Set (M.homology n)),
        ∀ y : M.cycles n, cls y = h →
          y.1 ∈ M.zeroSpan (Finset.univ.image fun h : g => (rep h).1) ⊔ M.boundaries n from
      H _ hmem ⟨x, hK hx⟩ rfl
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      intro y hy
      have hb : (y - rep ⟨h, hh⟩).1 ∈ M.boundaries n :=
        (hcls _).1 (by rw [map_sub, hy, hrep' ⟨h, hh⟩, sub_self])
      rw [← sub_add_cancel y.1 (rep ⟨h, hh⟩).1]
      exact add_mem (AddSubgroup.mem_sup_right hb) (AddSubgroup.mem_sup_left
        (AddSubgroup.subset_closure ⟨1, SetLike.one_mem_graded _, DGAlgCat.d_unit _, _,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), one_smul _ _⟩))
    | zero => exact fun y hy => AddSubgroup.mem_sup_right ((hcls y).1 hy)
    | add h₁ h₂ _ _ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ h₁
      have h₂' : cls (y - y₁) = h₂ := by rw [map_sub, hy]; exact add_sub_cancel_left _ _
      rw [← add_sub_cancel y₁.1 y.1]
      exact add_mem (ih₁ y₁ rfl) (ih₂ _ h₂')
    | smul c h _ ih =>
      intro y hy
      obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk'_surjective _ h
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      let y₂ : M.cycles n := ⟨c.1 • y₁.1, smul_mem_cycles c.2.1 c.2.2 y₁.2⟩
      have hb : (y - y₂).1 ∈ M.boundaries n :=
        (hcls _).1 (by rw [map_sub, hy]; exact sub_eq_zero.2 rfl)
      obtain ⟨p, hp, q, hq, hpq⟩ := AddSubgroup.mem_sup.1 (ih y₁ rfl)
      rw [← sub_add_cancel y.1 y₂.1]
      refine add_mem (AddSubgroup.mem_sup_right hb) ?_
      show c.1 • y₁.1 ∈ _
      rw [← hpq, smul_add]
      exact add_mem (AddSubgroup.mem_sup_left (smul_mem_zeroSpan c.2.1 c.2.2 hp))
        (AddSubgroup.mem_sup_right (smul_mem_boundaries c.2.1 c.2.2 hq))

end DGModule

namespace SemifreeModule

variable (F : SemifreeModule R.obj)

/-- The combinations supported in a set of generators. -/
noncomputable abbrev supportedBy (T : Set F.basis) : AddSubgroup (F.basis →₀ R.obj.carrier) :=
  (Finsupp.supported R.obj.carrier R.obj.carrier T).toAddSubgroup

variable {F}

theorem mem_supportedBy {T : Set F.basis} {x : F.basis →₀ R.obj.carrier} :
    x ∈ F.supportedBy T ↔ ∀ i ∉ T, x i = 0 :=
  Finsupp.mem_supported' R.obj.carrier x

/-- The differentials of combinations supported in a closed set are supported there. -/
theorem extendD_mem_supportedBy {T : Set F.basis} (hT : F.IsCellClosed T)
    {x : F.basis →₀ R.obj.carrier} (hx : x ∈ F.supportedBy T) :
    extendD R.obj F.differential x ∈ F.supportedBy T := by
  classical
  rw [← x.sum_single, Finsupp.sum, map_sum]
  refine sum_mem fun i hi => ?_
  have hiT : i ∈ T := by
    by_contra h
    exact Finsupp.mem_support_iff.1 hi (mem_supportedBy.1 hx i h)
  rw [extendD_single, mem_supportedBy]
  intro l hl
  have hne : l ≠ i := fun h => hl (by rw [h]; exact hiT)
  have hzero : F.differential i l = 0 := not_not.1 fun h => hl (hT hiT h)
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, hzero, smul_zero,
    add_zero]

/-- The coefficient of a differential at a generator that occurs in no differential of the
support. -/
theorem extendD_apply_of_forall_eq_zero {x : F.basis →₀ R.obj.carrier} {i₀ : F.basis}
    (h : ∀ i ∈ x.support, F.differential i i₀ = 0) :
    extendD R.obj F.differential x i₀ = R.obj.d (x i₀) := by
  classical
  conv_lhs => rw [← x.sum_single]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i₀]
  · by_cases hi : i₀ ∈ x.support
    · rw [extendD_single, Finsupp.add_apply, Finsupp.smul_apply, h i₀ hi, smul_zero, add_zero,
        Finsupp.single_eq_same]
    · rw [Finsupp.notMem_support_iff.1 hi]
      simp
  · intro i hi hne
    rw [extendD_single, Finsupp.add_apply, Finsupp.smul_apply, h i hi, smul_zero, add_zero,
      Finsupp.single_eq_of_ne hne.symm]
  · intro hi
    rw [Finsupp.notMem_support_iff.1 hi]
    simp

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]

/-- **Homology on finitely many generators.** For a finite closed set of generators, finitely
many cycles supported in it generate all of them of one degree, up to differentials of
combinations supported in it. -/
theorem exists_finset_cycles (hfin : ∀ n, (DGModule.self R.obj).HasFiniteHomology n)
    (n : ℤ) (T : Finset F.basis) (hT : F.IsCellClosed (T : Set F.basis)) :
    ∃ s : Finset F.toDGModule.carrier,
      (∀ x ∈ s, x ∈ F.toDGModule.cycles n ∧ x ∈ F.supportedBy T) ∧
      ∀ x ∈ F.toDGModule.cycles n, x ∈ F.supportedBy T →
        x ∈ F.toDGModule.zeroSpan s ⊔
          (F.degSubgroup (n + 1) ⊓ F.supportedBy T).map F.toDGModule.d := by
  classical
  induction T using Finset.strongInduction with
  | _ T ih =>
  rcases T.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, by simp, fun x _ hx => ?_⟩
    rw [show x = 0 from Finsupp.ext fun i => mem_supportedBy.1 hx i (by simp)]
    exact zero_mem _
  obtain ⟨i₀, hi₀, hmax⟩ := T.exists_max_image F.rank hne
  have hδ : ∀ i ∈ T, F.differential i i₀ = 0 := fun i hi => by
    by_contra h
    exact absurd (F.rank_lt i i₀ h) (not_lt.2 (hmax i hi))
  have hT' : F.IsCellClosed (T.erase i₀ : Finset F.basis) := by
    intro i l hi h
    obtain ⟨-, hi⟩ := Finset.mem_erase.1 hi
    exact Finset.mem_erase.2 ⟨fun e => h (e ▸ hδ i hi), hT hi h⟩
  obtain ⟨s', hs', hgen'⟩ := ih _ (Finset.erase_ssubset hi₀) hT'
  have hsub : F.supportedBy (T.erase i₀ : Finset F.basis) ≤ F.supportedBy T := fun x hx =>
    mem_supportedBy.2 fun i hi => mem_supportedBy.1 hx i fun h => hi (Finset.mem_of_mem_erase h)
  let ev : F.toDGModule.carrier →+ (DGModule.self R.obj).carrier := Finsupp.applyAddHom i₀
  let K : AddSubgroup (DGModule.self R.obj).carrier :=
    (F.toDGModule.cycles n ⊓ F.supportedBy T).map ev
  have hcoef : ∀ x : F.toDGModule.carrier, x ∈ F.toDGModule.cycles n → x ∈ F.supportedBy T →
      ev x ∈ (DGModule.self R.obj).cycles (n - F.degree i₀) := fun x hx hx' => by
    refine ⟨hx.1 i₀, ?_⟩
    refine ((extendD_apply_of_forall_eq_zero (F := F) fun i hi => hδ i ?_).symm).trans ?_
    · by_contra h
      exact Finsupp.mem_support_iff.1 hi (mem_supportedBy.1 hx' i h)
    · exact DFunLike.congr_fun (show extendD R.obj F.differential x = 0 from hx.2) i₀
  obtain ⟨g, hg, hg'⟩ := hfin (n - F.degree i₀)
  obtain ⟨t, ht, ht'⟩ := DGModule.exists_finset_generators hg (K := K)
    (by rintro _ ⟨x, hx, rfl⟩; exact hcoef x hx.1 hx.2)
    (by
      rintro c hc hc' _ ⟨x, hx, rfl⟩
      refine ⟨c • x, ⟨DGModule.smul_mem_cycles hc hc' hx.1, ?_⟩, rfl⟩
      exact Submodule.smul_mem (Finsupp.supported R.obj.carrier R.obj.carrier (T : Set F.basis))
        c hx.2)
    (by rintro _ ⟨x, hx, rfl⟩; exact hg' (hcoef x hx.1 hx.2))
  choose lift hlift hlift' using fun a : t => AddSubgroup.mem_map.1 (ht a.2)
  refine ⟨s' ∪ Finset.univ.image lift, fun x hx => ?_, fun x hx hx' => ?_⟩
  · rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(hs' x h).1, hsub (hs' x h).2⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
      exact hlift a
  set G : AddSubgroup F.toDGModule.carrier := F.toDGModule.zeroSpan (s' ∪ Finset.univ.image lift) ⊔
    (F.degSubgroup (n + 1) ⊓ F.supportedBy T).map F.toDGModule.d with hG
  have key : (DGModule.self R.obj).zeroSpan t ⊔
      (DGModule.self R.obj).boundaries (n - F.degree i₀) ≤
        (G ⊓ (F.toDGModule.cycles n ⊓ F.supportedBy T)).map ev := by
    refine sup_le ((AddSubgroup.closure_le _).2 ?_) ?_
    · rintro _ ⟨c, hc, hc', a, ha, rfl⟩
      refine ⟨c • lift ⟨a, ha⟩, ⟨?_, DGModule.smul_mem_cycles hc hc' (hlift _).1, ?_⟩, ?_⟩
      · exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨c, hc, hc', _,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl⟩)
      · exact Submodule.smul_mem (Finsupp.supported R.obj.carrier R.obj.carrier (T : Set F.basis))
          c (hlift _).2
      · show c • ev (lift ⟨a, ha⟩) = c • a
        rw [hlift' ⟨a, ha⟩]
    · rintro _ ⟨b, hb, rfl⟩
      let e : F.basis →₀ R.obj.carrier := Finsupp.single i₀ b
      have he : e ∈ F.degSubgroup (n + 1) := F.single_mem hb (by ring)
      have he' : e ∈ F.supportedBy T := mem_supportedBy.2 fun i hi =>
        Finsupp.single_eq_of_ne fun h => hi (h ▸ hi₀)
      refine ⟨F.toDGModule.d e,
        ⟨AddSubgroup.mem_sup_right (AddSubgroup.mem_map.2 ⟨e, ⟨he, he'⟩, rfl⟩),
          F.toDGModule.boundaries_le_cycles n ⟨e, he, rfl⟩,
          extendD_mem_supportedBy hT he'⟩, ?_⟩
      refine (extendD_apply_of_forall_eq_zero (F := F) fun i hi => hδ i ?_).trans ?_
      · by_contra h
        exact Finsupp.mem_support_iff.1 hi (mem_supportedBy.1 he' i h)
      · exact congrArg R.obj.d Finsupp.single_eq_same
  obtain ⟨y, ⟨hyG, hy⟩, hyx⟩ := key (ht' ⟨x, ⟨hx, hx'⟩, rfl⟩)
  have hdiff : x - y ∈ F.supportedBy (T.erase i₀ : Finset F.basis) := mem_supportedBy.2 fun i hi => by
    rcases eq_or_ne i i₀ with rfl | hne'
    · show ev (x - y) = 0
      rw [map_sub, hyx, sub_self]
    · exact mem_supportedBy.1 (sub_mem hx' hy.2) i fun h => hi (Finset.mem_erase.2 ⟨hne', h⟩)
  have hmono : F.toDGModule.zeroSpan s' ⊔
      (F.degSubgroup (n + 1) ⊓ F.supportedBy (T.erase i₀ : Finset F.basis)).map F.toDGModule.d ≤
        G := by
    refine sup_le_sup (AddSubgroup.closure_mono ?_) (AddSubgroup.map_mono (inf_le_inf_left _ hsub))
    rintro _ ⟨c, hc, hc', a, ha, rfl⟩
    exact ⟨c, hc, hc', a, Finset.mem_union_left _ ha, rfl⟩
  rw [← sub_add_cancel x y]
  exact add_mem (hmono (hgen' _ (sub_mem hx hy.1) hdiff)) hyG

/-- **Homology is finitely generated.** Over a connective algebra with Noetherian `H₀` and
finitely generated homology, a semifree module with finitely many generators in each degree and
none below `a` has finitely generated homology in every degree. -/
theorem hasFiniteHomology_of_finite_degree (hR : ∀ e < 0, R.obj.deg e = ⊥)
    (hfin : ∀ n, (DGModule.self R.obj).HasFiniteHomology n) (F : SemifreeModule R.obj) {a : ℤ}
    (hdeg : ∀ q, {i : F.basis | F.degree i = q}.Finite) (hlow : ∀ i, a ≤ F.degree i) (n : ℤ) :
    F.toDGModule.HasFiniteHomology n := by
  classical
  have hT : {i : F.basis | F.degree i ≤ n}.Finite :=
    ((Finset.Icc a n).finite_toSet.biUnion fun q _ => hdeg q).subset fun i hi =>
      Set.mem_biUnion (Finset.mem_Icc.2 ⟨hlow i, hi⟩) rfl
  have hclosed : F.IsCellClosed (hT.toFinset : Set F.basis) := by
    intro i l hi h
    rw [Set.Finite.coe_toFinset] at hi ⊢
    by_contra hl
    refine h ((Submodule.mem_bot k).1 (hR (F.degree i - 1 - F.degree l) ?_ ▸ F.differential_mem i l))
    simp only [Set.mem_ofPred_eq] at hi hl
    omega
  obtain ⟨s, hs, hgen⟩ := exists_finset_cycles hfin n hT.toFinset hclosed
  refine ⟨s, fun x hx => (hs x hx).1, fun x hx => ?_⟩
  have hx' : x ∈ F.supportedBy (hT.toFinset : Set F.basis) := mem_supportedBy.2 fun i hi => by
    refine (Submodule.mem_bot k).1 (hR (n - F.degree i) ?_ ▸ hx.1 i)
    rw [Set.Finite.coe_toFinset] at hi
    simp only [Set.mem_ofPred_eq] at hi
    omega
  exact sup_le_sup le_rfl (AddSubgroup.map_mono inf_le_left) (hgen x hx hx')

end SemifreeModule

end DerivedGeometry
