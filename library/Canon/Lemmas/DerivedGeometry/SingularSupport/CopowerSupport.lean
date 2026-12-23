import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick

/-!
# Finite sums of copies of a coherent module

A finite sum of copies of a semifree module splits by inclusions and projections, so it is
coherent when the module is, with singular support inside that of the module.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.copowerProj`: the projections.
* `DerivedGeometry.SemifreeModule.isCoherent_copower`,
  `DerivedGeometry.DG.mapSupport_copower_subset`.
-/

universe u

open CategoryTheory DerivedGeometry.DGModule

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

namespace SemifreeModule

variable (M : SemifreeModule R.obj) {J : Type u} [DecidableEq J]

/-- The projection to one copy. -/
noncomputable def copowerProj (j : J) :
    (sigma fun _ : J => M).toDGModule ⟶ M.toDGModule :=
  (sigma fun _ : J => M).lift (fun p => if p.1 = j then (M.gen p.2).val else 0)
    (fun p => by
      split_ifs
      exacts [M.gen_mem p.2, zero_mem _])
    (fun p => by
      refine Eq.trans ?_ (Finsupp.linearCombination_mapDomain R.obj.carrier
        (v' := fun q : Σ _ : J, M.basis => if q.1 = j then (M.gen q.2).val else 0)
        (Sigma.mk p.1) (M.differential p.2)).symm
      by_cases h : p.1 = j
      · simp only [h, if_true, Function.comp_def]
        refine (M.d_gen p.2).trans (Eq.symm ?_)
        exact (Finsupp.linearCombination_apply _ _).trans ((Finsupp.sum_congr fun i _ =>
          (Finsupp.smul_single _ _ _).trans (congrArg _ (mul_one _))).trans (Finsupp.sum_single _))
      · simp only [h, if_false, Function.comp_def, map_zero]
        exact ((Finsupp.linearCombination_apply _ _).trans (by simp)).symm)

/-- A projection on the generators. -/
theorem copowerProj_gen (j : J) (p : (sigma fun _ : J => M).basis) :
    (copowerProj M j).toLinearMap ((sigma fun _ : J => M).gen p).val =
      if p.1 = j then (M.gen p.2).val else 0 :=
  (sigma fun _ : J => M).lift_gen _ _ _ p

/-- A copy followed by its projection is the identity, by another one zero. -/
theorem copowerProj_sigmaIncl (j j' : J) (x : M.toDGModule.carrier) :
    (copowerProj M j).toLinearMap ((sigmaIncl (fun _ : J => M) j').toLinearMap x) =
      if j' = j then x else 0 := by
  have h : (copowerProj M j).toLinearMap.comp (sigmaIncl (fun _ : J => M) j').toLinearMap =
      if j' = j then LinearMap.id else 0 := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    show (copowerProj M j).toLinearMap ((sigmaIncl (fun _ : J => M) j').toLinearMap (M.gen i).val)
      = _
    rw [sigmaIncl_gen (fun _ : J => M) j' i, copowerProj_gen]
    show (if j' = j then _ else _) = _
    split_ifs <;> rfl
  refine (LinearMap.congr_fun h x).trans ?_
  split_ifs <;> rfl

/-- An element is the sum of its parts in the copies. -/
theorem sum_sigmaIncl_copowerProj [Fintype J]
    (x : (sigma fun _ : J => M).toDGModule.carrier) :
    ∑ j, (sigmaIncl (fun _ : J => M) j).toLinearMap ((copowerProj M j).toLinearMap x) = x := by
  have h : ∑ j, (sigmaIncl (fun _ : J => M) j).toLinearMap.comp
      (copowerProj M j).toLinearMap = LinearMap.id := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    refine (LinearMap.sum_apply _ _ _).trans ?_
    refine (Finset.sum_eq_single p.1 (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h).trans
      ?_
    · show (sigmaIncl (fun _ : J => M) j).toLinearMap
        ((copowerProj M j).toLinearMap ((sigma fun _ : J => M).gen p).val) = 0
      rw [copowerProj_gen, if_neg (Ne.symm hj), map_zero]
    · show (sigmaIncl (fun _ : J => M) p.1).toLinearMap
        ((copowerProj M p.1).toLinearMap ((sigma fun _ : J => M).gen p).val) =
          ((sigma fun _ : J => M).gen p).val
      rw [copowerProj_gen, if_pos rfl]
      exact sigmaIncl_gen (fun _ : J => M) p.1 p.2
  exact (LinearMap.sum_apply _ _ _).symm.trans (LinearMap.congr_fun h x)

variable [Finite J]

/-- A finite sum of copies of a coherent module is coherent. -/
theorem isCoherent_copower (hM : M.toDGModule.IsCoherent) :
    (sigma fun _ : J => M).toDGModule.IsCoherent := by
  classical
  cases nonempty_fintype J
  let S := (sigma fun _ : J => M).toDGModule
  let i : J → homCycles M.toDGModule S 0 := fun j => homCycleOfHom (sigmaIncl (fun _ : J => M) j)
  let p : J → homCycles S M.toDGModule 0 := fun j => homCycleOfHom (copowerProj M j)
  have hsum : ∀ x : S.carrier, ∑ j, (i j).1 ((p j).1 x) = x := sum_sigmaIncl_copowerProj M
  obtain ⟨⟨a, b, hab⟩, hfin⟩ := hM
  refine ⟨⟨a, b, fun n hn x hx => ?_⟩, fun n => ?_⟩
  · rw [← hsum x]
    refine sum_mem fun j _ => ?_
    have h := hab n hn (by simpa using apply_mem_cycles (p j) hx)
    simpa using apply_mem_boundaries (i j) h
  obtain ⟨s, hs, hgen⟩ := hfin n
  refine ⟨Finset.univ.biUnion fun j => s.image (i j).1, fun z hz => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hz)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    simpa using apply_mem_cycles (i j) (hs (Finset.mem_coe.2 hw))
  · rw [← hsum x]
    refine sum_mem fun j _ => ?_
    have hle : M.toDGModule.zeroSpan s ⊔ M.toDGModule.boundaries n ≤
        (S.zeroSpan (Finset.univ.biUnion fun j => s.image (i j).1) ⊔ S.boundaries n).comap
          (i j).1 := by
      refine sup_le ((AddSubgroup.closure_le _).2 ?_) fun y hy => ?_
      · rintro _ ⟨c, hc, hc', w, hw, rfl⟩
        refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
          ⟨c, hc, hc', (i j).1 w, Finset.mem_biUnion.2
            ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hw⟩, ?_⟩)
        exact ((sigmaIncl (fun _ : J => M) j).toLinearMap.map_smul c w).symm
      · exact AddSubgroup.mem_sup_right (by simpa using apply_mem_boundaries (i j) hy)
    exact hle (hgen (by simpa using apply_mem_cycles (p j) hx))

end SemifreeModule

namespace DG

open SemifreeModule

variable (M : SemifreeModule R.obj) {J : Type u} [Finite J]

/-- A finite sum of copies is supported inside the support of the module. -/
theorem mapSupport_copower_subset [Fact (IsSemifree R)] :
    mapSupport (sigma fun _ : J => M) ⊆ mapSupport M := by
  classical
  cases nonempty_fintype J
  refine closure_mono (Set.iUnion₂_mono fun P _ p hp => ?_)
  by_contra hpM
  obtain ⟨x, hx⟩ := Module.mem_support_iff'.1 hp
  let i := fun j : J => homClass (homCycleOfHom (sigmaIncl (fun _ : J => M) j))
  let q := fun j : J => homClass (homCycleOfHom (copowerProj M j))
  have hid : homId (sigma fun _ : J => M).toDGModule =
      ∑ j, homComp (add_zero 0) (i j) (q j) := by
    simp only [i, q, homComp_homClass]
    refine Eq.trans ?_ (map_sum (QuotientAddGroup.mk' _) _ _)
    refine congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))
    simp only [AddSubgroup.val_finsetSum, AddMonoidHom.finsetSum_apply]
    exact (sum_sigmaIncl_copowerProj M x).symm
  choose I hI hI' using fun j => exists_postcompose (F := P) (i j)
  choose Q hQ hQ' using fun j => exists_postcompose (F := P) (q j)
  have hsum : ∀ y, ∑ j, I j (Q j y) = y := fun y => by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
    | of n z =>
      simp only [hQ _ n n (add_zero n), hI _ n n (add_zero n)]
      refine (map_sum (DirectSum.of _ n) _ _).symm.trans (congrArg _ ?_)
      conv_rhs => rw [← homComp_homId_left z, hid, map_sum, AddMonoidHom.finsetSum_apply]
      exact Finset.sum_congr rfl fun j _ => homComp_assoc _ _ _ _ _ _ _
  have hkill : ∀ y : TotalHom P M, ∃ s ∉ p.asIdeal, s • y = 0 := by
    simpa using mt Module.mem_support_iff'.2 hpM
  choose s hs hs' using fun j => hkill (Q j x)
  refine hx (∏ j, s j) (fun h => ?_) ?_
  · obtain ⟨j, -, hj⟩ := p.isPrime.prod_mem_iff.1 h
    exact hs j hj
  · rw [← hsum x, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← hI', ← Finset.mul_prod_erase _ s (Finset.mem_univ j), mul_comm, mul_smul, hs', smul_zero,
      map_zero]

end DG

end DerivedGeometry
