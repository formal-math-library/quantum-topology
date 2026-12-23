import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Amplitude
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FiniteHomology.Perfect
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.ResidueExactness

/-!
# A resolution of the differentials with finitely many generators in each degree

Over a Noetherian `ℚ`-algebra, a semifree algebra with `H₀` of finite type and differentials
perfect of Tor amplitude `[0, 1]` has finitely generated homology, so the differentials have a
semifree resolution with finitely many generators in each degree, none negative; its base changes
to discrete algebras, in particular to the residue fields, are exact outside degrees zero and one.

* `DerivedGeometry.DGModule.hasFiniteHomology_self`: the two forms of finite homology;
* `DerivedGeometry.FreeGenerators.exists_finite_resolution_differentials`: the resolution;
* `DerivedGeometry.FreeGenerators.exists_finite_resolution_residue`: at the residue fields.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace DGModule

variable {R : CommDGAlgCat.{u} k}

set_option synthInstance.maxHeartbeats 100000 in
/-- Finitely generated homology modules give finite homology of the algebra as a module over
itself. -/
theorem hasFiniteHomology_self {n : ℤ}
    (h : Module.Finite R.homologyZero (R.homologyModule n)) :
    (DGModule.self R.obj).HasFiniteHomology n := by
  classical
  obtain ⟨t, ht⟩ := h.fg_top
  choose z hz using fun y : R.homologyModule n => toHomologyModule_surjective n y
  refine ⟨t.image fun y => (z y).1, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (z y).2
  let S := AddSubgroup.closure {y : R.obj.carrier |
      ∃ a ∈ R.obj.deg 0, R.obj.d a = 0 ∧ ∃ x ∈ t.image fun y => (z y).1, a * x = y} ⊔
    (homogeneousBoundaries R n).toAddSubgroup
  show x ∈ S
  have hS : ∀ (c : R.zeroCycles) (w : R.obj.carrier), w ∈ S → w * c.1 ∈ S := fun c w hw => by
    obtain ⟨p, hp, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hw
    rw [add_mul]
    refine add_mem (AddSubgroup.mem_sup_left ?_)
      (AddSubgroup.mem_sup_right (mul_zeroCycle_mem_boundaries hb c))
    refine AddSubgroup.closure_induction (p := fun p _ => p * c.1 ∈ _) (fun y hy => ?_)
      (by rw [zero_mul]; exact zero_mem _)
      (fun _ _ _ _ hp hq => by rw [add_mul]; exact add_mem hp hq)
      (fun _ _ hp => by rw [neg_mul]; exact neg_mem hp) hp
    obtain ⟨a, ha, hda, u, hu, rfl⟩ := hy
    refine AddSubgroup.subset_closure
      ⟨a * c.1, by simpa using SetLike.mul_mem_graded ha c.2.1, ?_, u, hu, ?_⟩
    · rw [R.obj.d_mul c.1 ha, hda, c.2.2]
      simp
    · rw [mul_assoc, mul_assoc, mul_comm_of_deg_zero c.2.1 u]
  have key : ∀ y ∈ Submodule.span R.homologyZero (t : Set (R.homologyModule n)),
      ∀ x : homogeneousCycles R n, toHomologyModule R n x = y → x.1 ∈ S := by
    have hbd : ∀ x w : homogeneousCycles R n, toHomologyModule R n x = toHomologyModule R n w →
        w.1 ∈ S → x.1 ∈ S := fun x w e hw => by
      rw [← sub_eq_zero, ← map_sub, toHomologyModule_eq_zero_iff] at e
      rw [← sub_add_cancel x.1 w.1]
      exact add_mem (AddSubgroup.mem_sup_right e) hw
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      intro x hx
      refine hbd x (z y) (hx.trans (hz y).symm) (AddSubgroup.mem_sup_left
        (AddSubgroup.subset_closure ⟨1, SetLike.one_mem_graded R.obj.deg, DGAlgCat.d_unit R.obj,
          (z y).1, Finset.mem_image_of_mem _ hy, one_mul _⟩))
    | zero => exact fun x hx => hbd x 0 (hx.trans (map_zero _).symm) (zero_mem S)
    | add y y' _ _ hy hy' =>
      exact fun x hx => hbd x (z y + z y') (hx.trans (by rw [map_add, hz, hz]))
        (add_mem (hy _ (hz y)) (hy' _ (hz y')))
    | smul c y _ hy =>
      intro x hx
      obtain ⟨c, rfl⟩ := zeroCycleClass_surjective c
      exact hbd x ⟨(z y).1 * c.1, mul_zeroCycle_mem_cycles (z y).2 c⟩
        (hx.trans (by rw [toHomologyModule_mul, hz])) (hS c _ (hy _ (hz y)))
  exact key _ (ht ▸ Submodule.mem_top) ⟨x, hx⟩ rfl

/-- Finite generation of homology passes along maps that are surjective on homology. -/
theorem HasFiniteHomology.of_surjective {M N : DGModule R.obj} (f : homCycles M N 0) {n : ℤ}
    (hf : ∀ y ∈ N.cycles n, ∃ x ∈ M.cycles n, f.1 x - y ∈ N.boundaries n)
    (hM : M.HasFiniteHomology n) : N.HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hgen⟩ := hM
  refine ⟨s.image f.1, fun z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    simpa using apply_mem_cycles f (hs hx)
  · obtain ⟨x, hx, hxy⟩ := hf y hy
    have hle : M.zeroSpan s ⊔ M.boundaries n ≤
        (N.zeroSpan (s.image f.1) ⊔ N.boundaries n).comap f.1 := by
      refine sup_le ((AddSubgroup.closure_le _).2 ?_) fun u hu => ?_
      · rintro _ ⟨c, hc, hc', u, hu, rfl⟩
        refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
          ⟨c, hc, hc', f.1 u, Finset.mem_image_of_mem _ hu, ?_⟩)
        rw [f.2.1.2 hc, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      · exact AddSubgroup.mem_sup_right (by simpa using apply_mem_boundaries f hu)
    rw [← sub_sub_cancel (f.1 x) y]
    exact sub_mem (hle (hgen hx)) (AddSubgroup.mem_sup_right hxy)

end DGModule

namespace FreeGenerators

open DGModule DG

variable [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

include G in
/-- The differentials have no elements of negative degree. -/
theorem homologyVanishes_differentials {n : ℤ} (hn : n < 0) :
    (differentials A).HomologyVanishes n := fun z hz => by
  have h0 : G.ofDifferentials.toLinearMap z = 0 := Finsupp.ext fun i =>
    G.eq_zero_of_neg (show n - G.degree i < 0 by omega) (G.ofDifferentials.map_mem hz.1 i)
  rw [← G.combineD_coordinates z, show G.coordinates z = 0 from h0, map_zero]
  exact zero_mem _

include G in
/-- The homology of perfect differentials of Tor amplitude `[0, 1]` is finitely generated. -/
theorem hasFiniteHomology_differentials [IsNoetherianRing k]
    [Algebra.FiniteType k A.zeroHomology]
    (hA : IsPerfectOfTorAmplitude (differentials A) 0 1) (n : ℤ) :
    (differentials A).HasFiniteHomology n := by
  classical
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have hself : ∀ q, (DGModule.self A.obj).HasFiniteHomology q := fun q =>
    hasFiniteHomology_self (finite_homologyModule_of_isPerfectOfTorAmplitude G hA q)
  obtain ⟨Q, ⟨f, hf, hiso⟩, ⟨P, hP, i, hi, r, hr, hri⟩, -⟩ := hA
  obtain ⟨a, ha⟩ := (Set.finite_range P.degree).bddBelow
  have hPfin := SemifreeModule.hasFiniteHomology_of_finite_degree
    (fun e he => eq_bot_iff.2 fun x hx => G.eq_zero_of_neg he hx) hself P
    (fun q => Set.toFinite _) (fun i => ha ⟨i, rfl⟩) n
  have hQ : Q.toDGModule.HasFiniteHomology n := by
    refine HasFiniteHomology.of_retract (add_zero 0) ⟨i, hi⟩ ⟨r, hr⟩ ?_ (by rwa [add_zero])
    rw [homComp_homClass, homId, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
    have := neg_mem hri
    rwa [neg_sub] at this
  exact hQ.of_surjective ⟨f, hf⟩ fun y hy => by
    obtain ⟨x, hx, hxy⟩ := (hiso n).1 y hy
    exact ⟨x, hx, QuotientAddGroup.eq_iff_sub_mem.1 hxy⟩

include G in
/-- **A finite resolution of perfect differentials**: finitely many generators in each degree,
none of negative degree, and Tor amplitude `[0, 1]`. -/
theorem exists_finite_resolution_differentials [IsNoetherianRing k]
    [Algebra.FiniteType k A.zeroHomology]
    (hA : IsPerfectOfTorAmplitude (differentials A) 0 1) :
    ∃ F : SemifreeModule A.obj, IsSemifreeResolution F (differentials A) ∧
      (∀ q, {i | F.degree i = q}.Finite) ∧ (∀ i, 0 ≤ F.degree i) ∧ F.HasTorAmplitude 0 1 := by
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨F, hfin, hlow, hf⟩ := exists_finiteCells_resolution
    (fun e he => eq_bot_iff.2 fun x hx => G.eq_zero_of_neg he hx)
    (fun q => hasFiniteHomology_self (finite_homologyModule_of_isPerfectOfTorAmplitude G hA q))
    (differentials A) (fun n hn => G.homologyVanishes_differentials hn)
    (G.hasFiniteHomology_differentials hA)
  obtain ⟨Q, hQ, -, hamp⟩ := hA
  exact ⟨F, hf, hfin, hlow, G.hasTorAmplitude_of_resolution hQ hamp hf⟩

include G in
/-- The base changes of a finite resolution of perfect differentials to the residue fields of the
maximal ideals of `H₀` have homology in degrees zero and one only. -/
theorem exists_finite_resolution_residue [IsNoetherianRing k]
    [Algebra.FiniteType k A.zeroHomology]
    (hR : ∀ e : ℤ, e < 0 → ∀ a ∈ A.obj.deg e, a = 0)
    (hA : IsPerfectOfTorAmplitude (differentials A) 0 1) :
    ∃ F : SemifreeModule A.obj, IsSemifreeResolution F (differentials A) ∧
      (∀ q, {i | F.degree i = q}.Finite) ∧ (∀ i, 0 ≤ F.degree i) ∧
        ∀ m : Ideal A.zeroHomology, m.IsMaximal → ∀ q ∉ Set.Icc (0 : ℤ) 1,
          (F.baseChange (SemifreeModule.residueMap hR m).hom).toDGModule.HomologyVanishes q := by
  obtain ⟨F, hF, hfin, hlow, hamp⟩ := G.exists_finite_resolution_differentials hA
  exact ⟨F, hF, hfin, hlow, fun m _ q hq =>
    hamp _ (SemifreeModule.residueMap hR m) (fun n hn => by simp [degreeZeroDeg, hn]) q hq⟩

end FreeGenerators

end DerivedGeometry
