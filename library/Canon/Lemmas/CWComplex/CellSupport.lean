import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.SingularHomology.PairExcision

/-!
# The support of a cellular chain of a covering

Let `p : E → X` be a covering of a CW complex whose group `G` of deck transformations acts
transitively on the fibres, with a fundamental family `f` of lifted cells, so that the cellular
`n`-chains of `E` are free on the translates `g • f.lift n i` of the lifted `n`-cells.  A
cellular chain which is carried by a subset of the preimage of the `n`-skeleton that misses an
open `n`-cell has coefficient zero at that cell.

* `Topology.RelCWComplex.relativeHomology_liftedSkeletonLT_succ_diff_openCell`: the preimage of
  the `n`-skeleton with one open `n`-cell removed is obtained from the preimage of the
  `(n - 1)`-skeleton by attaching the other `n`-cells, so its relative homology in degree `n`
  is free on the classes of the other cells.  This is the attachment of
  `Topology.RelCWComplex.exists_cellAttachment_lifted` restricted to the complement of the
  cell, fed to `AlgebraicTopology.relativeHomology.cellAttachment_of_expansion`.
* `Topology.RelCWComplex.repr_map_eq_zero_of_disjoint`: for `B ⊆ A` with `A` in the preimage of
  the `n`-skeleton, `B` in the preimage of the `(n - 1)`-skeleton and `A` disjoint from the open
  cell `g • f.lift n i`, the image of `H_n(A, B)` in the cellular `n`-chains has coordinate zero
  at `(i, g)` in the basis of the lifted cells.
-/

open CategoryTheory Limits Set Metric AlgebraicTopology

universe u v

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R]

section Covering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type*} [Group G] [MulAction G E]
  [ContinuousConstSMul G E]

omit [ContinuousConstSMul G E] in
/-- The open cells of dimension `n` of a covering of a CW complex miss the preimage of the
skeleton of the cells of dimension less than `n`: the latter lies in the complement of the
translate by `g` of the image of the open ball under a lifted characteristic map, inside the
preimage of the skeleton of the cells of dimension at most `n`. -/
theorem liftedSkeletonLT_subset_diff_openCell (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) (i : cell (univ : Set X) n) (g : G) :
    liftedSkeletonLT p (univ : Set X) n ⊆ liftedSkeletonLT p (univ : Set X) (n + 1) \
      (fun v : closedBall (0 : Fin n → ℝ) 1 => g • f.lift n i v) ''
        {v | ‖(v : Fin n → ℝ)‖ < 1} := by
  refine fun e he => ⟨liftedSkeletonLT_subset_succ p (univ : Set X) n he, ?_⟩
  rintro ⟨v, hv, rfl⟩
  have h1 : p (g • f.lift n i v) ∈ (skeletonLT (univ : Set X) n : Set X) := he
  rw [hp.map_smul, f.apply_lift] at h1
  have h2 := mem_sphere_zero_iff_norm.1 ((map_mem_skeletonLT_iff i v.2).1 h1)
  exact absurd h2 (ne_of_lt hv)

/-- **The relative homology of a lifted skeleton with one open cell removed.**  Let `p : E → X`
be a covering of a CW complex whose group `G` of deck transformations acts transitively on the
fibres, and let `f` be a fundamental family of lifted cells.  Remove from the preimage of the
skeleton of the cells of dimension at most `n` the open cell `g₀ • f.lift n i₀`.  The relative
singular homology of the rest modulo the preimage of the skeleton of the cells of dimension
less than `n` is free in degree `n`, with a basis formed by the classes of the translates of
the lifted cells other than the removed one. -/
theorem relativeHomology_liftedSkeletonLT_succ_diff_openCell (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) (i₀ : cell (univ : Set X) n) (g₀ : G) :
    ∃ b : Module.Basis {j : cell (univ : Set X) n × G // j ≠ (i₀, g₀)} R
        (relativeHomology R (liftedSkeletonLT p (univ : Set X) (n + 1) \
          (fun v : closedBall (0 : Fin n → ℝ) 1 => g₀ • f.lift n i₀ v) ''
            {v | ‖(v : Fin n → ℝ)‖ < 1})
          (liftedSkeletonLT p (univ : Set X) n)
          (liftedSkeletonLT_subset_diff_openCell hp f n i₀ g₀) n),
      ∀ j, b j = relativeHomology.ofSimplex R _ _
        (liftedSkeletonLT_subset_diff_openCell hp f n i₀ g₀) n
        (((smulMap G j.1.2).comp (f.lift n j.1.1)).comp (stdSimplex.toClosedBall n)) := by
  obtain ⟨Ψ, hΨ, hB, hcov, hinj, hopen, hclosed, hΓ⟩ := exists_cellAttachment_lifted hp f n
  have hpΨ : ∀ (j : cell (univ : Set X) n × G) (x : closedBall (0 : Fin n → ℝ) 1),
      p (Ψ j x : E) = map n j.1 x := by
    rintro ⟨i, g⟩ x
    rw [hΨ, hp.map_smul, f.apply_lift]
  have hsph : ∀ (j : cell (univ : Set X) n × G) (x : closedBall (0 : Fin n → ℝ) 1),
      ‖(x : Fin n → ℝ)‖ = 1 → (Ψ j x : E) ∈ liftedSkeletonLT p (univ : Set X) n := by
    intro j x hx
    change p (Ψ j x : E) ∈ (skeletonLT (univ : Set X) n : Set X)
    rw [hpΨ]
    exact (map_mem_skeletonLT_iff j.1 x.2).2 (mem_sphere_zero_iff_norm.2 hx)
  have hint : ∀ (j : cell (univ : Set X) n × G) (x : closedBall (0 : Fin n → ℝ) 1),
      ‖(x : Fin n → ℝ)‖ < 1 → (Ψ j x : E) ∉ liftedSkeletonLT p (univ : Set X) n := by
    intro j x hx hmem
    have hmem' : p (Ψ j x : E) ∈ (skeletonLT (univ : Set X) n : Set X) := hmem
    rw [hpΨ] at hmem'
    have h1 := mem_sphere_zero_iff_norm.1 ((map_mem_skeletonLT_iff j.1 x.2).1 hmem')
    exact absurd h1 hx.ne
  have hnorm : ∀ x : closedBall (0 : Fin n → ℝ) 1, ¬ ‖(x : Fin n → ℝ)‖ < 1 →
      ‖(x : Fin n → ℝ)‖ = 1 := fun x hx =>
    le_antisymm (mem_closedBall_zero_iff.1 x.2) (not_lt.1 hx)
  -- the cells other than the removed one miss the removed open cell
  have hmiss : ∀ j : cell (univ : Set X) n × G, j ≠ (i₀, g₀) →
      ∀ x : closedBall (0 : Fin n → ℝ) 1, (Ψ j x : E) ∉
        (fun v : closedBall (0 : Fin n → ℝ) 1 => g₀ • f.lift n i₀ v) ''
          {v | ‖(v : Fin n → ℝ)‖ < 1} := by
    rintro j hj x ⟨v, hv, hvx⟩
    have h1 : Ψ (i₀, g₀) v = Ψ j x := Subtype.ext ((hΨ i₀ g₀ v).trans hvx)
    by_cases hx : ‖(x : Fin n → ℝ)‖ < 1
    · exact hj (hinj _ _ _ _ hv hx h1).1.symm
    · exact hint (i₀, g₀) v hv (h1 ▸ hsph j x (hnorm x hx))
  -- the cells of the complement, and its inclusion into the lifted skeleton
  let Ψ' : {j : cell (univ : Set X) n × G // j ≠ (i₀, g₀)} →
      C(closedBall (0 : Fin n → ℝ) 1, ↥(liftedSkeletonLT p (univ : Set X) (n + 1) \
        (fun v : closedBall (0 : Fin n → ℝ) 1 => g₀ • f.lift n i₀ v) ''
          {v | ‖(v : Fin n → ℝ)‖ < 1})) :=
    fun j => ⟨fun x => ⟨(Ψ j.1 x : E), (Ψ j.1 x).2, hmiss j.1 j.2 x⟩,
      (continuous_subtype_val.comp (Ψ j.1).continuous).subtype_mk _⟩
  let ι : C(↥(liftedSkeletonLT p (univ : Set X) (n + 1) \
        (fun v : closedBall (0 : Fin n → ℝ) 1 => g₀ • f.lift n i₀ v) ''
          {v | ‖(v : Fin n → ℝ)‖ < 1}), ↥(liftedSkeletonLT p (univ : Set X) (n + 1))) :=
    ⟨fun y => ⟨(y : E), y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hιΨ : ∀ j x, ι (Ψ' j x) = Ψ j.1 x := fun j x => rfl
  have hιinj : Function.Injective ι := fun a b hab => by
    have h1 : ((ι a : ↥(liftedSkeletonLT p (univ : Set X) (n + 1))) : E) = (ι b : E) :=
      congrArg Subtype.val hab
    exact Subtype.ext h1
  -- a point of a cell which lies in the complement lies in a cell other than the removed one
  have hne : ∀ (y : ↥(liftedSkeletonLT p (univ : Set X) (n + 1) \
        (fun v : closedBall (0 : Fin n → ℝ) 1 => g₀ • f.lift n i₀ v) ''
          {v | ‖(v : Fin n → ℝ)‖ < 1})) (j : cell (univ : Set X) n × G)
      (x : closedBall (0 : Fin n → ℝ) 1), ‖(x : Fin n → ℝ)‖ < 1 → Ψ j x = ι y →
        j ≠ (i₀, g₀) := by
    rintro y j x hx hjx rfl
    refine y.2.2 ⟨x, hx, ?_⟩
    have h1 : (Ψ (i₀, g₀) x : E) = (y : E) := congrArg Subtype.val hjx
    exact (hΨ i₀ g₀ x).symm.trans h1
  have hcov' : ∀ y : ↥(liftedSkeletonLT p (univ : Set X) (n + 1) \
        (fun v : closedBall (0 : Fin n → ℝ) 1 => g₀ • f.lift n i₀ v) ''
          {v | ‖(v : Fin n → ℝ)‖ < 1}),
      (y : E) ∉ liftedSkeletonLT p (univ : Set X) n → ∃ j x, Ψ' j x = y := by
    intro y hy
    obtain ⟨j, x, hjx⟩ := hcov (ι y) hy
    have hx : ‖(x : Fin n → ℝ)‖ < 1 := by
      by_contra hx
      have h1 := hsph j x (hnorm x hx)
      rw [hjx] at h1
      exact hy h1
    exact ⟨⟨j, hne y j x hx hjx⟩, x, hιinj hjx⟩
  obtain ⟨-, b, hb⟩ := relativeHomology.cellAttachment_of_expansion R
    (liftedSkeletonLT_subset_diff_openCell hp f n i₀ g₀) n Ψ'
    (hB.preimage ι.continuous)
    (fun j x hx => hsph j.1 x hx)
    (fun j x hx => hint j.1 x hx)
    (fun j j' x y hx hy hxy => by
      obtain ⟨h1, h2⟩ := hinj j.1 j'.1 x y hx hy (congrArg ι hxy)
      exact ⟨Subtype.ext h1, h2⟩)
    hcov'
    (fun j U hU hU1 => by
      have h1 : Ψ' j '' U = ι ⁻¹' (Ψ j.1 '' U) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, hxy⟩
          exact ⟨x, hx, hιinj hxy⟩
      rw [h1]
      exact (hopen j.1 U hU hU1).preimage ι.continuous)
    (by
      have h1 : (⋃ j, Ψ' j '' {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) =
          ι ⁻¹' (⋃ j, Ψ j '' {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) := by
        ext y
        simp only [mem_iUnion, mem_preimage]
        constructor
        · rintro ⟨j, x, hx, rfl⟩
          exact ⟨j.1, x, hx, rfl⟩
        · rintro ⟨j, x, hx, hxy⟩
          have hx1 : ‖(x : Fin n → ℝ)‖ < 1 :=
            lt_of_le_of_lt hx (by norm_num)
          exact ⟨⟨j, hne y j x hx1 hxy⟩, x, hx, hιinj hxy⟩
      rw [h1]
      exact hclosed.preimage ι.continuous)
    (fun γ hγ0 hγs => by
      obtain ⟨Γ, hΓ0, hΓB, hΓΨ⟩ := hΓ γ hγ0 hγs
      have hΓM : ∀ (y : ↥(liftedSkeletonLT p (univ : Set X) (n + 1) \
          (fun v : closedBall (0 : Fin n → ℝ) 1 => g₀ • f.lift n i₀ v) ''
            {v | ‖(v : Fin n → ℝ)‖ < 1})) (s : unitInterval), (Γ (ι y, s) : E) ∉
          (fun v : closedBall (0 : Fin n → ℝ) 1 => g₀ • f.lift n i₀ v) ''
            {v | ‖(v : Fin n → ℝ)‖ < 1} := by
        intro y s
        by_cases hy : (y : E) ∈ liftedSkeletonLT p (univ : Set X) n
        · rw [hΓB (ι y) s hy]
          exact y.2.2
        · obtain ⟨j, x, rfl⟩ := hcov' y hy
          rw [hιΨ, hΓΨ]
          exact hmiss j.1 j.2 _
      refine ⟨⟨fun ys => ⟨(Γ (ι ys.1, ys.2) : E), (Γ (ι ys.1, ys.2)).2, hΓM ys.1 ys.2⟩,
        (continuous_subtype_val.comp (Γ.continuous.comp
          ((ι.continuous.comp continuous_fst).prodMk continuous_snd))).subtype_mk _⟩,
        fun y => ?_, fun y s hy => ?_, fun j x s => ?_⟩
      · have h1 : ((Γ (ι y, 0) : ↥(liftedSkeletonLT p (univ : Set X) (n + 1))) : E) = (ι y : E) :=
          congrArg Subtype.val (hΓ0 (ι y))
        exact Subtype.ext h1
      · have h1 : ((Γ (ι y, s) : ↥(liftedSkeletonLT p (univ : Set X) (n + 1))) : E) = (ι y : E) :=
          congrArg Subtype.val (hΓB (ι y) s hy)
        exact Subtype.ext h1
      · have h1 : ((Γ (Ψ j.1 x, s) : ↥(liftedSkeletonLT p (univ : Set X) (n + 1))) : E) =
            (Ψ j.1 (γ (x, s)) : E) := congrArg Subtype.val (hΓΨ j.1 x s)
        exact Subtype.ext h1)
  refine ⟨b, fun j => ?_⟩
  rw [hb j]
  congr 1
  ext z
  exact hΨ j.1.1 j.1.2 _

/-- **A cellular chain carried away from a cell has no coefficient at it.**  Let `p : E → X` be
a covering of a CW complex whose group `G` of deck transformations acts transitively on the
fibres, `f` a fundamental family of lifted cells, and `b` the basis of the cellular `n`-chains
of `E` formed by the translates of the lifted cells.  If `A` is a subset of the preimage of the
`n`-skeleton which misses the open cell `g • f.lift n i`, and `B ⊆ A` lies in the preimage of
the `(n - 1)`-skeleton, then every cellular chain in the image of `H_n(A, B)` has coefficient
zero at this cell. -/
theorem repr_map_eq_zero_of_disjoint (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ)
    (b : Module.Basis (cell (univ : Set X) n × G) R
      ((cellularChainComplexB R p (univ : Set X)).X n))
    (hb : ∀ i g, b (i, g) = cellClass R p (univ : Set X) n ((smulMap G g).comp (f.lift n i)))
    {A B : Set E} (hBA : B ⊆ A) (hA : A ⊆ liftedSkeletonLT p (univ : Set X) (n + 1))
    (hB : B ⊆ liftedSkeletonLT p (univ : Set X) n) (i : cell (univ : Set X) n) (g : G)
    (hdisj : ∀ v : closedBall (0 : Fin n → ℝ) 1, ‖(v : Fin n → ℝ)‖ < 1 →
      g • f.lift n i v ∉ A)
    (y : relativeHomology R A B hBA n) :
    b.repr ((relativeHomology.map R (ContinuousMap.id E) hBA
      (liftedSkeletonLT_subset_succ p (univ : Set X) n) hA hB n).hom y) (i, g) = 0 := by
  classical
  obtain ⟨b', hb'⟩ := relativeHomology_liftedSkeletonLT_succ_diff_openCell R hp f n i g
  have hM := liftedSkeletonLT_subset_diff_openCell hp f n i g
  have hAM : A ⊆ liftedSkeletonLT p (univ : Set X) (n + 1) \
      (fun v : closedBall (0 : Fin n → ℝ) 1 => g • f.lift n i v) ''
        {v | ‖(v : Fin n → ℝ)‖ < 1} := by
    refine fun a ha => ⟨hA ha, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact hdisj v hv ha
  have hfac := relativeHomology.map_id_comp_map_id R hBA hM
    (liftedSkeletonLT_subset_succ p (univ : Set X) n) hAM hB sdiff_subset (fun _ h => h) hA hB n
  -- the coefficient at the cell, as a functional on the homology of the complement
  have hT : (Finsupp.lapply (i, g) ∘ₗ b.repr.toLinearMap ∘ₗ
      (relativeHomology.map R (ContinuousMap.id E) hM
        (liftedSkeletonLT_subset_succ p (univ : Set X) n) sdiff_subset (fun _ h => h) n).hom :
      relativeHomology R _ _ hM n →ₗ[R] R) = 0 := by
    refine b'.ext fun j => ?_
    obtain ⟨⟨i', g'⟩, hj⟩ := j
    have h1 : b.repr ((relativeHomology.map R (ContinuousMap.id E) hM
        (liftedSkeletonLT_subset_succ p (univ : Set X) n) sdiff_subset (fun _ h => h) n).hom
          (b' ⟨(i', g'), hj⟩)) (i, g) = 0 := by
      have e1 : b' ⟨(i', g'), hj⟩ = relativeHomology.ofSimplex R _ _ hM n
          (((smulMap G g').comp (f.lift n i')).comp (stdSimplex.toClosedBall n)) :=
        hb' ⟨(i', g'), hj⟩
      rw [e1]
      by_cases hs : ∀ x, (((smulMap G g').comp (f.lift n i')).comp (stdSimplex.toClosedBall n)) x ∈
          liftedSkeletonLT p (univ : Set X) (n + 1) \
            (fun v : closedBall (0 : Fin n → ℝ) 1 => g • f.lift n i v) ''
              {v | ‖(v : Fin n → ℝ)‖ < 1}
      · have hcyc := isCycle_toRelativeChainComplex_ofSimplex_of_boundary R hM n _ hs
          (fun x hx => by
            change p (g' • f.lift n i' (stdSimplex.toClosedBall n x)) ∈
              (skeletonLT (univ : Set X) n : Set X)
            rw [hp.map_smul, f.apply_lift]
            exact (map_mem_skeletonLT_iff i' (stdSimplex.toClosedBall n x).2).2
              (mem_sphere_zero_iff_norm.2 ((stdSimplex.norm_toClosedBall_eq_one_iff n x).2 hx)))
        have e2 := relativeHomology.map_ofSimplex R hM n (ContinuousMap.id E)
          (liftedSkeletonLT_subset_succ p (univ : Set X) n) sdiff_subset (fun _ h => h) _ hs hcyc
        rw [ContinuousMap.id_comp] at e2
        have e3 : (relativeHomology.map R (ContinuousMap.id E) hM
            (liftedSkeletonLT_subset_succ p (univ : Set X) n) sdiff_subset (fun _ h => h) n).hom
            (relativeHomology.ofSimplex R _ _ hM n
              (((smulMap G g').comp (f.lift n i')).comp (stdSimplex.toClosedBall n))) =
            b (i', g') := e2.trans (hb i' g').symm
        rw [e3, b.repr_self, Finsupp.single_apply, if_neg hj]
      · rw [relativeHomology.ofSimplex_of_not_mem R _ _ hM n _ hs, map_zero]
        exact congrArg (fun v : cell (univ : Set X) n × G →₀ R => v (i, g)) (map_zero b.repr)
    exact h1
  have h3 := congrArg (fun φ => b.repr (φ.hom y) (i, g)) hfac
  refine h3.symm.trans ?_
  exact congrArg (fun T => T ((relativeHomology.map R (ContinuousMap.id E) hBA hM hAM hB n).hom y))
    hT

end Covering

end Topology.RelCWComplex
