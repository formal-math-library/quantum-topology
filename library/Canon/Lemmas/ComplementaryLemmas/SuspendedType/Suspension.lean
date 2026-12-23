/-
The suspension of a highly connected space.
-/
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.MinimalComplex
import Canon.Lemmas.CWComplex.Compression
import Canon.Lemmas.Checks.ClassifyingSpace.BasedEquivalence
import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizationCWComplex
import Canon.Lemmas.FundamentalGroup.Suspension
import Canon.Lemmas.Topology.CWComplex.Suspension
import Canon.Lemmas.Topology.SuspensionHomotopy

/-!
# The suspension raises the connectivity

The realisation of the singular set of a path connected space whose homotopy groups vanish up to
dimension `k` is homotopy equivalent to a CW complex with one vertex and no other cells up to
dimension `k`. The suspension of that complex has one vertex and no other cells up to dimension
`k + 1`, and every map of a cube of dimension `i` deforms into the `i`-skeleton.

## Main results

* `ComplementaryLemmas.cofibred_range_toTop_map`: subcomplexes are cofibred in the realisation.
* `ComplementaryLemmas.subsingleton_pi_of_skeleton_eq`: the homotopy groups of a CW complex vanish up to
  the dimension of a skeleton that is a point.
* `ComplementaryLemmas.subsingleton_pi_suspension_singularRealization`: the suspension is one degree more
  connected than the space.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Set Topology Topology.RelCWComplex
open scoped unitInterval Topology.Homotopy

namespace ComplementaryLemmas

variable {X : SSet.{u}}

/-- The realisation of a subcomplex is cofibred. -/
theorem cofibred_range_toTop_map (A : X.Subcomplex) : Cofibred (range (SSet.toTop.map A.ι)) := by
  let Z : Set (SSet.toTop.obj X × I) := {p | p.2 = 0 ∨ p.1 ∈ range (SSet.toTop.map A.ι)}
  obtain ⟨G, hG₀, hG⟩ := SSet.exists_homotopy_extend A
    (⟨fun x => ⟨(x, 0), Or.inl rfl⟩, by fun_prop⟩ : C(SSet.toTop.obj X, Z))
    ⟨fun p => ⟨(SSet.toTop.map A.ι p.2, p.1), Or.inr ⟨p.2, rfl⟩⟩, by fun_prop⟩ fun _ => rfl
  refine cofibred_of_retraction (SSet.isClosedEmbedding_toTop_map A.ι).isClosed_range
    ⟨fun p => (G (p.2, p.1)).1, by fun_prop⟩ (fun p => (G _).2)
    (fun x => congrArg Subtype.val (hG₀ x)) ?_
  rintro _ ⟨a, rfl⟩ t
  exact congrArg Subtype.val (hG (t, a))

/-- The point of a vertex is cofibred in the realisation. -/
theorem cofibred_realizationPoint (v : X _⦋0⦌) :
    Cofibred ({SSet.realizationPoint v} : Set (SSet.toTop.obj X)) := by
  convert cofibred_range_toTop_map (SSet.Subcomplex.ofSimplex v)
  refine (subset_antisymm ?_ ?_).symm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨n, s, t, rfl⟩ := SSet.exists_simplexMap_eq x
    obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff v s.1).1 s.2
    rw [SSet.toTop_map_simplexMap]
    refine (DFunLike.congr_fun (congrArg SSet.simplexMap hf.symm) t).trans ?_
    rw [SSet.simplexMap_map, SSet.realizationPoint_eq_simplexMap]
    exact congrArg _ (Subsingleton.elim _ _)
  · rintro _ rfl
    exact ⟨_, SSet.toTop_map_realizationPoint (SSet.Subcomplex.ofSimplex v).ι
      ⟨v, SSet.Subcomplex.mem_ofSimplex_obj v⟩⟩

/-- If a simplicial set has one simplex in each dimension up to `k`, then the `k`-skeleton of its
realisation is a point. -/
theorem exists_cwSpace_toTop {v : X _⦋0⦌} {k : ℕ}
    (hX : ∀ n ≤ k, ∀ s : X _⦋n⦌, s = SSet.constSimplex v n) :
    ∃ _ : CWSpace (SSet.toTop.obj X),
      (skeleton (univ : Set (SSet.toTop.obj X)) (k : ℕ∞) : Set (SSet.toTop.obj X)) =
        {SSet.realizationPoint v} := by
  let := FoundationalLemmas.OmegaExamples.realizationCWComplex X
  have := SSet.t2Space_toTop (X := X)
  have hcell : ∀ n ≤ k, ∀ i : cell (univ : Set (SSet.toTop.obj X)) n,
      closedCell n i = {SSet.realizationPoint v} := fun n hn i => by
    refine (Set.Nonempty.subset_singleton_iff
      ⟨_, mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)⟩).1 ?_
    rintro _ ⟨y, hy, rfl⟩
    refine (FoundationalLemmas.OmegaExamples.cellFun_apply X i ⟨y, hy⟩).trans ?_
    rw [hX n hn i.1, SSet.simplexMap_constSimplex]
  refine ⟨{}, subset_antisymm ?_ ?_⟩
  · rw [← CWComplex.iUnion_openCell_eq_skeleton]
    simp only [iUnion_subset_iff]
    exact fun n hn i => (openCell_subset_closedCell n i).trans
      (hcell n (by exact_mod_cast Order.le_of_lt_add_one hn) i).subset
  · have h := closedCell_subset_skeleton (C := (univ : Set (SSet.toTop.obj X))) 0
      (⟨v, by simp⟩ : X.nonDegenerate 0)
    rw [hcell 0 zero_le] at h
    exact h.trans (skeleton_mono zero_le)

/-- The homotopy groups of a CW complex vanish up to the dimension of a skeleton that is a point. -/
theorem subsingleton_pi_of_skeleton_eq {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] {y : Y} {k : ℕ}
    (hY : (skeleton (univ : Set Y) (k : ℕ∞) : Set Y) = {y}) {i : ℕ} (hi : i ≤ k) :
    Subsingleton (π_ i Y y) := by
  suffices h : ∀ a : π_ i Y y, a = Quotient.mk _ GenLoop.const from
    ⟨fun a b => (h a).trans (h b).symm⟩
  intro a
  induction a using Quotient.inductionOn with | h γ => ?_
  obtain ⟨γ', hγ', ⟨H⟩⟩ := CobordismGeneral.StructureGroup.exists_homotopicRel_skeleton γ.1
  have hi' : (skeleton (univ : Set Y) (i : ℕ∞) : Set Y) ⊆ {y} :=
    hY ▸ skeleton_mono (by exact_mod_cast hi)
  have hconst : γ' = (GenLoop.const : GenLoop (Fin i) Y y).1 :=
    ContinuousMap.ext fun t => hi' (hγ' ⟨t, rfl⟩)
  have hy : y ∈ (skeleton (univ : Set Y) (i : ℕ∞) : Set Y) :=
    hi' (hγ' ⟨0, rfl⟩) ▸ hγ' ⟨0, rfl⟩
  subst hconst
  exact Quotient.sound ⟨{ H with
    prop' := fun t x hx => H.prop' t x (mem_of_eq_of_mem (x := γ.1 x) (γ.2 x hx) hy) }⟩

/-- **The suspension raises the connectivity.** If the homotopy groups of a path connected space
vanish up to the dimension `k`, then those of the suspension vanish up to the dimension `k + 1`. -/
theorem subsingleton_pi_suspension_singularRealization {k : ℕ} (X : PointedTopCat.{u})
    [PathConnectedSpace X.right]
    (hX : ∀ i, 0 < i → i ≤ k → ∀ x : X.right, Subsingleton (π_ i X.right x)) {i : ℕ}
    (hi : i ≤ k + 1) (x : (PointedTopCat.suspension.obj (singularRealization.obj X)).right) :
    Subsingleton (π_ i (PointedTopCat.suspension.obj (singularRealization.obj X)).right x) := by
  have : Nonempty ((TopCat.toSSet.obj X.right) _⦋0⦌) := ⟨singularVertex X⟩
  have h₀ : ∀ v w : (TopCat.toSSet.obj X.right) _⦋0⦌, ∃ e : (TopCat.toSSet.obj X.right) _⦋1⦌,
      (TopCat.toSSet.obj X.right).δ 1 e = w ∧ (TopCat.toSSet.obj X.right).δ 0 e = v := fun v w => by
    obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective v
    obtain ⟨y, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective w
    exact exists_singular_edge (PathConnectedSpace.joined y x)
  obtain ⟨M, v, hM, ⟨e⟩⟩ := exists_homotopyEquiv_of_spheresBound h₀ (k := k) fun v n hn => by
    obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective v
    exact spheresBound_singular x (hX (n + 1) n.succ_pos hn x)
  obtain ⟨c, hM'⟩ := exists_cwSpace_toTop hM
  let Y := PointedTopCat.of (SSet.toTop.obj M) (SSet.realizationPoint v)
  let _ : CWSpace Y.right := c
  have : PathConnectedSpace Y.right := SSet.pathConnectedSpace_toTop (v := v) fun w =>
    ⟨SSet.constSimplex v 1, by rw [SSet.δ_constSimplex, ← hM 0 k.zero_le v],
      by rw [SSet.δ_constSimplex, ← hM 0 k.zero_le w]⟩
  obtain ⟨_, hM''⟩ := PointedTopCat.exists_cwSpace_suspension_of_skeleton_eq (X := Y) hM'
  obtain ⟨f⟩ := PointedTopCat.nonempty_basedHomotopyEquiv_suspension
    (X := singularRealization.obj X) (Y := Y)
    (Checks.ClassifyingSpace.nonempty_basedHomotopyEquiv_of_homotopyEquiv
      (cofibred_realizationPoint (singularVertex X)) (cofibred_realizationPoint v) e)
  have := PointedTopCat.pathConnectedSpace_right_suspension Y
  have := subsingleton_pi_of_joined (PathConnectedSpace.joined (f.toFun.1 x) _)
    (subsingleton_pi_of_skeleton_eq hM'' hi)
  exact ((Export.isWeakHomotopyEquiv_of_homotopic f.toFun.1 f.invFun.1
    (f.left_inv.map (·.toHomotopy)) (f.right_inv.map (·.toHomotopy))).2 i x).1.subsingleton

end ComplementaryLemmas

end
