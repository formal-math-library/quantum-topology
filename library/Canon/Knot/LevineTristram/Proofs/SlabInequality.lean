/-
The signature inequality for the two ends of a level in a slab.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.Blanchfield.SpaceIndex
import Canon.Lemmas.Knot.PositiveSpaceChart
import Canon.Knot.LevineTristram.Proofs.Algebra
import Canon.Lemmas.LevineTristram.EndKernel
import Canon.Lemmas.LevineTristram.SlabLinking
import Canon.Lemmas.LevineTristram.SlabSurface

/-!
# The signature inequality for a level in a slab

Let a level join the curves on `F₀` at height `0` to those on `F₁` at height `1`.  Two integer
combinations of the curves that die in the level bound, after multiples, chains `A`, `B` of the
level; `A` retracts into the slab and `B`, pushed off the level, retracts into the slab off it, so
the two combinations have the same linking numbers at the two ends.  The dying combinations are
thus isotropic for the form of `-S₀ ⊕ S₁`, and there are many of them.

## Main results

* `Knot.crossingIndex_sum_sum`: the intersection number of combinations of closed curves.
* `Knot.SlabLevel.sum_mul_eq_zero`: dying combinations are isotropic.
* `Knot.SlabLevel.abs_signature_sub_le`: the inequality.
-/

open Filter Set Topology AlgebraicTopology Module
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Knot

section Bilinear

variable {E : Type} [TopologicalSpace E] [T2Space E]
  (π : C(E, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hπ : IsLocallyInjective π)

/-- The intersection number of a combination of cycles in `S` with a combination of chains whose
boundaries lie in a set `T` disjoint from `S`. -/
theorem crossingIndex_sum_sum {κ κ' : Type*} (s : Finset κ) (t : Finset κ') (n : κ → ℤ)
    (m : κ' → ℤ) (α : κ → singularChain E 1) (σ : κ' → singularChain E 2) {S T : Set E}
    (hST : Disjoint S T) (hα : ∀ i, α i ∈ singularChainsIn E S 1)
    (hdα : ∀ i, singularChainBoundary E 1 (α i) = 0)
    (hσ : ∀ j, singularChainBoundary E 2 (σ j) ∈ singularChainsIn E T 1) :
    crossingIndex π hπ (∑ i ∈ s, n i • α i) (∑ j ∈ t, m j • σ j) =
      ∑ i ∈ s, ∑ j ∈ t, n i * m j * crossingIndex π hπ (α i) (σ j) := by
  classical
  have hα' : ∀ u : Finset κ, (∑ i ∈ u, n i • α i) ∈ singularChainsIn E S 1 := fun u =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hα i)
  have hσ' : ∀ u : Finset κ', singularChainBoundary E 2 (∑ j ∈ u, m j • σ j) ∈
      singularChainsIn E T 1 := fun u => by
    simp only [map_sum, map_zsmul]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hσ j)
  have h0 : ∀ (u : Finset κ) (c : singularChain E 2),
      ChainsDisjoint (singularChainBoundary E 1 (∑ i ∈ u, n i • α i)) c := fun u c => by
    simp only [map_sum, map_zsmul, hdα, zsmul_zero, Finset.sum_const_zero]
    exact ChainsDisjoint.zero_left
  have h0' : ∀ (i : κ) (c : singularChain E 2),
      ChainsDisjoint (singularChainBoundary E 1 (α i)) c := fun i c => by
    rw [hdα]
    exact ChainsDisjoint.zero_left
  have hright : ∀ i, crossingIndex π hπ (α i) (∑ j ∈ t, m j • σ j) =
      ∑ j ∈ t, m j * crossingIndex π hπ (α i) (σ j) := fun i => by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact crossingIndex_eq_zero_of_disjoint π hπ ChainsDisjoint.zero_left.symm
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        crossingIndex_add_right π hπ (h0' i _)
          (ChainsDisjoint.of_mem (hα i) (by rw [map_zsmul]; exact Submodule.smul_mem _ _ (hσ j))
            hST)
          (h0' i _) (ChainsDisjoint.of_mem (hα i) (hσ' t) hST),
        crossingIndex_zsmul_right π hπ (h0' i _) (ChainsDisjoint.of_mem (hα i) (hσ j) hST), ih]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact crossingIndex_eq_zero_of_disjoint π hπ ChainsDisjoint.zero_left
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      crossingIndex_add_left π hπ (by rw [map_zsmul, hdα, zsmul_zero]; exact ChainsDisjoint.zero_left)
        (ChainsDisjoint.of_mem (Submodule.smul_mem _ _ (hα i)) (hσ' t) hST) (h0 s _)
        (ChainsDisjoint.of_mem (hα' s) (hσ' t) hST),
      crossingIndex_zsmul_left π hπ (h0' i _) (ChainsDisjoint.of_mem (hα i) (hσ' t) hST), ih,
      hright i, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm)

end Bilinear

/-- The retraction of `ℝ³ × ℝ` on the slab. -/
def slabRetraction : C(EuclideanSpace ℝ (Fin 3) × ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) :=
  ⟨fun p => (p.1, max 0 (min 1 p.2)), by fun_prop⟩

/-- The retraction has values in the slab. -/
theorem slabRetraction_snd_mem (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (slabRetraction p).2 ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The retraction fixes the slab. -/
theorem slabRetraction_of_mem {p : EuclideanSpace ℝ (Fin 3) × ℝ} (h : p.2 ∈ Icc (0 : ℝ) 1) :
    slabRetraction p = p :=
  Prod.ext rfl (by simp [slabRetraction, min_eq_right h.2, max_eq_right h.1])

/-- The boundary of the image of a chain bounded by a combination of loops, when the map carries
the loops to curves at the two heights. -/
theorem boundary_push_eq {X : Type} [TopologicalSpace X] {V : Type} [NormedAddCommGroup V]
    {κ₀ κ₁ : Type*} [Fintype κ₀] [Fintype κ₁] (c : κ₀ ⊕ κ₁ → C(Circle, X)) (g : C(X, V × ℝ))
    (p₀ : κ₀ → C(Circle, V)) (p₁ : κ₁ → C(Circle, V))
    (h0 : ∀ i z, g (c (Sum.inl i) z) = (p₀ i z, 0))
    (h1 : ∀ i z, g (c (Sum.inr i) z) = (p₁ i z, 1))
    {u : singularChain X 2} {k : ℤ} {v : κ₀ ⊕ κ₁ → ℤ}
    (hu : singularChainBoundary X 2 u = k • ∑ j, v j • loopChain (c j)) :
    singularChainBoundary (V × ℝ) 2 (singularChainPush 2 g u) =
      singularChainPush 1 (atHeight V 1) (∑ i, (k * v (Sum.inr i)) • loopChain (p₁ i)) -
        singularChainPush 1 (atHeight V 0) (∑ i, (-(k * v (Sum.inl i))) • loopChain (p₀ i)) := by
  have e0 : ∀ i, singularChainPush 1 g (loopChain (c (Sum.inl i))) =
      singularChainPush 1 (atHeight V 0) (loopChain (p₀ i)) := fun i =>
    ((lmapDomain_loopChain g _).trans (congrArg loopChain (ContinuousMap.ext (h0 i) :
      g.comp (c (Sum.inl i)) = (atHeight V 0).comp (p₀ i)))).trans
      (lmapDomain_loopChain (atHeight V 0) (p₀ i)).symm
  have e1 : ∀ i, singularChainPush 1 g (loopChain (c (Sum.inr i))) =
      singularChainPush 1 (atHeight V 1) (loopChain (p₁ i)) := fun i =>
    ((lmapDomain_loopChain g _).trans (congrArg loopChain (ContinuousMap.ext (h1 i) :
      g.comp (c (Sum.inr i)) = (atHeight V 1).comp (p₁ i)))).trans
      (lmapDomain_loopChain (atHeight V 1) (p₁ i)).symm
  rw [singularChainBoundary_singularChainPush, hu]
  simp only [map_sum, map_zsmul, Fintype.sum_sum_type, smul_add, Finset.smul_sum, smul_smul,
    neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add, map_neg, map_add]
  simp only [Nat.add_one_sub_one, e0, e1]
  exact add_comm _ _

namespace SlabLevel

variable {n₀ n₁ N : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3))}
  {ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (Λ : SlabLevel L₀ L₁ F₀ F₁ ν₀ ν₁ N)

/-- A point lies on the level exactly if its retraction does. -/
theorem slabRetraction_mem_iff (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    slabRetraction p ∈ Λ.level ↔ p ∈ Λ.level := by
  obtain ⟨x, t⟩ := p
  rcases le_total t 0 with h | h
  · have : slabRetraction (x, t) = (x, 0) :=
      Prod.ext rfl (by simp [slabRetraction, min_eq_right (h.trans zero_le_one), max_eq_left h])
    rw [this, Λ.mem_level_of_nonpos x 0 le_rfl, Λ.mem_level_of_nonpos x t h]
  · rcases le_total 1 t with h' | h'
    · have : slabRetraction (x, t) = (x, 1) :=
        Prod.ext rfl (by simp [slabRetraction, min_eq_left h'])
      rw [this, Λ.mem_level_of_one_le x 1 le_rfl, Λ.mem_level_of_one_le x t h']
    · rw [slabRetraction_of_mem ⟨h, h'⟩]

/-- The inclusion of the level followed by the retraction. -/
def retract : C(Λ.level, EuclideanSpace ℝ (Fin 3) × ℝ) :=
  slabRetraction.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The retraction followed by the push. -/
def pushed (ε : ℝ) : C(Λ.level, EuclideanSpace ℝ (Fin 3) × ℝ) :=
  slabRetraction.comp ⟨fun p => Λ.retract p + ε • Λ.push (Λ.retract p), by
    have h : Continuous fun p : Λ.level => Λ.push (Λ.retract p) :=
      Λ.continuousOn_push.comp_continuous Λ.retract.continuous
        fun p => (Λ.slabRetraction_mem_iff p.1).2 p.2
    fun_prop⟩

variable {r₀ r₁ : ℕ} (a₀ : Fin r₀ → C(Circle, EuclideanSpace ℝ (Fin 3)))
  (a₁ : Fin r₁ → C(Circle, EuclideanSpace ℝ (Fin 3)))
  (ha₀ : ∀ i z, a₀ i z ∈ F₀ \ L₀.carrier) (ha₁ : ∀ i z, a₁ i z ∈ F₁ \ L₁.carrier)

include ha₀ ha₁ in
/-- The curves at the two heights, as loops of the level. -/
theorem exists_endLoops : ∃ c : Fin r₀ ⊕ Fin r₁ → C(Circle, Λ.level),
    (∀ i z, (c (Sum.inl i) z).1 = (a₀ i z, 0)) ∧ ∀ i z, (c (Sum.inr i) z).1 = (a₁ i z, 1) := by
  refine ⟨Sum.elim
    (fun i => ⟨fun z => ⟨(a₀ i z, 0), (Λ.mem_level_of_nonpos _ _ le_rfl).2 (ha₀ i z)⟩,
      by fun_prop⟩)
    (fun i => ⟨fun z => ⟨(a₁ i z, 1), (Λ.mem_level_of_one_le _ _ le_rfl).2 (ha₁ i z)⟩,
      by fun_prop⟩), fun i z => rfl, fun i z => rfl⟩

include ha₀ ha₁ in
/-- **Dying combinations are isotropic.**  Two combinations of the curves that die in the level
have the same linking numbers at the two ends. -/
theorem sum_mul_eq_zero (hν₀ : ContDiff ℝ ∞ ν₀) (hν₁ : ContDiff ℝ ∞ ν₁)
    (hsm₀ : ∀ i, ContDiff ℝ ∞ fun t => a₀ i (Circle.exp t))
    (hsm₁ : ∀ i, ContDiff ℝ ∞ fun t => a₁ i (Circle.exp t))
    {S₀ : Matrix (Fin r₀) (Fin r₀) ℤ} {S₁ : Matrix (Fin r₁) (Fin r₁) ℤ}
    (hS₀ : IsSeifertMatrix.OfCurves ν₀ (fun i t => a₀ i (Circle.exp t)) S₀)
    (hS₁ : IsSeifertMatrix.OfCurves ν₁ (fun i t => a₁ i (Circle.exp t)) S₁)
    (c : Fin r₀ ⊕ Fin r₁ → C(Circle, Λ.level))
    (hc₀ : ∀ i z, (c (Sum.inl i) z).1 = (a₀ i z, 0))
    (hc₁ : ∀ i z, (c (Sum.inr i) z).1 = (a₁ i z, 1))
    {x y : Fin r₀ ⊕ Fin r₁ → ℤ} {m m' : ℤ} (hm : m ≠ 0) (hm' : m' ≠ 0)
    {w w' : singularChain Λ.level 2}
    (hw : singularChainBoundary Λ.level 2 w = m • ∑ j, x j • loopChain (c j))
    (hw' : singularChainBoundary Λ.level 2 w' = m' • ∑ j, y j • loopChain (c j)) :
    ∑ i, ∑ k, x i * y k * (Matrix.fromBlocks (-S₀) 0 0 S₁) i k = 0 := by
  classical
  obtain ⟨ι, hιo, hιs, -, -, hιpos, -⟩ :=
    exists_positive_chart_of_isotopicB_toSphere (Link.IsotopicB.refl L₁.toSphere)
  let ι' : C(EuclideanSpace ℝ (Fin 3), Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨ι, hιo.continuous⟩
  have hι : IsLocallyInjective ι' := fun p => ⟨univ, isOpen_univ, mem_univ p, hιo.injective.injOn⟩
  -- a compact part of the level which carries everything
  set K₀ : Set Λ.level := (⋃ σ ∈ w.support, range (SingularSimplex.toMap σ)) ∪
    (⋃ σ ∈ w'.support, range (SingularSimplex.toMap σ)) ∪ ⋃ j, range (c j) with hK₀def
  have hK₀ : IsCompact K₀ :=
    ((w.support.isCompact_biUnion fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous).union
      (w'.support.isCompact_biUnion fun σ _ =>
        isCompact_range (SingularSimplex.toMap σ).continuous)).union
      (isCompact_iUnion fun j => isCompact_range (c j).continuous)
  set SA := Λ.retract '' K₀ with hSAdef
  have hSA : IsCompact SA := hK₀.image Λ.retract.continuous
  have hSAl : SA ⊆ Λ.level := image_subset_iff.2 fun p _ => (Λ.slabRetraction_mem_iff p.1).2 p.2
  obtain ⟨ε, ⟨hε₀, hε₁⟩, hεK⟩ :=
    ((hS₀.and hS₁).and (Λ.eventually_push_notMem SA hSA hSAl)).exists
  set SB := Λ.pushed ε '' K₀ with hSBdef
  have hSB : IsCompact SB := hK₀.image (Λ.pushed ε).continuous
  have hdisj : Disjoint SA SB := disjoint_left.2 fun q hq hq' => by
    obtain ⟨p, hp, rfl⟩ := hq'
    exact hεK _ (mem_image_of_mem _ hp) ((Λ.slabRetraction_mem_iff _).1 (hSAl hq))
  have hcK : ∀ j z, c j z ∈ K₀ := fun j z => Or.inr (mem_iUnion.2 ⟨j, mem_range_self z⟩)
  have hwK : w ∈ singularChainsIn Λ.level K₀ 2 := (mem_singularChainsIn_iff w).2
    fun σ hσ t => Or.inl (Or.inl (mem_biUnion hσ (mem_range_self t)))
  have hwK' : w' ∈ singularChainsIn Λ.level K₀ 2 := (mem_singularChainsIn_iff w').2
    fun σ hσ t => Or.inl (Or.inr (mem_biUnion hσ (mem_range_self t)))
  -- the pushed curves
  let b₀ : Fin r₀ → C(Circle, EuclideanSpace ℝ (Fin 3)) := fun i =>
    ⟨fun z => a₀ i z + ε • ν₀ (a₀ i z), by have := hν₀.continuous; fun_prop⟩
  let b₁ : Fin r₁ → C(Circle, EuclideanSpace ℝ (Fin 3)) := fun i =>
    ⟨fun z => a₁ i z + ε • ν₁ (a₁ i z), by have := hν₁.continuous; fun_prop⟩
  have hA₀ : ∀ i z, Λ.retract (c (Sum.inl i) z) = (a₀ i z, 0) := fun i z => by
    show slabRetraction (c (Sum.inl i) z).1 = _
    rw [hc₀]
    exact slabRetraction_of_mem ⟨le_rfl, zero_le_one⟩
  have hA₁ : ∀ i z, Λ.retract (c (Sum.inr i) z) = (a₁ i z, 1) := fun i z => by
    show slabRetraction (c (Sum.inr i) z).1 = _
    rw [hc₁]
    exact slabRetraction_of_mem ⟨zero_le_one, le_rfl⟩
  have hB₀ : ∀ i z, Λ.pushed ε (c (Sum.inl i) z) = (b₀ i z, 0) := fun i z => by
    show slabRetraction (Λ.retract _ + ε • Λ.push (Λ.retract _)) = _
    rw [hA₀, Λ.push_of_nonpos _ _ le_rfl ((Λ.mem_level_of_nonpos _ _ le_rfl).2 (ha₀ i z))]
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    exact slabRetraction_of_mem ⟨le_rfl, zero_le_one⟩
  have hB₁ : ∀ i z, Λ.pushed ε (c (Sum.inr i) z) = (b₁ i z, 1) := fun i z => by
    show slabRetraction (Λ.retract _ + ε • Λ.push (Λ.retract _)) = _
    rw [hA₁, Λ.push_of_one_le _ _ le_rfl ((Λ.mem_level_of_one_le _ _ le_rfl).2 (ha₁ i z))]
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    exact slabRetraction_of_mem ⟨zero_le_one, le_rfl⟩
  have hma₀ : ∀ i, loopChain (a₀ i) ∈ singularChainsIn _ (atHeight _ 0 ⁻¹' SA) 1 := fun i =>
    singularChainsIn_mono (show range (a₀ i) ⊆ atHeight (EuclideanSpace ℝ (Fin 3)) 0 ⁻¹' SA from
      range_subset_iff.2 fun z => ⟨_, hcK (Sum.inl i) z, hA₀ i z⟩) 1 (loopChain_mem_range (a₀ i))
  have hma₁ : ∀ i, loopChain (a₁ i) ∈ singularChainsIn _ (atHeight _ 1 ⁻¹' SA) 1 := fun i =>
    singularChainsIn_mono (show range (a₁ i) ⊆ atHeight (EuclideanSpace ℝ (Fin 3)) 1 ⁻¹' SA from
      range_subset_iff.2 fun z => ⟨_, hcK (Sum.inr i) z, hA₁ i z⟩) 1 (loopChain_mem_range (a₁ i))
  have hmb₀ : ∀ i, loopChain (b₀ i) ∈ singularChainsIn _ (atHeight _ 0 ⁻¹' SB) 1 := fun i =>
    singularChainsIn_mono (show range (b₀ i) ⊆ atHeight (EuclideanSpace ℝ (Fin 3)) 0 ⁻¹' SB from
      range_subset_iff.2 fun z => ⟨_, hcK (Sum.inl i) z, hB₀ i z⟩) 1 (loopChain_mem_range (b₀ i))
  have hmb₁ : ∀ i, loopChain (b₁ i) ∈ singularChainsIn _ (atHeight _ 1 ⁻¹' SB) 1 := fun i =>
    singularChainsIn_mono (show range (b₁ i) ⊆ atHeight (EuclideanSpace ℝ (Fin 3)) 1 ⁻¹' SB from
      range_subset_iff.2 fun z => ⟨_, hcK (Sum.inr i) z, hB₁ i z⟩) 1 (loopChain_mem_range (b₁ i))
  choose σ₀ hσ₀ using fun i =>
    exists_boundary_eq_of_normedSpace (singularChainBoundary_loopChain (b₀ i))
  choose σ₁ hσ₁ using fun i =>
    exists_boundary_eq_of_normedSpace (singularChainBoundary_loopChain (b₁ i))
  have key := crossingIndex_eq_of_slab ι' hι (A := singularChainPush 2 Λ.retract w)
    (B := singularChainPush 2 (Λ.pushed ε) w')
    (σ₀ := ∑ i, (-(m' * y (Sum.inl i))) • σ₀ i) (σ₁ := ∑ i, (m' * y (Sum.inr i)) • σ₁ i)
    hSA.isClosed hSB.isClosed hdisj
    (image_subset_iff.2 fun p _ => slabRetraction_snd_mem p.1)
    (image_subset_iff.2 fun p _ => slabRetraction_snd_mem _)
    (singularChainPush_mem_singularChainsIn 2 _ (fun p hp => mem_image_of_mem _ hp) hwK)
    (singularChainPush_mem_singularChainsIn 2 _ (fun p hp => mem_image_of_mem _ hp) hwK')
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hma₀ i))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hma₁ i))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmb₀ i))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmb₁ i))
    (by simp only [map_sum, map_zsmul, singularChainBoundary_loopChain, zsmul_zero,
      Finset.sum_const_zero])
    (by simp only [map_sum, map_zsmul, singularChainBoundary_loopChain, zsmul_zero,
      Finset.sum_const_zero])
    (by simp only [map_sum, map_zsmul, hσ₀])
    (by simp only [map_sum, map_zsmul, hσ₁])
    (boundary_push_eq c Λ.retract a₀ a₁ hA₀ hA₁ hw)
    (boundary_push_eq c (Λ.pushed ε) b₀ b₁ hB₀ hB₁ hw')
  rw [crossingIndex_sum_sum ι' hι _ _ _ _ _ σ₀ (hdisj.preimage _) hma₀
      (fun i => singularChainBoundary_loopChain _) (fun j => by rw [hσ₀]; exact hmb₀ j),
    crossingIndex_sum_sum ι' hι _ _ _ _ _ σ₁ (hdisj.preimage _) hma₁
      (fun i => singularChainBoundary_loopChain _) (fun j => by rw [hσ₁]; exact hmb₁ j)] at key
  have hne₀ : ∀ i j z u, a₀ i z ≠ b₀ j u := fun i j z u h => by
    refine disjoint_left.1 hdisj ⟨_, hcK (Sum.inl i) z, hA₀ i z⟩ ?_
    rw [h]
    exact ⟨_, hcK (Sum.inl j) u, hB₀ j u⟩
  have hne₁ : ∀ i j z u, a₁ i z ≠ b₁ j u := fun i j z u h => by
    refine disjoint_left.1 hdisj ⟨_, hcK (Sum.inr i) z, hA₁ i z⟩ ?_
    rw [h]
    exact ⟨_, hcK (Sum.inr j) u, hB₁ j u⟩
  have hl₀ : ∀ i j, crossingIndex ι' hι (loopChain (a₀ i)) (σ₀ j) = S₀ i j := fun i j => by
    rw [crossingIndex_loopChain_eq_curveLinkingNumber hι (hιs.differentiable (by simp)) hιpos
      (a₀ i) (b₀ j) ((hsm₀ i).of_le (by norm_cast))
      ((((hsm₀ j).add ((hν₀.comp (hsm₀ j)).const_smul ε))).of_le (by norm_cast)) (hne₀ i j) (hσ₀ j)]
    exact (hε₀ i j).symm
  have hl₁ : ∀ i j, crossingIndex ι' hι (loopChain (a₁ i)) (σ₁ j) = S₁ i j := fun i j => by
    rw [crossingIndex_loopChain_eq_curveLinkingNumber hι (hιs.differentiable (by simp)) hιpos
      (a₁ i) (b₁ j) ((hsm₁ i).of_le (by norm_cast))
      ((((hsm₁ j).add ((hν₁.comp (hsm₁ j)).const_smul ε))).of_le (by norm_cast)) (hne₁ i j) (hσ₁ j)]
    exact (hε₁ i j).symm
  simp only [hl₀, hl₁] at key
  refine (mul_eq_zero.1 (?_ : (m * m') * _ = 0)).resolve_left (mul_ne_zero hm hm')
  rw [← sub_eq_zero.2 key.symm]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_add, Finset.mul_sum]
  rw [sub_eq_add_neg, add_comm]
  simp only [← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

include Λ ha₀ ha₁ in
/-- **The signature inequality of a level.** -/
theorem abs_signature_sub_le (hν₀ : ContDiff ℝ ∞ ν₀) (hν₁ : ContDiff ℝ ∞ ν₁)
    (hsm₀ : ∀ i, ContDiff ℝ ∞ fun t => a₀ i (Circle.exp t))
    (hsm₁ : ∀ i, ContDiff ℝ ∞ fun t => a₁ i (Circle.exp t))
    {S₀ : Matrix (Fin r₀) (Fin r₀) ℤ} {S₁ : Matrix (Fin r₁) (Fin r₁) ℤ}
    (hS₀ : IsSeifertMatrix.OfCurves ν₀ (fun i t => a₀ i (Circle.exp t)) S₀)
    (hS₁ : IsSeifertMatrix.OfCurves ν₁ (fun i t => a₁ i (Circle.exp t)) S₁)
    {ζ : ℂ} (hd₀ : (Matrix.levineTristramForm ζ S₀).det ≠ 0) (hd₁ : (Matrix.levineTristramForm ζ S₁).det ≠ 0) :
    |(Matrix.levineTristramForm ζ S₁).hermitianSignature -
      (Matrix.levineTristramForm ζ S₀).hermitianSignature| ≤
        2 * ((N / 2 : ℕ) : ℤ) - (r₀ + r₁ : ℕ) := by
  classical
  obtain ⟨c, hc₀, hc₁⟩ := Λ.exists_endLoops a₀ a₁ ha₀ ha₁
  obtain ⟨Z, hZ, hdie⟩ := End.exists_loops_subspace Λ.isOpenEmbedding_collar
    Λ.isOrientation_endOrientation Λ.isOrientation_orientation Λ.isClosed_collar
    Λ.isCompact_compl_band Λ.finrank_le c fun j => Λ.exists_homotopic (c j) (by
      cases j with
      | inl i => exact Or.inl fun z => congrArg Prod.snd (hc₀ i z)
      | inr i => exact Or.inr fun z => congrArg Prod.snd (hc₁ i z))
  set W := Matrix.fromBlocks (-S₀) 0 0 S₁ with hW
  -- integer multiples
  have hint : ∀ v ∈ Z, ∃ (D : ℤ) (x : Fin r₀ ⊕ Fin r₁ → ℤ), D ≠ 0 ∧
      (∀ j, (x j : ℚ) = D * v j) ∧
      ∃ (m : ℤ) (w : singularChain Λ.level 2), m ≠ 0 ∧
        singularChainBoundary Λ.level 2 w = m • ∑ j, x j • loopChain (c j) := by
    intro v hv
    obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ v
    choose x hx using fun j => hD j (Finset.mem_univ j)
    have hx' : ∀ j, (x j : ℚ) = ((D : ℤ) : ℚ) * v j := fun j => by
      simpa [zsmul_eq_mul] using hx j
    refine ⟨D, x, nonZeroDivisors.ne_zero D.2, hx', exists_smul_eq_boundary fun φ hφ => ?_⟩
    rw [map_sum]
    simp only [map_zsmul, zsmul_eq_mul, hx', mul_assoc]
    rw [← Finset.mul_sum, hdie v hv φ hφ, mul_zero]
  have hiso : ∀ u ∈ Z, ∀ v ∈ Z, ∑ i, ∑ k, u i * v k * (W i k : ℚ) = 0 := by
    intro u hu v hv
    obtain ⟨D, x, hD, hx, m, w, hm, hw⟩ := hint u hu
    obtain ⟨D', y, hD', hy, m', w', hm', hw'⟩ := hint v hv
    have h := congrArg (Int.cast : ℤ → ℚ)
      (Λ.sum_mul_eq_zero a₀ a₁ ha₀ ha₁ hν₀ hν₁ hsm₀ hsm₁ hS₀ hS₁ c hc₀ hc₁ hm hm' hw hw')
    push_cast at h
    simp only [hx, hy] at h
    refine (mul_eq_zero.1 (?_ : ((D : ℚ) * D') * _ = 0)).resolve_left
      (mul_ne_zero (by exact_mod_cast hD) (by exact_mod_cast hD'))
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  let b := Module.finBasis ℚ Z
  have hiso' : ∀ k k', (fun k => (b k).1 ∘ Sum.swap) k ⬝ᵥ
      (Matrix.fromBlocks S₁ 0 0 (-S₀)).map (Int.cast : ℤ → ℚ) *ᵥ
        (fun k => (b k).1 ∘ Sum.swap) k' = 0 := fun k k' => by
    have h := hiso _ (b k).2 _ (b k').2
    refine Eq.trans ?_ h
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, hW, Matrix.map_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Int.cast_zero, Int.cast_neg,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply,
      Sum.swap_inl, Sum.swap_inr, Finset.mul_sum]
    rw [add_comm]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hli : LinearIndependent ℚ fun k => (b k).1 ∘ Sum.swap :=
    (b.linearIndependent.map' Z.subtype (Submodule.ker_subtype Z)).map'
      (LinearMap.funLeft ℚ ℚ Sum.swap) (LinearMap.ker_eq_bot.2 fun u v huv => funext fun j => by
        simpa using congrFun huv j.swap)
  have h := Matrix.abs_hermitianSignature_sub_le_of_isotropic hd₁ hd₀ _ hli hiso'
  refine h.trans ?_
  simp only [Fintype.card_sum, Fintype.card_fin] at hZ ⊢
  omega

end SlabLevel

end Knot

end
