/-
Chains of cuts with bicollared stages become chains of smooth stages.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Push
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageChain

/-!
# Tame chains

A tame chain in an open set of space consists of compact sets, each in the interior of the one
before, with bicollared surfaces as frontiers, and satisfies the other conditions on a chain of
stages.  A homeomorphism supported in a compact part of the open set makes it smooth.

## Main definitions

* `LowDimensionalTopology.Tower.IsTameChain`

## Main results

* `LowDimensionalTopology.Tower.IsTameChain.exists_stageChain`
-/

open Set Metric Topology
open Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

/-- The sets `Z 0, …, Z n` form a tame chain in `O` with the maps `g j` to the circle. -/
structure IsTameChain (O : Set (EuclideanSpace ℝ (Fin 3)))
    (Z : ℕ → Set (EuclideanSpace ℝ (Fin 3))) (g : ℕ → EuclideanSpace ℝ (Fin 3) → Circle) (n : ℕ) :
    Prop where
  isCompact : ∀ j ≤ n, IsCompact (Z j)
  isConnected : ∀ j ≤ n, IsConnected (Z j)
  nested : ∀ j < n, Z (j + 1) ⊆ interior (Z j)
  hasPlaneCharts : ∀ j ≤ n, HasPlaneCharts (frontier (Z j))
  exists_bicollar : ∀ j ≤ n,
    ∃ c : frontier (Z j) × Ioo (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding c ∧ (∀ x, c (x, ⟨0, by simp⟩) = x) ∧ ∀ p, c p ∈ Z j ↔ (0 : ℝ) ≤ p.2
  discsRetreat : ∀ j ≤ n, DiscsRetreat O (Z j)
  discsRetreat_edge : ∀ j ≤ n, DiscsRetreat (Z j) (frontier (Z j))
  not_sphere : ∀ j ≤ n, ∀ x ∈ frontier (Z j),
    IsEmpty (connectedComponentIn (frontier (Z j)) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  continuousOn : ∀ j < n, ContinuousOn (g j) (Z j)
  exists_lift_succ : ∀ j < n, ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ,
    ContinuousOn θ (Z (j + 1)) ∧ ∀ x ∈ Z (j + 1), Circle.exp (θ x) = g j x
  not_exists_lift_edge : ∀ j < n, ¬ ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ,
    ContinuousOn θ (frontier (Z j)) ∧ ∀ x ∈ frontier (Z j), Circle.exp (θ x) = g j x

namespace IsTameChain

variable {O : Set (EuclideanSpace ℝ (Fin 3))} {Z : ℕ → Set (EuclideanSpace ℝ (Fin 3))}
  {g : ℕ → EuclideanSpace ℝ (Fin 3) → Circle} {n : ℕ}

/-- The stages decrease. -/
theorem subset_of_le (hc : IsTameChain O Z g n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    Z j ⊆ Z i := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih => exact ((hc.nested j hj).trans interior_subset).trans (ih (by omega))

/-- Homeomorphisms of space carry tame chains to tame chains. -/
theorem image (hc : IsTameChain O Z g n) (Φ : E₃ ≃ₜ E₃) :
    IsTameChain (Φ '' O) (fun j => Φ '' Z j) (fun j => g j ∘ Φ.symm) n := by
  have he : ∀ A : Set E₃, IsEmbedding (A.domRestrict Φ) := fun A =>
    Φ.isEmbedding.comp .subtypeVal
  have hfr : ∀ j, frontier (Φ '' Z j) = Φ '' frontier (Z j) := fun j => (Φ.image_frontier _).symm
  refine ⟨fun j hj => (hc.isCompact j hj).image Φ.continuous,
    fun j hj => (hc.isConnected j hj).image _ Φ.continuous.continuousOn,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_, fun j hj h => hc.not_exists_lift_edge j hj ?_⟩
  · exact (image_mono (hc.nested j hj)).trans (Φ.image_interior _).subset
  · let e : frontier (Φ '' Z j) ≃ₜ frontier (Z j) :=
      (Homeomorph.setCongr (hfr j)).trans (Φ.image _).symm
    intro x
    obtain ⟨χ, hχ⟩ := hc.hasPlaneCharts j hj (e x)
    exact ⟨e.toOpenPartialHomeomorph.trans χ, by simpa using hχ⟩
  · let e : frontier (Φ '' Z j) ≃ₜ frontier (Z j) :=
      (Homeomorph.setCongr (hfr j)).trans (Φ.image _).symm
    obtain ⟨c, hco, hc0, hcs⟩ := hc.exists_bicollar j hj
    refine ⟨fun p => Φ (c (e p.1, p.2)), Φ.isOpenEmbedding.comp (hco.comp
      (e.prodCongr (Homeomorph.refl (Ioo (-1 : ℝ) 1))).isOpenEmbedding), fun x => ?_,
      fun p => Φ.injective.mem_set_image.trans (hcs _)⟩
    show Φ (c (e x, ⟨0, _⟩)) = x
    rw [hc0]
    exact congrArg Subtype.val ((Φ.image _).apply_symm_apply (Homeomorph.setCongr (hfr j) x))
  · intro f hf hfO hfS
    obtain ⟨f', hf', hf'S, heq⟩ := hc.discsRetreat j hj (Φ.symm ∘ f)
      (Φ.symm.continuous.comp_continuousOn hf)
      (fun z hz => by obtain ⟨a, ha, h⟩ := hfO hz; simpa [← h] using ha)
      fun z hz => by obtain ⟨a, ha, h⟩ := hfS hz; simpa [← h] using ha
    exact ⟨Φ ∘ f', Φ.continuous.comp_continuousOn hf', fun z hz => mem_image_of_mem Φ (hf'S hz),
      fun z hz => by simp [heq hz]⟩
  · rw [hfr]
    exact discsRetreat_image (he _) (hc.isCompact j hj).isClosed.frontier_subset
      (hc.discsRetreat_edge j hj)
  · rw [hfr]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun q => (hc.not_sphere j hj x hx).false (Homeomorph.trans ?_ q)⟩
    exact (Φ.image _).trans (Homeomorph.setCongr (Φ.image_connectedComponentIn hx))
  · exact (hc.continuousOn j hj).comp Φ.symm.continuous.continuousOn fun z hz => by
      obtain ⟨a, ha, rfl⟩ := hz
      simpa using ha
  · exact exists_lift_comp Φ.symm.continuous.continuousOn
      (fun z hz => by obtain ⟨a, ha, rfl⟩ := hz; simpa using ha) (fun z _ => rfl)
      (hc.exists_lift_succ j hj)
  · rw [hfr] at h
    exact exists_lift_comp Φ.continuous.continuousOn (fun z hz => mem_image_of_mem Φ hz)
      (fun z _ => by simp) h

/-- **A tame chain in an open set is carried to a chain of smooth stages there**, with the first
stage still inside a given open set. -/
theorem exists_stageChain (hc : IsTameChain O Z g n) {W : Set (EuclideanSpace ℝ (Fin 3))}
    (hW : IsOpen W) (hWO : W ⊆ O) (hZW : Z 0 ⊆ W) :
    ∃ h g', IsStageChain O h g' n ∧ {x | 0 ≤ h 0 x} ⊆ W := by
  classical
  -- make the first `k` stages smooth
  suffices key : ∀ k ≤ n + 1, ∃ Φ : E₃ ≃ₜ E₃, Φ '' W = W ∧ Φ '' O = O ∧
      ∀ i < k, ∃ h : E₃ → ℝ, IsCompactSide h ∧ {x | 0 ≤ h x} = Φ '' Z i by
    obtain ⟨Φ, hΦW, hΦO, hs⟩ := key (n + 1) le_rfl
    choose! h hh hhZ using hs
    have hc' := hΦO ▸ hc.image Φ
    have hzero : ∀ j ≤ n, {x | h j x = 0} = frontier (Φ '' Z j) := fun j hj => by
      have hj' : j < n + 1 := by omega
      rw [← hhZ j hj', (isClosed_le continuous_const
        (hh j hj').contMDiff.continuous).frontier_eq, (hh j hj').interior_eq]
      ext x
      exact ⟨fun hx => ⟨(Eq.ge hx), (Eq.le hx).not_gt⟩,
        fun hx => le_antisymm (not_lt.1 hx.2) hx.1⟩
    refine ⟨h, fun j => g j ∘ Φ.symm, ?_, ?_⟩
    · refine ⟨fun j hj => hh j (by omega), fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_,
        fun j hj x hx => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hhZ j (by omega)]
        exact hc'.isConnected j hj
      · rw [hhZ 0 (by omega), ← hΦO]
        exact image_mono (hZW.trans hWO)
      · rw [hhZ (j + 1) (by omega), ← (hh j (by omega)).interior_eq, hhZ j (by omega)]
        exact hc'.nested j hj
      · rw [hzero j hj]
        exact (hc'.discsRetreat j hj).trans (hc'.discsRetreat_edge j hj)
          (hc'.isCompact j hj).isClosed.frontier_subset
      · rw [hzero j hj]
        exact hc'.not_sphere j hj x (hzero j hj ▸ hx)
      · rw [hhZ j (by omega)]
        exact hc'.continuousOn j hj
      · intro f hf hfO hfS
        rw [hhZ j (by omega)] at hfS
        exact (hc'.discsRetreat j hj.le).exists_lift_rim (hc'.continuousOn j hj) hf hfO hfS
      · obtain ⟨θ, hθ, hθg⟩ := hc'.exists_lift_succ j hj
        refine ⟨θ, by rw [hhZ (j + 1) (by omega)]; exact hθ, fun x hx => hθg x ?_⟩
        exact (hhZ (j + 1) (by omega)).subset hx
      · rintro ⟨θ, hθ, hθg⟩
        refine hc'.not_exists_lift_edge j hj ⟨θ, ?_, fun x hx => hθg x ?_⟩
        · rw [← hzero j hj.le]
          exact hθ
        · exact (hzero j hj.le).superset hx
    · rw [hhZ 0 (by omega), ← hΦW]
      exact image_mono hZW
  intro k hk
  induction k with
  | zero => exact ⟨.refl _, image_id _, image_id _, fun i hi => absurd hi i.not_lt_zero⟩
  | succ k ih =>
    obtain ⟨Φ, hΦW, hΦO, hs⟩ := ih (by omega)
    have hkn : k ≤ n := by omega
    have hc' := hc.image Φ
    obtain ⟨c, hco, hc0, hcs⟩ := hc'.exists_bicollar k hkn
    -- inside the stages before, outside those after
    let U : Set E₃ := (W ∩ ⋂ i ∈ Finset.range k, interior (Φ '' Z i)) ∩
      ⋂ i ∈ Finset.Ioc k n, (Φ '' Z i)ᶜ
    have hU : IsOpen U := (hW.inter (isOpen_biInter_finset fun i _ => isOpen_interior)).inter
      (isOpen_biInter_finset fun i hi =>
        (hc'.isCompact i (Finset.mem_Ioc.1 hi).2).isClosed.isOpen_compl)
    have hFk : frontier (Φ '' Z k) ⊆ Φ '' Z k :=
      (hc'.isCompact k hkn).isClosed.frontier_subset
    have hFU : frontier (Φ '' Z k) ⊆ U := fun x hx => by
      refine ⟨⟨hΦW ▸ image_mono ((hc.subset_of_le k.zero_le hkn).trans hZW) (hFk hx),
        mem_iInter₂.2 fun i hi => ?_⟩, mem_iInter₂.2 fun i hi hxi => ?_⟩
      · have hik : i + 1 ≤ k := Finset.mem_range.1 hi
        exact hc'.nested i (by omega) (hc'.subset_of_le hik hkn (hFk hx))
      · obtain ⟨hki, hin⟩ := Finset.mem_Ioc.1 hi
        exact hx.2 (hc'.nested k (by omega) (hc'.subset_of_le hki hin hxi))
    obtain ⟨φ, ⟨S, -, hSU, hφS⟩, h, hh, hhZ⟩ := exists_straightened_side
      (hc'.isCompact k hkn) (hc'.hasPlaneCharts k hkn) hco hc0 hcs hU hFU
    have hfix : ∀ {A : Set E₃}, U ⊆ A → φ '' A = A := fun {A} hA => by
      have hout : ∀ x ∉ A, φ x = x := fun x hx => hφS fun h => hx (hA (hSU h))
      refine subset_antisymm ?_ fun y hy => ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      · rintro _ ⟨x, hx, rfl⟩
        by_contra hφx
        have := φ.injective (hout _ hφx)
        exact hφx (this.symm ▸ hx)
      · by_contra hx
        exact hx ((φ.apply_symm_apply y).symm.trans (hout _ hx) ▸ hy)
    refine ⟨Φ.trans φ, ?_, ?_, fun i hi => ?_⟩
    · rw [show ⇑(Φ.trans φ) = φ ∘ Φ from rfl, image_comp, hΦW]
      exact hfix fun x hx => hx.1.1
    · rw [show ⇑(Φ.trans φ) = φ ∘ Φ from rfl, image_comp, hΦO]
      exact hfix fun x hx => hWO hx.1.1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · obtain ⟨h', hh', hhZ'⟩ := hs i hi'
        refine ⟨h', hh', ?_⟩
        rw [show ⇑(Φ.trans φ) = φ ∘ Φ from rfl, image_comp, hhZ']
        exact (hfix fun x hx =>
          interior_subset (mem_iInter₂.1 hx.1.2 i (Finset.mem_range.2 hi'))).symm
      · exact ⟨h, hh, by rw [show ⇑(Φ.trans φ) = φ ∘ Φ from rfl, image_comp, hhZ]⟩

end IsTameChain

end LowDimensionalTopology.Tower
