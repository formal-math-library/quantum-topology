/-
Complete systems that kill each other are joined.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Exchange
import Canon.Bridge.Proofs.Sutured.Moves.Slides.ParallelReplace
import Canon.Bridge.Proofs.Sutured.Moves.Slides.SurgeryStep
import Canon.Lemmas.Sutured.Slides.CappingExists
import Canon.Lemmas.Sutured.Slides.SeparatedTwin

/-!
# The descent

Two complete systems on an open surface, each of which kills the circles of the other, are
joined by isotopies and handleslides.  First they are made transverse and their crossings are
removed by surgeries; then circles of the first are exchanged for those of the second.

## Main results

* `Sutured.Slides.SystemsJoined.symm`.
* `Sutured.Slides.systemsJoined_of_killed`: the descent.
-/

open Set Topology Function Metric Canon FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

/-- Being joined is symmetric. -/
theorem SystemsJoined.symm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n m : ℕ}
    {γ : Fin n → Circle → X} {δ : Fin m → Circle → X} (h : SystemsJoined γ δ) :
    SystemsJoined δ γ := by
  obtain ⟨σ, hσ⟩ := h
  have hrev : ∀ ε, Relation.ReflTransGen IsSystemStep γ ε →
      Relation.ReflTransGen IsSystemStep ε γ := fun ε hε => by
    induction hε with
    | refl => exact .refl
    | tail _ hs ih =>
      exact .head ⟨hs.2.1, hs.1, hs.2.2.imp MOV.isSmoothCircleIsotopy_symm
        MOV.isSmoothHandleslide_symm⟩ ih
  refine ⟨σ.symm, ?_⟩
  simpa [Function.onFun, comp_assoc] using
    Relation.ReflTransGen.lift (fun ε : Fin n → Circle → X => ε ∘ σ.symm)
      (fun _ _ hab => hab.comp σ.symm) _ _ (hrev _ hσ)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [SecondCountableTopology X] {n m : ℕ}

/-- Systems that kill each other and whose circles are equal or disjoint are joined. -/
theorem systemsJoined_of_disjoint (N : ℕ) {γ : Fin n → Circle → X} {δ : Fin m → Circle → X}
    (hγ : IsCompleteSystem γ) (hδ : IsCompleteSystem δ)
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (hk' : ∀ i, IsKilledBy (fun j => range (δ j)) (range (γ i)))
    (hd : ∀ l j, range (γ l) = range (δ j) ∨ Disjoint (range (γ l)) (range (δ j)))
    (hN : Nat.card {j // ∀ l, range (γ l) ≠ range (δ j)} = N) : SystemsJoined γ δ := by
  induction N using Nat.strong_induction_on generalizing γ with
  | _ N ih =>
    obtain ⟨C⟩ := hγ.nonempty_capping
    obtain ⟨C'⟩ := hδ.nonempty_capping
    by_cases hall : ∀ j, ∃ l, range (γ l) = range (δ j)
    · choose f hf using hall
      have hinj : Injective f := fun a b hab => by
        by_contra hne
        have h : range (δ a) = range (δ b) := by rw [← hf a, ← hf b, hab]
        exact disjoint_left.1 (hδ.disjoint hne) (mem_range_self 1) (h ▸ mem_range_self 1)
      have hsurj : Surjective f := fun l => by
        by_contra hl
        push Not at hl
        have hdl : range (γ l) ⊆ (⋃ j, range (δ j))ᶜ := fun x hx hx' => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
          rcases hd l j with h | h
          · exact disjoint_right.1 (hγ.disjoint (hl j)) (mem_range_self 1)
              ((h.trans (hf j).symm).subset (mem_range_self 1))
          · exact disjoint_left.1 h hx hj
        obtain ⟨g, hg, hgr⟩ := C'.exists_disc_of_isKilledBy (hγ.isSmoothEmbedding l).isEmbedding
          hdl (hk' l)
        obtain ⟨j, s, hj, -⟩ := Capping.exists_separated_twin C' C hγ hg.isCompact_image
          (hg.isOpen_image_ball C'.hasPlaneCharts) ⟨_, 0, mem_ball_self one_pos, rfl⟩
          (image_mono ball_subset_closedBall) (fun y ⟨⟨w, hw, e⟩, hy⟩ => by
            rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
            · exact absurd ⟨w, mem_ball_zero_iff.2 h, e⟩ hy
            · obtain ⟨u, hu⟩ := hgr.subset ⟨w, mem_sphere_zero_iff_norm.2 h, e⟩
              exact ⟨_, ⟨hdl (mem_range_self u), mem_iUnion.2 ⟨l, mem_range_self u⟩⟩, hu⟩)
        exact hj fun x hx => mem_iUnion.2 ⟨f j, (hf j).symm ▸ hx⟩
      let e : Fin m ≃ Fin n := Equiv.ofBijective f ⟨hinj, hsurj⟩
      refine hγ.systemsJoined hδ e.symm fun l => ?_
      rw [← hf (e.symm l)]
      exact congrArg (fun i => range (γ i)) (e.apply_symm_apply l)
    · push Not at hall
      obtain ⟨k, hk₀⟩ := hall
      have hkγ : range (δ k) ⊆ (⋃ l, range (γ l))ᶜ := fun x hx hx' => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
        exact disjoint_left.1 ((hd l k).resolve_left (hk₀ l)) hl hx
      obtain ⟨g, hg, hgr⟩ := C.exists_disc_of_isKilledBy (hδ.isSmoothEmbedding k).isEmbedding
        hkγ (hk k)
      obtain ⟨i, s, hi, hin, hout⟩ := Capping.exists_separated_twin C C' hδ hg.isCompact_image
        (hg.isOpen_image_ball C.hasPlaneCharts) ⟨_, 0, mem_ball_self one_pos, rfl⟩
        (image_mono ball_subset_closedBall) (fun y ⟨⟨w, hw, e⟩, hy⟩ => by
          rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
          · exact absurd ⟨w, mem_ball_zero_iff.2 h, e⟩ hy
          · obtain ⟨u, hu⟩ := hgr.subset ⟨w, mem_sphere_zero_iff_norm.2 h, e⟩
            exact ⟨_, ⟨hkγ (mem_range_self u), mem_iUnion.2 ⟨k, mem_range_self u⟩⟩, hu⟩)
      obtain ⟨hγ₁, hjoin, -, hback⟩ := exists_exchange hγ C (hδ.isSmoothEmbedding k) hkγ hg hgr
        hin hout
      have hne : ∀ j, range (γ i) ≠ range (δ j) := fun j h =>
        hi fun x hx => mem_iUnion.2 ⟨j, h ▸ hx⟩
      have hγ₁γ : ∀ l, IsKilledBy (fun l => range (update γ i (δ k) l)) (range (γ l)) := fun l => by
        rcases eq_or_ne l i with rfl | hl
        · exact hback
        · have h := isKilledBy_self (fun l => range (update γ i (δ k) l)) l
          rwa [update_of_ne hl] at h
      refine hjoin.trans (ih _ ?_ hγ₁ (fun j => (hk j).trans hγ₁γ) (fun l => ?_) (fun l j => ?_)
        rfl)
      · rw [← hN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
          Fintype.card_subtype]
        refine Finset.card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro l
          rcases eq_or_ne l i with rfl | hl
          · exact hne j
          · simpa [update_of_ne hl] using hj l
        · have h := hsub (show k ∈ Finset.univ.filter _ by simpa using hk₀)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h i (by rw [update_self])
      · rcases eq_or_ne l i with rfl | hl
        · rw [update_self]
          exact isKilledBy_self _ k
        · rw [update_of_ne hl]
          exact hk' l
      · rcases eq_or_ne l i with rfl | hl
        · rw [update_self]
          rcases eq_or_ne k j with rfl | hkj
          · exact Or.inl rfl
          · exact Or.inr (hδ.disjoint hkj)
        · rw [update_of_ne hl]
          exact hd l j

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Transverse systems that kill each other are joined: induction on the crossings. -/
theorem systemsJoined_of_transverse (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (o : ManifoldOrientation (𝓡 2) F)
    (N : ℕ) {γ : Fin n → Circle → X} {δ : Fin m → Circle → X} (C : Capping γ)
    (z : Fin m → SimpleClosedCurve (𝓡 2) F) (hγ : IsCompleteSystem γ) (hδ : IsCompleteSystem δ)
    (hz : ∀ j, (z j).range = d '' range (δ j))
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (hk' : ∀ i, IsKilledBy (fun j => range (δ j)) (range (γ i)))
    (ht : ∀ l j, (C.core d l).IsTransverse (z j))
    (hN : ∑ p : Fin n × Fin m, ((C.core d p.1).range ∩ (z p.2).range).ncard = N) :
    SystemsJoined γ δ := by
  classical
  induction N using Nat.strong_induction_on generalizing γ δ z with
  | _ N ih =>
    by_cases hmeet : ∃ k t l, z k t ∈ (C.core d l).range
    · obtain ⟨k, hmeet⟩ := hmeet
      have hcurve : (range fun t => d.symm (z k t)) = range (δ k) := by
        rw [range_comp' (d.symm : F → X) (z k).toFun, show range (z k).toFun = d '' range (δ k) from
          hz k, image_image]
        simp
      obtain ⟨i, s, c, D, w, f, hf, ρ, hc, hcw, hcd, hD, hDr, hin, hout, hfz, hfg, hpar, hwt, hwn,
        hwg⟩ := C.exists_surgery_step d hγ o (fun j : {j // j ≠ k} => z j) (z k)
          (fun j => by rw [hz, hz]; exact (disjoint_image_iff d.injective).2 (hδ.disjoint j.2))
          (hcurve ▸ hk k) (fun l => ht l k) (fun l j => ht l j) hmeet
      obtain ⟨c', hc', hc'r⟩ := exists_circle_of_curve d (hf.parallel ρ)
      obtain ⟨hδ₁, hjoinδ, hkc', hδ₁δ⟩ := parallel_replace d o hδ hf (hfz.symm ▸ hz k)
        (fun l hl => hz l ▸ hfg ⟨l, hl⟩) hc' hc'r
      obtain ⟨hγ₁, hjoin, hkc, hback⟩ := exists_exchange hγ C hc hcd hD hDr hin hout
      obtain ⟨C₁⟩ := hγ₁.nonempty_capping
      have hz₁ : ∀ j, (update z k (hf.parallel ρ) j).range = d '' range (update δ k c' j) :=
        fun j => by
          rcases eq_or_ne j k with rfl | hj
          · rw [update_self, update_self, hc'r]
          · rw [update_of_ne hj, update_of_ne hj, hz]
      have hcore : ∀ l, (C₁.core d l).range = if l = i then w.range else (C.core d l).range :=
        fun l => by
          rw [Capping.core, C₁.range_parallel_zero]
          split_ifs with hl
          · rw [hl, update_self, hcw]
          · rw [update_of_ne hl, Capping.core, C.range_parallel_zero]
      have hγ₁γ : ∀ l, IsKilledBy (fun l => range (update γ i c l)) (range (γ l)) := fun l => by
        rcases eq_or_ne l i with rfl | hl
        · exact hback
        · have h := isKilledBy_self (fun l => range (update γ i c l)) l
          rwa [update_of_ne hl] at h
      have hδ₁δ' : ∀ j, IsKilledBy (fun j => range (update δ k c' j)) (range (δ j)) := fun j => by
        rcases eq_or_ne j k with rfl | hj
        · exact hδ₁δ
        · have h := isKilledBy_self (fun j => range (update δ k c' j)) j
          rwa [update_of_ne hj] at h
      have ht₁ : ∀ l j, (C₁.core d l).IsTransverse (update z k (hf.parallel ρ) j) ∧
          ((C₁.core d l).range ∩ (update z k (hf.parallel ρ) j).range).ncard ≤
            ((C.core d l).range ∩ (z j).range).ncard := fun l j => by
        rcases eq_or_ne l i with rfl | hl <;> rcases eq_or_ne j k with rfl | hj
        · rw [update_self, hcore, if_pos rfl]
          exact ⟨hwt.of_range_eq (by rw [hcore, if_pos rfl]) rfl, hwn.le⟩
        · rw [update_of_ne hj, hcore, if_pos rfl]
          exact ⟨(hwg ⟨j, hj⟩).1.of_range_eq (by rw [hcore, if_pos rfl]) rfl, (hwg ⟨j, hj⟩).2⟩
        · rw [update_self, hcore, if_neg hl]
          exact ⟨(hpar l).1.of_range_eq (by rw [hcore, if_neg hl]) rfl, (hpar l).2.le⟩
        · rw [update_of_ne hj, hcore, if_neg hl]
          exact ⟨(ht l j).of_range_eq (by rw [hcore, if_neg hl]) rfl, le_rfl⟩
      refine hjoin.trans (SystemsJoined.trans ?_ hjoinδ.symm)
      refine ih _ ?_ C₁ (update z k (hf.parallel ρ)) hγ₁ hδ₁ hz₁ (fun j => ?_) (fun l => ?_)
        (fun l j => (ht₁ l j).1) rfl
      · rw [← hN]
        refine Finset.sum_lt_sum (fun p _ => (ht₁ p.1 p.2).2) ⟨(i, k), Finset.mem_univ _, ?_⟩
        simp only [hcore, if_true, update_self]
        exact hwn
      · refine IsKilledBy.trans ?_ fun j' => (hk j').trans hγ₁γ
        rcases eq_or_ne j k with rfl | hj
        · rwa [update_self]
        · rw [update_of_ne hj]
          exact isKilledBy_self (fun j => range (δ j)) j
      · refine IsKilledBy.trans ?_ fun l' => (hk' l').trans hδ₁δ'
        rcases eq_or_ne l i with rfl | hl
        · rwa [update_self]
        · rw [update_of_ne hl]
          exact isKilledBy_self (fun l => range (γ l)) l
    · push Not at hmeet
      refine systemsJoined_of_disjoint _ hγ hδ hk hk' (fun l j => Or.inr ?_) rfl
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨t, hxt⟩ := (hz j).symm.subset (mem_image_of_mem d hx')
      exact hmeet j t l ((C.range_parallel_zero d l).symm.subset ⟨x, hx, hxt.symm⟩)

/-- **Descent.** Complete systems that kill each other's circles are joined. -/
theorem systemsJoined_of_killed {γ : Fin n → Circle → X}
    {δ : Fin m → Circle → X} (hγ : IsCompleteSystem γ) (hδ : IsCompleteSystem δ)
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (hk' : ∀ i, IsKilledBy (fun j => range (δ j)) (range (γ i))) : SystemsJoined γ δ := by
  obtain ⟨F, _, _, _, _, o, ⟨d⟩⟩ := exists_planeModel X
  obtain ⟨C⟩ := hγ.nonempty_capping
  obtain ⟨δ', hδ', hjoin, hkd, hkd', ht⟩ := C.exists_transverse d o hδ
  choose z hz using fun j => exists_curve d (hδ'.isSmoothEmbedding j)
  exact (systemsJoined_of_transverse d o _ C z hγ hδ' hz (fun j => (hkd j).trans hk)
    (fun i => (hk' i).trans hkd') (fun l j => ht l j (z j) (hz j)) rfl).trans hjoin.symm

end Sutured.Slides

end
