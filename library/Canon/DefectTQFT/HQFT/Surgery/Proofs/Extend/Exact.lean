/-
Exact drawings with the same number of link components.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.Exists

/-!
# Exact drawings, keeping the link

A loose graph braid becomes exact with as many link components.  The moves are those of
`FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_isExact`, whose statement forgets the link.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isExact_components`: the exact drawing.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults FieldTheoryResults.SurgeryHQFT FieldTheoryResults.SurgeryHQFT.GraphBraid
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

open FieldTheoryResults.SurgeryHQFT.Exact Braid Braid.ClosedBraid IsotopyExtension

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- Without twists and defects a loose graph braid becomes exact, with the same components. -/
theorem exists_isExact_of_twist_eq_zero_components (Q : GraphBraid P) (hQ : Q.IsLoose)
    (ht : ∀ a, Q.HasTwist a 0) (hf : ∀ c, Q.framingDefect c = 0) :
    ∃ Q' : GraphBraid P, Q'.components = Q.components ∧ Q'.IsExact := by
  obtain ⟨H, hH, hHa⟩ := Q.exists_straightening hQ ht
  obtain ⟨hiso, K, hK, hKR, hKid⟩ := hH
  obtain ⟨D, hD⟩ := FieldTheoryResults.Orbifold.exists_diffeomorph_of_isotopy hiso
  have hDK : ∀ y, y ∉ K → D y = y := fun y hy => (hD y).trans (hKid 1 y hy)
  have hDo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) D := by
    refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun y => ?_
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [show (D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = H 1 from funext hD]
    exact hiso.det_pos 1 y
  have hLfix : ∀ c t, D (Q.link c t) = Q.link c t := fun c t =>
    hDK _ fun h => hKR h (Or.inl (mem_iUnion.2 ⟨c, mem_range_self t⟩))
  set Ξ := Knot.stereoExtendDiffeo D hK hDK with hΞdef
  have hΞo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ :=
    preserves_stereoExtendDiffeo hK hDK hDo
  let T' : Knot.Tube Q.link.toSphere := (Q.tube.mapDiffeo Ξ).copy _ fun i t => by
    show Knot.stereoInv (Q.link i t) = Ξ (Knot.stereoInv (Q.link i t))
    rw [hΞdef, Knot.stereoExtendDiffeo_apply, Knot.stereoExtend_stereoInv, hLfix]
  have hlk : ∀ c, (T'.corePair c).sphereLinkingNumber 0 1 =
      (Q.tube.corePair c).sphereLinkingNumber 0 1 := fun c => by
    rw [show T'.corePair c = (Q.tube.corePair c).mapDiffeo Ξ from Knot.Link.ext fun j t => rfl,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Ξ hΞo]
  have hσ : ∀ y, (Q.surgery ∘ Ξ.symm) (Knot.stereoInv (D y)) = Q.surgery (Knot.stereoInv y) :=
    fun y => by
      rw [comp_apply, ← Knot.stereoExtend_stereoInv D,
        ← Knot.stereoExtendDiffeo_apply D hK hDK, Diffeomorph.symm_apply_apply]
  have hoffC : ∀ c, ∀ᶠ q in 𝓝ˢ box,
      drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) q ∉ K := fun c =>
    eventually_nhdsSet_iff_forall.2 fun q hq =>
      (hK.isClosed.isOpen_compl.preimage (Q.continuous_drawnCoupon _ _)).mem_nhds fun h =>
        hKR h (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
  let Q' : GraphBraid P := { Q with
    tube := T'
    surgery := Q.surgery ∘ Ξ.symm
    isSurgeryMap := DefectTQFT.SurgeryHQFT.OpenBook.isSurgeryMap_comp_symm Q.isSurgeryMap _
      hΞo.diffeomorph_symm hΞo T' fun _ _ => rfl
    coupon_eq := fun c => by
      filter_upwards [Q.coupon_eq c, hoffC c] with q hq hqK
      refine ⟨hq.1, ?_⟩
      conv_rhs => rw [← hDK _ hqK, hσ]
      exact hq.2
    arc := fun a => D ∘ Q.arc a
    isSpaceBox_arc := fun a => (Q.isSpaceBox_arc a).comp hDo
    arc_eq := fun a => by
      filter_upwards [Q.arc_eq a] with q hq
      exact ⟨fun i t e => hq.1 i t (D.injective ((hLfix i t).trans e)),
        hq.2.trans (hσ _).symm⟩ }
  exact ⟨Q', rfl, fun c => (hlk c).trans (isExact_framing hf c),
    fun a q hq => (hD _).trans (hHa a q hq)⟩

/-- A nonzero integer gets nearer to zero by a step of one. -/
private theorem exists_unit_natAbs_lt {i : ℤ} (hi : i ≠ 0) :
    ∃ s : ℤˣ, (i + s).natAbs < i.natAbs := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨1, by rw [Units.val_one]; omega⟩
  · exact ⟨-1, by rw [Units.val_neg, Units.val_one]; omega⟩

/-- **Exact drawings**, the number of components kept. -/
theorem exists_isExact_components (Q : GraphBraid P) (hQ : Q.IsLoose) :
    ∃ Q' : GraphBraid P, Q'.components = Q.components ∧ Q'.IsExact := by
  classical
  suffices key : ∀ (N : ℕ) (Q : GraphBraid P) (m : P.graph.Arc → ℤ), Q.IsLoose →
      (∀ a, Q.HasTwist a (m a)) →
      ∑ a, (m a).natAbs + ∑ c, (Q.framingDefect c).natAbs = N →
        ∃ Q' : GraphBraid P, Q'.components = Q.components ∧ Q'.IsExact by
    choose m hm using Q.exists_hasTwist hQ
    exact key _ Q m hQ hm rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Q m hQ hm hN
  by_cases ha : ∀ a, m a = 0
  · by_cases hc : ∀ c, Q.framingDefect c = 0
    · exact exists_isExact_of_twist_eq_zero_components Q hQ (fun a => ha a ▸ hm a) hc
    · push Not at hc
      obtain ⟨c₀, hc₀⟩ := hc
      obtain ⟨s, hs⟩ := exists_unit_natAbs_lt hc₀
      obtain ⟨Q', hQ', hm', h, hd⟩ := Q.exists_kinkStep_link hQ hm c₀ s
      refine (ih _ ?_ Q' m hQ' hm' rfl).imp fun R hR => ⟨hR.1.trans h, hR.2⟩
      rw [← hN, Nat.add_lt_add_iff_left,
        ← (finCongr h).symm.sum_comp fun c => (Q'.framingDefect c).natAbs]
      refine Finset.sum_lt_sum (fun c _ => ?_) ⟨c₀, Finset.mem_univ _, ?_⟩
      · rw [hd]
        by_cases hcc : c = c₀
        · subst hcc; simpa using hs.le
        · simp [hcc]
      · rw [hd]
        simpa using hs
  · push Not at ha
    obtain ⟨a₀, ha₀⟩ := ha
    obtain ⟨s, hs⟩ := exists_unit_natAbs_lt ha₀
    obtain ⟨Q', hQ', hm', h, hd⟩ := Q.exists_kinkStep_arc hQ hm a₀ s
    refine (ih _ ?_ Q' _ hQ' hm' rfl).imp fun R hR => ⟨hR.1.trans h, hR.2⟩
    rw [← hN, ← (finCongr h).symm.sum_comp fun c => (Q'.framingDefect c).natAbs]
    refine Nat.add_lt_add_of_lt_of_le (Finset.sum_lt_sum (fun a _ => ?_) ⟨a₀, Finset.mem_univ _, ?_⟩)
      (le_of_eq (Finset.sum_congr rfl fun c _ => by simp [hd]))
    · by_cases hcc : a = a₀
      · subst hcc; simpa using hs.le
      · simp [hcc]
    · simpa using hs

end ShortProofs.SurgeryHQFT

end
