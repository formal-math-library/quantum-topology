/-
Clearing an arc of all lower circles by handleslides over the circle at its start.
-/
import Canon.Lemmas.FloerAnalysis.BP.SlideAlong
import Mathlib.Logic.Relation

/-!
# Clearing an arc

The circles that a clearing arc meets are slid one after another over the circle at its start,
until the arc meets no lower circle after its start.

## Main results

* `FloerAnalysis.BP.exists_slides_clearing`: the chain of handleslides.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {D : PointedDiagram} {Z : Set D.Surface} {i : Fin D.d} {η : ℝ → D.Surface}

/-- **Clearing an arc.**  Handleslides that keep the circle at the start of a clearing arc lead to
a family of lower circles off the marked points that the arc does not meet after its start, nor
behind it if the old circles did not.  Marked points that lie one in each piece still do so. -/
theorem exists_slides_clearing (hZ : IsClosed Z)
    (hZl : Disjoint Z (⋃ l, range (D.lower l))) (h : IsClearingArc D Z i η) {a : ℝ} (ha : a ≤ 0)
    (hinj : InjOn η (Icc a 1)) (hback : ∀ t ∈ Ico a 0, η t ∉ ⋃ l, range (D.lower l)) :
    ∃ (γ : Fin D.d → Circle → D.Surface) (hγ : IsLowerFamily D γ), γ i = D.lower i ∧
      Disjoint Z (⋃ l, range (γ l)) ∧ IsClearingArc (withLower D γ hγ) Z i η ∧
      (∀ t ∈ Ico a 0, η t ∉ ⋃ l, range (γ l)) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, η t ∉ ⋃ l, range (γ l)) ∧
      (∀ (k : ℕ) (v : Fin k → D.Surface), (∀ m, v m ∈ range D.w ∪ Z) →
        (∀ q ∉ ⋃ l, range (D.lower l),
          ∃! m, v m ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ q) →
        ∀ q ∉ ⋃ l, range (γ l), ∃! m, v m ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ q) ∧
      Relation.ReflTransGen (fun c c' => IsLowerFamily D c' ∧
        IsSmoothHandleslide (range D.w ∪ Z) c c') D.lower γ ∧
      Relation.ReflTransGen SlideStep ⟨D, Z⟩ ⟨withLower D γ hγ, Z⟩ := by
  suffices H : ∀ (n : ℕ) (γ : Fin D.d → Circle → D.Surface) (hγ : IsLowerFamily D γ),
      γ i = D.lower i → Disjoint Z (⋃ l, range (γ l)) → IsClearingArc (withLower D γ hγ) Z i η →
      (∀ t ∈ Ico a 0, η t ∉ ⋃ l, range (γ l)) →
      (∀ (k : ℕ) (v : Fin k → D.Surface), (∀ m, v m ∈ range D.w ∪ Z) →
        (∀ q ∉ ⋃ l, range (D.lower l),
          ∃! m, v m ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ q) →
        ∀ q ∉ ⋃ l, range (γ l), ∃! m, v m ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ q) →
      Relation.ReflTransGen (fun c c' => IsLowerFamily D c' ∧
        IsSmoothHandleslide (range D.w ∪ Z) c c') D.lower γ →
      Relation.ReflTransGen SlideStep ⟨D, Z⟩ ⟨withLower D γ hγ, Z⟩ →
      (arcCrossings (withLower D γ hγ) η).ncard = n →
      ∃ (γ : Fin D.d → Circle → D.Surface) (hγ : IsLowerFamily D γ), γ i = D.lower i ∧
        Disjoint Z (⋃ l, range (γ l)) ∧ IsClearingArc (withLower D γ hγ) Z i η ∧
        (∀ t ∈ Ico a 0, η t ∉ ⋃ l, range (γ l)) ∧
        (∀ t ∈ Ioc (0 : ℝ) 1, η t ∉ ⋃ l, range (γ l)) ∧
        (∀ (k : ℕ) (v : Fin k → D.Surface), (∀ m, v m ∈ range D.w ∪ Z) →
          (∀ q ∉ ⋃ l, range (D.lower l),
            ∃! m, v m ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ q) →
          ∀ q ∉ ⋃ l, range (γ l), ∃! m, v m ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ q) ∧
        Relation.ReflTransGen (fun c c' => IsLowerFamily D c' ∧
          IsSmoothHandleslide (range D.w ∪ Z) c c') D.lower γ ∧
        Relation.ReflTransGen SlideStep ⟨D, Z⟩ ⟨withLower D γ hγ, Z⟩ from
    H _ D.lower (isLowerFamily_lower D) rfl hZl h hback (fun _ _ _ hv => hv) .refl .refl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ hγ hi hdis harc hbk hpc hslides hchain hn
    rcases (arcCrossings (withLower D γ hγ) η).eq_empty_or_nonempty with hempty | hne
    · exact ⟨γ, hγ, hi, hdis, harc, hbk, fun t ht hm =>
        eq_empty_iff_forall_notMem.1 hempty t ⟨ht, hm⟩, hpc, hslides, hchain⟩
    · obtain ⟨b, hb⟩ := (finite_arcCrossings harc).isCompact.exists_isLeast hne
      obtain ⟨j, c, hji, -, hc, hdis', harc', hstep, hbk', hpc', hcard⟩ :=
        exists_slide_first (D := withLower D γ hγ) hZ hdis harc ha hinj hbk hb
      have hγ' : IsLowerFamily D (update γ j c) :=
        ⟨hc.isSmoothEmbedding, hc.disjoint, hc.transverse, hc.w_notMem, hc.component⟩
      refine ih (arcCrossings (withLower D (update γ j c) hγ') η).ncard ?_ (update γ j c) hγ'
        ((update_of_ne hji.symm c γ).trans hi) hdis' harc' hbk'
        (fun k v hv h0 => hpc' k v hv (hpc k v hv h0)) (hslides.tail ⟨hγ', hstep⟩)
        (hchain.tail ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_id _,
          Or.inr ⟨rfl, hstep⟩⟩) rfl
      show (arcCrossings (withLower (withLower D γ hγ) _ hc) η).ncard < n
      omega

end FloerAnalysis.BP

end
