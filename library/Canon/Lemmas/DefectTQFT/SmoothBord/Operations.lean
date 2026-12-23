/-
Gluing, cylinders and disjoint unions of decorated bordisms.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Decorated
import Canon.Lemmas.OrientedStratified.Labelled.Laws
import Canon.Lemmas.OrientedStratified.OpenProduct

/-!
# Operations on decorated bordisms

Decorated manifolds and bordisms are closed under disjoint union, and decorated bordisms contain the
cylinders and are closed under gluing.

## Main definitions

* `DefectTQFT.DecoratedClosed.empty`, `DefectTQFT.DecoratedClosed.sum`.
* `DefectTQFT.DecoratedBord.cylinder`, `DefectTQFT.DecoratedBord.comp`,
  `DefectTQFT.DecoratedBord.sum`, `DefectTQFT.DecoratedBord.ofHomeo`.
-/

open Set Filter Topology SignedModel

noncomputable section

universe u v

namespace OrientedStratified.Stratification

/-- Labelled local models pass along an injective isomorphism that keeps the labels. -/
theorem IsLabelledAt.map {C : ∀ j, Set (Fin j → ℝ)} {d : ℕ} {Λ : Type v} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    {N : Set (Stratification C d (Euc d) × (Euc d → Λ))} {S : Stratification C d X}
    {S' : Stratification C d Y} {k : X → Λ} {k' : Y → Λ} {x : X} (g : X → Y)
    (hg : Function.Injective g) {U : Set X}
    (hU : ∀ T ∈ N, ∀ f : Euc d → X, (∀ y, T.1.IsOrientedIsoAt S f y) → range f ⊆ U)
    (hiso : ∀ x ∈ U, S.IsOrientedIsoAt S' g x) (hk : ∀ x, k' (g x) = k x)
    (h : S.IsLabelledAt N k x) : S'.IsLabelledAt N k' (g x) := by
  obtain ⟨T, hT, f, hf, ⟨y, rfl⟩, hfi⟩ := h
  have hgf : ∀ z, T.1.IsOrientedIsoAt S' (g ∘ f) z := fun z =>
    (hfi z).1.comp (hiso _ (hU T hT f (fun y => (hfi y).1) ⟨z, rfl⟩))
  exact ⟨T, hT, g ∘ f, isOpenEmbedding_of_isOrientedIsoAt (hg.comp hf.injective) hgf, ⟨y, rfl⟩,
    fun z => ⟨hgf z, (hk _).trans (hfi z).2⟩⟩

end OrientedStratified.Stratification

namespace DefectTQFT

open OrientedStratified Stratification

variable {n : ℕ} {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}

namespace DecoratedClosed

/-- The empty decorated manifold. -/
def empty (F : (adjacencyLevel.{u} (n + 1)).Maps L) : DecoratedClosed F where
  toLabelledClosed := .empty _ n
  isLabelledAt x := isEmptyElim x

/-- The disjoint union of decorated manifolds. -/
def sum (M N : DecoratedClosed F) : DecoratedClosed F where
  toLabelledClosed := M.toLabelledClosed.sum N.toLabelledClosed
  isLabelledAt
    | .inl x => (M.isLabelledAt x).map Sum.inl Sum.inl_injective (U := univ)
        (fun _ _ _ _ => subset_univ _) (fun q _ => isOrientedIsoAt_inl q) fun _ => rfl
    | .inr x => (N.isLabelledAt x).map Sum.inr Sum.inr_injective (U := univ)
        (fun _ _ _ _ => subset_univ _) (fun q _ => isOrientedIsoAt_inr q) fun _ => rfl

/-- A neighbourhood of a point gives one of every interior point of the product with the half
line. -/
theorem isLabelledAt_prodHalf (M : DecoratedClosed F) (y : M.carrier) {t : (Ici 0 : Set ℝ)}
    (ht : 0 < (t : ℝ)) :
    M.strat.prodHalf.IsLabelledAt (bordModels F) (fun p => M.label p.1) (y, t) := by
  obtain ⟨_, ⟨T, hT, rfl⟩, f₀, hf₀, ⟨z, rfl⟩, hfi⟩ := M.isLabelledAt y
  let E := eucProdHomeomorph n
  let f : Euc (n + 1) → M.carrier × (Ici 0 : Set ℝ) := Prod.map f₀ id ∘ expHalf ∘ E
  have hf : ∀ w, T.lineCylinder.toHalf.IsOrientedIsoAt M.strat.prodHalf f w := fun w =>
    ((isOrientedIsoAt_comap T.prodLine E E.isOpenEmbedding w).toHalf.comp
      (isOrientedIsoAt_expHalf T.toStratification _)).comp ((hfi _).1.prodHalf _)
  refine ⟨_, ⟨_, Or.inl ⟨T, hT, rfl⟩, rfl⟩, f, isOpenEmbedding_of_isOrientedIsoAt ?_ hf,
    ⟨E.symm (z, ⟨Real.log t, trivial⟩), ?_⟩, fun w => ⟨hf w, (hfi _).2⟩⟩
  · refine (hf₀.injective.prodMap Function.injective_id).comp
      (Function.Injective.comp ?_ E.injective)
    intro a b hab
    exact Prod.ext (congrArg Prod.fst hab :) (Subtype.ext
      (Real.exp_injective (congrArg (fun r : Euc n × (Ici 0 : Set ℝ) => (r.2 : ℝ)) hab :)))
  · show Prod.map f₀ id (expHalf (E (E.symm _))) = _
    rw [E.apply_symm_apply]
    exact Prod.ext rfl (Subtype.ext (Real.exp_log ht))

end DecoratedClosed

/-- The image of a model is in the interior. -/
theorem range_subset_interior_of_mem_bordModels {X : Type} [TopologicalSpace X]
    {S : Stratification halfSpace (n + 1) X} : ∀ T ∈ bordModels F, ∀ f : Euc (n + 1) → X,
      (∀ y, T.1.IsOrientedIsoAt S f y) → range f ⊆ S.interior := by
  rintro _ ⟨T, -, rfl⟩ f hf _ ⟨y, rfl⟩
  exact (mem_interior_iff_of_isOrientedIsoAt (hf y)).2 (mem_interior_toHalf T.toStratification y)

namespace DecoratedBord

variable {M N P M' N' : DecoratedClosed F}

/-- The cylinder of a decorated manifold. -/
def cylinder (M : DecoratedClosed F) : DecoratedBord M M where
  toLabelledBord := .cylinder M.toLabelledClosed
  isLabelledAt x hx := by
    obtain ⟨h0, h1⟩ := (Cylinder.mem_interior_iff M.toMfd x).1 hx
    obtain ⟨t, ht⟩ : x.2 ∈ range Cylinder.lineToInterval := by
      rw [Cylinder.range_lineToInterval]
      exact h1
    have htp : 0 < (t : ℝ) := by
      refine lt_of_le_of_ne t.2 fun h => ?_
      rw [← ht] at h0
      simp [Cylinder.lineToInterval, ← h] at h0
    rw [show x = Cylinder.incl M.toMfd false (x.1, t) from Prod.ext rfl ht.symm]
    exact (M.isLabelledAt_prodHalf x.1 htp).map (Cylinder.incl M.toMfd false)
      (Cylinder.isOpenEmbedding_incl M.toMfd false).injective (U := univ)
      (fun _ _ _ _ => subset_univ _) (fun p _ => Cylinder.isOrientedIsoAt_incl M.toMfd false p)
      fun _ => rfl

/-- The cylinder of an isomorphism. -/
def ofHomeo (e : M.carrier ≃ₜ N.carrier)
    (he : LabelledClosed.IsIso M.toLabelledClosed N.toLabelledClosed e) : DecoratedBord M N where
  toLabelledBord := .ofHomeo e he
  isLabelledAt := (cylinder M).isLabelledAt

/-- The disjoint union of decorated bordisms. -/
def sum (W : DecoratedBord M N) (V : DecoratedBord M' N') :
    DecoratedBord (M.sum M') (N.sum N') where
  toLabelledBord := W.toLabelledBord.sum V.toLabelledBord
  isLabelledAt
    | .inl x, hx => (W.isLabelledAt x ((Bord.mem_interior_inl W.toBord V.toBord x).1 hx)).map
        Sum.inl Sum.inl_injective range_subset_interior_of_mem_bordModels
        (fun q _ => isOrientedIsoAt_inl q) fun _ => rfl
    | .inr x, hx => (V.isLabelledAt x ((Bord.mem_interior_inr W.toBord V.toBord x).1 hx)).map
        Sum.inr Sum.inr_injective range_subset_interior_of_mem_bordModels
        (fun q _ => isOrientedIsoAt_inr q) fun _ => rfl

open Gluing

/-- Gluing of decorated bordisms. -/
def comp (W : DecoratedBord M N) (V : DecoratedBord N P) : DecoratedBord M P where
  toLabelledBord := W.toLabelledBord.comp V.toLabelledBord
  isLabelledAt x hx := by
    have hseam : ∀ y, (strat W.toBord V.toBord).IsLabelledAt (bordModels F)
        (W.toLabelledBord.comp V.toLabelledBord).label (seam W.toBord V.toBord (y, 0)) := by
      intro y
      obtain ⟨T, hT, f, hf, ⟨z, hz⟩, hfi⟩ := N.isLabelledAt_prodHalf y
        (t := ⟨Real.exp 0, mem_Ici.2 (Real.exp_pos _).le⟩) (Real.exp_pos _)
      have hr : range f ⊆ range (expLine : N.carrier × ℝ → _) := by
        rintro _ ⟨w, rfl⟩
        rw [range_expLine]
        exact (mem_interior_prodHalf_iff _ _).1
          (range_subset_interior_of_mem_bordModels T hT f (fun y => (hfi y).1) ⟨w, rfl⟩)
      choose g hg using fun w => hr ⟨w, rfl⟩
      have hgc : Continuous g := (isOpenEmbedding_expLine _).isInducing.continuous_iff.2 (by
        rw [show expLine ∘ g = f from funext hg]
        exact hf.continuous)
      have hgi : ∀ w, T.1.IsOrientedIsoAt (pieceStrat W.toBord V.toBord 1) g w := fun w =>
        Stratification.IsOrientedIsoAt.of_comp_left
          (isOrientedIsoAt_comap N.strat.prodHalf expLine (isOpenEmbedding_expLine _) (g w))
          ((hfi w).1.congr (Eventually.of_forall hg)) hgc.continuousAt
      have hinj : Function.Injective g := fun a b h => hf.injective (by rw [← hg a, ← hg b, h])
      have hgz : g z = (y, 0) := (isOpenEmbedding_expLine _).injective ((hg z).trans hz)
      rw [← hgz]
      have hall : ∀ w, T.1.IsOrientedIsoAt (strat W.toBord V.toBord)
          (seam W.toBord V.toBord ∘ g) w := fun w =>
        (hgi w).comp (Gluing.isOrientedIsoAt_incl W.toBord V.toBord 1 (g w))
      refine ⟨T, hT, seam W.toBord V.toBord ∘ g, isOpenEmbedding_of_isOrientedIsoAt
        ((Gluing.isOpenEmbedding_incl W.toBord V.toBord 1).injective.comp hinj) hall, ⟨z, rfl⟩,
        fun w => ⟨hall w, ?_⟩⟩
      refine Eq.trans ?_ ((congrArg (fun p => N.label p.1) (hg w)).trans (hfi w).2)
      rcases le_total (g w).2 0 with h | h
      · exact (congrArg _ (seam_of_nonpos _ _ h)).trans (W.label_out _)
      · exact (congrArg _ (seam_of_nonneg _ _ h)).trans (V.label_in _)
    rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · by_cases hp : p ∈ range (outEnd W.toBord)
      · obtain ⟨y, rfl⟩ := hp
        rw [← seam_zero W.toBord V.toBord y]
        exact hseam y
      · refine (W.isLabelledAt p ((mem_interior_iff_of_isOrientedIsoAt
          (Gluing.isOrientedIsoAt_inl W.toBord V.toBord p hp)).1 hx)).map (GluedSpace.inl _ _)
          (GluedSpace.inl_injective (isClosedEmbedding_outEnd W.toBord).injective
            (isClosedEmbedding_inEnd V.toBord).injective)
          range_subset_interior_of_mem_bordModels (fun q hq => ?_) fun _ => rfl
        refine Gluing.isOrientedIsoAt_inl W.toBord V.toBord q fun ⟨y, hy⟩ => ?_
        rw [← hy] at hq
        exact lt_irrefl (0 : ℝ) ((W.outCollar.mem_interior_iff_out _).1 hq)
    · by_cases hp : p ∈ range (inEnd V.toBord)
      · obtain ⟨y, rfl⟩ := hp
        rw [← GluedSpace.inl_seam, ← seam_zero W.toBord V.toBord y]
        exact hseam y
      · refine (V.isLabelledAt p ((mem_interior_iff_of_isOrientedIsoAt
          (Gluing.isOrientedIsoAt_inr W.toBord V.toBord p hp)).1 hx)).map (GluedSpace.inr _ _)
          (GluedSpace.inr_injective (isClosedEmbedding_outEnd W.toBord).injective
            (isClosedEmbedding_inEnd V.toBord).injective)
          range_subset_interior_of_mem_bordModels (fun q hq => ?_) fun _ => rfl
        refine Gluing.isOrientedIsoAt_inr W.toBord V.toBord q fun ⟨y, hy⟩ => ?_
        rw [← hy] at hq
        exact lt_irrefl (0 : ℝ) ((V.inCollar.mem_interior_iff_in _).1 hq)

end DecoratedBord

end DefectTQFT
