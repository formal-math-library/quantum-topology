/-
Surgery on a disjoint union of two oriented 3-manifolds.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.SurgeryClopen
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Clasper.TorusY.Charts
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Surgery on a disjoint union

Surgery along solid tori in the disjoint union of two oriented 3-manifolds is done in each of the
two manifolds separately; a connected graph clasper lies in one of them and leaves the other one
as it is.

## Main results

* `Clasper.IsTubeSurgery.sum`: if `Q` and `R` are obtained from `A` and `B` by surgery along two
  families of solid tori, then `Q ⊔ R` is obtained from `A ⊔ B` by surgery along both families.
* `Clasper.GraphClasper.exists_isSurgeryResult_sum`: the same for allowable graph claspers.
* `Clasper.GraphClasper.IsSurgeryResult.exists_isOpenEmbedding`: a result of surgery on a connected
  graph clasper in `A ⊔ B` contains `A` or `B` as an open subset.
-/

open scoped Manifold ContDiff
open Set

namespace Clasper

variable {A : Type*} [TopologicalSpace A] [T2Space A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [IsManifold (𝓡 3) ∞ A] {B : Type*} [TopologicalSpace B] [T2Space B]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B] [IsManifold (𝓡 3) ∞ B]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
  [IsManifold (𝓡 3) ∞ Q] {R : Type*} [TopologicalSpace R]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) R] [IsManifold (𝓡 3) ∞ R]
  {oA : Manifold.Orientation (𝓡 3) A} {oB : Manifold.Orientation (𝓡 3) B}
  {oQ : Manifold.Orientation (𝓡 3) Q} {oR : Manifold.Orientation (𝓡 3) R}

/-- The solid tori of a tube in `A` and of a tube in `B` form a tube in the disjoint union. -/
theorem exists_tube_sum {c₁ c₂ : ℕ} {L₁ : Knot.Link (𝓡 3) A c₁} (T₁ : Knot.Tube L₁)
    {L₂ : Knot.Link (𝓡 3) B c₂} (T₂ : Knot.Tube L₂) :
    ∃ (L : Knot.Link (𝓡 3) (A ⊕ B) (c₁ + c₂)) (T : Knot.Tube L), ∀ k : Fin c₁ ⊕ Fin c₂,
      T (finSumFinEquiv k) = Sum.elim (fun i => Sum.inl ∘ T₁ i) (fun i => Sum.inr ∘ T₂ i) k := by
  have hinl : ContMDiff (𝓡 3) (𝓡 3) ∞ (Sum.inl : A → A ⊕ B) := ContMDiff.inl
  have hinr : ContMDiff (𝓡 3) (𝓡 3) ∞ (Sum.inr : B → A ⊕ B) := ContMDiff.inr
  let F : Fin c₁ ⊕ Fin c₂ → ℝ × ℂ → A ⊕ B :=
    Sum.elim (fun i => Sum.inl ∘ T₁ i) fun i => Sum.inr ∘ T₂ i
  let f : Fin c₁ ⊕ Fin c₂ → ℝ → A ⊕ B :=
    Sum.elim (fun i => Sum.inl ∘ L₁ i) fun i => Sum.inr ∘ L₂ i
  have hF : ∀ {k k' : Fin c₁ ⊕ Fin c₂} {s t : ℝ} {w w' : ℂ}, F k (s, w) = F k' (t, w') →
      k = k' ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi) := by
    rintro (i | i) (j | j) s t w w' h
    · obtain ⟨h1, h2⟩ := T₁.injective (Sum.inl_injective h)
      exact ⟨congrArg _ h1, h2⟩
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain ⟨h1, h2⟩ := T₂.injective (Sum.inr_injective h)
      exact ⟨congrArg _ h1, h2⟩
  have hcore : ∀ k t, F k (t, 0) = f k t := by
    rintro (i | i) t
    · exact congrArg Sum.inl (T₁.core i t)
    · exact congrArg Sum.inr (T₂.core i t)
  let L : Knot.Link (𝓡 3) (A ⊕ B) (c₁ + c₂) :=
    { toFun := fun k => f (finSumFinEquiv.symm k)
      contMDiff' := fun k => by
        rcases finSumFinEquiv.symm k with i | i
        · exact hinl.comp (L₁.contMDiff i)
        · exact hinr.comp (L₂.contMDiff i)
      periodic' := fun k t => by
        rcases finSumFinEquiv.symm k with i | i
        · exact congrArg Sum.inl (L₁.periodic i t)
        · exact congrArg Sum.inr (L₂.periodic i t)
      mfderiv_ne_zero' := fun k t => by
        rcases finSumFinEquiv.symm k with i | i
        · exact fun h => L₁.mfderiv_ne_zero i t ((Manifold.mfderiv_inl_comp (L₁ i) t).symm.trans h)
        · exact fun h => L₂.mfderiv_ne_zero i t ((Manifold.mfderiv_inr_comp (L₂ i) t).symm.trans h)
      injective' := fun k k' s t h => by
        rw [← hcore, ← hcore] at h
        obtain ⟨h1, -, h2⟩ := hF h
        exact ⟨finSumFinEquiv.symm.injective h1, h2⟩ }
  exact ⟨L,
    { toFun := fun k => F (finSumFinEquiv.symm k)
      contMDiff' := fun k => by
        rcases finSumFinEquiv.symm k with i | i
        · exact hinl.comp (T₁.contMDiff i)
        · exact hinr.comp (T₂.contMDiff i)
      periodic' := fun k t w => by
        rcases finSumFinEquiv.symm k with i | i
        · exact congrArg Sum.inl (T₁.periodic i t w)
        · exact congrArg Sum.inr (T₂.periodic i t w)
      mfderiv_injective' := fun k p => by
        rcases finSumFinEquiv.symm k with i | i
        · change Function.Injective
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ((Sum.inl : A → A ⊕ B) ∘ T₁ i) p)
          rw [Manifold.mfderiv_inl_comp]
          exact T₁.mfderiv_injective i p
        · change Function.Injective
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ((Sum.inr : B → A ⊕ B) ∘ T₂ i) p)
          rw [Manifold.mfderiv_inr_comp]
          exact T₂.mfderiv_injective i p
      injective' := fun k k' s t w w' h => by
        obtain ⟨h1, h2⟩ := hF h
        exact ⟨finSumFinEquiv.symm.injective h1, h2⟩
      core' := fun k t => hcore _ t }, fun k => congrArg F (finSumFinEquiv.symm_apply_apply k)⟩

/-- **Surgery on a disjoint union.**  If `Q` is obtained from `A` by surgery along the solid tori
`κ₁` and `R` from `B` by surgery along the solid tori `κ₂`, then `Q ⊔ R` is obtained from `A ⊔ B`
by surgery along all of them. -/
theorem IsTubeSurgery.sum {ι₁ ι₂ : Type*} {κ₁ : ι₁ → ℝ × ℂ → A} {κ₂ : ι₂ → ℝ × ℂ → B}
    (h₁ : IsTubeSurgery oA κ₁ oQ) (h₂ : IsTubeSurgery oB κ₂ oR) :
    IsTubeSurgery (oA.sum oB) (Sum.elim (fun i => Sum.inl ∘ κ₁ i) fun i => Sum.inr ∘ κ₂ i)
      (oQ.sum oR) := by
  obtain ⟨c₁, ε₁, L₁, T₁, hT₁, hQ, hTo₁, e₁, g₁, r₁, s₁, he₁, hes₁, ⟨oU₁, hU₁a, hU₁b⟩, hgs₁, hgo₁,
    hcov₁, hdet₁, hglue₁⟩ := h₁
  obtain ⟨c₂, ε₂, L₂, T₂, hT₂, hR, hTo₂, e₂, g₂, r₂, s₂, he₂, hes₂, ⟨oU₂, hU₂a, hU₂b⟩, hgs₂, hgo₂,
    hcov₂, hdet₂, hglue₂⟩ := h₂
  obtain ⟨L, T, hT⟩ := exists_tube_sum T₁ T₂
  have hinl : ContMDiff (𝓡 3) (𝓡 3) ∞ (Sum.inl : Q → Q ⊕ R) := ContMDiff.inl
  have hinr : ContMDiff (𝓡 3) (𝓡 3) ∞ (Sum.inr : R → Q ⊕ R) := ContMDiff.inr
  have hr : ∀ k, ∃ x : Fin c₁ ⊕ Fin c₂, finSumFinEquiv x = k := finSumFinEquiv.surjective
  have hLl : ∀ i t, L (finSumFinEquiv (Sum.inl i)) t = Sum.inl (L₁ i t) := fun i t => by
    rw [← T.core, hT, Sum.elim_inl, Function.comp_apply, T₁.core]
  have hLr : ∀ i t, L (finSumFinEquiv (Sum.inr i)) t = Sum.inr (L₂ i t) := fun i t => by
    rw [← T.core, hT, Sum.elim_inr, Function.comp_apply, T₂.core]
  have hml : ∀ a, (Sum.inl a : A ⊕ B) ∈ L.complement ↔ a ∈ L₁.complement := fun a => by
    rw [Knot.Link.mem_complement, Knot.Link.mem_complement]
    refine ⟨fun h i t hi => h (finSumFinEquiv (Sum.inl i)) t (by rw [hLl, hi]), fun h k t hk => ?_⟩
    obtain ⟨i | i, rfl⟩ := hr k
    · exact h i t (Sum.inl_injective ((hLl i t).symm.trans hk))
    · exact Sum.inr_ne_inl ((hLr i t).symm.trans hk)
  have hmr : ∀ b, (Sum.inr b : A ⊕ B) ∈ L.complement ↔ b ∈ L₂.complement := fun b => by
    rw [Knot.Link.mem_complement, Knot.Link.mem_complement]
    refine ⟨fun h i t hi => h (finSumFinEquiv (Sum.inr i)) t (by rw [hLr, hi]), fun h k t hk => ?_⟩
    obtain ⟨i | i, rfl⟩ := hr k
    · exact Sum.inl_ne_inr ((hLl i t).symm.trans hk)
    · exact h i t (Sum.inr_injective ((hLr i t).symm.trans hk))
  -- an extension of the two embeddings to the disjoint union
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : A → Q ⊕ R, ∀ y : L₁.complement, j₁ y = Sum.inl (e₁ y) := by
    classical
    exact ⟨fun x => if hx : x ∈ L₁.complement then Sum.inl (e₁ ⟨x, hx⟩) else
      Sum.inl (g₁ (Classical.choose (not_forall.1 (((L₁.mem_complement x).not).1 hx))) (0, 0)),
      fun y => dif_pos y.2⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : B → Q ⊕ R, ∀ y : L₂.complement, j₂ y = Sum.inr (e₂ y) := by
    classical
    exact ⟨fun x => if hx : x ∈ L₂.complement then Sum.inr (e₂ ⟨x, hx⟩) else
      Sum.inr (g₂ (Classical.choose (not_forall.1 (((L₂.mem_complement x).not).1 hx))) (0, 0)),
      fun y => dif_pos y.2⟩
  have hJs : ∀ y : L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Sum.elim j₁ j₂) (y : A ⊕ B) := by
    rintro ⟨a | b, hy⟩
    · exact Manifold.contMDiffAt_sum_inl_iff.2
        (Manifold.contMDiffAt_of_eq_on_opens (hinl.comp hes₁) hj₁ ⟨a, (hml a).1 hy⟩)
    · exact Manifold.contMDiffAt_sum_inr_iff.2
        (Manifold.contMDiffAt_of_eq_on_opens (hinr.comp hes₂) hj₂ ⟨b, (hmr b).1 hy⟩)
  have hJo : ∀ y : L.complement,
      (oA.sum oB).PreservesAt (oQ.sum oR) (Sum.elim j₁ j₂) (y : A ⊕ B) := by
    rintro ⟨a | b, hy⟩
    · obtain ⟨F, hF, h⟩ := Manifold.Orientation.preservesAt_of_eq_on_opens hU₁a
        ((Manifold.Orientation.preserves_inl_comp_iff oQ oR oU₁ e₁).2 hU₁b)
        ((hinl.comp hes₁).of_le (by simp)) hj₁ ⟨a, (hml a).1 hy⟩
      exact ⟨F, fun v => (hF v).trans (by rw [← Manifold.mfderiv_comp_inl]; rfl), h⟩
    · obtain ⟨F, hF, h⟩ := Manifold.Orientation.preservesAt_of_eq_on_opens hU₂a
        ((Manifold.Orientation.preserves_inr_comp_iff oQ oR oU₂ e₂).2 hU₂b)
        ((hinr.comp hes₂).of_le (by simp)) hj₂ ⟨b, (hmr b).1 hy⟩
      exact ⟨F, fun v => (hF v).trans (by rw [← Manifold.mfderiv_comp_inr]; rfl), h⟩
  refine ⟨c₁ + c₂, finSumFinEquiv.symm.trans (Equiv.sumCongr ε₁ ε₂), L, T, fun k => ?_,
    inferInstance, fun k => ?_, fun y => Sum.elim j₁ j₂ (y : A ⊕ B),
    fun k => Sum.elim (fun i => Sum.inl ∘ g₁ i) (fun i => Sum.inr ∘ g₂ i) (finSumFinEquiv.symm k),
    fun k => Sum.elim r₁ r₂ (finSumFinEquiv.symm k),
    fun k => Sum.elim s₁ s₂ (finSumFinEquiv.symm k), ?_, fun y => ?_,
    ⟨(oA.sum oB).restrictOpens L.complement, (oA.sum oB).restrictOpens_preserves _, fun y => ?_⟩,
    fun k => ?_, fun k => ?_, eq_univ_of_forall fun z => ?_, fun k => ?_, fun k y t u θ hy => ?_⟩
  · obtain ⟨i | i, rfl⟩ := hr k
    · rw [hT, Equiv.trans_apply, Equiv.symm_apply_apply, Sum.elim_inl, hT₁]
      rfl
    · rw [hT, Equiv.trans_apply, Equiv.symm_apply_apply, Sum.elim_inr, hT₂]
      rfl
  · obtain ⟨i | i, rfl⟩ := hr k
    · rw [hT]
      exact (Manifold.Orientation.preserves_inl_comp_iff oA oB _ (T₁ i)).2 (hTo₁ i)
    · rw [hT]
      exact (Manifold.Orientation.preserves_inr_comp_iff oA oB _ (T₂ i)).2 (hTo₂ i)
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.2 fun y =>
        (hJs y).continuousAt.comp continuous_subtype_val.continuousAt) ?_ fun S hS => ?_
    · rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ h
      · have h1 := (hj₁ ⟨a, (hml a).1 ha⟩).symm.trans (h.trans (hj₁ ⟨b, (hml b).1 hb⟩))
        exact Subtype.ext (congrArg Sum.inl
          (congrArg Subtype.val (he₁.injective (Sum.inl_injective h1))))
      · exact absurd ((hj₁ ⟨a, (hml a).1 ha⟩).symm.trans (h.trans (hj₂ ⟨b, (hmr b).1 hb⟩)))
          Sum.inl_ne_inr
      · exact absurd ((hj₂ ⟨a, (hmr a).1 ha⟩).symm.trans (h.trans (hj₁ ⟨b, (hml b).1 hb⟩)))
          Sum.inr_ne_inl
      · have h1 := (hj₂ ⟨a, (hmr a).1 ha⟩).symm.trans (h.trans (hj₂ ⟨b, (hmr b).1 hb⟩))
        exact Subtype.ext (congrArg Sum.inr
          (congrArg Subtype.val (he₂.injective (Sum.inr_injective h1))))
    · refine isOpen_sum_iff.2 ⟨?_, ?_⟩
      · have h : Sum.inl ⁻¹' ((fun y : L.complement => Sum.elim j₁ j₂ (y : A ⊕ B)) '' S) =
            e₁ '' ((fun y : L₁.complement =>
              (⟨Sum.inl y, (hml y).2 y.2⟩ : L.complement)) ⁻¹' S) := by
          ext q
          constructor
          · rintro ⟨⟨a | b, hy⟩, hS, h⟩
            · exact ⟨⟨a, (hml a).1 hy⟩, hS,
                Sum.inl_injective ((hj₁ ⟨a, (hml a).1 hy⟩).symm.trans h)⟩
            · exact absurd ((hj₂ ⟨b, (hmr b).1 hy⟩).symm.trans h) Sum.inr_ne_inl
          · rintro ⟨y, hS, rfl⟩
            exact ⟨_, hS, hj₁ y⟩
        rw [h]
        exact he₁.isOpenMap _ (hS.preimage
          ((continuous_inl.comp continuous_subtype_val).subtype_mk _))
      · have h : Sum.inr ⁻¹' ((fun y : L.complement => Sum.elim j₁ j₂ (y : A ⊕ B)) '' S) =
            e₂ '' ((fun y : L₂.complement =>
              (⟨Sum.inr y, (hmr y).2 y.2⟩ : L.complement)) ⁻¹' S) := by
          ext q
          constructor
          · rintro ⟨⟨a | b, hy⟩, hS, h⟩
            · exact absurd ((hj₁ ⟨a, (hml a).1 hy⟩).symm.trans h) Sum.inl_ne_inr
            · exact ⟨⟨b, (hmr b).1 hy⟩, hS,
                Sum.inr_injective ((hj₂ ⟨b, (hmr b).1 hy⟩).symm.trans h)⟩
          · rintro ⟨y, hS, rfl⟩
            exact ⟨_, hS, hj₂ y⟩
        rw [h]
        exact he₂.isOpenMap _ (hS.preimage
          ((continuous_inr.comp continuous_subtype_val).subtype_mk _))
  · exact (hJs y).comp y (contMDiff_subtype_val y)
  · exact Manifold.Orientation.PreservesAt.comp (f := Subtype.val) (g := Sum.elim j₁ j₂) (x := y)
      (hJo y) ((oA.sum oB).restrictOpens_preserves L.complement y)
      ((hJs y).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · obtain ⟨i | i, rfl⟩ := hr k
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact hinl.comp (hgs₁ i)
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact hinr.comp (hgs₂ i)
  · obtain ⟨i | i, rfl⟩ := hr k
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact (Manifold.Orientation.preserves_inl_comp_iff oQ oR _ (g₁ i)).2 (hgo₁ i)
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact (Manifold.Orientation.preserves_inr_comp_iff oQ oR _ (g₂ i)).2 (hgo₂ i)
  · rcases z with q | q
    · rcases (hcov₁ ▸ mem_univ q : q ∈ range e₁ ∪ ⋃ i, range (g₁ i)) with ⟨y, rfl⟩ | hq
      · exact Or.inl ⟨⟨Sum.inl y, (hml y).2 y.2⟩, hj₁ y⟩
      · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hq
        exact Or.inr (mem_iUnion.2 ⟨finSumFinEquiv (Sum.inl i), x, by simp⟩)
    · rcases (hcov₂ ▸ mem_univ q : q ∈ range e₂ ∪ ⋃ i, range (g₂ i)) with ⟨y, rfl⟩ | hq
      · exact Or.inl ⟨⟨Sum.inr y, (hmr y).2 y.2⟩, hj₂ y⟩
      · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hq
        exact Or.inr (mem_iUnion.2 ⟨finSumFinEquiv (Sum.inr i), x, by simp⟩)
  · obtain ⟨i | i, rfl⟩ := hr k
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact hdet₁ i
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact hdet₂ i
  · obtain ⟨i | i, rfl⟩ := hr k
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl, hT] at hy ⊢
      obtain ⟨a | b, hm⟩ := y
      · exact (hj₁ ⟨a, (hml a).1 hm⟩).trans (congrArg Sum.inl
          (hglue₁ i ⟨a, (hml a).1 hm⟩ t u θ (Sum.inl_injective hy)))
      · exact absurd hy Sum.inr_ne_inl
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr, hT] at hy ⊢
      obtain ⟨a | b, hm⟩ := y
      · exact absurd hy Sum.inl_ne_inr
      · exact (hj₂ ⟨b, (hmr b).1 hm⟩).trans (congrArg Sum.inr
          (hglue₂ i ⟨b, (hmr b).1 hm⟩ t u θ (Sum.inr_injective hy)))

/-- The neighbourhood of a connected graph clasper that an atlas covers lies on one side of every
open and closed subset of the manifold: on the side of the clasper. -/
theorem GraphClasper.IsSurgeryTube.mem_iff_carrier_subset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {G : GraphClasper o γ} {U : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube U κ) (hc : IsConnected G.carrier)
    {S : Set M} (hS : IsClopen S) {q : M} (hq : q ∈ U) : q ∈ S ↔ G.carrier ⊆ S := by
  obtain ⟨ends, twist, χ, ⟨hsmooth, -, hl, hd, hn, -⟩, hN, -⟩ := h
  rw [hN] at hq
  obtain ⟨c, q₀, hq₀, rfl⟩ := mem_iUnion.1 hq
  have hpre : IsPreconnected (χ c '' chartDomain c) := by
    refine IsPreconnected.image ?_ _ (hsmooth c).continuousOn
    rcases c with l | d | v
    · exact TorusY.isPreconnected_leafDomain
    · exact isPreconnected_diskLeafDomain
    · exact isPreconnected_nodeDomain
  have hr : χ c ((0 : ℝ), (1 : ℂ)) ∈ G.carrier := by
    rcases c with l | d | v
    · refine Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨l, ?_⟩)))
      rw [hl l]
      exact ⟨_, zero_one_mem_stdAnnulus, rfl⟩
    · refine Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d, ?_⟩)))
      rw [hd d]
      exact ⟨_, zero_one_mem_stdDisc, rfl⟩
    · refine Or.inl (Or.inr (mem_iUnion.2 ⟨v, ?_⟩))
      rw [hn v]
      exact ⟨_, zero_one_mem_stdDisc, rfl⟩
  have hr' : χ c ((0 : ℝ), (1 : ℂ)) ∈ χ c '' chartDomain c :=
    ⟨_, zero_one_mem_chartDomain c, rfl⟩
  constructor
  · intro hqS
    have h1 := hpre.subset_isClopen hS ⟨_, ⟨q₀, hq₀, rfl⟩, hqS⟩ hr'
    exact hc.isPreconnected.subset_isClopen hS ⟨_, hr, h1⟩
  · intro hcS
    exact hpre.subset_isClopen hS ⟨_, hr', hcS hr⟩ ⟨q₀, hq₀, rfl⟩

/-- **A surgery on a connected graph clasper leaves one part of a disjoint union as it is**: that
part is an open subset of the result. -/
theorem GraphClasper.IsSurgeryResult.exists_isOpenEmbedding {γ : Set (A ⊕ B)}
    {G : GraphClasper (oA.sum oB) γ} (h : G.IsSurgeryResult oQ) (hc : IsConnected G.carrier) :
    (∃ f : A → Q, Topology.IsOpenEmbedding f) ∨ ∃ f : B → Q, Topology.IsOpenEmbedding f := by
  obtain ⟨U, κ, hκ, c, ε, L, T, hT, -, -, e, -, -, -, he, -⟩ := h
  replace hκ : G.IsSurgeryTube U κ := hκ
  have hS : IsClopen (range (Sum.inl : A → A ⊕ B)) := isClopen_range_inl
  have hL : ∀ i t, L i t ∈ U := fun i t => by
    rw [← T.core, hT]
    exact hκ.apply_mem _ _ (by simp)
  by_cases hcS : G.carrier ⊆ range (Sum.inl : A → A ⊕ B)
  · have hm : ∀ b : B, (Sum.inr b : A ⊕ B) ∈ L.complement := fun b => by
      rw [Knot.Link.mem_complement]
      intro i t hi
      obtain ⟨a, ha⟩ := (hκ.mem_iff_carrier_subset hc hS (hL i t)).2 hcS
      exact Sum.inl_ne_inr (ha.trans hi)
    exact Or.inr ⟨fun b => e ⟨Sum.inr b, hm b⟩, he.comp
      ((Topology.IsOpenEmbedding.of_comp_iff _ L.complement.2.isOpenEmbedding_subtypeVal).1
        Topology.IsOpenEmbedding.inr)⟩
  · have hm : ∀ a : A, (Sum.inl a : A ⊕ B) ∈ L.complement := fun a => by
      rw [Knot.Link.mem_complement]
      intro i t hi
      exact hcS ((hκ.mem_iff_carrier_subset hc hS (hL i t)).1 ⟨a, hi.symm⟩)
    exact Or.inl ⟨fun a => e ⟨Sum.inl a, hm a⟩, he.comp
      ((Topology.IsOpenEmbedding.of_comp_iff _ L.complement.2.isOpenEmbedding_subtypeVal).1
        Topology.IsOpenEmbedding.inl)⟩

/-- **Graph claspers in the two parts of a disjoint union.**  If `Q` and `R` are results of surgery
on allowable graph claspers in `A` and in `B`, then `Q ⊔ R` is a result of surgery on an allowable
graph clasper in `A ⊔ B`, which consists of the two. -/
theorem GraphClasper.exists_isSurgeryResult_sum {G₁ : GraphClasper oA (∅ : Set A)}
    {G₂ : GraphClasper oB (∅ : Set B)} (ha₁ : G₁.IsAllowable) (ha₂ : G₂.IsAllowable)
    (h₁ : G₁.IsSurgeryResult oQ) (h₂ : G₂.IsSurgeryResult oR) :
    ∃ G : GraphClasper (oA.sum oB) (∅ : Set (A ⊕ B)),
      G.carrier = Sum.inl '' G₁.carrier ∪ Sum.inr '' G₂.carrier ∧
        G.numNodes = G₁.numNodes + G₂.numNodes ∧ G.IsAllowable ∧
          G.IsSurgeryResult (oQ.sum oR) := by
  obtain ⟨U₁, κ₁, hκ₁, hs₁⟩ := h₁
  obtain ⟨U₂, κ₂, hκ₂, hs₂⟩ := h₂
  have hint : ∀ x : A ⊕ B, x ∈ (𝓡 3).interior (A ⊕ B) := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact mem_univ x
  let H₁ : GraphClasper (oA.sum oB) (∅ : Set (A ⊕ B)) :=
    G₁.map (oA.sum oB) ∅ Sum.inl ContMDiff.inl Sum.inl_injective
      (Manifold.Orientation.preserves_inl oA oB) (fun _ => hint _) fun _ => Iff.rfl
  let H₂ : GraphClasper (oA.sum oB) (∅ : Set (A ⊕ B)) :=
    G₂.map (oA.sum oB) ∅ Sum.inr ContMDiff.inr Sum.inr_injective
      (Manifold.Orientation.preserves_inr oA oB) (fun _ => hint _) fun _ => Iff.rfl
  have hH₁ : H₁.IsSurgeryTube (Sum.inl '' U₁) fun x => Sum.inl ∘ κ₁ x := hκ₁.map ..
  have hH₂ : H₂.IsSurgeryTube (Sum.inr '' U₂) fun x => Sum.inr ∘ κ₂ x := hκ₂.map ..
  have hd : Disjoint (Sum.inl '' U₁ : Set (A ⊕ B)) (Sum.inr '' U₂) :=
    disjoint_left.2 fun _ ⟨_, _, h⟩ ⟨_, _, h'⟩ => Sum.inl_ne_inr (h.trans h'.symm)
  have hc : (H₁.sum H₂ ⟨_, _, _, _, hH₁, hH₂, hd⟩).carrier =
      Sum.inl '' G₁.carrier ∪ Sum.inr '' G₂.carrier := by
    rw [GraphClasper.carrier_sum, GraphClasper.carrier_map, GraphClasper.carrier_map]
  refine ⟨H₁.sum H₂ ⟨_, _, _, _, hH₁, hH₂, hd⟩, hc, rfl, ⟨?_, fun x hx => ?_⟩, _, _,
    hH₁.sum _ hH₂ hd, (isTubeSurgery_reindex_iff edgeSplit).2 (hs₁.sum hs₂)⟩
  · show G₁.numDiskLeaves + G₂.numDiskLeaves = 0
    rw [ha₁.1, ha₂.1]
  · rw [hc] at hx ⊢
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨i, hi⟩ := ha₁.2 a ha
      refine ⟨Fin.castAdd _ i, (Fin.append_left H₁.node H₂.node i).trans_subset ?_⟩
      exact ((image_mono hi).trans (continuous_inl.continuousOn.image_connectedComponentIn_subset ha)).trans
        (connectedComponentIn_mono _ subset_union_left)
    · obtain ⟨i, hi⟩ := ha₂.2 b hb
      refine ⟨Fin.natAdd _ i, (Fin.append_right H₁.node H₂.node i).trans_subset ?_⟩
      exact ((image_mono hi).trans (continuous_inr.continuousOn.image_connectedComponentIn_subset hb)).trans
        (connectedComponentIn_mono _ subset_union_right)

end Clasper
