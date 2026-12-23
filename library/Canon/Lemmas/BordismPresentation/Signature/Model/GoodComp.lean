/-
Composites of good representatives of 2-morphisms are good.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Faces
import Canon.Lemmas.BordismPresentation.Signature.Model.Good
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningPieces

/-!
# Composites of good representatives

A map on the closed-up 3-manifold of a vertical gluing, a horizontal gluing or a disjoint union
is given by maps on the closed-up 3-manifolds of the two parts which agree where the parts meet.
Hence goodness at an end passes to all three composites.

## Main results

* `exists_map_of_isVerticalGluing`, `exists_map_of_isHorizontalGluing`,
  `exists_map_of_isDisjointUnion`: maps out of the three composites.
* `IsTargetGood.of_isVerticalGluing`, `IsTargetGood.of_isHorizontalGluing`,
  `IsTargetGood.of_isDisjointUnion`, and the same for `IsSourceGood`.
-/

open scoped Manifold ContDiff
open Set Function Topology BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {A B C : Obj}

/-- Two maps of the segment to itself, read through a closed embedding, which start and end at
the two ends and meet in the middle, cover the segment. -/
theorem range_union_range_eq_univ {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {φ : Icc (0 : ℝ) 1 → Z} (hφ : Continuous φ) (hinj : Injective φ)
    {κ₁ κ₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (h₁ : Continuous (φ ∘ κ₁))
    (h₂ : Continuous (φ ∘ κ₂)) (h0 : φ (κ₁ 0) = φ 0) (h01 : φ (κ₁ 1) = φ (κ₂ 0))
    (h1 : φ (κ₂ 1) = φ 1) : range κ₁ ∪ range κ₂ = univ := by
  have he := (hφ.isClosedEmbedding hinj).isInducing
  have hpre : IsPreconnected (range κ₁ ∪ range κ₂) :=
    IsPreconnected.union (κ₁ 1) (mem_range_self 1) ⟨0, (hinj h01).symm⟩
      (isPreconnected_range (he.continuous_iff.2 h₁))
      (isPreconnected_range (he.continuous_iff.2 h₂))
  exact eq_univ_of_forall fun t =>
    hpre.Icc_subset (Or.inl ⟨0, hinj h0⟩) (Or.inr ⟨1, hinj h1⟩) ⟨t.2.1, t.2.2⟩

section Vertical

variable {f g h : Hom A B} {x : TwoHom f g} {y : TwoHom g h} {z : TwoHom f h}

/-- Maps on the closed-up 3-manifolds of two representatives which agree on the bounding
3-manifold between them give a map on the closed-up 3-manifold of their vertical gluing. -/
theorem exists_map_of_isVerticalGluing (hz : x.IsVerticalGluing y z) {T : Type*}
    [TopologicalSpace T] {u : x.closed.carrier → T} {v : y.closed.carrier → T}
    (hu : Continuous u) (hv : Continuous v)
    (huv : ∀ w, u (x.inclTarget w) = v (y.inclSource w)) :
    ∃ w : z.closed.carrier → T, Continuous w ∧
      (∀ a, w (z.inclSource a) = u (x.inclSource a)) ∧
      (∀ a, w (z.inclTarget a) = v (y.inclTarget a)) ∧
      (∀ t p, ∃ s, w (z.inclIn (t, p)) = u (x.inclIn (s, p)) ∨
        w (z.inclIn (t, p)) = v (y.inclIn (s, p))) ∧
      ∀ t p, ∃ s, w (z.inclOut (t, p)) = u (x.inclOut (s, p)) ∨
        w (z.inclOut (t, p)) = v (y.inclOut (s, p)) := by
  obtain ⟨j₁, j₂, i₁, i₂, κ₁, κ₂, -, hi, hS, hT, -, -, hI, hO⟩ := hz
  have cx := (isClosedEmbedding_boundaryIncl x).continuous
  have cy := (isClosedEmbedding_boundaryIncl y).continuous
  have cz := (isClosedEmbedding_boundaryIncl z).continuous
  have e₁ : IsClosedEmbedding fun p => i₁ (x.boundaryIncl p) :=
    (hi.1.1.comp cx).isClosedEmbedding (hi.2.1.1.comp (isClosedEmbedding_boundaryIncl x).injective)
  have e₂ : IsClosedEmbedding fun p => i₂ (y.boundaryIncl p) :=
    (hi.1.2.comp cy).isClosedEmbedding (hi.2.1.2.comp (isClosedEmbedding_boundaryIncl y).injective)
  have hmeet : ∀ w, i₁ (x.boundaryIncl (x.inclTarget w)) = i₂ (y.boundaryIncl (y.inclSource w)) :=
    fun w => (hi.2.2.1.2 _ _).2 ⟨w, rfl, rfl⟩
  obtain ⟨w, hw, hwu, hwv⟩ := exists_continuous_of_images e₁ e₂ cz
    (fun q => exists_boundaryPoint_of_mem_boundary hi (boundaryIncl_mem_boundary z q)) hu hv
    fun p q hpq => by
      obtain ⟨a, ha, hb⟩ := (hi.2.2.1.2 _ _).1 hpq
      obtain rfl : p = x.inclTarget a := (isClosedEmbedding_boundaryIncl x).injective ha
      obtain rfl : q = y.inclSource a := (isClosedEmbedding_boundaryIncl y).injective hb
      exact huv a
  refine ⟨w, hw, fun a => hwu _ _ (hS a), fun a => hwv _ _ (hT a), fun t p => ?_, fun t p => ?_⟩
  · have hc := range_union_range_eq_univ
      (φ := fun t => z.boundaryIncl (z.inclIn (t, p)))
      (cz.comp (z.isRetractiblePiece_inclIn.1.continuous.comp (by fun_prop)))
      (fun a b hab => (Prod.ext_iff.1 (z.isRetractiblePiece_inclIn.1.injective
        ((isClosedEmbedding_boundaryIncl z).injective hab))).1)
      (κ₁ := κ₁) (κ₂ := κ₂)
      ((e₁.continuous.comp (x.isRetractiblePiece_inclIn.1.continuous.comp
        (continuous_id.prodMk continuous_const))).congr fun s => (hI s p).1.symm)
      ((e₂.continuous.comp (y.isRetractiblePiece_inclIn.1.continuous.comp
        (continuous_id.prodMk continuous_const))).congr fun s => (hI s p).2.symm)
      (by simp only [(hI _ p).1, ← x.isClosedUp.faces.1.1 p, ← hS, z.isClosedUp.faces.1.1 p])
      (by simp only [(hI _ p).1, (hI _ p).2, ← x.isClosedUp.faces.2.1.1 p,
        ← y.isClosedUp.faces.1.1 p, hmeet])
      (by simp only [(hI _ p).2, ← y.isClosedUp.faces.2.1.1 p, ← hT, z.isClosedUp.faces.2.1.1 p])
    rcases hc.ge (mem_univ t) with ⟨s, rfl⟩ | ⟨s, rfl⟩
    exacts [⟨s, Or.inl (hwu _ _ (hI s p).1)⟩, ⟨s, Or.inr (hwv _ _ (hI s p).2)⟩]
  · have hc := range_union_range_eq_univ
      (φ := fun t => z.boundaryIncl (z.inclOut (t, p)))
      (cz.comp (z.isRetractiblePiece_inclOut.1.continuous.comp
        (continuous_id.prodMk continuous_const)))
      (fun a b hab => (Prod.ext_iff.1 (z.isRetractiblePiece_inclOut.1.injective
        ((isClosedEmbedding_boundaryIncl z).injective hab))).1)
      (κ₁ := κ₁) (κ₂ := κ₂)
      ((e₁.continuous.comp (x.isRetractiblePiece_inclOut.1.continuous.comp
        (continuous_id.prodMk continuous_const))).congr fun s => (hO s p).1.symm)
      ((e₂.continuous.comp (y.isRetractiblePiece_inclOut.1.continuous.comp
        (continuous_id.prodMk continuous_const))).congr fun s => (hO s p).2.symm)
      (by simp only [(hO _ p).1, ← x.isClosedUp.faces.1.2.2 p, ← hS, z.isClosedUp.faces.1.2.2 p])
      (by simp only [(hO _ p).1, (hO _ p).2, ← x.isClosedUp.faces.2.1.2.2 p,
        ← y.isClosedUp.faces.1.2.2 p, hmeet])
      (by simp only [(hO _ p).2, ← y.isClosedUp.faces.2.1.2.2 p, ← hT,
        z.isClosedUp.faces.2.1.2.2 p])
    rcases hc.ge (mem_univ t) with ⟨s, rfl⟩ | ⟨s, rfl⟩
    exacts [⟨s, Or.inl (hwu _ _ (hO s p).1)⟩, ⟨s, Or.inr (hwv _ _ (hO s p).2)⟩]

/-- A vertical gluing of two representatives good at their targets is good at its target. -/
theorem IsTargetGood.of_isVerticalGluing (hx : IsTargetGood x) (hy : IsTargetGood y)
    (hz : x.IsVerticalGluing y z) : IsTargetGood z := by
  obtain ⟨r, hr, hrT, hrI, hrO⟩ := hx
  obtain ⟨r', hr', hrT', hrI', hrO'⟩ := hy
  obtain ⟨w, hw, -, hT, hI, hO⟩ := exists_map_of_isVerticalGluing hz
    (hr'.comp (y.isRetractiblePiece_inclSource.1.continuous.comp hr)) hr'
    fun a => congrArg (r' ∘ y.inclSource) (hrT a)
  refine ⟨w, hw, fun a => (hT a).trans (hrT' a), fun t p => ?_, fun t p => ?_⟩
  · obtain ⟨s, h₁ | h₂⟩ := hI t p
    · rw [h₁, comp_apply, comp_apply, hrI, y.isClosedUp.faces.1.1 p, hrI']
    · exact h₂.trans (hrI' s p)
  · obtain ⟨s, h₁ | h₂⟩ := hO t p
    · rw [h₁, comp_apply, comp_apply, hrO, y.isClosedUp.faces.1.2.2 p, hrO']
    · exact h₂.trans (hrO' s p)

/-- A vertical gluing of two representatives good at their sources is good at its source. -/
theorem IsSourceGood.of_isVerticalGluing (hx : IsSourceGood x) (hy : IsSourceGood y)
    (hz : x.IsVerticalGluing y z) : IsSourceGood z := by
  obtain ⟨r, hr, hrS, hrI, hrO⟩ := hx
  obtain ⟨r', hr', hrS', hrI', hrO'⟩ := hy
  obtain ⟨w, hw, hS, -, hI, hO⟩ := exists_map_of_isVerticalGluing hz hr
    (hr.comp (x.isRetractiblePiece_inclTarget.1.continuous.comp hr'))
    fun a => (congrArg (r ∘ x.inclTarget) (hrS' a)).symm
  refine ⟨w, hw, fun a => (hS a).trans (hrS a), fun t p => ?_, fun t p => ?_⟩
  · obtain ⟨s, h₁ | h₂⟩ := hI t p
    · exact h₁.trans (hrI s p)
    · rw [h₂, comp_apply, comp_apply, hrI', x.isClosedUp.faces.2.1.1 p, hrI]
  · obtain ⟨s, h₁ | h₂⟩ := hO t p
    · exact h₁.trans (hrO s p)
    · rw [h₂, comp_apply, comp_apply, hrO', x.isClosedUp.faces.2.1.2.2 p, hrO]

end Vertical

section Horizontal

variable {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C} {x : TwoHom f f'} {y : TwoHom g g'}
  {z : TwoHom h h'} {a₁ : f.bordism.carrier → h.bordism.carrier}
  {a₂ : g.bordism.carrier → h.bordism.carrier} {b₁ : f'.bordism.carrier → h'.bordism.carrier}
  {b₂ : g'.bordism.carrier → h'.bordism.carrier} {k₁ : f.bounding.carrier → h.bounding.carrier}
  {k₂ : g.bounding.carrier → h.bounding.carrier} {l₁ : f'.bounding.carrier → h'.bounding.carrier}
  {l₂ : g'.bounding.carrier → h'.bounding.carrier}

/-- Maps on the closed-up 3-manifolds of two representatives which agree on the cylinder between
them give a map on the closed-up 3-manifold of their horizontal gluing. -/
theorem exists_map_of_isHorizontalGluing
    (hz : x.IsHorizontalGluing y z a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂) {T : Type*} [TopologicalSpace T]
    {u : x.closed.carrier → T} {v : y.closed.carrier → T} (hu : Continuous u)
    (hv : Continuous v) (huv : ∀ q, u (x.inclOut q) = v (y.inclIn q)) :
    ∃ w : z.closed.carrier → T, Continuous w ∧
      (∀ p, w (z.inclSource (k₁ p)) = u (x.inclSource p)) ∧
      (∀ p, w (z.inclSource (k₂ p)) = v (y.inclSource p)) ∧
      (∀ p, w (z.inclTarget (l₁ p)) = u (x.inclTarget p)) ∧
      (∀ p, w (z.inclTarget (l₂ p)) = v (y.inclTarget p)) ∧
      (∀ q, w (z.inclIn q) = u (x.inclIn q)) ∧ ∀ q, w (z.inclOut q) = v (y.inclOut q) := by
  obtain ⟨j, j', i, i', -, hi, hS, hS', hT, hT', -, -, hI, hO⟩ := hz
  have e₁ : IsClosedEmbedding fun p => i (x.boundaryIncl p) :=
    (hi.1.1.comp (isClosedEmbedding_boundaryIncl x).continuous).isClosedEmbedding
      (hi.2.1.1.comp (isClosedEmbedding_boundaryIncl x).injective)
  have e₂ : IsClosedEmbedding fun p => i' (y.boundaryIncl p) :=
    (hi.1.2.comp (isClosedEmbedding_boundaryIncl y).continuous).isClosedEmbedding
      (hi.2.1.2.comp (isClosedEmbedding_boundaryIncl y).injective)
  obtain ⟨w, hw, hwu, hwv⟩ := exists_continuous_of_images e₁ e₂
    (isClosedEmbedding_boundaryIncl z).continuous
    (fun q => exists_boundaryPoint_of_mem_boundary hi (boundaryIncl_mem_boundary z q)) hu hv
    fun p q hpq => by
      obtain ⟨a, ha, hb⟩ := (hi.2.2.1.2 _ _).1 hpq
      obtain rfl : p = x.inclOut a := (isClosedEmbedding_boundaryIncl x).injective ha
      obtain rfl : q = y.inclIn a := (isClosedEmbedding_boundaryIncl y).injective hb
      exact huv a
  exact ⟨w, hw, fun p => hwu _ _ (hS p), fun p => hwv _ _ (hS' p), fun p => hwu _ _ (hT p),
    fun p => hwv _ _ (hT' p), fun q => hwu _ _ (hI q), fun q => hwv _ _ (hO q)⟩

/-- A horizontal gluing of two representatives good at their targets is good at its target. -/
theorem IsTargetGood.of_isHorizontalGluing (hx : IsTargetGood x) (hy : IsTargetGood y)
    (hh : Hom.IsGluing f' g' h' b₁ b₂ l₁ l₂)
    (hz : x.IsHorizontalGluing y z a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂) : IsTargetGood z := by
  obtain ⟨r, hr, hrT, hrI, hrO⟩ := hx
  obtain ⟨r', hr', hrT', hrI', hrO'⟩ := hy
  obtain ⟨-, hl, hlI, -, -, hlO⟩ := hh
  obtain ⟨w, hw, -, -, hT, hT', hI, hO⟩ := exists_map_of_isHorizontalGluing hz
    (hl.1.1.comp hr) (hl.1.2.comp hr') fun ⟨t, p⟩ => (congrArg l₁ (hrO t p)).trans
      (((hl.2.2.1.2 _ _).2 ⟨p, rfl, rfl⟩).trans (congrArg l₂ (hrI' t p)).symm)
  refine ⟨w, hw, fun a => ?_, fun t p => ?_, fun t p => ?_⟩
  · rcases hl.2.2.1.1.ge (mem_univ a) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [(hT b).trans (congrArg l₁ (hrT b)), (hT' b).trans (congrArg l₂ (hrT' b))]
  · exact (hI _).trans ((congrArg l₁ (hrI t p)).trans (hlI p).symm)
  · exact (hO _).trans ((congrArg l₂ (hrO' t p)).trans (hlO p).symm)

/-- A horizontal gluing of two representatives good at their sources is good at its source. -/
theorem IsSourceGood.of_isHorizontalGluing (hx : IsSourceGood x) (hy : IsSourceGood y)
    (hh : Hom.IsGluing f g h a₁ a₂ k₁ k₂)
    (hz : x.IsHorizontalGluing y z a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂) : IsSourceGood z := by
  obtain ⟨r, hr, hrS, hrI, hrO⟩ := hx
  obtain ⟨r', hr', hrS', hrI', hrO'⟩ := hy
  obtain ⟨-, hl, hlI, -, -, hlO⟩ := hh
  obtain ⟨w, hw, hS, hS', -, -, hI, hO⟩ := exists_map_of_isHorizontalGluing hz
    (hl.1.1.comp hr) (hl.1.2.comp hr') fun ⟨t, p⟩ => (congrArg k₁ (hrO t p)).trans
      (((hl.2.2.1.2 _ _).2 ⟨p, rfl, rfl⟩).trans (congrArg k₂ (hrI' t p)).symm)
  refine ⟨w, hw, fun a => ?_, fun t p => ?_, fun t p => ?_⟩
  · rcases hl.2.2.1.1.ge (mem_univ a) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [(hS b).trans (congrArg k₁ (hrS b)), (hS' b).trans (congrArg k₂ (hrS' b))]
  · exact (hI _).trans ((congrArg k₁ (hrI t p)).trans (hlI p).symm)
  · exact (hO _).trans ((congrArg k₂ (hrO' t p)).trans (hlO p).symm)

end Horizontal

section Disjoint

variable {A' B' A'' B'' : Obj} {f f' : Hom A B} {g g' : Hom A' B'} {h h' : Hom A'' B''}
  {x : TwoHom f f'} {y : TwoHom g g'} {z : TwoHom h h'}
  {s₁ : A.bounding.carrier → A''.bounding.carrier}
  {s₂ : A'.bounding.carrier → A''.bounding.carrier}
  {t₁ : B.bounding.carrier → B''.bounding.carrier}
  {t₂ : B'.bounding.carrier → B''.bounding.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier} {l₂ : g'.bounding.carrier → h'.bounding.carrier}
  {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
  {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}

/-- Maps on the closed-up 3-manifolds of two representatives give a map on the closed-up
3-manifold of their disjoint union. -/
theorem exists_map_of_isDisjointUnion
    (hz : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) {T : Type*}
    [TopologicalSpace T] {u : x.closed.carrier → T} {v : y.closed.carrier → T}
    (hu : Continuous u) (hv : Continuous v) :
    ∃ w : z.closed.carrier → T, Continuous w ∧
      ((∀ p, w (z.inclSource (k₁ p)) = u (x.inclSource p)) ∧
        ∀ p, w (z.inclSource (k₂ p)) = v (y.inclSource p)) ∧
      ((∀ p, w (z.inclTarget (l₁ p)) = u (x.inclTarget p)) ∧
        ∀ p, w (z.inclTarget (l₂ p)) = v (y.inclTarget p)) ∧
      ((∀ t p, w (z.inclIn (t, s₁ p)) = u (x.inclIn (t, p))) ∧
        ∀ t p, w (z.inclIn (t, s₂ p)) = v (y.inclIn (t, p))) ∧
      (∀ t p, w (z.inclOut (t, t₁ p)) = u (x.inclOut (t, p))) ∧
        ∀ t p, w (z.inclOut (t, t₂ p)) = v (y.inclOut (t, p)) := by
  obtain ⟨-, -, -, -, -, -, -, hi, -, -, hS, hS', hT, hT', hI, hI', hO, hO'⟩ := hz
  obtain ⟨⟨hi₁, hi₂⟩, hc, ⟨hd₁, -⟩, hd₂, -⟩ := hi
  have e₁ : IsClosedEmbedding fun p => i₁ (x.boundaryIncl p) :=
    (hd₁.contMDiff.continuous.comp (isClosedEmbedding_boundaryIncl x).continuous).isClosedEmbedding
      (hi₁.comp (isClosedEmbedding_boundaryIncl x).injective)
  have e₂ : IsClosedEmbedding fun p => i₂ (y.boundaryIncl p) :=
    (hd₂.contMDiff.continuous.comp (isClosedEmbedding_boundaryIncl y).continuous).isClosedEmbedding
      (hi₂.comp (isClosedEmbedding_boundaryIncl y).injective)
  obtain ⟨w, hw, hwu, hwv⟩ := exists_continuous_of_images e₁ e₂
    (isClosedEmbedding_boundaryIncl z).continuous (b := z.boundaryIncl) (fun q => by
      rcases hc.sup_eq_top.ge (mem_univ (z.boundaryIncl q)) with ⟨a, ha⟩ | ⟨a, ha⟩
      · have hb := ((hd₁ a).isBoundaryPoint_iff (by simp)).2
          (ha.symm ▸ boundaryIncl_mem_boundary z q)
        obtain ⟨⟨t, p⟩, ht, rfl⟩ := x.bounding.boundary_eq.le hb
        refine Or.inl ⟨p, ?_⟩
        rw [← ha]
        exact congrArg (fun s => i₁ (x.bounding.collar (s, p)))
          (Manifold.halfLine_ext (ht.trans (by simp)).symm)
      · have hb := ((hd₂ a).isBoundaryPoint_iff (by simp)).2
          (ha.symm ▸ boundaryIncl_mem_boundary z q)
        obtain ⟨⟨t, p⟩, ht, rfl⟩ := y.bounding.boundary_eq.le hb
        refine Or.inr ⟨p, ?_⟩
        rw [← ha]
        exact congrArg (fun s => i₂ (y.bounding.collar (s, p)))
          (Manifold.halfLine_ext (ht.trans (by simp)).symm)) hu hv
    fun p q hpq => (Set.disjoint_left.1 hc.disjoint ⟨_, rfl⟩ ⟨_, hpq.symm⟩).elim
  exact ⟨w, hw, ⟨fun p => hwu _ _ (hS _ p), fun p => hwv _ _ (hS' _ p)⟩,
    ⟨fun p => hwu _ _ (hT _ p), fun p => hwv _ _ (hT' _ p)⟩,
    ⟨fun t p => hwu _ _ (hI _ t p), fun t p => hwv _ _ (hI' _ t p)⟩,
    fun t p => hwu _ _ (hO _ t p), fun t p => hwv _ _ (hO' _ t p)⟩

/-- A disjoint union of two representatives good at their targets is good at its target. -/
theorem IsTargetGood.of_isDisjointUnion (hx : IsTargetGood x) (hy : IsTargetGood y)
    (hz : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) : IsTargetGood z := by
  obtain ⟨r, hr, hrT, hrI, hrO⟩ := hx
  obtain ⟨r', hr', hrT', hrI', hrO'⟩ := hy
  obtain ⟨m₁, m₂, ⟨⟨hs, ht⟩, -, hl, -, -, hlI, hlI', hlO, hlO', -⟩, -⟩ := hz.2.1
  obtain ⟨w, hw, -, ⟨hT, hT'⟩, ⟨hI, hI'⟩, hO, hO'⟩ := exists_map_of_isDisjointUnion hz
    (hl.2.2.1.1.contMDiff.continuous.comp hr) (hl.2.2.2.1.contMDiff.continuous.comp hr')
  refine ⟨w, hw, fun a => ?_, fun t p => ?_, fun t p => ?_⟩
  · rcases hl.2.1.sup_eq_top.ge (mem_univ a) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [(hT b).trans (congrArg l₁ (hrT b)), (hT' b).trans (congrArg l₂ (hrT' b))]
  · rcases hs.2.1.sup_eq_top.ge (mem_univ p) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [(hI t b).trans ((congrArg l₁ (hrI t b)).trans (hlI _ b).symm),
      (hI' t b).trans ((congrArg l₂ (hrI' t b)).trans (hlI' _ b).symm)]
  · rcases ht.2.1.sup_eq_top.ge (mem_univ p) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [(hO t b).trans ((congrArg l₁ (hrO t b)).trans (hlO _ b).symm),
      (hO' t b).trans ((congrArg l₂ (hrO' t b)).trans (hlO' _ b).symm)]

/-- A disjoint union of two representatives good at their sources is good at its source. -/
theorem IsSourceGood.of_isDisjointUnion (hx : IsSourceGood x) (hy : IsSourceGood y)
    (hz : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) : IsSourceGood z := by
  obtain ⟨r, hr, hrS, hrI, hrO⟩ := hx
  obtain ⟨r', hr', hrS', hrI', hrO'⟩ := hy
  obtain ⟨m₁, m₂, ⟨⟨hs, ht⟩, -, hl, -, -, hlI, hlI', hlO, hlO', -⟩, -⟩ := hz.1
  obtain ⟨w, hw, ⟨hS, hS'⟩, -, ⟨hI, hI'⟩, hO, hO'⟩ := exists_map_of_isDisjointUnion hz
    (hl.2.2.1.1.contMDiff.continuous.comp hr) (hl.2.2.2.1.contMDiff.continuous.comp hr')
  refine ⟨w, hw, fun a => ?_, fun t p => ?_, fun t p => ?_⟩
  · rcases hl.2.1.sup_eq_top.ge (mem_univ a) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [(hS b).trans (congrArg k₁ (hrS b)), (hS' b).trans (congrArg k₂ (hrS' b))]
  · rcases hs.2.1.sup_eq_top.ge (mem_univ p) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [(hI t b).trans ((congrArg k₁ (hrI t b)).trans (hlI _ b).symm),
      (hI' t b).trans ((congrArg k₂ (hrI' t b)).trans (hlI' _ b).symm)]
  · rcases ht.2.1.sup_eq_top.ge (mem_univ p) with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [(hO t b).trans ((congrArg k₁ (hrO t b)).trans (hlO _ b).symm),
      (hO' t b).trans ((congrArg k₂ (hrO' t b)).trans (hlO' _ b).symm)]

end Disjoint

end BordismPresentation.Signature
