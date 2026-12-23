/-
A short pair inserted into an axis of a placed diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Lower
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert.Upper

/-!
# A short pair inserted into an axis

A placed diagram leads, by a free stabilisation and moves, to a diagram placed for an isotopic link
whose axes are those of the first with one upper, or one lower, axis cut at a given segment: this
segment is the axis of the new pair on the other side.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_insert_lower`: a segment of an upper axis
  becomes a lower axis.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_insert_upper`: a segment of a lower axis
  becomes an upper axis.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {comp : Fin k → Fin r} {L : Knot.Link (𝓡 3) M.carrier r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- Axes on the surface of the first diagram, off the sets which the circles miss there, give axes
of the diagram read on it. -/
private theorem IsReadAs.exists_axes {c : Fin r} {W Z : Fin (k + 1) → P.D.Surface}
    {A B : Set P.D.Surface} {Q : LinkPointed (k + 1)} {L' : Knot.Link (𝓡 3) M.carrier r}
    {g : Q.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface}
    (h : P.IsReadAs comp L U e c W Z A B Q L' g) {π : Equiv.Perm (Fin (k + 1))}
    {ξ η : Fin (k + 1) → ℂ → P.D.Surface} (hξ : IsAxes Z W ∅ ξ) (hη : IsAxes W (Z ∘ π) ∅ η)
    (hξA : axisSet ξ ⊆ A) (hηB : axisSet η ⊆ B) :
    IsAxes Q.z Q.w (⋃ i, range (Q.D.lower i)) (fun i => g.symm ∘ ξ i) ∧
      IsAxes Q.w (Q.z ∘ π) (⋃ i, range (Q.D.upper i)) (fun i => g.symm ∘ η i) := by
  have hdet := BP.det_mfderiv_symm_pos g h.det_pos
  have hw : g.symm ∘ W = Q.w := funext fun i => by simp [← h.w_eq i]
  have hz : g.symm ∘ Z = Q.z := funext fun i => by simp [← h.z_eq i]
  have hback : ∀ {x}, g (g.symm x) = x := g.apply_symm_apply _
  constructor
  · have h1 := hξ.map g.symm fun x _ => hdet x
    rw [hw, hz] at h1
    refine { h1 with avoids := fun i => disjoint_left.2 ?_ }
    rintro _ ⟨z, hz', rfl⟩ hm
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    refine h.lower_off l u ?_
    rw [hu, comp_apply, hback]
    exact hξA (mem_iUnion.2 ⟨i, z, hz', rfl⟩)
  · have h1 := hη.map g.symm fun x _ => hdet x
    rw [hw, ← comp_assoc, hz] at h1
    refine { h1 with avoids := fun i => disjoint_left.2 ?_ }
    rintro _ ⟨z, hz', rfl⟩ hm
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    refine h.upper_off l u ?_
    rw [hu, comp_apply, hback]
    exact hηB (mem_iUnion.2 ⟨i, z, hz', rfl⟩)

/-- An axis pulled to the diagram read on the first surface has the same image in the manifold. -/
private theorem image_pullback {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] (g : S' ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (f : S → M.carrier) (ξ : ℂ → S) :
    (f ∘ g) '' ((g.symm ∘ ξ) '' axisSeg) = f '' (ξ '' axisSeg) := by
  simp [image_image]

/-- The pieces into which the axis `j` is cut are axes off each other and off the other axes. -/
private theorem exists_pieces {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {x y : Fin k → S} {A : Set S} {η : Fin k → ℂ → S} (hη : IsAxes x y A η) (j : Fin k) {s t : ℝ}
    (hs : -1 < s) (hst : s < t) (ht : t < 1) :
    ∃ ζ₁ ζ₂ : ℂ → S, ζ₁ '' axisSeg = axisImage (η j) (-1) s ∧
      ζ₂ '' axisSeg = axisImage (η j) t 1 ∧
      IsAxes (Fin.snoc x (η j t)) (Fin.snoc (update y j (η j s)) (y j)) ∅
        (Fin.snoc (update η j ζ₁) ζ₂) ∧
      IsAxes (Fin.snoc (update x j (η j t)) (x j)) (Fin.snoc y (η j s)) ∅
        (Fin.snoc (update η j ζ₂) ζ₁) := by
  obtain ⟨O, hγ, hseg⟩ := hη.isDisc j
  have hI : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 → ∀ z ∈ Icc a b, (z : ℂ) ∈ O := fun ha hb z hz =>
    hseg ⟨z, ⟨ha.trans hz.1, hz.2.trans hb⟩, rfl⟩
  obtain ⟨ζ₁, O₁, hζ₁, hO₁, hl₁, hr₁, hI₁⟩ :=
    exists_subAxis hγ hs (hI le_rfl (hst.trans ht).le)
  obtain ⟨ζ₂, O₂, hζ₂, hO₂, hl₂, hr₂, hI₂⟩ :=
    exists_subAxis hγ ht (hI (hs.trans hst).le le_rfl)
  rw [show ((-1 : ℝ) : ℂ) = -1 by simp, hη.left j] at hl₁
  rw [Complex.ofReal_one, hη.right j] at hr₂
  have hsub : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 → axisImage (η j) a b ⊆ η j '' axisSeg :=
    fun ha hb => axisImage_mono _ ha hb
  have hd₁ : ∀ i, i ≠ j → Disjoint (η i '' axisSeg) (ζ₁ '' axisSeg) := fun i hi =>
    (hη.disjoint hi).mono_right (hI₁.le.trans (hsub le_rfl (hst.trans ht).le))
  have hd₂ : ∀ i, i ≠ j → Disjoint (η i '' axisSeg) (ζ₂ '' axisSeg) := fun i hi =>
    (hη.disjoint hi).mono_right (hI₂.le.trans (hsub (hs.trans hst).le le_rfl))
  have h12 : Disjoint (ζ₁ '' axisSeg) (ζ₂ '' axisSeg) := by
    rw [hI₁, hI₂]
    exact disjoint_axisImage hγ.injOn (hI le_rfl (hst.trans ht).le) (hI (hs.trans hst).le le_rfl)
      hst
  have h0 := hη.mono (empty_subset A)
  refine ⟨ζ₁, ζ₂, hI₁, hI₂, ?_, ?_⟩
  · have h1 := h0.update hζ₁ hO₁ hl₁ hr₁ hd₁ (disjoint_empty _)
    rw [update_eq_self] at h1
    refine h1.snoc hζ₂ hO₂ hl₂ hr₂ (fun i => ?_) (disjoint_empty _)
    rcases eq_or_ne i j with rfl | hi
    · simpa using h12
    · simpa [hi] using hd₂ i hi
  · have h1 := h0.update hζ₂ hO₂ hl₂ hr₂ hd₂ (disjoint_empty _)
    rw [update_eq_self] at h1
    refine h1.snoc hζ₁ hO₁ hl₁ hr₁ (fun i => ?_) (disjoint_empty _)
    rcases eq_or_ne i j with rfl | hi
    · simpa using h12.symm
    · simpa [hi] using hd₁ i hi

/-- The axes with one cut cover the split axis set. -/
private theorem axisSet_snoc_update_subset {S : Type*} {η : Fin k → ℂ → S} {j : Fin k}
    {ζ ζ' : ℂ → S} {T : Set S} (hT : ∀ i, i ≠ j → η i '' axisSeg ⊆ T) (hζ : ζ '' axisSeg ⊆ T)
    (hζ' : ζ' '' axisSeg ⊆ T) : axisSet (Fin.snoc (update η j ζ) ζ' : Fin (k + 1) → ℂ → S) ⊆ T := by
  refine axisSet_snoc _ _ ▸ union_subset (iUnion_subset fun i => ?_) hζ'
  rcases eq_or_ne i j with rfl | hi
  · simpa using hζ
  · simpa [hi] using hT i hi

/-- **A short lower axis in an upper axis.**  When the lower axes miss a segment of an upper axis
and a germ of it at its end, the diagram leads to one placed for an isotopic link with this segment
as the lower axis of a new pair and the axis cut there. -/
theorem IsPlacedFor.exists_insert_lower (h : P.IsPlacedFor L comp U e)
    {π : Equiv.Perm (Fin k)} {ξ η : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η)
    (j : Fin k) {s t : ℝ} (hs : -1 < s) (hst : s < t) (ht : t < 1)
    (hoff : ∀ i, Disjoint (η j '' (((↑) : ℝ → ℂ) '' Icc s t)) (ξ i '' axisSeg))
    {d : ℝ} (hd : d < 1)
    (hend : ∀ i, Disjoint (η j '' (((↑) : ℝ → ℂ) '' Ioo d 1)) (ξ i '' axisSeg)) :
    ∃ (Q : LinkPointed (k + 1)) (L' : Knot.Link (𝓡 3) M.carrier r)
      (e' : Q.D.Surface → M.carrier) (π' : Equiv.Perm (Fin (k + 1)))
      (ξ' η' : Fin (k + 1) → ℂ → Q.D.Surface),
      LeadsTo ⟨k, P, comp⟩ ⟨k + 1, Q, Fin.snoc comp (comp (π j))⟩ ∧ L.IsotopicB L' ∧
      Q.IsPlacedFor L' (Fin.snoc comp (comp (π j))) U e' ∧
      IsAxes Q.z Q.w (⋃ i, range (Q.D.lower i)) ξ' ∧
      IsAxes Q.w (Q.z ∘ π') (⋃ i, range (Q.D.upper i)) η' ∧
      (∀ i, e' (Q.w i.castSucc) = e (P.w i)) ∧ e' (Q.w (Fin.last k)) = e (η j t) ∧
      (∀ i, e' (Q.z i.castSucc) = e (P.z i)) ∧ e' (Q.z (Fin.last k)) = e (η j s) ∧
      (∀ i, π' i.castSucc = if i = j then Fin.last k else (π i).castSucc) ∧
      π' (Fin.last k) = (π j).castSucc ∧
      (∀ i, e' '' (ξ' i.castSucc '' axisSeg) = e '' (ξ i '' axisSeg)) ∧
      e' '' (ξ' (Fin.last k) '' axisSeg) = e '' (η j '' (((↑) : ℝ → ℂ) '' Icc s t)) ∧
      (∀ i, i ≠ j → e' '' (η' i.castSucc '' axisSeg) = e '' (η i '' axisSeg)) ∧
      e' '' (η' j.castSucc '' axisSeg) = e '' (η j '' (((↑) : ℝ → ℂ) '' Icc (-1) s)) ∧
      e' '' (η' (Fin.last k) '' axisSeg) = e '' (η j '' (((↑) : ℝ → ℂ) '' Icc t 1)) := by
  obtain ⟨Q, L', g, hR⟩ := h.canReach_lower hξ hη j hs hst ht hoff hd hend
  obtain ⟨O, hγ, hseg⟩ := hη.isDisc j
  obtain ⟨ζ, Oζ, hζ, hζO, hζl, hζr, hζI⟩ := exists_subAxis hγ hst fun z hz =>
    hseg ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
  obtain ⟨ζ₁, ζ₂, hI₁, hI₂, hpieces, -⟩ := exists_pieces hη j hs hst ht
  rw [comp_apply, ← snoc_comp_splitPerm] at hpieces
  have hlow : IsAxes (Fin.snoc P.z (η j s)) (Fin.snoc P.w (η j t)) ∅ (Fin.snoc ξ ζ) :=
    (hξ.mono (empty_subset _)).snoc hζ hζO hζl hζr
      (fun i => hζI ▸ (hoff i).symm) (disjoint_empty _)
  obtain ⟨hξ', hη'⟩ := hR.exists_axes hlow hpieces (by rw [axisSet_snoc, hζI])
    (axisSet_snoc_update_subset
      (fun i hi x hx => Or.inl (Or.inl (mem_iUnion₂.2 ⟨i, hi, hx⟩)))
      (hI₁ ▸ fun x hx => Or.inl (Or.inr hx)) (hI₂ ▸ fun x hx => Or.inr hx))
  refine ⟨Q, L', e ∘ g, splitPerm π (π j), _, _, hR.leadsTo, hR.isotopicB, hR.placed, hξ', hη',
    fun i => by simp [hR.w_eq], by simp [hR.w_eq], fun i => by simp [hR.z_eq], by simp [hR.z_eq],
    fun i => ?_, splitPerm_last _ _, fun i => ?_, ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [splitPerm_castSucc]
    exact if_congr π.injective.eq_iff rfl rfl
  · rw [image_pullback, Fin.snoc_castSucc]
  · rw [image_pullback, Fin.snoc_last, hζI, axisImage]
  · rw [image_pullback, Fin.snoc_castSucc, update_of_ne hi]
  · rw [image_pullback, Fin.snoc_castSucc, update_self, hI₁, axisImage]
  · rw [image_pullback, Fin.snoc_last, hI₂, axisImage]

/-- **A short upper axis in a lower axis.**  When the upper axes miss a segment of a lower axis and
a germ of it at its start, the diagram leads to one placed for an isotopic link with this segment
as the upper axis of a new pair and the axis cut there. -/
theorem IsPlacedFor.exists_insert_upper (h : P.IsPlacedFor L comp U e)
    {π : Equiv.Perm (Fin k)} {ξ η : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η)
    (j : Fin k) {s t : ℝ} (hs : -1 < s) (hst : s < t) (ht : t < 1)
    (hoff : ∀ i, Disjoint (ξ j '' (((↑) : ℝ → ℂ) '' Icc s t)) (η i '' axisSeg))
    {d : ℝ} (hd : -1 < d)
    (hend : ∀ i, Disjoint (ξ j '' (((↑) : ℝ → ℂ) '' Ioo (-1) d)) (η i '' axisSeg)) :
    ∃ (Q : LinkPointed (k + 1)) (L' : Knot.Link (𝓡 3) M.carrier r)
      (e' : Q.D.Surface → M.carrier) (π' : Equiv.Perm (Fin (k + 1)))
      (ξ' η' : Fin (k + 1) → ℂ → Q.D.Surface),
      LeadsTo ⟨k, P, comp⟩ ⟨k + 1, Q, Fin.snoc comp (comp j)⟩ ∧ L.IsotopicB L' ∧
      Q.IsPlacedFor L' (Fin.snoc comp (comp j)) U e' ∧
      IsAxes Q.z Q.w (⋃ i, range (Q.D.lower i)) ξ' ∧
      IsAxes Q.w (Q.z ∘ π') (⋃ i, range (Q.D.upper i)) η' ∧
      (∀ i, e' (Q.w i.castSucc) = e (P.w i)) ∧ e' (Q.w (Fin.last k)) = e (ξ j s) ∧
      (∀ i, i ≠ j → e' (Q.z i.castSucc) = e (P.z i)) ∧ e' (Q.z j.castSucc) = e (ξ j t) ∧
      e' (Q.z (Fin.last k)) = e (P.z j) ∧
      (∀ i, π' i.castSucc = if π i = j then Fin.last k else (π i).castSucc) ∧
      π' (Fin.last k) = j.castSucc ∧
      (∀ i, e' '' (η' i.castSucc '' axisSeg) = e '' (η i '' axisSeg)) ∧
      e' '' (η' (Fin.last k) '' axisSeg) = e '' (ξ j '' (((↑) : ℝ → ℂ) '' Icc s t)) ∧
      (∀ i, i ≠ j → e' '' (ξ' i.castSucc '' axisSeg) = e '' (ξ i '' axisSeg)) ∧
      e' '' (ξ' j.castSucc '' axisSeg) = e '' (ξ j '' (((↑) : ℝ → ℂ) '' Icc t 1)) ∧
      e' '' (ξ' (Fin.last k) '' axisSeg) = e '' (ξ j '' (((↑) : ℝ → ℂ) '' Icc (-1) s)) := by
  obtain ⟨Q, L', g, hR⟩ := h.canReach_upper hξ hη j hs hst ht hoff hd hend
  obtain ⟨O, hγ, hseg⟩ := hξ.isDisc j
  obtain ⟨ζ, Oζ, hζ, hζO, hζl, hζr, hζI⟩ := exists_subAxis hγ hst fun z hz =>
    hseg ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
  obtain ⟨ζ₁, ζ₂, hI₁, hI₂, -, hpieces⟩ := exists_pieces hξ j hs hst ht
  have hup : IsAxes (Fin.snoc P.w (ξ j s))
      ((Fin.snoc (update P.z j (ξ j t)) (P.z j) : Fin (k + 1) → P.D.Surface) ∘ splitPerm π j) ∅
      (Fin.snoc η ζ) := by
    rw [snoc_update_comp_splitPerm]
    exact (hη.mono (empty_subset _)).snoc hζ hζO hζl hζr
      (fun i => hζI ▸ (hoff i).symm) (disjoint_empty _)
  obtain ⟨hξ', hη'⟩ := hR.exists_axes hpieces hup
    (axisSet_snoc_update_subset
      (fun i hi x hx => Or.inl (Or.inl (mem_iUnion₂.2 ⟨i, hi, hx⟩)))
      (hI₂ ▸ fun x hx => Or.inr hx) (hI₁ ▸ fun x hx => Or.inl (Or.inr hx)))
    (by rw [axisSet_snoc, hζI])
  refine ⟨Q, L', e ∘ g, splitPerm π j, _, _, hR.leadsTo, hR.isotopicB, hR.placed, hξ', hη',
    fun i => by simp [hR.w_eq], by simp [hR.w_eq], fun i hi => by simp [hR.z_eq, hi],
    by simp [hR.z_eq], by simp [hR.z_eq], splitPerm_castSucc π j, splitPerm_last _ _,
    fun i => ?_, ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [image_pullback, Fin.snoc_castSucc]
  · rw [image_pullback, Fin.snoc_last, hζI, axisImage]
  · rw [image_pullback, Fin.snoc_castSucc, update_of_ne hi]
  · rw [image_pullback, Fin.snoc_castSucc, update_self, hI₂, axisImage]
  · rw [image_pullback, Fin.snoc_last, hI₁, axisImage]

end FloerAnalysis.Link.LinkPointed

end
