/-
Inserting a short pair on a drawn axis.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend.States
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceIdentification
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareRegion

/-!
# Insertions in drawn axes

An arc inside the axes of one side which misses those of the other side becomes an axis of the
other side, and is cut out of the axes of its own side.  The drawing stays such that the two sides
meet nowhere near the marks, apart from them.

This is bookkeeping of the proof that axes are moved off a bend.

## Main definitions

* `FloerAnalysis.Link.IsSeparated`: the two sides do not accumulate at a mark.

## Main results

* `FloerAnalysis.Link.IsDrawn.exists_insert_lower`,
  `FloerAnalysis.Link.IsDrawn.exists_insert_upper`: the two insertions.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

section sets

variable {S : Type*} {k : ℕ}

/-- The two sides do not meet near a mark, apart from the mark. -/
def IsSeparated [TopologicalSpace S] (x y : Fin k → S) (ξ η : Fin k → ℂ → S) : Prop :=
  ∀ p ∈ range x ∪ range y, ∀ᶠ q in 𝓝[≠] p, q ∉ axisSet ξ ∩ axisSet η

/-- A new axis is added to the union. -/
private theorem axisSet_add {ξ : Fin k → ℂ → S} {ξ' : Fin (k + 1) → ℂ → S} {J : Set S}
    (hold : ∀ i, ξ' i.castSucc '' axisSeg = ξ i '' axisSeg)
    (hlast : ξ' (Fin.last k) '' axisSeg = J) : axisSet ξ' = axisSet ξ ∪ J := by
  ext p
  simp only [axisSet, mem_union, mem_iUnion, Fin.exists_fin_succ', hold, hlast]

/-- Cutting the inside of a subarc out of one of disjoint arcs leaves its two ends. -/
private theorem axisSet_cut {η : Fin k → ℂ → S} {η' : Fin (k + 1) → ℂ → S} {j : Fin k} {s t : ℝ}
    (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hinj : InjOn (fun u : ℝ => η j u) (Icc (-1) 1))
    (hdis : ∀ i ≠ j, Disjoint (η i '' axisSeg) (η j '' axisSeg))
    (hold : ∀ i ≠ j, η' i.castSucc '' axisSeg = η i '' axisSeg)
    (hnew : η' j.castSucc '' axisSeg ∪ η' (Fin.last k) '' axisSeg =
      η j '' (((↑) : ℝ → ℂ) '' Icc (-1) s) ∪ η j '' (((↑) : ℝ → ℂ) '' Icc t 1)) :
    axisSet η' = axisSet η \ η j '' (((↑) : ℝ → ℂ) '' Icc s t) ∪ {η j s, η j t} := by
  simp only [image_image, axisSeg] at *
  ext p
  simp only [axisSet, mem_union, Set.mem_sdiff, mem_iUnion, Fin.exists_fin_succ', mem_insert_iff,
    mem_singleton_iff, axisSeg, image_image]
  constructor
  · intro hp
    have hcase : (∃ i, i ≠ j ∧ p ∈ (fun u : ℝ => η i u) '' Icc (-1) 1) ∨
        p ∈ (fun u : ℝ => η j u) '' Icc (-1) s ∪ (fun u : ℝ => η j u) '' Icc t 1 := by
      rcases hp with ⟨i, hi⟩ | hl
      · rcases eq_or_ne i j with rfl | hij
        · exact .inr (hnew.le (.inl hi))
        · exact .inl ⟨i, hij, hold i hij ▸ hi⟩
      · exact .inr (hnew.le (.inr hl))
    rcases hcase with ⟨i, hij, hi⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact .inl ⟨⟨i, hi⟩, fun hj => disjoint_left.1 (hdis i hij) hi
        (image_mono (Icc_subset_Icc hs ht) hj)⟩
    · rcases hu.2.eq_or_lt with rfl | hlt
      · exact .inr (.inl rfl)
      refine .inl ⟨⟨j, u, ⟨hu.1, hu.2.trans (hst.trans ht)⟩, rfl⟩, ?_⟩
      rintro ⟨v, hv, hvu⟩
      have := hinj ⟨hs.trans hv.1, hv.2.trans ht⟩ ⟨hu.1, hu.2.trans (hst.trans ht)⟩ hvu
      linarith [hv.1]
    · rcases hu.1.eq_or_lt with rfl | hlt
      · exact .inr (.inr rfl)
      refine .inl ⟨⟨j, u, ⟨hs.trans (hst.trans hu.1), hu.2⟩, rfl⟩, ?_⟩
      rintro ⟨v, hv, hvu⟩
      have := hinj ⟨hs.trans hv.1, hv.2.trans ht⟩ ⟨hs.trans (hst.trans hu.1), hu.2⟩ hvu
      linarith [hv.2]
  · have hmem : p ∈ η' j.castSucc ∘ Complex.ofReal '' Icc (-1) 1 ∪
        η' (Fin.last k) ∘ Complex.ofReal '' Icc (-1) 1 →
        (∃ i : Fin k, p ∈ (fun u : ℝ => η' i.castSucc u) '' Icc (-1) 1) ∨
          p ∈ (fun u : ℝ => η' (Fin.last k) u) '' Icc (-1) 1 :=
      fun h => h.elim (fun h => .inl ⟨j, h⟩) .inr
    rintro (⟨⟨i, hi⟩, hnot⟩ | rfl | rfl)
    · rcases eq_or_ne i j with rfl | hij
      · obtain ⟨u, hu, rfl⟩ := hi
        refine hmem (hnew.ge ?_)
        rcases lt_or_ge u s with h | h
        · exact .inl ⟨u, ⟨hu.1, h.le⟩, rfl⟩
        rcases lt_or_ge t u with h' | h'
        · exact .inr ⟨u, ⟨h'.le, hu.2⟩, rfl⟩
        exact absurd ⟨u, ⟨h, h'⟩, rfl⟩ hnot
      · exact .inl ⟨i, (hold i hij).ge hi⟩
    · exact hmem (hnew.ge (.inl ⟨s, right_mem_Icc.2 hs, rfl⟩))
    · exact hmem (hnew.ge (.inr ⟨t, left_mem_Icc.2 ht, rfl⟩))

variable [TopologicalSpace S] [T2Space S]

/-- Moving a closed arc from one side to the other keeps the sides separated. -/
private theorem isSeparated_insert {x y : Fin k → S} {ξ η : Fin k → ℂ → S}
    {x' y' : Fin (k + 1) → S} {ξ' η' : Fin (k + 1) → ℂ → S} {a b : S}
    (h : IsSeparated x y ξ η) (hcl : IsClosed (axisSet ξ ∩ axisSet η))
    (ha : a ∉ axisSet ξ ∩ axisSet η) (hb : b ∉ axisSet ξ ∩ axisSet η)
    (hm : range x' ∪ range y' = range x ∪ range y ∪ {a, b})
    (hsub : axisSet ξ' ∩ axisSet η' ⊆ axisSet ξ ∩ axisSet η ∪ {a, b}) :
    IsSeparated x' y' ξ' η' := by
  intro p hp
  have h1 : ∀ᶠ q in 𝓝[≠] p, q ∉ axisSet ξ ∩ axisSet η := by
    rcases hm.le hp with hp | rfl | rfl
    · exact h p hp
    · exact nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds ha)
    · exact nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hb)
  have h2 : ∀ᶠ q in 𝓝[≠] p, q ∉ ({a, b} : Set S) := by
    filter_upwards [nhdsWithin_le_nhds ((((finite_singleton b).insert a).sdiff
      (t := {p})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin]
      with q hq hqp hqm using hq ⟨hqm, hqp⟩
  filter_upwards [h1, h2] with q hq1 hq2 hq using (hsub hq).elim hq1 hq2

/-- A disc arc among disjoint axes, off their ends, is a subinterval of one of them, strictly
inside. -/
private theorem exists_param [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {x y : Fin k → S}
    {ξ : Fin k → ℂ → S} (h : IsAxes x y ∅ ξ) {ψ : ℂ → S} {O : Set ℂ} (hψ : BP.IsDisc ψ O)
    (hO : axisSeg ⊆ O) (hsub : ψ '' axisSeg ⊆ axisSet ξ)
    (hend : ∀ i, x i ∉ ψ '' axisSeg ∧ y i ∉ ψ '' axisSeg) :
    ∃ j s t, -1 < s ∧ s < t ∧ t < 1 ∧ ξ j '' (((↑) : ℝ → ℂ) '' Icc s t) = ψ '' axisSeg ∧
      ({ξ j s, ξ j t} : Set S) = {ψ (-1), ψ 1} := by
  obtain ⟨j, hj⟩ := exists_subset_axis_of_isPreconnected h
    ((isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image ψ
      (hψ.contMDiffOn.continuousOn.mono hO))
    ⟨ψ (-1), mem_image_of_mem ψ ⟨-1, by norm_num, by simp⟩⟩ hsub
  obtain ⟨s, t, hs, hst, ht, himg, hends⟩ := exists_Icc_of_arc (h.arc j).1 (h.arc j).2
    (g := fun u : ℝ => ψ u)
    (hψ.contMDiffOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun u hu => hO ⟨u, hu, rfl⟩)
    (fun u hu v hv e => Complex.ofReal_injective (hψ.injOn (hO ⟨u, hu, rfl⟩) (hO ⟨v, hv, rfl⟩) e))
    (by simpa only [axisSeg, image_image] using hj)
  have himg' : ξ j '' (((↑) : ℝ → ℂ) '' Icc s t) = ψ '' axisSeg := by
    simpa only [axisSeg, image_image] using himg
  refine ⟨j, s, t, hs.lt_of_ne fun e => (hend j).1 ?_, hst, ht.lt_of_ne fun e => (hend j).2 ?_,
    himg', by simpa using hends⟩
  · rw [← himg', ← h.left j]
    exact mem_image_of_mem _ ⟨-1, ⟨e.ge, by linarith⟩, by simp⟩
  · rw [← himg', ← h.right j]
    exact mem_image_of_mem _ ⟨1, ⟨by linarith, e.ge⟩, by simp⟩

end sets

variable {M : Canon.ClosedOrientedManifold 3} {r : ℕ} {S : Type} [TopologicalSpace S]
  [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {X : OnComponents r}
  {L₀ : Knot.Link (𝓡 3) M.carrier r} {U : Set M.carrier} {e₀ : S → M.carrier} {k : ℕ}
  {π : Equiv.Perm (Fin k)} {x y : Fin k → S} {ξ η : Fin k → ℂ → S} {ψ : ℂ → S} {O : Set ℂ}

/-- The pairs of the image of a function on `Fin (k + 1)`. -/
private theorem range_eq_snoc {T : Type*} (f : Fin (k + 1) → T) :
    range f = range (f ∘ Fin.castSucc) ∪ {f (Fin.last k)} := by
  ext p
  simp [Fin.exists_fin_succ', eq_comm, or_comm]

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The drawing is carried to any later diagram placed at the same side. -/
private theorem exists_redraw {k₁ k₂ : ℕ} {Q : LinkPointed k₁} {Q' : LinkPointed k₂}
    {L L' : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k₁ → Fin r} {comp' : Fin k₂ → Fin r}
    {e : Q.D.Surface → M.carrier} {e' : Q'.D.Surface → M.carrier}
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.D.Surface) (hφ : IsOrientationPreservingOn φ univ)
    (hφe : ∀ p, e (φ p) = e₀ p) (hpl : Q.IsPlacedFor L comp U e)
    (hpl' : Q'.IsPlacedFor L' comp' U e') :
    ∃ F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q'.D.Surface,
      IsOrientationPreservingOn F univ ∧ (∀ p, e' (F p) = e₀ p) ∧
      (∀ {a : Q'.D.Surface} {b : S}, e' a = e (φ b) → F.symm a = b) ∧
      ∀ {c : ℂ → Q'.D.Surface} {A : Set S},
        e' '' (c '' axisSeg) = e '' (φ '' A) → (F.symm ∘ c) '' axisSeg = A := by
  obtain ⟨g, hg, hge⟩ :=
    exists_identification_of_isSide hpl.isSide hpl.toIsPlaced hpl'.toIsPlaced
  set F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q'.D.Surface := φ.trans g
  have hFe : ∀ p, e' (F p) = e₀ p := fun p => (hge (φ p)).trans (hφe p)
  have hback : ∀ {a : Q'.D.Surface} {b : S}, e' a = e (φ b) → F.symm a = b := fun {a b} hab =>
    F.injective (hpl'.isEmbedding.injective ((congrArg e' (F.apply_symm_apply a)).trans
      (hab.trans ((hφe b).trans (hFe b).symm))))
  refine ⟨F, fun p _ => BP.det_mfderiv_comp_pos (f := φ) (g := g)
    (φ.contMDiff.mdifferentiable (by simp) p) (g.contMDiff.mdifferentiable (by simp) _)
    (hφ p (mem_univ _)) (hg _ (mem_univ _)), hFe, hback, fun {c A} hcA => ?_⟩
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := hcA.le (mem_image_of_mem _ (mem_image_of_mem c hz))
    rw [comp_apply, hback he.symm]
    exact hp
  · obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hcA.ge (mem_image_of_mem _ (mem_image_of_mem φ hp))
    exact ⟨z, hz, hback he⟩

/-- **Inserting a lower pair.**  An arc of the upper axes off the lower ones becomes a lower
axis. -/
theorem IsDrawn.exists_insert_lower (h : IsDrawn X L₀ U e₀ π x y ξ η)
    (hsep : IsSeparated x y ξ η) (hψ : BP.IsDisc ψ O) (hO : axisSeg ⊆ O)
    (hsub : ψ '' axisSeg ⊆ axisSet η) (hoff : Disjoint (ψ '' axisSeg) (axisSet ξ)) :
    ∃ (π' : Equiv.Perm (Fin (k + 1))) (x' y' : Fin (k + 1) → S) (ξ' η' : Fin (k + 1) → ℂ → S),
      IsDrawn X L₀ U e₀ π' x' y' ξ' η' ∧ IsSeparated x' y' ξ' η' ∧
      range x' ∪ range y' = range x ∪ range y ∪ {ψ (-1), ψ 1} ∧
      axisSet ξ' = axisSet ξ ∪ ψ '' axisSeg ∧
      axisSet η' = axisSet η \ ψ '' axisSeg ∪ {ψ (-1), ψ 1} ∧
      (∀ i, ∃ i', ξ' i' '' axisSeg = ξ i '' axisSeg) ∧
      (∃ i', ξ' i' '' axisSeg = ψ '' axisSeg) ∧
      ∀ i, Disjoint (η i '' axisSeg) (ψ '' axisSeg) →
        ∃ i', η' i' '' axisSeg = η i '' axisSeg := by
  obtain ⟨hξa, hηa⟩ := h.isAxes
  obtain ⟨Q, comp, L, e, φ, hlead, hiso, hpl, hφ, hφe, hx, hy, hξ, hη⟩ := h
  have hmark : ∀ i, y i ∈ axisSet ξ ∧ (x ∘ π) i ∈ axisSet ξ := fun i =>
    ⟨mem_iUnion.2 ⟨i, hξa.right i ▸ mem_image_of_mem _ ⟨1, by norm_num, by simp⟩⟩,
      mem_iUnion.2 ⟨π i, -1, ⟨-1, by norm_num, by simp⟩, hξa.left (π i)⟩⟩
  obtain ⟨j, s, t, hs, hst, ht, himg, hends⟩ := exists_param hηa hψ hO hsub fun i =>
    ⟨fun hm => disjoint_left.1 hoff hm (hmark i).1, fun hm => disjoint_left.1 hoff hm (hmark i).2⟩
  -- near its end the cut axis misses the other side
  obtain ⟨d, hd, hend⟩ : ∃ d < (1 : ℝ), ∀ u ∈ Ioo d 1, η j u ∉ axisSet ξ := by
    have h1 : Tendsto (fun u : ℝ => η j u) (𝓝[<] 1) (𝓝[≠] (η j 1)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((hηa.arc j).1 1 (right_mem_Icc.2 (by norm_num))).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLT (by norm_num)))
      · filter_upwards [Icc_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num), self_mem_nhdsWithin]
          with u hu hu1 hue
        exact (show u < 1 from hu1).ne
          ((hηa.arc j).2 hu (right_mem_Icc.2 (by norm_num)) (by simpa using hue))
    have h2 := h1.eventually (hsep (η j 1) (.inl ⟨π j, (hηa.right j).symm⟩))
    obtain ⟨d, hd, hsub'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (h2.and (Icc_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)))
    exact ⟨d, hd, fun u hu hm => (hsub' hu).1
      ⟨hm, mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨u, (hsub' hu).2, rfl⟩⟩⟩⟩
  obtain ⟨Q', L', e', π', ξ', η', hlead', hiso', hpl', hξ', hη', hw, hwl, hz, hzl, -, -, hξo,
    hξl, hηo, hη₁, hη₂⟩ := hpl.exists_insert_lower (π := π) (ξ := fun i => φ ∘ ξ i)
      (η := fun i => φ ∘ η i) hξ hη j hs hst ht (fun i => by
        rw [image_comp φ, image_comp φ]
        exact disjoint_image_of_injective φ.injective
          (himg ▸ hoff.mono_right (subset_iUnion (fun i => ξ i '' axisSeg) i)))
      hd (fun i => by
        rw [image_comp φ, image_comp φ]
        refine disjoint_image_of_injective φ.injective (disjoint_left.2 ?_)
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ hm
        exact hend u hu (mem_iUnion.2 ⟨i, hm⟩))
  obtain ⟨F, hF, hFe, hback, hset⟩ := exists_redraw φ hφ hφe hpl hpl'
  have hc : ∀ ζ : Fin (k + 1) → ℂ → Q'.D.Surface, (fun i => F ∘ F.symm ∘ ζ i) = ζ := fun ζ =>
    funext fun i => funext fun z => F.apply_symm_apply _
  have hmarks : range (F.symm ∘ Q'.z) ∪ range (F.symm ∘ Q'.w) =
      range x ∪ range y ∪ {ψ (-1), ψ 1} := by
    have hz' : (F.symm ∘ Q'.z) ∘ Fin.castSucc = x := funext fun i =>
      hback ((hz i).trans (congrArg e (congrFun hx i).symm))
    have hw' : (F.symm ∘ Q'.w) ∘ Fin.castSucc = y := funext fun i =>
      hback ((hw i).trans (congrArg e (congrFun hy i).symm))
    rw [range_eq_snoc, range_eq_snoc (F.symm ∘ Q'.w), hz', hw', comp_apply, comp_apply, hback hzl,
      hback hwl, ← hends]
    ext p
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    tauto
  have hadd : axisSet (fun i => F.symm ∘ ξ' i) = axisSet ξ ∪ ψ '' axisSeg :=
    axisSet_add (fun i => hset ((hξo i).trans (by rw [image_comp φ])))
      (hset (hξl.trans (by rw [image_comp φ, himg])))
  have hcut : axisSet (fun i => F.symm ∘ η' i) =
      axisSet η \ ψ '' axisSeg ∪ {ψ (-1), ψ 1} := by
    rw [← himg, ← hends]
    exact axisSet_cut hs.le hst.le ht.le (hηa.arc j).2 (fun i hi => hηa.disjoint hi)
      (fun i hi => hset ((hηo i hi).trans (by rw [image_comp φ])))
      (congrArg₂ (· ∪ ·) (hset (hη₁.trans (by rw [image_comp φ])))
        (hset (hη₂.trans (by rw [image_comp φ]))))
  have hJ : ∀ p ∈ ({ψ (-1), ψ 1} : Set S), p ∈ ψ '' axisSeg := by
    rintro _ (rfl | rfl)
    · exact mem_image_of_mem ψ ⟨-1, by norm_num, by simp⟩
    · exact mem_image_of_mem ψ ⟨1, by norm_num, by simp⟩
  refine ⟨π', F.symm ∘ Q'.z, F.symm ∘ Q'.w, fun i => F.symm ∘ ξ' i, fun i => F.symm ∘ η' i,
    ⟨Q', _, L', e', F, hlead.trans hlead', hiso.trans hiso', hpl', hF, hFe,
      funext fun i => F.apply_symm_apply _, funext fun i => F.apply_symm_apply _,
      (hc ξ').symm ▸ hξ', (hc η').symm ▸ hη'⟩,
    isSeparated_insert hsep (hξa.isCompact_axisSet.inter hηa.isCompact_axisSet).isClosed
      (fun hm => disjoint_left.1 hoff (hJ _ (.inl rfl)) hm.1)
      (fun hm => disjoint_left.1 hoff (hJ _ (.inr rfl)) hm.1) hmarks ?_,
    hmarks, hadd, hcut, fun i => ⟨i.castSucc, hset ((hξo i).trans (by rw [image_comp φ]))⟩,
    ⟨Fin.last k, hset (hξl.trans (by rw [image_comp φ, himg]))⟩, fun i hi => ⟨i.castSucc,
      hset ((hηo i fun e => ?_).trans (by rw [image_comp φ]))⟩⟩
  · rw [hadd, hcut]
    rintro p ⟨hp | hp, hp' | hp'⟩
    · exact .inl ⟨hp, hp'.1⟩
    · exact .inr hp'
    · exact absurd hp hp'.2
    · exact .inr hp'
  · subst e
    exact disjoint_left.1 hi (image_mono (image_mono (Icc_subset_Icc hs.le ht.le))
      (himg.ge (hJ _ (.inl rfl)))) (hJ _ (.inl rfl))

/-- **Inserting an upper pair.**  An arc of the lower axes off the upper ones becomes an upper
axis. -/
theorem IsDrawn.exists_insert_upper (h : IsDrawn X L₀ U e₀ π x y ξ η)
    (hsep : IsSeparated x y ξ η) (hψ : BP.IsDisc ψ O) (hO : axisSeg ⊆ O)
    (hsub : ψ '' axisSeg ⊆ axisSet ξ) (hoff : Disjoint (ψ '' axisSeg) (axisSet η)) :
    ∃ (π' : Equiv.Perm (Fin (k + 1))) (x' y' : Fin (k + 1) → S) (ξ' η' : Fin (k + 1) → ℂ → S),
      IsDrawn X L₀ U e₀ π' x' y' ξ' η' ∧ IsSeparated x' y' ξ' η' ∧
      range x' ∪ range y' = range x ∪ range y ∪ {ψ (-1), ψ 1} ∧
      axisSet ξ' = axisSet ξ \ ψ '' axisSeg ∪ {ψ (-1), ψ 1} ∧
      axisSet η' = axisSet η ∪ ψ '' axisSeg ∧
      (∀ i, ∃ i', η' i' '' axisSeg = η i '' axisSeg) ∧
      (∃ i', η' i' '' axisSeg = ψ '' axisSeg) ∧
      ∀ i, Disjoint (ξ i '' axisSeg) (ψ '' axisSeg) →
        ∃ i', ξ' i' '' axisSeg = ξ i '' axisSeg := by
  obtain ⟨hξa, hηa⟩ := h.isAxes
  obtain ⟨Q, comp, L, e, φ, hlead, hiso, hpl, hφ, hφe, hx, hy, hξ, hη⟩ := h
  have hmark : ∀ i, x i ∈ axisSet η ∧ y i ∈ axisSet η := fun i =>
    ⟨mem_iUnion.2 ⟨π.symm i, 1, ⟨1, by norm_num, by simp⟩,
        (hηa.right _).trans (congrArg x (π.apply_symm_apply i))⟩,
      mem_iUnion.2 ⟨i, -1, ⟨-1, by norm_num, by simp⟩, hηa.left i⟩⟩
  obtain ⟨j, s, t, hs, hst, ht, himg, hends⟩ := exists_param hξa hψ hO hsub fun i =>
    ⟨fun hm => disjoint_left.1 hoff hm (hmark i).1, fun hm => disjoint_left.1 hoff hm (hmark i).2⟩
  -- near its start the cut axis misses the other side
  obtain ⟨d, hd, hend⟩ : ∃ d > (-1 : ℝ), ∀ u ∈ Ioo (-1) d, ξ j u ∉ axisSet η := by
    have h1 : Tendsto (fun u : ℝ => ξ j u) (𝓝[>] (-1)) (𝓝[≠] (ξ j (-1))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((hξa.arc j).1 (-1) (left_mem_Icc.2 (by norm_num))).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (by norm_num)))
      · filter_upwards [Icc_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num), self_mem_nhdsWithin]
          with u hu hu1 hue
        exact (show -1 < u from hu1).ne'
          ((hξa.arc j).2 hu (left_mem_Icc.2 (by norm_num)) (by simpa using hue))
    have h2 := h1.eventually (hsep (ξ j (-1)) (.inl ⟨j, (hξa.left j).symm⟩))
    obtain ⟨d, hd, hsub'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (h2.and (Icc_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num)))
    exact ⟨d, hd, fun u hu hm => (hsub' hu).1
      ⟨mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨u, (hsub' hu).2, rfl⟩⟩, hm⟩⟩
  obtain ⟨Q', L', e', π', ξ', η', hlead', hiso', hpl', hξ', hη', hw, hwl, hz, hzj, hzl, -, -,
    hηo, hηl, hξo, hξ₁, hξ₂⟩ := hpl.exists_insert_upper (π := π) (ξ := fun i => φ ∘ ξ i)
      (η := fun i => φ ∘ η i) hξ hη j hs hst ht (fun i => by
        rw [image_comp φ, image_comp φ]
        exact disjoint_image_of_injective φ.injective
          (himg ▸ hoff.mono_right (subset_iUnion (fun i => η i '' axisSeg) i)))
      hd (fun i => by
        rw [image_comp φ, image_comp φ]
        refine disjoint_image_of_injective φ.injective (disjoint_left.2 ?_)
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ hm
        exact hend u hu (mem_iUnion.2 ⟨i, hm⟩))
  obtain ⟨F, hF, hFe, hback, hset⟩ := exists_redraw φ hφ hφe hpl hpl'
  have hc : ∀ ζ : Fin (k + 1) → ℂ → Q'.D.Surface, (fun i => F ∘ F.symm ∘ ζ i) = ζ := fun ζ =>
    funext fun i => funext fun z => F.apply_symm_apply _
  have hmarks : range (F.symm ∘ Q'.z) ∪ range (F.symm ∘ Q'.w) =
      range x ∪ range y ∪ {ψ (-1), ψ 1} := by
    have hw' : (F.symm ∘ Q'.w) ∘ Fin.castSucc = y := funext fun i =>
      hback ((hw i).trans (congrArg e (congrFun hy i).symm))
    have hz' : ∀ i, i ≠ j → F.symm (Q'.z i.castSucc) = x i := fun i hi =>
      hback ((hz i hi).trans (congrArg e (congrFun hx i).symm))
    have hzl' : F.symm (Q'.z (Fin.last k)) = x j :=
      hback (hzl.trans (congrArg e (congrFun hx j).symm))
    have hzr : range (F.symm ∘ Q'.z) = range x ∪ {ξ j t} := by
      ext p
      simp only [mem_range, mem_union, mem_singleton_iff, comp_apply, Fin.exists_fin_succ']
      constructor
      · rintro (⟨i, rfl⟩ | rfl)
        · rcases eq_or_ne i j with rfl | hi
          · exact .inr (hback hzj)
          · exact .inl ⟨i, (hz' i hi).symm⟩
        · exact .inl ⟨j, hzl'.symm⟩
      · rintro (⟨i, rfl⟩ | rfl)
        · rcases eq_or_ne i j with rfl | hi
          · exact .inr hzl'
          · exact .inl ⟨i, hz' i hi⟩
        · exact .inl ⟨j, hback hzj⟩
    rw [hzr, range_eq_snoc (F.symm ∘ Q'.w), hw', comp_apply, hback hwl, ← hends]
    ext p
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    tauto
  have hadd : axisSet (fun i => F.symm ∘ η' i) = axisSet η ∪ ψ '' axisSeg :=
    axisSet_add (fun i => hset ((hηo i).trans (by rw [image_comp φ])))
      (hset (hηl.trans (by rw [image_comp φ, himg])))
  have hcut : axisSet (fun i => F.symm ∘ ξ' i) =
      axisSet ξ \ ψ '' axisSeg ∪ {ψ (-1), ψ 1} := by
    rw [← himg, ← hends]
    exact axisSet_cut hs.le hst.le ht.le (hξa.arc j).2 (fun i hi => hξa.disjoint hi)
      (fun i hi => hset ((hξo i hi).trans (by rw [image_comp φ])))
      ((union_comm _ _).trans (congrArg₂ (· ∪ ·) (hset (hξ₂.trans (by rw [image_comp φ])))
        (hset (hξ₁.trans (by rw [image_comp φ])))))
  have hJ : ∀ p ∈ ({ψ (-1), ψ 1} : Set S), p ∈ ψ '' axisSeg := by
    rintro _ (rfl | rfl)
    · exact mem_image_of_mem ψ ⟨-1, by norm_num, by simp⟩
    · exact mem_image_of_mem ψ ⟨1, by norm_num, by simp⟩
  refine ⟨π', F.symm ∘ Q'.z, F.symm ∘ Q'.w, fun i => F.symm ∘ ξ' i, fun i => F.symm ∘ η' i,
    ⟨Q', _, L', e', F, hlead.trans hlead', hiso.trans hiso', hpl', hF, hFe,
      funext fun i => F.apply_symm_apply _, funext fun i => F.apply_symm_apply _,
      (hc ξ').symm ▸ hξ', (hc η').symm ▸ hη'⟩,
    isSeparated_insert hsep (hξa.isCompact_axisSet.inter hηa.isCompact_axisSet).isClosed
      (fun hm => disjoint_left.1 hoff (hJ _ (.inl rfl)) hm.2)
      (fun hm => disjoint_left.1 hoff (hJ _ (.inr rfl)) hm.2) hmarks ?_,
    hmarks, hcut, hadd, fun i => ⟨i.castSucc, hset ((hηo i).trans (by rw [image_comp φ]))⟩,
    ⟨Fin.last k, hset (hηl.trans (by rw [image_comp φ, himg]))⟩, fun i hi => ⟨i.castSucc,
      hset ((hξo i fun e => ?_).trans (by rw [image_comp φ]))⟩⟩
  · rw [hadd, hcut]
    rintro p ⟨hp' | hp', hp | hp⟩
    · exact .inl ⟨hp'.1, hp⟩
    · exact absurd hp hp'.2
    · exact .inr hp'
    · exact .inr hp'
  · subst e
    exact disjoint_left.1 hi (image_mono (image_mono (Icc_subset_Icc hs.le ht.le))
      (himg.ge (hJ _ (.inl rfl)))) (hJ _ (.inl rfl))

end FloerAnalysis.Link

end
