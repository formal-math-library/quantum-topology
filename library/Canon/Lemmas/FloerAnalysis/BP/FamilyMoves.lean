/-
Steps of one family of a diagram give moves of diagrams.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerMoves
import Canon.Lemmas.FloerAnalysis.BP.PairFrame
import Canon.Lemmas.FloerAnalysis.INV.FamilyDiagrams
import Canon.Lemmas.FloerAnalysis.INV.PieceSlides
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans

/-!
# Moves from the steps of one family

Isotopies and handleslides of the lower circles that avoid the basepoints and the further points
become moves of diagrams once, at every step, the upper circles have been isotoped off these
points to cross both the old and the new family.

## Main results

* `FloerAnalysis.BP.isPointedFamily_image`: homeomorphisms fixing the basepoints keep pointed
  families.
* `FloerAnalysis.BP.exists_plainSteps_of_familySteps`: the moves.
-/

open Set Function Topology Relation
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

open INV (IsPointedFamily IsFamilyStepOff)

/-- The images of the circles of a pointed family under a homeomorphism that fixes the basepoints
form a pointed family, when they are smoothly embedded. -/
theorem isPointedFamily_image {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k n : ℕ}
    {w : Fin k → S} {γ γ' : Fin n → Circle → S} (hγ : IsPointedFamily w γ) (e : S ≃ₜ S)
    (he : ∀ m, e (w m) = w m) (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' i))
    (hr : ∀ i, range (γ' i) = e '' range (γ i)) : IsPointedFamily w γ' := by
  have hU : ⋃ i, range (γ' i) = e '' ⋃ i, range (γ i) := by
    rw [image_iUnion]
    exact iUnion_congr hr
  refine ⟨hemb, fun i l h => ?_, fun m hm => ?_, fun p hp => ?_⟩
  · simpa only [hr] using disjoint_image_of_injective e.injective (hγ.disjoint h)
  · rw [hU] at hm
    obtain ⟨x, hx, hxe⟩ := hm
    exact hγ.notMem m (e.injective (hxe.trans (he m).symm) ▸ hx)
  · rw [hU] at hp ⊢
    obtain ⟨q, rfl⟩ := e.surjective p
    have hq : q ∉ ⋃ i, range (γ i) := fun h => hp (mem_image_of_mem _ h)
    obtain ⟨m, hm, hu⟩ := hγ.component q hq
    have hc : e '' connectedComponentIn (⋃ i, range (γ i))ᶜ q =
        connectedComponentIn (e '' ⋃ i, range (γ i))ᶜ (e q) := by
      rw [← image_compl_eq e.bijective]
      exact e.image_connectedComponentIn hq
    refine ⟨m, hc ▸ ⟨w m, hm, he m⟩, fun m' hm' => hu m' ?_⟩
    rw [← hc] at hm'
    obtain ⟨x, hx, hxe⟩ := hm'
    rwa [e.injective (hxe.trans (he m').symm)] at hx

variable {D : PointedDiagram} {Z : Set D.Surface}

/-- A pointed family off the further points stands still off all marked points. -/
theorem isSmoothCircleIsotopy_still_family {c : Fin D.d → Circle → D.Surface}
    (h : IsPointedFamily D.w c) (hZ : Disjoint Z (⋃ i, range (c i))) :
    IsSmoothCircleIsotopy (range D.w ∪ Z) c c :=
  isSmoothCircleIsotopy_still h.isSmoothEmbedding h.disjoint fun i =>
    disjoint_left.2 fun _ hx hm => hm.elim
      (fun ⟨m, hm⟩ => h.notMem m (hm ▸ mem_iUnion.2 ⟨i, hx⟩))
      fun hm => disjoint_left.1 hZ hm (mem_iUnion.2 ⟨i, hx⟩)

/-- The upper circles are isotopic off the marked points to a family that crosses two given
ones. -/
theorem exists_upper_translate (hZ : IsFurtherPoints D Z)
    {a a' : Fin D.d → Circle → D.Surface} (ha : IsPointedFamily D.w a)
    (ha' : IsPointedFamily D.w a') :
    ∃ b, IsPointedFamily D.w b ∧ HeegaardFloer.CurveFamily.Crosses a b ∧
      HeegaardFloer.CurveFamily.Crosses a' b ∧
      IsSmoothCircleIsotopy (range D.w ∪ Z) D.upper b := by
  have hK : IsClosed (range D.w ∪ Z) := ((finite_range D.w).union hZ.finite).isClosed
  obtain ⟨b, e, hb, -, -, hiso, hx, -, -, hfix, hr⟩ := MOV.exists_transverse_translate
    D.upper_isSmoothEmbedding D.upper_disjoint hK
    (fun i => disjoint_left.2 fun _ hx hm => hm.elim
      (fun ⟨m, hm⟩ => D.w_notMem m (Or.inr (hm ▸ mem_iUnion.2 ⟨i, hx⟩)))
      fun hm => disjoint_left.1 hZ.disjoint hm (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hx⟩))))
    (b := Sum.elim a a') (fun j => Sum.rec (fun i => (ha.isSmoothEmbedding i).contMDiff)
      (fun i => (ha'.isSmoothEmbedding i).contMDiff) j)
  have hswap : ∀ {x y : ℂ}, ((starRingEnd ℂ) x * y).im ≠ 0 → ((starRingEnd ℂ) y * x).im ≠ 0 :=
    fun {x y} h h0 => h (by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
      linarith)
  exact ⟨b, isPointedFamily_image (INV.isPointedFamily_upper D) (e 1)
      (fun m => hfix 1 _ (Or.inl ⟨m, rfl⟩)) hb (fun i => (hr i).symm),
    fun i j s t h => hswap (hx j (Sum.inl i) t s h.symm),
    fun i j s t h => hswap (hx j (Sum.inr i) t s h.symm), hiso⟩

/-- An isotopy off the further points ends off them. -/
theorem disjoint_of_isotopy {γ γ' : Fin D.d → Circle → D.Surface}
    (h : IsSmoothCircleIsotopy (range D.w ∪ Z) γ γ') : Disjoint Z (⋃ i, range (γ' i)) :=
  let ⟨_, _, hT, hsub, _⟩ := exists_cons_of_isSmoothCircleIsotopy h
  (hT.mono hsub subset_union_right).symm

/-- A step off the further points keeps the circles off them. -/
theorem disjoint_of_familyStep {c c' : Fin D.d → Circle → D.Surface}
    (h : IsFamilyStepOff D.w Z c c') (hc : Disjoint Z (⋃ i, range (c i))) :
    Disjoint Z (⋃ i, range (c' i)) := by
  rcases h.2.2 with h | h
  · exact disjoint_of_isotopy h
  · obtain ⟨T, -, hT, hsub, -⟩ := exists_cons_of_isSmoothHandleslide h
    exact ((hT.mono_right subset_union_right).symm.union_right hc).mono_right hsub

/-- **Moves from steps.**  A chain of isotopies and handleslides of the lower circles off the
marked points, to a family that crosses the upper circles, gives a chain of moves of diagrams
with the same surface and marked points. -/
theorem exists_plainSteps_of_familySteps (hZ : IsFurtherPoints D Z)
    {a' : Fin D.d → Circle → D.Surface}
    (h : ReflTransGen (IsFamilyStepOff D.w Z) D.lower a') (hc : IsLowerFamily D a') :
    ReflTransGen PlainStep ⟨D, Z⟩ ⟨withLower D a' hc, Z⟩ := by
  suffices H : IsPointedFamily D.w a' ∧ Disjoint Z (⋃ i, range (a' i)) ∧
      ∀ (ha : IsPointedFamily D.w a') (b : Fin D.d → Circle → D.Surface)
        (hb : IsPointedFamily D.w b) (hx : HeegaardFloer.CurveFamily.Crosses a' b),
        IsSmoothCircleIsotopy (range D.w ∪ Z) D.upper b →
          ReflTransGen PlainStep ⟨D, Z⟩
            ⟨Isotopy.withCircles ha.isDiagramFamily hb.isDiagramFamily hx, Z⟩ by
    exact H.2.2 H.1 D.upper (INV.isPointedFamily_upper D) hc.transverse
      (isSmoothCircleIsotopy_still_family (INV.isPointedFamily_upper D)
        (hZ.disjoint.mono_right fun _ hx => Or.inl (Or.inr hx)))
  clear hc
  induction h with
  | refl =>
    have hd : Disjoint Z (⋃ i, range (D.lower i)) :=
      hZ.disjoint.mono_right fun _ hx => Or.inl (Or.inl hx)
    refine ⟨INV.isPointedFamily_lower D, hd, fun ha b hb hx hiso => .single (Or.inr (Or.inl ?_))⟩
    exact ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_id _,
      isSmoothCircleIsotopy_still_family ha hd, hiso⟩
  | @tail c c' _ hs ih =>
    obtain ⟨hcp, hcd, ih⟩ := ih
    have hd' := disjoint_of_familyStep hs hcd
    refine ⟨hs.2.1, hd', fun ha b hb hx hiso => ?_⟩
    obtain ⟨b₂, hb₂, hx₂, hx₂', hiso₂⟩ := exists_upper_translate hZ hcp hs.2.1
    have h₁ : PlainStep
        ⟨Isotopy.withCircles hcp.isDiagramFamily hb₂.isDiagramFamily hx₂, Z⟩
        ⟨Isotopy.withCircles ha.isDiagramFamily hb₂.isDiagramFamily hx₂', Z⟩ := by
      rcases hs.2.2 with hi | hsl
      · exact Or.inr (Or.inl ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_id _, hi,
          isSmoothCircleIsotopy_still_family hb₂ (disjoint_of_isotopy hiso₂)⟩)
      · exact Or.inr (Or.inr ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_id _,
          Or.inr ⟨rfl, hsl⟩⟩)
    exact ((ih hcp b₂ hb₂ hx₂ hiso₂).tail h₁).tail (Or.inr (Or.inl
      ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_id _,
        isSmoothCircleIsotopy_still_family ha hd',
        MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hiso₂) hiso⟩))

end FloerAnalysis.BP

end
