/-
Crossing families of a side whose circles miss two systems of axes.
-/
import Canon.Lemmas.FloerAnalysis.BP.FamilyMoves
import Canon.Lemmas.FloerAnalysis.INV.SlidFamilies
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.RoundFamilies
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition

/-!
# Families from systems and axes

A system whose circles bound in a closed side, with round circles about all axes of given pairs
but one, is a pointed family bounding in that side and missing the axes and a given closed set.
Two such families, of the two sides, are moved to crossing ones off the same sets.

## Main results

* `FloerAnalysis.Link.exists_crossingFamilies`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {k : ℕ}

/-- A family pointed for injectively numbered points is pointed for any injective numbering of
the same points. -/
theorem isPointedFamily_of_range_eq {n k' : ℕ} {w : Fin k → S} {w' : Fin k' → S}
    {γ : Fin n → Circle → S} (h : INV.IsPointedFamily w γ) (hw : Injective w)
    (hw' : Injective w') (hr : range w' = range w) : INV.IsPointedFamily w' γ := by
  choose σ hσ using fun m => show ∃ m', w m' = w' m from hr.le (mem_range_self m)
  have hb : Bijective σ := ⟨fun m m' he => hw' (by rw [← hσ m, he, hσ m']), fun m => by
    obtain ⟨m', hm'⟩ := hr.ge (mem_range_self m)
    exact ⟨m', hw ((hσ m').trans hm')⟩⟩
  have hcomp : w ∘ Equiv.ofBijective σ hb = w' := funext hσ
  exact hcomp ▸ h.comp_equiv (Equiv.ofBijective σ hb)

variable {M : Canon.ClosedOrientedManifold 3} [RiemannSurface S]
  {e : S → M.carrier}

/-- A system and round circles about all axes but one, off the axes and a closed set. -/
theorem exists_familyOffAxes {g d : ℕ} (hd : d + 1 = g + k) (he : Continuous e)
    {U : Set M.carrier} (heU : ∀ x, e x ∈ U) {G : Fin g → Circle → S} (hG : MOV.IsSystem ∅ G)
    (hGnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ U ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (G j u))
    {D : Set S} (hD : IsClosed D) (hDG : Disjoint D (⋃ j, range (G j)))
    {x y : Fin k → S} {ξ : Fin k → ℂ → S} (hξ : IsAxes x y ((⋃ j, range (G j)) ∪ D) ξ)
    {w : Fin k → S} (hw : ∀ i, w i = x i ∨ w i = y i) (i₀ : Fin k) :
    ∃ a : Fin d → Circle → S, INV.IsPointedFamily w a ∧
      Disjoint (D ∪ axisSet ξ) (⋃ j, range (a j)) ∧
      ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ U ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a j u) := by
  have hend : ∀ m, w m ∈ ξ m '' axisSeg := fun m => by
    rcases hw m with h | h
    · exact h ▸ hξ.left m ▸ ⟨_, ⟨-1, by norm_num, by simp⟩, rfl⟩
    · exact h ▸ hξ.right m ▸ ⟨_, ⟨1, by norm_num, by simp⟩, rfl⟩
  obtain ⟨a, ha, hAa, hother, hkind⟩ := exists_isPointedFamily_rounds hd hG (w := w) i₀
    (fun m _ => hξ.isDisc m) (fun m _ m' _ hne => hξ.disjoint hne)
    (fun m _ => (hξ.avoids m).mono_right subset_union_left) (fun m _ => hend m)
    (A := D ∪ ξ i₀ '' axisSeg)
    (hD.union (isCompact_image_axisSeg (hξ.isDisc i₀).choose_spec.1
      (hξ.isDisc i₀).choose_spec.2).isClosed)
    (Or.inr (hend i₀))
    (fun m hm => disjoint_union_left.2
      ⟨((hξ.avoids m).mono_right subset_union_right).symm, hξ.disjoint hm.symm⟩)
    (disjoint_union_left.2 ⟨hDG, (hξ.avoids i₀).mono_right subset_union_left⟩)
  obtain ⟨hDa, hia⟩ := disjoint_union_left.1 hAa
  refine ⟨a, ha, disjoint_union_left.2 ⟨hDa, disjoint_iUnion_left.2 fun m => ?_⟩, fun j => ?_⟩
  · rcases eq_or_ne m i₀ with rfl | hm
    exacts [hia, hother m hm]
  · rcases hkind j with ⟨j', hj⟩ | ⟨φ, O, hφ, hO, hj⟩
    · rw [hj]; exact hGnull j'
    · have hmem : ∀ ζ : closedBall (0 : ℂ) 1, (3 / 2 : ℝ) • (ζ : ℂ) ∈ O := fun ζ => hO (by
        have h1 : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 ζ.2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith)
      refine ⟨⟨fun ζ => e (φ ((3 / 2 : ℝ) • (ζ : ℂ))), he.comp
        (hφ.contMDiffOn.continuousOn.comp_continuous
          (continuous_subtype_val.const_smul (3 / 2 : ℝ)) hmem)⟩, ?_, fun ζ u hu => ?_⟩
      · rintro _ ⟨ζ, rfl⟩
        exact heU _
      · rw [hj]
        exact congrArg (fun z : ℂ => e (φ ((3 / 2 : ℝ) • z))) hu

/-- **Crossing families off the axes.**  Systems bounding in the two sides give crossing pointed
families bounding there, the first off the first axes and the second off the second ones. -/
theorem exists_crossingFamilies [CompactSpace S] {g d : ℕ} (hd : d + 1 = g + k)
    (hemb : IsEmbedding e) {U : Set M.carrier} (heU : ∀ x, e x ∈ closure U)
    (heU' : ∀ x, e x ∈ Uᶜ) {G H : Fin g → Circle → S} (hG : MOV.IsSystem ∅ G)
    (hH : MOV.IsSystem ∅ H)
    (hGnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (G j u))
    (hHnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (H j u))
    {D : Set S} (hD : IsClosed D) (hDG : Disjoint D (⋃ j, range (G j)))
    (hDH : Disjoint D (⋃ j, range (H j))) {w z : Fin k → S} {π : Equiv.Perm (Fin k)}
    {ξ η : Fin k → ℂ → S} (hξ : IsAxes z w ((⋃ j, range (G j)) ∪ D) ξ)
    (hη : IsAxes w (z ∘ π) ((⋃ j, range (H j)) ∪ D) η) (i₀ : Fin k) :
    ∃ a b : Fin d → Circle → S, INV.IsPointedFamily w a ∧ INV.IsPointedFamily w b ∧
      HeegaardFloer.CurveFamily.Crosses a b ∧
      Disjoint (D ∪ axisSet ξ) (⋃ j, range (a j)) ∧
      Disjoint (D ∪ axisSet η) (⋃ j, range (b j)) ∧
      (∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a j u)) ∧
      ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (b j u) := by
  obtain ⟨a, ha, haD, hanull⟩ := exists_familyOffAxes hd hemb.continuous heU hG hGnull hD hDG hξ
    (w := w) (fun _ => Or.inr rfl) i₀
  obtain ⟨b, hb, hbD, hbnull⟩ := exists_familyOffAxes hd hemb.continuous heU' hH hHnull hD hDH hη
    (w := w) (fun _ => Or.inl rfl) i₀
  have hwK : ∀ m, w m ∈ D ∪ axisSet ξ := fun m =>
    .inr (mem_iUnion.2 ⟨m, _, ⟨1, by norm_num, by simp⟩, hξ.right m⟩)
  obtain ⟨a', T, hemb', -, ha'K, hiso, hx, -, -, hTK, hT⟩ := MOV.exists_transverse_translate
    ha.isSmoothEmbedding ha.disjoint (K := D ∪ axisSet ξ) (hD.union hξ.isCompact_axisSet.isClosed)
    (fun j => (disjoint_iUnion_right.1 haD j).symm) (b := b)
    fun j => (hb.isSmoothEmbedding j).contMDiff
  exact ⟨a', b, BP.isPointedFamily_image ha (T 1) (fun m => hTK 1 _ (hwK m)) hemb'
      fun i => (hT i).symm, hb, fun i j s t => hx i j s t,
    disjoint_iUnion_right.2 fun j => (ha'K j).symm, hbD,
    MOV.exists_disc_of_isSmoothCircleIsotopy hemb (fun x _ => heU x)
      (fun j => (ha.isSmoothEmbedding j).isEmbedding)
      (fun j => (hemb' j).contMDiff.continuous) hiso hanull, hbnull⟩

end FloerAnalysis.Link

end
