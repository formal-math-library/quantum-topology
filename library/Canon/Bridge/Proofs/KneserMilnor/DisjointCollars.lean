/-
Sphere families with disjoint collars.
-/
import Canon.Bridge.Proofs.KneserMilnor.Families
import Canon.Bridge.Proofs.KneserMilnor.PieceCount

/-!
# Making the collars of a sphere family disjoint

The closed shells of a family are disjoint compact sets, so the collars may be squeezed, fixing the
shells, into disjoint open sets.  The body of the family is then the complement of the middle parts
of disjoint collars.

* `KneserMilnor.SphereFamily.exists_disjoint_ranges`.
* `KneserMilnor.SphereFamily.cutComplement_chart`.
-/

open Set Metric Topology Function

noncomputable section

namespace KneserMilnor.SphereFamily

variable {X : Type*} [TopologicalSpace X] {m : ℕ} (F : SphereFamily X m)

/-- The body is the complement of the middle parts of the charts. -/
theorem cutComplement_chart : cutComplement F.chart = F.body := by
  ext x
  simp [cutComplement, body, abs_lt]

/-- A family has one with the same body and shells whose charts have pairwise disjoint ranges,
inside those of the given charts. -/
theorem exists_disjoint_ranges [T2Space X] :
    ∃ F' : SphereFamily X m, F'.body = F.body ∧
      (∀ i p, |p.2| ≤ 1 → F'.chart i p = F.chart i p) ∧
      (∀ i, range (F'.chart i) ⊆ range (F.chart i)) ∧
      Pairwise fun i j => Disjoint (range (F'.chart i)) (range (F'.chart j)) := by
  have hsep : ∀ i j, i ≠ j → ∃ A A' : Set X, IsOpen A ∧ IsOpen A' ∧
      F.chart i '' {p | |p.2| ≤ 1} ⊆ A ∧ F.chart j '' {p | |p.2| ≤ 1} ⊆ A' ∧ Disjoint A A' :=
    fun i j hij => SeparatedNhds.of_isCompact_isCompact (F.isCompact_shell i) (F.isCompact_shell j)
      (F.disjoint hij)
  choose A A' hA hA' hiA hjA hAA using hsep
  let Ω : Fin m → Set X := fun i =>
    ⋂ (j : Fin m) (h : i ≠ j), A i j h ∩ A' j i (Ne.symm h)
  have hΩo : ∀ i, IsOpen (Ω i) := fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun h => (hA i j h).inter (hA' j i _)
  have hΩs : ∀ i, F.chart i '' {p | |p.2| ≤ 1} ⊆ Ω i := fun i =>
    subset_iInter₂ fun j h => subset_inter (hiA i j h) (hjA j i _)
  have hsq : ∀ i, ∃ γ : ℝ → ℝ, IsOpenEmbedding γ ∧ (∀ t, |t| ≤ 1 → γ t = t) ∧
      ∀ v t, F.chart i (v, γ t) ∈ Ω i := fun i => by
    obtain ⟨ε, hε, hεΩ⟩ := exists_thicker (F.isOpenEmbedding i).continuous
      (hΩo i).isClosed_compl (disjoint_compl_right.mono_left (hΩs i))
    obtain ⟨γ, hγ, hfix, hle⟩ := exists_squeeze hε
    exact ⟨γ, hγ, hfix, fun v t => not_notMem.1 (hεΩ v (γ t) (hle t))⟩
  choose γ hγ hfix hγΩ using hsq
  let F' : Fin m → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X := fun i p =>
    F.chart i (p.1, γ i p.2)
  have heq : ∀ i p, |p.2| ≤ 1 → F' i p = F.chart i p := fun i p hp => by
    show F.chart i (p.1, γ i p.2) = _
    rw [hfix i p.2 hp]
  have himg : ∀ i, ∀ Q ⊆ {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ | |p.2| ≤ 1},
      F' i '' Q = F.chart i '' Q := fun i Q hQ => image_congr fun p hp => heq i p (hQ hp)
  refine ⟨⟨F', fun i => (F.isOpenEmbedding i).comp (IsOpenEmbedding.id.prodMap (hγ i)),
    fun i j hij => ?_⟩, ?_, heq, fun i => ?_, fun i j hij => ?_⟩
  · show Disjoint (F' i '' _) (F' j '' _)
    rw [himg i _ subset_rfl, himg j _ subset_rfl]
    exact F.disjoint hij
  · show (⋃ i, F' i '' _)ᶜ = (⋃ i, F.chart i '' _)ᶜ
    refine congrArg _ (iUnion_congr fun i => himg i _ fun p (hp : |p.2| < 1) => ?_)
    exact hp.le
  · rintro _ ⟨p, rfl⟩
    exact mem_range_self _
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := mem_iInter₂.1 (hγΩ i p.1 p.2) j hij
    have h2 := mem_iInter₂.1 (hγΩ j q.1 q.2) i hij.symm
    exact Set.disjoint_left.1 (hAA i j hij) h1.1 (hq ▸ h2.2)

end KneserMilnor.SphereFamily
