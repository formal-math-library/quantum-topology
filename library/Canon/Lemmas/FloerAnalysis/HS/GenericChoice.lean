/-
Choices of paths and families for a multi-diagram in countably many generic sets.
-/
import Canon.FloerAnalysis.TriangleLevels
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming

/-!
# Generic choices for a multi-diagram

For countably many conditions that hold for generic paths of each pair there are paths, one for
each pair and as near to the complex structure as desired, that satisfy all of them; given the
paths, there are families over the triangles of all triples that satisfy countably many generic
conditions, as the spaces of paths and of families are Baire spaces.  Pairs with common data, as
those of several diagrams on one surface, have one space of paths, whatever their circles, so a
pair that diagrams share can get one path with the conditions of all of them.

## Main results

* `FloerAnalysis.HS.exists_paths_of_common_data`: one path for each pair of common data.
* `FloerAnalysis.HS.exists_paths`: the paths.
* `FloerAnalysis.HS.exists_families`: the families.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer Set Function

namespace FloerAnalysis.HS

/-- **One path for each pair**: conditions indexed by a countable type, each generic for a pair of
families with the common data, hold at paths, one for each key, near the complex structure, the
condition `k` at the path of `key k`. -/
theorem exists_paths_of_common_data {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hV : IsOpen V) (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)))
    {ι π : Type*} [Countable ι] (key : ι → π) {a b : ι → Fin d → Set S} {B : ι → Set S}
    {P : ι → (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (h : ∀ k, ∃ J, IsNearlySymmetric (a k) (b k) (B k) V g J)
    (hP : ∀ k, HoldsForGenericPath (h k) (P k)) :
    ∃ J : π → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ p, J p ∈ O ∧ IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J p)) ∧
        ∀ k, P k (J (key k)) := by
  have hbaire : BaireSpace {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J} :=
    baireSpace_isNearlySymmetricPathFor hV hdiag
  -- the space of paths does not depend on the pair
  have hspace : ∀ k, nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric (a k) (b k) (B k) V g F} =
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J} := fun k => by
    obtain ⟨K, hK⟩ := h k
    refine Set.ext fun J => ⟨fun h => h.1, fun h => ⟨h, fun s hs => ⟨hK.1, ⟨?_, ?_⟩,
      fun _ _ => h.2.1 s hs, fun _ _ => h.2.2 s hs⟩⟩⟩
    · exact fun _ _ => h.1.1 s hs
    · exact h.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
        fun a _ => ⟨hs, mem_univ _⟩
  have hgen : ∀ k, ∃ G : Set {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace S d) | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J},
      IsGδ G ∧ Dense G ∧ ∀ J ∈ G, P k J.1 := fun k => by
    have := hP k
    unfold HoldsForGenericPath HoldsForGenericPath.model at this
    rw [hspace k] at this
    exact this
  choose G hGδ hG hGP using hgen
  have h0 : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      (complexStructurePath (SymmetricProductSpace S d)) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag g
  have key' : ∀ p, ∃ J, (J ∈ O ∧ IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) ∧
      ∀ k, key k = p → P k J := fun p => by
    obtain ⟨J, hJO, hJG⟩ := mem_closure_iff_nhds.1
      ((dense_iInter_of_Gδ (fun k : {k // key k = p} => hGδ k.1) fun k => hG k.1) ⟨_, h0⟩)
      (Subtype.val ⁻¹' O) (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
    exact ⟨J.1, ⟨hJO, J.2⟩, fun k hk => hGP k J (mem_iInter.1 hJG ⟨k, hk⟩)⟩
  choose J hJ hJP using key'
  exact ⟨J, hJ, fun k => hJP _ k rfl⟩

variable {n : ℕ} {Q : MultiDiagram n} (Δ : MultiAnalyticData Q) {ι : Type*} [Countable ι]

/-- **Paths near the complex structure in countably many generic sets.** -/
theorem exists_paths
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)))
    (P : ι → ∀ i j, i < j → (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop)
    (hP : ∀ a i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (P a i j h)) :
    ∃ J : Fin n → Fin n → EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ)
        (SymmetricProductSpace Q.Surface Q.d),
      ∀ i j (h : i < j), J i j ∈ O ∧ (Δ.pairData i j h.ne).IsPath (J i j) ∧
        ∀ a, P a i j h (J i j) := by
  have hne : (⟨0, by linarith [Q.two_le]⟩ : Fin n) ≠ ⟨1, Q.two_le⟩ := by simp [Fin.ext_iff]
  obtain ⟨J, hJ, hJP⟩ := exists_paths_of_common_data (d := Q.d)
    (Δ.pairData _ _ hne).isOpen_nearDiagonal (Δ.pairData _ _ hne).diagonal_subset hO
    (fun k : ι × {p : Fin n × Fin n // p.1 < p.2} => k.2.1)
    (fun k => (Δ.pairData k.2.1.1 k.2.1.2 k.2.2.ne).exists_isNearlySymmetric)
    (fun k => hP k.1 k.2.1.1 k.2.1.2 k.2.2)
  exact ⟨fun i j => J (i, j), fun i j h =>
    ⟨(hJ (i, j)).1, (hJ (i, j)).2, fun a => hJP (a, ⟨(i, j), h⟩)⟩⟩

/-- **Families over the triangles in countably many generic sets.** -/
theorem exists_families
    {J : Fin n → Fin n → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    (hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j))
    (P : ι → Fin n → Fin n → Fin n → (ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop)
    (hP : ∀ a i j l, i < j → j < l → HoldsForGenericTriangleFamily (range ∘ Q.curve i)
      (range ∘ Q.curve j) (range ∘ Q.curve l) Δ.marked Δ.nearDiagonal Δ.metric
      (J i j) (J j l) (J i l) (P a i j l)) :
    ∃ K : Fin n → Fin n → Fin n → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x,
      ∀ a i j l, i < j → j < l → P a i j l (K i j l) := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  have key : ∀ i j l, ∃ K : ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x,
      i < j → j < l → ∀ a, P a i j l K := fun i j l => by
    by_cases h : i < j ∧ j < l
    · obtain ⟨hij, hjl⟩ := h
      obtain ⟨⟨K, hK⟩, G, -, hG, hGP⟩ := holdsForGenericTriangleFamily_forall (hJ₀ i j).1
        (hJ₀ j l).1 (hJ i j hij) (hJ j l hjl) (hJ i l (hij.trans hjl))
        (fun a => hP a i j l hij hjl) 1 le_rfl
      obtain ⟨K', -, hK'⟩ := mem_closure_iff.1 (hG ⟨K, hK⟩) univ isOpen_univ trivial
      exact ⟨K'.1, fun _ _ => hGP K' hK'⟩
    · exact ⟨fun _ => complexStructurePath _ 0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose K hK using key
  exact ⟨K, fun a i j l h₁ h₂ => hK i j l h₁ h₂ a⟩

end FloerAnalysis.HS
