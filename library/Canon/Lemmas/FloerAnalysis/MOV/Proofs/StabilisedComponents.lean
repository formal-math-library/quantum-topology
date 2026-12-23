/-
Components of a stabilised surface off one of the new circles.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ChartComplement
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Components after a stabilisation

A homeomorphism of a space without a point onto another one without two closed sets carries the
components off some closed set to components: the component of the omitted point gains what
remains of the second set.

## Main results

* `FloerAnalysis.MOV.existsUnique_component_stabilised`.
-/

open Set Topology

namespace FloerAnalysis.MOV

/-- Exactly one of the named points lies in each component off the carried set and the first
omitted set when this holds before for the carried set. -/
theorem existsUnique_component_stabilised {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [LocallyConnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : OpenPartialHomeomorph X Y) {p : X} (hsrc : f.source = {p}ᶜ)
    {Γ : Set X} (hΓ : IsClosed Γ) (hpΓ : p ∉ Γ) {A B : Set Y} (htgt : f.target = (A ∪ B)ᶜ)
    (hA : IsClosed A) (hB : B \ A ⊆ closure f.target)
    (hconn : ∀ C : Set X, IsOpen C → IsPreconnected C → IsPreconnected (C \ {p}))
    {ι : Type*} {w : ι → X} (hwp : ∀ m, w m ≠ p)
    (hw : ∀ x ∉ Γ, ∃! m, w m ∈ connectedComponentIn Γᶜ x) :
    ∀ y ∉ f '' Γ ∪ A, ∃! m, f (w m) ∈ connectedComponentIn (f '' Γ ∪ A)ᶜ y := by
  classical
  have hΓs : Γ ⊆ f.source := fun x hx => hsrc ▸ fun h => hpΓ (h ▸ hx)
  have hΓt : ∀ y ∈ f '' Γ, y ∈ f.target := fun y ⟨x, hx, he⟩ => he ▸ f.map_source (hΓs hx)
  set O := (f '' Γ ∪ A)ᶜ with hO
  set C : X → Set X := fun x => connectedComponentIn Γᶜ x
  have hCo : ∀ x, IsOpen (C x) := fun x => hΓ.isOpen_compl.connectedComponentIn
  have hCs : ∀ x, C x \ {p} ⊆ f.source := fun x z hz => hsrc ▸ hz.2
  set T : X → Set Y := fun x =>
    f '' (C x \ {p}) ∪ {y | p ∈ C x ∧ y ∈ B \ A}
  have hnotA : ∀ y ∈ f.target, y ∉ A := fun y hy h => (htgt ▸ hy : y ∈ (A ∪ B)ᶜ) (.inl h)
  have hTO : ∀ x, T x ⊆ O := fun x y hy => by
    rcases hy with ⟨z, hz, rfl⟩ | ⟨-, hyB⟩
    · rintro (⟨z', hz', he⟩ | h)
      · exact connectedComponentIn_subset _ _ hz.1
          (f.injOn (hΓs hz') (hCs x hz) he ▸ hz')
      · exact hnotA _ (f.map_source (hCs x hz)) h
    · rintro (h | h)
      · exact (htgt ▸ hΓt y h : y ∈ (A ∪ B)ᶜ) (.inr hyB.1)
      · exact hyB.2 h
  -- near the part of the second set the values come from near the omitted point
  have hnear : ∀ x, p ∈ C x → ∀ y ∈ B \ A, ∀ᶠ y' in 𝓝 y, y' ∈ T x := fun x hp y hy => by
    obtain ⟨W, hW, hWt, hWN⟩ := Stab.exists_isOpen_compl_target f hsrc (hCo x) hp
    filter_upwards [hW.mem_nhds (hWt fun h => (htgt ▸ h : y ∈ (A ∪ B)ᶜ) (.inr hy.1)),
      hA.isOpen_compl.mem_nhds hy.2] with y' hy'W hy'A
    by_cases ht : y' ∈ f.target
    · exact .inl ⟨f.symm y', ⟨hWN y' ⟨hy'W, ht⟩, fun h => (hsrc ▸ f.map_target ht :
        f.symm y' ∈ ({p} : Set X)ᶜ) h⟩, f.right_inv ht⟩
    · rw [htgt, mem_compl_iff, not_not] at ht
      exact .inr ⟨hp, ht.resolve_left hy'A, hy'A⟩
  have hTopen : ∀ x, IsOpen (T x) := fun x => isOpen_iff_mem_nhds.2 fun y hy => by
    rcases hy with hy | ⟨hp, hy⟩
    · exact Filter.mem_of_superset ((f.isOpen_image_of_subset_source
        ((hCo x).sdiff isClosed_singleton) (hCs x)).mem_nhds hy) subset_union_left
    · exact hnear x hp y hy
  have hTconn : ∀ x, IsPreconnected (T x) := fun x => by
    refine ((hconn _ (hCo x) isPreconnected_connectedComponentIn).image f
      (f.continuousOn.mono (hCs x))).subset_closure subset_union_left
        (union_subset subset_closure ?_)
    rintro y ⟨hp, hy⟩
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨y', ⟨hy'N, hy'T⟩, hy't⟩ := mem_closure_iff_nhds.1 (hB hy) _
      (Filter.inter_mem hN (hnear x hp y hy))
    refine ⟨y', hy'N, hy'T.resolve_right fun h => ?_⟩
    exact (htgt ▸ hy't : y' ∈ (A ∪ B)ᶜ) (.inr h.2.1)
  have hcover : ∀ y ∈ O, ∃ x ∈ Γᶜ, y ∈ T x := fun y hy => by
    by_cases ht : y ∈ f.target
    · have hx : f.symm y ∉ Γ := fun h => hy (.inl ⟨_, h, f.right_inv ht⟩)
      exact ⟨_, hx, .inl ⟨f.symm y, ⟨mem_connectedComponentIn hx, fun h => (hsrc ▸ f.map_target ht :
        f.symm y ∈ ({p} : Set X)ᶜ) h⟩, f.right_inv ht⟩⟩
    · rw [htgt, mem_compl_iff, not_not] at ht
      exact ⟨p, hpΓ, .inr ⟨mem_connectedComponentIn hpΓ,
        ht.resolve_left fun h => hy (.inr h), fun h => hy (.inr h)⟩⟩
  have hsame : ∀ x x', (T x ∩ T x').Nonempty → C x = C x' := fun x x' ⟨y, h, h'⟩ => by
    have hmeet : (C x ∩ C x').Nonempty := by
      rcases h with ⟨z, hz, rfl⟩ | ⟨hp, hy⟩ <;> rcases h' with ⟨z', hz', he⟩ | ⟨hp', hy'⟩
      · exact ⟨z, hz.1, f.injOn (hCs x' hz') (hCs x hz) he ▸ hz'.1⟩
      · exact absurd (htgt ▸ f.map_source (hCs x hz) : f z ∈ (A ∪ B)ᶜ) fun h => h (.inr hy'.1)
      · exact absurd (he ▸ htgt ▸ f.map_source (hCs x' hz') : y ∈ (A ∪ B)ᶜ)
          fun h => h (.inr hy.1)
      · exact ⟨p, hp, hp'⟩
    obtain ⟨z, hz, hz'⟩ := hmeet
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
  have hT : ∀ x x', C x = C x' → T x = T x' := fun x x' h => by simp only [T, h]
  intro y hy
  obtain ⟨x, hx, hyx⟩ := hcover y hy
  have hcomp : connectedComponentIn O y = T x := by
    refine Subset.antisymm ?_ ((hTconn x).subset_connectedComponentIn hyx (hTO x))
    set R := ⋃ x' ∈ {x' | C x' ≠ C x}, T x'
    have hR : IsOpen R := isOpen_biUnion fun x' _ => hTopen x'
    have hsub : connectedComponentIn O y ⊆ T x ∪ R := fun v hv => by
      obtain ⟨x', -, hv'⟩ := hcover v (connectedComponentIn_subset _ _ hv)
      by_cases h : C x' = C x
      · exact .inl (hT x' x h ▸ hv')
      · exact .inr (mem_biUnion h hv')
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hTopen x) hR ?_ hsub
      ⟨y, mem_connectedComponentIn hy, hyx⟩
    refine disjoint_left.2 fun v hv hvR => ?_
    obtain ⟨x', hx', hv'⟩ := mem_iUnion₂.1 hvR
    exact hx' (hsame x' x ⟨v, hv', hv⟩)
  rw [hcomp]
  have hiff : ∀ m, f (w m) ∈ T x ↔ w m ∈ C x := fun m => by
    refine ⟨fun h => ?_, fun h => .inl ⟨w m, ⟨h, hwp m⟩, rfl⟩⟩
    rcases h with ⟨z, hz, he⟩ | ⟨-, hB'⟩
    · exact f.injOn (hCs x hz) (hsrc ▸ hwp m) he ▸ hz.1
    · exact absurd (htgt ▸ f.map_source (hsrc ▸ hwp m) : f (w m) ∈ (A ∪ B)ᶜ)
        fun h => h (.inr hB'.1)
  simpa only [hiff] using hw x hx

end FloerAnalysis.MOV
