import Canon.Lemmas.Disproofs.FactorizationHomology.AtInfinity
import Canon.Lemmas.Disproofs.FactorizationHomology.InfinityTheory
import Canon.Lemmas.Disproofs.FactorizationHomology.Telescope

/-!
# Telescopes that are not contractible at infinity

Let `g : V → V` be an open embedding and `C` a compact subset of `V`.  Suppose that a map of the
complement of `g '' C` to the complement of `C` moves only the points of a compact set, and that
some loop that avoids the range of `g` is not null-homotopic in the complement of `g '' C` in the
one-point compactification of `V`.  Then the telescope of `g` is not contractible at infinity: the
images of the loop in the successive copies of `V` tend to infinity, but none of them is
null-homotopic in the complement of the first copy of `C`.

## Main result

* `Disproofs.not_contractibleAtInfinity_of_telescope`.
-/

open Set Topology OnePoint unitInterval Function

namespace Disproofs

/-- A map between subspaces sends null-homotopic loops to null-homotopic loops. -/
theorem exists_homotopic_refl_of_mapsTo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} {f : X → Y} (hf : ContinuousOn f S) (hST : MapsTo f S T) {c : I → X}
    (h : ∃ (x : S) (γ : Path x x), (∀ s, (γ s : X) = c s) ∧ γ.Homotopic (.refl x)) :
    ∃ (y : T) (δ : Path y y), (∀ s, (δ s : Y) = f (c s)) ∧ δ.Homotopic (.refl y) := by
  obtain ⟨x, γ, hγ, hγ'⟩ := h
  let F : C(S, T) := ⟨hST.restrict f S T, hf.mapsToRestrict hST⟩
  exact ⟨F x, γ.map F.continuous, fun s => congrArg f (hγ s), hγ'.map F⟩

/-- Let `φ` be an open embedding of `V` and `r` a map of `V` to itself that is continuous outside
the closed set `K` and the identity outside the set `Q`, whose image is closed.  The map that is `r`
on the copy of `V` and the identity elsewhere is continuous outside the copy of `K`. -/
theorem continuousOn_extend_comp {V X : Type*} [TopologicalSpace V] [TopologicalSpace X]
    {φ : V → X} (hφ : IsOpenEmbedding φ) {K Q : Set V} (hK : IsClosed K) (hQ : IsClosed (φ '' Q))
    {r : V → V} (hr : ContinuousOn r Kᶜ) (hrQ : EqOn r id Qᶜ) :
    ContinuousOn (extend φ (φ ∘ r) id) (φ '' K)ᶜ := by
  refine continuousOn_of_forall_continuousAt fun p hp => ?_
  by_cases h : p ∈ φ '' Q
  · obtain ⟨v, -, rfl⟩ := h
    rw [← hφ.continuousAt_iff, extend_comp hφ.injective]
    exact hφ.continuous.continuousAt.comp
      (hr.continuousAt (hK.isOpen_compl.mem_nhds fun hv => hp (mem_image_of_mem φ hv)))
  · refine continuousAt_id.congr (Filter.eventually_of_mem (hQ.isOpen_compl.mem_nhds h) ?_)
    intro q hq
    by_cases hq' : ∃ v, φ v = q
    · obtain ⟨v, rfl⟩ := hq'
      rw [hφ.injective.extend_apply, comp_apply, hrQ fun hv => hq (mem_image_of_mem φ hv)]
      rfl
    · rw [extend_apply' _ _ _ hq']

/-- If the map `r` sends the complement of `K` to the complement of `C`, then so does the map that
is `r` on a copy of the space and the identity elsewhere, for the copies of `K` and `C`. -/
theorem mapsTo_extend_comp {V X : Type*} {φ : V → X} (hφ : Injective φ) {K C : Set V} {r : V → V}
    (hr : MapsTo r Kᶜ Cᶜ) : MapsTo (extend φ (φ ∘ r) id) (φ '' K)ᶜ (φ '' C)ᶜ := by
  intro p hp
  by_cases h : ∃ v, φ v = p
  · obtain ⟨v, rfl⟩ := h
    rw [hφ.extend_apply, comp_apply, mem_compl_iff, hφ.mem_set_image]
    exact hr fun hv => hp (mem_image_of_mem φ hv)
  · rw [extend_apply' _ _ _ h]
    exact fun ⟨v, _, hv⟩ => h ⟨v, hv⟩

variable {V M : Type*} [TopologicalSpace V] [TopologicalSpace M]

/-- **Endless knotting.**  A telescope is not contractible at infinity if some loop outside the
range of `g` is not null-homotopic outside the image `K` of a compact set `C`, and the complement of
`K` can be mapped to the complement of `C` by a map that moves only the points of a compact set. -/
theorem not_contractibleAtInfinity_of_telescope [T2Space M] {g : V → V} {ι : ℕ → V → M}
    (hι : ∀ i, IsOpenEmbedding (ι i)) (hs : ∀ i x, ι (i + 1) (g x) = ι i x)
    (hu : ⋃ i, range (ι i) = univ) {C K Q : Set V} (hC : IsCompact C) (hK : g '' C = K)
    (hQ : IsCompact Q) {r : V → V} (hr : ContinuousOn r Kᶜ) (hrC : MapsTo r Kᶜ Cᶜ)
    (hrQ : EqOn r id Qᶜ) {x : ↥((↑) '' K : Set (OnePoint V))ᶜ} (γ : Path x x)
    (hγ : ∀ s, ∃ v ∉ range g, (v : OnePoint V) = γ s) (hγ' : ¬ γ.Homotopic (.refl x)) :
    ¬ ContractibleAtInfinity M := by
  subst hK
  intro hM
  choose c hc hcγ using hγ
  have hcc : Continuous c := by
    rw [isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (continuous_subtype_val.comp γ.continuous).congr fun s => (hcγ s).symm
  have hm : Monotone fun i => range (ι i) := by
    simpa only [image_univ] using monotone_image_telescope hs (mapsTo_univ g univ)
  have hsC (i : ℕ) : ι (i + 1) '' (g '' C) = ι i '' C := by
    rw [image_image]
    exact image_congr fun x _ => hs i x
  have hgC : IsClosed (g '' C) := by
    have : IsClosed (ι 1 ⁻¹' (ι 0 '' C)) :=
      (hC.image (hι 0).continuous).isClosed.preimage (hι 1).continuous
    rwa [← hsC, preimage_image_eq _ (hι 1).injective] at this
  have hcl {K : Set V} (hK : IsCompact K) (i : ℕ) :
      IsClosed ((↑) '' (ι i '' K) : Set (OnePoint M)) :=
    isClosed_image_coe.2 ⟨(hK.image (hι i).continuous).isClosed, hK.image (hι i).continuous⟩
  -- far away, the loop is null-homotopic outside the first copy of `C`
  obtain ⟨U, hU, h⟩ := hM.exists_forall_homotopic_refl
    ((hcl hC 0).isOpen_compl.mem_nhds infty_notMem_image_coe)
  obtain ⟨K, ⟨-, hK⟩, hKU⟩ := hasBasis_nhds_infty.mem_iff.1 hU
  obtain ⟨k, hk⟩ := hK.elim_directed_cover (fun i => range (ι i)) (fun i => (hι i).isOpen_range)
    (hu ▸ subset_univ K) hm.directed_le
  have hck {j : ℕ} (hj : j ≤ k) (s : I) : ι (k + 1) (c s) ∉ range (ι j) := fun h' => by
    obtain ⟨v, hv⟩ := hm hj h'
    rw [← hs k v] at hv
    exact hc s ⟨v, (hι _).injective hv⟩
  have hloop {j : ℕ} (hj : j ≤ k) : ∃ (y : ↥((↑) '' (ι j '' C) : Set (OnePoint M))ᶜ)
      (δ : Path y y), (∀ s, (δ s : OnePoint M) = ι (k + 1) (c s)) ∧ δ.Homotopic (.refl y) := by
    induction j with
    | zero =>
      let p (s : I) : ↥((↑) '' (ι 0 '' C) : Set (OnePoint M))ᶜ :=
        ⟨ι (k + 1) (c s), fun ⟨_, ⟨v, _, hv⟩, hv'⟩ =>
          hck hj s ⟨v, hv.trans (OnePoint.coe_injective hv')⟩⟩
      have hp : Continuous p :=
        (continuous_coe.comp ((hι _).continuous.comp hcc)).subtype_mk _
      have hp1 : p 1 = p 0 := by
        have h01 : c 1 = c 0 := OnePoint.coe_injective (by rw [hcγ, hcγ, γ.source, γ.target])
        exact Subtype.ext (congrArg (fun v => (ι (k + 1) v : OnePoint M)) h01)
      exact ⟨p 0, ⟨⟨p, hp⟩, rfl, hp1⟩, fun s => rfl, h _ _ fun s => hKU (.inl
        (mem_image_of_mem _ fun hs => hck le_rfl s (hk hs)))⟩
    | succ j ih =>
      -- change the homotopy in the next copy of `V` so that it avoids the next copy of `C`
      have hφ := isOpenEmbedding_coe.comp (hι (j + 1))
      have hφC : (↑) ∘ ι (j + 1) '' (g '' C) = ((↑) '' (ι j '' C) : Set (OnePoint M)) := by
        rw [image_comp, hsC]
      have hρ := continuousOn_extend_comp hφ hgC (by rw [image_comp]; exact hcl hQ _) hr hrQ
      have hρC := mapsTo_extend_comp hφ.injective hrC
      rw [hφC] at hρ hρC
      rw [← image_comp]
      obtain ⟨y, δ, hδ, hδ'⟩ :=
        exists_homotopic_refl_of_mapsTo hρ hρC (ih (Nat.le_of_succ_le hj))
      refine ⟨y, δ, fun s => (hδ s).trans (extend_apply' _ _ _ ?_), hδ'⟩
      rintro ⟨v, hv⟩
      exact hck hj s ⟨v, OnePoint.coe_injective hv⟩
  -- the collapse to the last copy of `V` gives a contradiction
  have hcol : MapsTo (collapse (ι (k + 1))) ((↑) '' (ι k '' C))ᶜ ((↑) '' (g '' C))ᶜ := by
    rintro p hp ⟨v, hv, hv'⟩
    rw [eq_comm, collapse_eq_coe_iff (hι _).injective] at hv'
    rw [hv', ← hsC] at hp
    exact hp (mem_image_of_mem _ (mem_image_of_mem _ hv))
  obtain ⟨y, δ, hδ, hδ'⟩ := exists_homotopic_refl_of_mapsTo
    (continuous_collapse (hι (k + 1))).continuousOn hcol (hloop le_rfl)
  have hδγ (s : I) : δ s = γ s :=
    Subtype.ext ((hδ s).trans ((collapse_coe (hι _).injective _).trans (hcγ s)))
  obtain rfl : y = x := by rw [← δ.source, hδγ, γ.source]
  exact hγ' (by rwa [← Path.ext (funext hδγ)])

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
