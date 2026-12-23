import Canon.Bridge.Proofs.CraneYetter.Moves.Invariance
import Canon.Bridge.Proofs.CraneYetter.Moves.Renaming
import Canon.Bridge.Proofs.Stellar.Linked

/-!
# The sum along a chain of starrings of edges

A carried complex has the value `x` over a cycle `z` of its base when it is the complex of good
4-simplices and has a cycle over `z` with values `±1` whose positive tuples have the sum `x`.
Starring an edge, being a chain of bistellar moves, and renaming the vertices keep this property
in both directions, so linked complexes share it.

## Main definitions and results

* `CraneYetter.Bridge.HasValue`: the property.
* `CraneYetter.Bridge.hasValue_iff_of_linked`: linked complexes share it.
-/

open CategoryTheory Canon Canon.StateSum Canon.Pachner Function

namespace CraneYetter.Bridge

universe w v u i t t'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  [Fintype ι] [Nonempty ι] [DecidableEq ι] {J : ι → C}
  {U : Type t} [LinearOrder U] {Z : Type t'} [DecidableEq Z]

variable (k J) in
/-- The carried complex `A` has the value `x` over the cycle `z` of its base `K`. -/
def HasValue (φ : U → Z) (z : (Fin 5 → Z) →₀ ℤ) (x : k)
    (A : Set (Finset U)) : Prop :=
  ∃ (F : Finset (Finset U)) (σ : Finset U → ℤˣ) (c : (Fin 5 → U) →₀ ℤ),
    A = complexOf F ∧ IsGoodFacets F ∧
      Stellar.IsCycle A c ∧ Stellar.push φ c = z ∧ IsSignChain F σ c ∧
      facetSum k J (positiveTuples c) = x

/-- A member of the complex of 4-simplices has at most five vertices. -/
theorem card_le_of_mem_complexOf {F : Finset (Finset U)} (h : IsGoodFacets F) :
    ∀ s ∈ complexOf F, s.card ≤ 4 + 1 := by
  rintro s (rfl | ⟨f, hf, hs⟩)
  · simp
  · exact (Finset.card_le_card hs).trans (h.card_eq f hf).le

/-- Starring an edge does not change the sum of the positive tuples. -/
theorem facetSum_starChain (hJ : IsCompleteSimpleFamily k J) (hN : familyDimension k J ≠ 0)
    {F : Finset (Finset U)} {σ : Finset U → ℤˣ} {c : (Fin 5 → U) →₀ ℤ} {u v w : U}
    (hF : IsGoodFacets F) (hc : Stellar.IsCycle (complexOf F) c) (hσ : IsSignChain F σ c)
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) (hw : ∀ f ∈ F, w ∉ f)
    (hedge : ∃ f ∈ F, {u, v} ⊆ f) :
    IsGoodFacets (starFacets F u v w) ∧
      IsSignChain (starFacets F u v w) (starSign σ u v w) (Stellar.starChain u v w c) ∧
      facetSum k J (positiveTuples (Stellar.starChain u v w c)) =
        facetSum k J (positiveTuples c) := by
  have hs := hσ.starChain huv hwu hwv hw
  have hco := hσ.isCoherent hF.toPseudo hc
  refine ⟨(hF.star huv hw hedge hco).1, hs, ?_⟩
  rw [hs.positiveTuples_eq, hσ.positiveTuples_eq]
  exact facetSum_starFacets hJ hN hF huv hw hedge hco

/-- Renaming the vertices does not change the sum of the positive tuples. -/
theorem facetSum_push (hJ : IsCompleteSimpleFamily k J) {W : Type*} [LinearOrder W]
    {F : Finset (Finset U)} {σ : Finset U → ℤˣ} {c : (Fin 5 → U) →₀ ℤ} {g : U → W}
    (hg : Set.InjOn g (Stellar.verts (complexOf F))) (hF : IsGoodFacets F)
    (hc : Stellar.IsCycle (complexOf F) c) (hσ : IsSignChain F σ c) :
    IsGoodFacets (F.image (Finset.image g)) ∧
      Stellar.IsCycle (complexOf (F.image (Finset.image g))) (Stellar.push g c) ∧
      ∃ σ', IsSignChain (F.image (Finset.image g)) σ' (Stellar.push g c) ∧
        facetSum k J (positiveTuples (Stellar.push g c)) = facetSum k J (positiveTuples c) := by
  have hsub : ∀ f ∈ F, ↑f ⊆ Stellar.verts (complexOf F) := fun f hf x hx =>
    ⟨f, mem_complexOf hf, hx⟩
  have hgood := hF.image hg hsub
  have hc' : Stellar.IsCycle (complexOf (F.image (Finset.image g))) (Stellar.push g c) :=
    hc.push g fun s hs => complexOf_image (F := F) g ▸ Set.mem_image_of_mem _ hs
  obtain ⟨σ', hσ'⟩ := exists_isSignChain hgood.card_eq hc' fun f hf => by
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.1 hf
    let t : Fin 5 → U := ⇑(f₀.orderEmbOfFin (hF.card_eq f₀ hf₀))
    have ht : Finset.univ.image t = f₀ := Finset.image_orderEmbOfFin_univ _ _
    have hunit : IsUnit (c t) := by
      rw [(hσ t).1 ⟨(f₀.orderEmbOfFin _).injective, ht.symm ▸ hf₀⟩]
      exact Units.isUnit _
    refine ⟨g ∘ t, by rw [← Finset.image_image, ht], ?_⟩
    rw [Pachner.push_apply_eq fun t' he hne => ?_]
    · exact hunit
    by_contra h'
    have hv : ∀ {s : Fin 5 → U}, c s ≠ 0 → ∀ i, s i ∈ Stellar.verts (complexOf F) :=
      fun {s} hs i => ⟨_, hc.image_mem s (Finsupp.mem_support_iff.2 hs),
        Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
    exact hne (funext fun i => hg (hv h' i) (hv hunit.ne_zero i) (congrFun he i))
  refine ⟨hgood, hc', σ', hσ', ?_⟩
  rw [positiveTuples_push hc hg]
  refine facetSum_image hJ (hσ.positiveTuples_eq ▸
    hF.toPseudo.isClosed_orientedTuples (hσ.isCoherent hF.toPseudo hc)) (hg.mono fun x hx => ?_)
  obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.1 hx
  exact ⟨_, hc.image_mem t (Finset.mem_filter.1 ht).1, hxt⟩

variable {car : U → Finset Z} {K : Set (Finset Z)} {φ : U → Z} {z : (Fin 5 → Z) →₀ ℤ} {x : k}

/-- Starring an edge keeps the value in both directions. -/
theorem hasValue_starEdge_iff (hJ : IsCompleteSimpleFamily k J) (hN : familyDimension k J ≠ 0)
    (hK : ∀ M ∈ K, M.card ≤ 4 + 1) (hφ : ∀ y, φ y ∈ car y) {A : Set (Finset U)} {u v w : U}
    (hA : Stellar.IsComplex A) (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hw : w ∉ Stellar.verts A) (hcw : car u ∪ car v ⊆ car w)
    (hc' : Stellar.Carried car K (Stellar.starEdge u v w A)) :
    HasValue k J φ z x (Stellar.starEdge u v w A) ↔ HasValue k J φ z x A := by
  by_cases hedge : {u, v} ∈ A
  swap
  · rw [Stellar.starEdge_eq_self (fun s hs hsub => hedge (hA.mono hs hsub)) hw]
  set π := update id w u
  have hpush : ∀ {d : (Fin 5 → U) →₀ ℤ}, Stellar.IsCycle (Stellar.starEdge u v w A) d →
      Stellar.push φ d = Stellar.push φ (Stellar.push π d) := fun {d} hd => by
    rw [Stellar.push_push]
    refine hd.push_eq_push hK hc' (fun y _ => hφ y) fun y _ => ?_
    rcases eq_or_ne y w with rfl | hy
    · simpa [π] using hcw (Finset.mem_union_left _ (hφ u))
    · simpa [π, update_of_ne hy] using hφ y
  have hπ : ∀ {c : (Fin 5 → U) →₀ ℤ}, Stellar.IsCycle A c →
      Stellar.push π (Stellar.starChain u v w c) = c := fun {c} hc => by
    rw [Stellar.IsCycle.push_starChain hc huv (by simp [π, update_of_ne hwu.symm])]
    conv_rhs => rw [← Stellar.push_id c]
    exact Stellar.push_congr fun s hs => funext fun i => update_of_ne
      (fun e => hw ⟨_, hc.image_mem s hs, Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩⟩) _ _
  constructor
  · rintro ⟨G, σ', d, hG, hgood, hd, hz, hσ', hx⟩
    obtain ⟨F, rfl, h5, hwF, hedgeF, rfl⟩ :=
      exists_complexOf_of_starEdge hA huv hw hedge hgood.toPseudo hG
    have hgoodF := IsGoodFacets.of_starFacets huv hwF h5 hgood
    have hc := Stellar.IsCycle.push_update hd hA
    obtain ⟨σ, hσ⟩ := exists_isSignChain h5 hc (isUnit_push_update h5 huv hwu hwv hwF (hG ▸ hd)
      fun g hg => by
        have ht := Finset.image_orderEmbOfFin_univ g (hgood.card_eq g hg)
        refine ⟨_, ht, ?_⟩
        rw [(hσ' _).1 ⟨(g.orderEmbOfFin _).injective, ht.symm ▸ hg⟩]
        exact Units.isUnit _)
    obtain ⟨-, -, hsum⟩ := facetSum_starChain hJ hN hgoodF hc hσ huv hwu hwv hwF hedgeF
    have hd' : Stellar.starChain u v w (Stellar.push π d) = d :=
      (Stellar.IsCycle.bijOn_push_update hA (card_le_of_mem_complexOf hgoodF) huv hwu hwv hw).injOn
        (hc.starChain huv hwu hwv hw) hd (hπ hc)
    refine ⟨F, σ, _, rfl, hgoodF, hc, (hpush hd).symm.trans hz, hσ, ?_⟩
    rw [← hsum, hd', hx]
  · rintro ⟨F, σ, c, rfl, hgood, hc, hz, hσ, hx⟩
    have hwF : ∀ f ∈ F, w ∉ f := fun f hf hwf => hw ⟨f, mem_complexOf hf, hwf⟩
    have hedgeF : ∃ f ∈ F, {u, v} ⊆ f := hedge.resolve_left (by simp)
    obtain ⟨hgood', hσ', hsum⟩ := facetSum_starChain hJ hN hgood hc hσ huv hwu hwv hwF hedgeF
    have hd := hc.starChain huv hwu hwv hw
    exact ⟨_, _, _, (complexOf_starFacets huv hwF).symm, hgood', hd,
      by rw [hpush hd, hπ hc, hz], hσ', hsum.trans hx⟩

/-- Renaming with growing carriers keeps the value in both directions. -/
theorem hasValue_image_iff (hJ : IsCompleteSimpleFamily k J) (hK : ∀ M ∈ K, M.card ≤ 4 + 1)
    (hφ : ∀ y, φ y ∈ car y) {A : Set (Finset U)} {e : U → U}
    (he : Set.InjOn e (Stellar.verts A)) (hcar : ∀ y ∈ Stellar.verts A, car y ⊆ car (e y))
    (hc' : Stellar.Carried car K (Finset.image e '' A)) :
    HasValue k J φ z x (Finset.image e '' A) ↔ HasValue k J φ z x A := by
  constructor
  · rintro ⟨G, σ', d, hG, hgood, hd, hz, hσ', hx⟩
    rcases isEmpty_or_nonempty U with hU | hU
    · obtain ⟨s, hs, -⟩ : ∅ ∈ Finset.image e '' A := by rw [hG]; exact Or.inl rfl
      have hAe : Finset.image e '' A = A := by
        ext r
        rw [Finset.eq_empty_of_isEmpty r]
        exact ⟨fun _ => Finset.eq_empty_of_isEmpty s ▸ hs,
          fun h => ⟨s, hs, Finset.eq_empty_of_isEmpty _⟩⟩
      rw [hAe] at hG hd
      exact ⟨G, σ', d, hG, hgood, hd, hz, hσ', hx⟩
    set g := invFunOn e (Stellar.verts A)
    have hge : ∀ y ∈ Stellar.verts A, g (e y) = y := fun y hy => he.leftInvOn_invFunOn hy
    have hvert : ∀ y ∈ Stellar.verts (complexOf G), ∃ a ∈ Stellar.verts A, e a = y := by
      rintro y ⟨s, hs, hy⟩
      rw [← hG] at hs
      obtain ⟨r, hr, rfl⟩ := hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨a, ⟨r, hr, ha⟩, rfl⟩
    have hg : Set.InjOn g (Stellar.verts (complexOf G)) := fun y hy y' hy' h => by
      obtain ⟨a, ha, rfl⟩ := hvert y hy
      obtain ⟨a', ha', rfl⟩ := hvert y' hy'
      rw [hge a ha, hge a' ha'] at h
      rw [h]
    have hA' : A = complexOf (G.image (Finset.image g)) := by
      rw [complexOf_image, ← hG, Set.image_image]
      conv_lhs => rw [← Set.image_id A]
      refine Set.image_congr fun s hs => ?_
      rw [id, Finset.image_image]
      conv_lhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr fun y hy => (hge y ⟨s, hs, hy⟩).symm
    rw [hG] at hd
    obtain ⟨hgood', hc, σ, hσ, hsum⟩ := facetSum_push hJ hg hgood hd hσ'
    rw [← hA'] at hc
    have hed : Stellar.push e (Stellar.push g d) = d := by
      rw [Stellar.push_push]
      conv_rhs => rw [← Stellar.push_id d]
      refine Stellar.push_congr fun s hs => funext fun i => ?_
      obtain ⟨a, ha, hai⟩ := hvert (s i)
        ⟨_, hd.image_mem s hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
      simp only [Function.comp_apply, id, ← hai, hge a ha]
    refine ⟨_, σ, _, hA', hgood', hc, ?_, hσ, hsum.trans hx⟩
    rw [← push_eq_push_image hc he hcar hK hc' hφ, hed, hz]
  · rintro ⟨F, σ, c, rfl, hgood, hc, hz, hσ, hx⟩
    obtain ⟨hgood', hd, σ', hσ', hsum⟩ := facetSum_push hJ he hgood hc hσ
    refine ⟨_, σ', _, (complexOf_image e).symm, hgood', ?_,
      by rw [push_eq_push_image hc he hcar hK hc' hφ, hz], hσ', hsum.trans hx⟩
    rwa [← complexOf_image]

/-- Linked complexes share their values. -/
theorem hasValue_iff_of_linked (hJ : IsCompleteSimpleFamily k J)
    (hN : familyDimension k J ≠ 0) (hK : ∀ M ∈ K, M.card ≤ 4 + 1) (hφ : ∀ y, φ y ∈ car y)
    {A B : Set (Finset U)} (h : Stellar.Linked car K A B) :
    HasValue k J φ z x A ↔ HasValue k J φ z x B := by
  induction h with
  | rel A B hstep =>
    cases hstep with
    | edge u v w hA huv hwu hwv hw hcw hc hc' =>
      exact (hasValue_starEdge_iff hJ hN hK hφ hA huv hwu hwv hw hcw.ge hc').symm
    | rename e hA he hcar hc hc' =>
      exact (hasValue_image_iff hJ hK hφ he (fun x hx => (hcar x hx).ge) hc').symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end CraneYetter.Bridge
