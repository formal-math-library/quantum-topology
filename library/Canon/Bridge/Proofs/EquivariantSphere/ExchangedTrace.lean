/-
The exchange of discs of two crossing fills, read on the triangles.
-/
import Canon.Bridge.Proofs.EquivariantSphere.CrossingFills
import Canon.NormalSurfaces.BallJoins.Proofs.Crosscut
import Mathlib.Topology.Order.IntermediateValue

/-!
# The exchanged discs on the triangles

Let a common circle of two crossing fills cut each into two discs, one disc of the first meeting
the second fill in the circle alone.  The circle passes a crossing of the traces, and there each
trace passes from one of its discs to the other.  One disc of each fill make a set which is radial
near the rims over the parts of the traces in them.

## Main definitions

* `EquivariantSphere.IsDiscExchange`: the circle and the discs.

## Main results

* `EquivariantSphere.isDiscExchange_image`: the sets of an exchange of discs of spheres.
* `EquivariantSphere.IsDiscExchange.exists_crossing`,
  `EquivariantSphere.IsDiscExchange.isRadialNear`: the circle and the new set on the triangles.
* `EquivariantSphere.IsDiscExchange.crossing_side`,
  `EquivariantSphere.IsDiscExchange.crossing_side'`: the traces change their discs at the circle.
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*}

/-- A component `C` of the common points of `A` and `B` cuts `A` into `D`, `D'` and `B` into `E`,
`E'`, and `D` meets `B` in `C` alone. -/
structure IsDiscExchange (A B C D D' E E' : Set (V → ℝ)) : Prop where
  nonempty : C.Nonempty
  isClosed_left : IsClosed D
  isClosed_left' : IsClosed D'
  isClosed_right : IsClosed E
  isClosed_right' : IsClosed E'
  subset_inter : C ⊆ A ∩ B
  component : ∀ p ∈ C, connectedComponentIn (A ∩ B) p = C
  union_left : D ∪ D' = A
  inter_left : D ∩ D' = C
  union_right : E ∪ E' = B
  inter_right : E ∩ E' = C
  disc_inter : D ∩ B = C
  dense_left : C ⊆ closure (D \ C) ∩ closure (D' \ C)
  dense_right : C ⊆ closure (E \ C) ∩ closure (E' \ C)

variable {T : Set (Finset V)}

/-- The sets of an exchange of discs in the polyhedron. -/
theorem isDiscExchange_image {A B C D D' E E' : Set (polyhedron T)} (hne : C.Nonempty)
    (hC : C ⊆ A ∩ B) (hcomp : ∀ p ∈ C, connectedComponentIn (A ∩ B) p = C) (hD : IsClosed D)
    (hD' : IsClosed D') (hE : IsClosed E) (hE' : IsClosed E') (hA : IsCompact A)
    (hB : IsCompact B) (hAun : D ∪ D' = A) (hAint : D ∩ D' = C) (hBun : E ∪ E' = B)
    (hBint : E ∩ E' = C) (hDB : D ∩ B = C)
    (hchart : ∀ p ∈ C, ∃ ψ : (ℝ × ℝ) × ℝ → polyhedron T, IsOpenEmbedding ψ ∧ ψ 0 = p ∧
      (∀ v, ψ v ∈ A ↔ v.1.1 = 0) ∧ (∀ v, ψ v ∈ B ↔ v.1.2 = 0) ∧
      (∀ v, ψ v ∈ D ↔ v.1.1 = 0 ∧ 0 ≤ v.1.2) ∧ ∀ v, ψ v ∈ E ↔ v.1.2 = 0 ∧ 0 ≤ v.1.1) :
    IsDiscExchange (Subtype.val '' A) (Subtype.val '' B) (Subtype.val '' C) (Subtype.val '' D)
      (Subtype.val '' D') (Subtype.val '' E) (Subtype.val '' E') := by
  have hcl : ∀ {K W : Set (polyhedron T)}, IsCompact K → IsClosed W → W ⊆ K →
      IsClosed (Subtype.val '' W) := fun hK hW hsub =>
    ((hK.of_isClosed_subset hW hsub).image continuous_subtype_val).isClosed
  have himg : ∀ {s t : Set (polyhedron T)}, Subtype.val '' (s ∩ t) =
      Subtype.val '' s ∩ Subtype.val '' t := image_inter Subtype.val_injective
  -- both halves of a line through the centre reach it
  have hline : ∀ {W : Set (polyhedron T)} {ψ : (ℝ × ℝ) × ℝ → polyhedron T}, Continuous ψ →
      ∀ (f : ℝ → (ℝ × ℝ) × ℝ), Continuous f → f 0 = 0 → (∀ t, 0 < t → ψ (f t) ∈ W \ C) →
        (ψ 0 : V → ℝ) ∈ closure (Subtype.val '' W \ Subtype.val '' C) := by
    intro W ψ hψ f hf hf0 hW
    have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by simp
    have hk : Continuous fun t => (ψ (f t) : V → ℝ) :=
      continuous_subtype_val.comp (hψ.comp hf)
    have := map_mem_closure (f := fun t => (ψ (f t) : V → ℝ)) hk h0
      (t := Subtype.val '' W \ Subtype.val '' C) fun t ht => by
        rw [← image_sdiff Subtype.val_injective]
        exact mem_image_of_mem _ (hW t ht)
    simpa [hf0] using this
  refine ⟨hne.image _, hcl hA hD (hAun ▸ subset_union_left), hcl hA hD' (hAun ▸ subset_union_right),
    hcl hB hE (hBun ▸ subset_union_left), hcl hB hE' (hBun ▸ subset_union_right),
    himg ▸ image_mono hC, ?_, by rw [← image_union, hAun], by rw [← himg, hAint],
    by rw [← image_union, hBun], by rw [← himg, hBint], by rw [← himg, hDB], ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine Subset.antisymm (fun z hz => ?_) ?_
    · have hsub := connectedComponentIn_subset _ _ hz
      rw [← himg] at hsub
      obtain ⟨a, -, rfl⟩ := hsub
      refine mem_image_of_mem _ ((hcomp p hp).subset ?_)
      have hK := isPreconnected_connectedComponentIn (F := Subtype.val '' A ∩ Subtype.val '' B)
        (x := (p : V → ℝ))
      have hK' : IsPreconnected (Subtype.val ⁻¹'
          connectedComponentIn (Subtype.val '' A ∩ Subtype.val '' B) (p : V → ℝ) :
            Set (polyhedron T)) := by
        refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
        rwa [image_preimage_eq_of_subset]
        rw [← himg]
        exact (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
      refine hK'.subset_connectedComponentIn ?_ (fun b hb => ?_) hz
      · exact mem_connectedComponentIn ⟨mem_image_of_mem _ (hC hp).1, mem_image_of_mem _ (hC hp).2⟩
      · have := connectedComponentIn_subset _ _ hb
        rw [← himg, Subtype.val_injective.mem_set_image] at this
        exact this
    · refine (((hcomp p hp) ▸ isPreconnected_connectedComponentIn).image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hp) ?_
      rw [← himg]
      exact image_mono hC
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ψ, hψ, rfl, hψA, hψB, hψD, -⟩ := hchart p hp
    refine ⟨hline hψ.continuous (fun t => ((0, t), 0)) (by fun_prop) rfl fun t ht => ?_,
      hline hψ.continuous (fun t => ((0, -t), 0)) (by fun_prop) (by simp [Prod.ext_iff])
        fun t ht => ?_⟩
    · exact ⟨(hψD _).2 ⟨rfl, ht.le⟩, fun h => ht.ne' ((hψB _).1 (hC h).2)⟩
    · refine ⟨((hAun.symm.subset ((hψA _).2 rfl)).resolve_left fun h => ?_),
        fun h => ht.ne' (neg_eq_zero.1 ((hψB _).1 (hC h).2))⟩
      exact absurd ((hψD _).1 h).2 (by simpa using ht)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ψ, hψ, rfl, hψA, hψB, -, hψE⟩ := hchart p hp
    refine ⟨hline hψ.continuous (fun t => ((t, 0), 0)) (by fun_prop) rfl fun t ht => ?_,
      hline hψ.continuous (fun t => ((-t, 0), 0)) (by fun_prop) (by simp [Prod.ext_iff])
        fun t ht => ?_⟩
    · exact ⟨(hψE _).2 ⟨rfl, ht.le⟩, fun h => ht.ne' ((hψA _).1 (hC h).1)⟩
    · refine ⟨((hBun.symm.subset ((hψB _).2 rfl)).resolve_left fun h => ?_),
        fun h => ht.ne' (neg_eq_zero.1 ((hψA _).1 (hC h).1))⟩
      exact absurd ((hψE _).1 h).2 (by simpa using ht)

variable {τ τ' A B C D D' E E' K : Set (V → ℝ)} {q : Finset V → V → ℝ}
  {r r' : Finset V → Set (V → ℝ) → ℝ} {p a b : V → ℝ}

/-- A connected subset of `A` which is in `B` or off it lies in one disc if a point of it does. -/
private theorem subset_of_mem (hD : IsClosed D) (hD' : IsClosed D') (hun : D ∪ D' = A)
    (hint : D ∩ D' = C) (hCB : C ⊆ B)
    (hcomp : ∀ p ∈ C, connectedComponentIn (A ∩ B) p = C) (hK : IsPreconnected K) (hKA : K ⊆ A)
    (hKB : K ⊆ B ∨ Disjoint K B) (ha : a ∈ K) (haD : a ∈ D) : K ⊆ D := by
  by_cases hd : Disjoint K C
  · exact ((NormalSurfaces.subset_or_subset_of_sides hK hD hD' (hKA.trans hun.symm.subset)
      hint.subset hd).resolve_right fun h => disjoint_left.1 h.2 ha haD).1
  obtain ⟨z, hz, hzC⟩ := not_disjoint_iff.1 hd
  have hKB' := hKB.resolve_right fun h => disjoint_left.1 h hz (hCB hzC)
  calc K ⊆ connectedComponentIn (A ∩ B) z :=
        hK.subset_connectedComponentIn hz (subset_inter hKA hKB')
    _ = C := hcomp z hzC
    _ ⊆ D := hint.symm.subset.trans inter_subset_left

/-- **The circle passes a crossing of the traces.** -/
theorem IsDiscExchange.exists_crossing
    (hx : IsDiscExchange (fill T τ q r) (fill T τ' q r') C D D' E E') (hT : IsManifoldComplex T)
    (h : IsCrossingPair T τ τ' q r r') : (C ∩ (τ ∩ τ')).Nonempty := by
  obtain ⟨z, hz⟩ := hx.nonempty
  have hm := hx.subset_inter hz
  have := h.exists_joined_crossing hT hm.1 hm.2
  rwa [hx.component z hz] at this

/-- **The new set is radial** near the rims over the parts of the traces in it. -/
theorem IsDiscExchange.isRadialNear
    (hx : IsDiscExchange (fill T τ q r) (fill T τ' q r') C D D' E E') (hT : IsManifoldComplex T)
    (h : IsCrossingPair T τ τ' q r r') : IsRadialNear T (D ∪ E) (τ ∩ D ∪ τ' ∩ E) := by
  obtain ⟨hA, hAr⟩ := h.isTrace.isRadialNear_fill hT h.data
  obtain ⟨hB, hBr⟩ := h.isTrace'.isRadialNear_fill hT h.data'
  refine ⟨Subset.antisymm ?_ ?_, fun s hs => ?_⟩
  · rintro z ⟨hz | hz, hk⟩
    exacts [Or.inl ⟨hA.subset ⟨hx.union_left.subset (Or.inl hz), hk⟩, hz⟩,
      Or.inr ⟨hB.subset ⟨hx.union_right.subset (Or.inl hz), hk⟩, hz⟩]
  · rintro z (⟨hz, hz'⟩ | ⟨hz, hz'⟩)
    exacts [⟨Or.inl hz', h.isTrace.subset_skeleton hz⟩, ⟨Or.inr hz', h.isTrace'.subset_skeleton hz⟩]
  obtain ⟨ρ, hρ, hr⟩ := hAr s hs
  obtain ⟨ρ', hρ', hr'⟩ := hBr s hs
  have hρmax : max ρ ρ' < 1 := max_lt hρ.2 hρ'.2
  refine ⟨max ρ ρ', ⟨hρ.1.trans (le_max_left _ _), hρmax⟩, fun t ht x hxs => ?_⟩
  have ht₁ : ∀ {u}, u ∈ Ioc (max ρ ρ') 1 → u ∈ Ioc ρ 1 := fun hu =>
    ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩
  have ht₂ : ∀ {u}, u ∈ Ioc (max ρ ρ') 1 → u ∈ Ioc ρ' 1 := fun hu =>
    ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩
  -- the radius over the point
  set R := (fun u => radial s u x) '' Ioc (max ρ ρ') 1
  have hR : IsPreconnected R := isPreconnected_Ioc.image _
    ((continuous_radial s).comp (continuous_id.prodMk continuous_const)).continuousOn
  have htR : radial s t x ∈ R := mem_image_of_mem _ ht
  have hxR : x ∈ R := ⟨1, right_mem_Ioc.2 hρmax, radial_one s x⟩
  have hin : x ∈ τ → R ⊆ fill T τ q r := fun hxτ => by
    rintro _ ⟨u, hu, rfl⟩
    exact (hr u (ht₁ hu) x hxs).2 hxτ
  have hin' : x ∈ τ' → R ⊆ fill T τ' q r' := fun hxτ => by
    rintro _ ⟨u, hu, rfl⟩
    exact (hr' u (ht₂ hu) x hxs).2 hxτ
  have horA : R ⊆ fill T τ q r ∨ Disjoint R (fill T τ q r) := by
    refine (em (x ∈ τ)).imp hin fun hn => disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ hm
    exact hn ((hr u (ht₁ hu) x hxs).1 hm)
  have horB : R ⊆ fill T τ' q r' ∨ Disjoint R (fill T τ' q r') := by
    refine (em (x ∈ τ')).imp hin' fun hn => disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ hm
    exact hn ((hr' u (ht₂ hu) x hxs).1 hm)
  have hD := fun {a} (hxτ : x ∈ τ) (ha : a ∈ R) (haD : a ∈ D) => subset_of_mem hx.isClosed_left
    hx.isClosed_left' hx.union_left hx.inter_left (hx.subset_inter.trans inter_subset_right)
    hx.component hR (hin hxτ) horB ha haD
  have hE := fun {a} (hxτ : x ∈ τ') (ha : a ∈ R) (haE : a ∈ E) => subset_of_mem hx.isClosed_right
    hx.isClosed_right' hx.union_right hx.inter_right (hx.subset_inter.trans inter_subset_left)
    (fun p hp => by rw [inter_comm]; exact hx.component p hp) hR (hin' hxτ) horA ha haE
  constructor
  · rintro (hm | hm)
    · have hxτ := (hr t (ht₁ ht) x hxs).1 (hx.union_left.subset (Or.inl hm))
      exact Or.inl ⟨hxτ, hD hxτ htR hm hxR⟩
    · have hxτ := (hr' t (ht₂ ht) x hxs).1 (hx.union_right.subset (Or.inl hm))
      exact Or.inr ⟨hxτ, hE hxτ htR hm hxR⟩
  · rintro (⟨hxτ, hm⟩ | ⟨hxτ, hm⟩)
    exacts [Or.inl (hD hxτ hxR hm htR), Or.inr (hE hxτ hxR hm htR)]

/-- In coordinates at a crossing on the circle, a segment of the trace changes discs. -/
private theorem sides_of_chart (hD : IsClosed D) (hD' : IsClosed D') (hun : D ∪ D' = A)
    (hint : D ∩ D' = C) (hC : C ⊆ A ∩ B)
    (hcomp : ∀ p ∈ C, connectedComponentIn (A ∩ B) p = C)
    (hden : C ⊆ closure (D \ C) ∩ closure (D' \ C)) (hτA : τ ⊆ A) (hτk : τ ⊆ skeleton T 3)
    (hApoly : A ⊆ polyhedron T) (hab : a ≠ b) (hτC : τ ∩ C ⊆ τ') {ψ : (ℝ × ℝ) × ℝ → polyhedron T}
    (hψ : IsOpenEmbedding ψ) (hψ0 : (ψ 0 : V → ℝ) = p) (hψA : ∀ v, (ψ v : V → ℝ) ∈ A ↔ v.1.1 = 0)
    (hψB : ∀ v, (ψ v : V → ℝ) ∈ B ↔ v.1.2 = 0)
    (hψk : ∀ v, (ψ v : V → ℝ) ∈ skeleton T 3 ↔ v.2 = 0) (hp : p ∈ C)
    (hpab : p ∈ openSegment ℝ a b) (hsub : segment ℝ a b ⊆ τ)
    (honce : openSegment ℝ a b ∩ τ' = {p}) :
    openSegment ℝ a p ⊆ D \ C ∧ openSegment ℝ p b ⊆ D' \ C ∨
      openSegment ℝ a p ⊆ D' \ C ∧ openSegment ℝ p b ⊆ D \ C := by
  set κ : (ℝ × ℝ) × ℝ → V → ℝ := fun v => (ψ v : V → ℝ)
  have hκ : Continuous κ := continuous_subtype_val.comp hψ.continuous
  have hline : ∀ v : (ℝ × ℝ) × ℝ, κ v ∈ C ↔ v.1.1 = 0 ∧ v.1.2 = 0 := fun v => by
    refine ⟨fun h => ⟨(hψA v).1 (hC h).1, (hψB v).1 (hC h).2⟩, fun h => ?_⟩
    rw [← hcomp p hp]
    refine ((isPreconnected_univ.image (fun u : ℝ => κ ((0, 0), u))
      (hκ.comp (by fun_prop)).continuousOn).subset_connectedComponentIn
      ⟨0, mem_univ _, hψ0⟩ ?_)
      ⟨v.2, mem_univ _, congrArg κ (Prod.ext (Prod.ext h.1.symm h.2.symm) rfl)⟩
    rintro _ ⟨u, -, rfl⟩
    exact ⟨(hψA _).2 rfl, (hψB _).2 rfl⟩
  -- the two halves of the plane
  let H : Set ℝ → Set (V → ℝ) := fun S => κ '' (({0} ×ˢ S) ×ˢ univ)
  have hhalf : ∀ {S : Set ℝ}, Convex ℝ S → (0 : ℝ) ∉ S → H S ⊆ D \ C ∨ H S ⊆ D' \ C := by
    intro S hS h0
    have hd : Disjoint (H S) C := disjoint_left.2 <| by
      rintro _ ⟨v, hv, rfl⟩ hm
      exact h0 (((hline v).1 hm).2 ▸ hv.1.2)
    have hHA : H S ⊆ D ∪ D' := hun.symm ▸ fun z ⟨v, hv, hz⟩ => hz ▸ (hψA v).2 hv.1.1
    exact (NormalSurfaces.subset_or_subset_of_sides
      ((((convex_singleton (0 : ℝ)).prod hS).prod convex_univ).isPreconnected.image κ
        hκ.continuousOn) hD hD' hHA hint.subset hd).imp
      (fun h => subset_sdiff.2 ⟨h.1, hd⟩) fun h => subset_sdiff.2 ⟨h.1, hd⟩
  have hnear : ∀ {W : Set (V → ℝ)}, W ⊆ A → p ∈ closure (W \ C) → W ⊆ polyhedron T →
      ∃ v : (ℝ × ℝ) × ℝ, κ v ∈ W \ C ∧ v.1.1 = 0 ∧ v.1.2 ≠ 0 := by
    intro W hWA hcl hWp
    obtain ⟨U, hU, hUψ⟩ := isOpen_induced_iff.1 hψ.isOpen_range
    have hpU : p ∈ U := hψ0 ▸ hUψ.superset (mem_range_self 0)
    obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 hcl U hU hpU
    obtain ⟨v, hv⟩ := hUψ.subset (show (⟨z, hWp hz.1⟩ : polyhedron T) ∈ Subtype.val ⁻¹' U from hzU)
    have hvz : κ v = z := congrArg Subtype.val hv
    have h1 : v.1.1 = 0 := (hψA v).1 (hvz ▸ hWA hz.1 : κ v ∈ A)
    exact ⟨v, hvz ▸ hz, h1, fun h2 => hz.2 (hvz ▸ (hline v).2 ⟨h1, h2⟩)⟩
  have hsplit : H (Ioi 0) ⊆ D \ C ∧ H (Iio 0) ⊆ D' \ C ∨
      H (Ioi 0) ⊆ D' \ C ∧ H (Iio 0) ⊆ D \ C := by
    have hex : ∀ {W W' : Set (V → ℝ)}, W ∪ W' = A → W ∩ W' = C → p ∈ closure (W \ C) →
        H (Ioi 0) ⊆ W' \ C → H (Iio 0) ⊆ W' \ C → False := by
      intro W W' hW hW' hcl h₁ h₂
      obtain ⟨v, hv, h1, h2⟩ := hnear (hW ▸ subset_union_left) hcl
        ((hW ▸ subset_union_left : W ⊆ A).trans hApoly)
      have hmem : κ v ∈ W' \ C := h2.lt_or_gt.elim
        (fun hl => h₂ ⟨v, ⟨⟨h1, hl⟩, mem_univ _⟩, rfl⟩)
        fun hl => h₁ ⟨v, ⟨⟨h1, hl⟩, mem_univ _⟩, rfl⟩
      exact hv.2 (hW'.subset ⟨hv.1, hmem.1⟩)
    rcases hhalf (convex_Ioi 0) (lt_irrefl (0 : ℝ)) with h₁ | h₁ <;>
      rcases hhalf (convex_Iio 0) (lt_irrefl (0 : ℝ)) with h₂ | h₂
    · exact (hex ((union_comm _ _).trans hun) ((inter_comm _ _).trans hint) (hden hp).2 h₁ h₂).elim
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, h₂⟩
    · exact (hex hun hint (hden hp).1 h₁ h₂).elim
  -- along the segment
  rw [openSegment_eq_image_lineMap] at hpab
  obtain ⟨t₀, ht₀, rfl⟩ := hpab
  set L : ℝ → V → ℝ := fun t => AffineMap.lineMap a b t
  have hL : Continuous L := AffineMap.lineMap_continuous
  have hLτ : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → L t ∈ τ := fun {t} ht => hsub <| by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  -- the second coordinate near the crossing
  obtain ⟨U, hU, hUψ⟩ := isOpen_induced_iff.1 hψ.isOpen_range
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((hU.preimage hL).inter isOpen_Ioo).mem_nhds (show t₀ ∈ L ⁻¹' U ∩ Ioo 0 1 from
      ⟨show L t₀ ∈ U by
        have := hUψ.superset (mem_range_self 0)
        rw [mem_preimage, hψ0] at this
        exact this, ht₀⟩))
  rw [Real.closedBall_eq_Icc] at hball
  have hle : t₀ - η ≤ t₀ + η := by linarith
  have hmem : ∀ t : Icc (t₀ - η) (t₀ + η), L t ∈ τ := fun t =>
    hLτ (Ioo_subset_Icc_self (hball t.2).2)
  let e := hψ.isEmbedding.toHomeomorph
  let G : Icc (t₀ - η) (t₀ + η) → range ψ := fun t =>
    ⟨⟨L t, hApoly (hτA (hmem t))⟩, hUψ.subset (show L t ∈ U from (hball t.2).1)⟩
  have hG : Continuous G :=
    ((hL.comp continuous_subtype_val).subtype_mk fun t => hApoly (hτA (hmem t))).subtype_mk _
  have hκG : ∀ t, κ (e.symm (G t)) = L t := fun t =>
    congrArg (fun z : range ψ => ((z : polyhedron T) : V → ℝ)) (e.apply_symm_apply (G t))
  have hcoord : ∀ t, (e.symm (G t)).1.1 = 0 ∧ (e.symm (G t)).2 = 0 := fun t =>
    ⟨(hψA _).1 (show κ (e.symm (G t)) ∈ A by rw [hκG]; exact hτA (hmem t)),
      (hψk _).1 (show κ (e.symm (G t)) ∈ skeleton T 3 by rw [hκG]; exact hτk (hmem t))⟩
  set f : ℝ → ℝ := IccExtend hle fun t => (e.symm (G t)).1.2
  have hf : ∀ t (ht : t ∈ Icc (t₀ - η) (t₀ + η)), f t = (e.symm (G ⟨t, ht⟩)).1.2 := fun t ht =>
    IccExtend_of_mem _ _ ht
  have hfc : Continuous f :=
    ((continuous_snd.comp (continuous_fst.comp (e.symm.continuous.comp hG)))).Icc_extend'
  have hfi : InjOn f (Icc (t₀ - η) (t₀ + η)) := fun x hx y hy hxy => by
    rw [hf x hx, hf y hy] at hxy
    have := congrArg κ (Prod.ext (Prod.ext ((hcoord ⟨x, hx⟩).1.trans (hcoord ⟨y, hy⟩).1.symm) hxy)
      ((hcoord ⟨x, hx⟩).2.trans (hcoord ⟨y, hy⟩).2.symm))
    rw [hκG, hκG] at this
    exact AffineMap.lineMap_injective ℝ hab this
  have ht₀J : t₀ ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  have hf0 : f t₀ = 0 := by
    rw [hf t₀ ht₀J]
    exact ((hline _).1 (show κ (e.symm (G ⟨t₀, ht₀J⟩)) ∈ C by rw [hκG]; exact hp)).2
  have hl : t₀ - η ∈ Icc (t₀ - η) (t₀ + η) := left_mem_Icc.2 hle
  have hr : t₀ + η ∈ Icc (t₀ - η) (t₀ + η) := right_mem_Icc.2 hle
  have hHmem : ∀ {S : Set ℝ} {t} (ht : t ∈ Icc (t₀ - η) (t₀ + η)), f t ∈ S → L t ∈ H S :=
    fun {S t} ht h => ⟨e.symm (G ⟨t, ht⟩), ⟨⟨(hcoord _).1, hf t ht ▸ h⟩, mem_univ _⟩, hκG _⟩
  have hsign : L (t₀ - η) ∈ H (Iio 0) ∧ L (t₀ + η) ∈ H (Ioi 0) ∨
      L (t₀ - η) ∈ H (Ioi 0) ∧ L (t₀ + η) ∈ H (Iio 0) := by
    rcases hfc.continuousOn.strictMonoOn_of_injOn_Icc' hle hfi with hm | hm
    · exact Or.inl ⟨hHmem hl (hf0 ▸ hm hl ht₀J (by linarith) : f (t₀ - η) < 0),
        hHmem hr (hf0 ▸ hm ht₀J hr (by linarith) : 0 < f (t₀ + η))⟩
    · exact Or.inr ⟨hHmem hl (hf0 ▸ hm hl ht₀J (by linarith) : 0 < f (t₀ - η)),
        hHmem hr (hf0 ▸ hm ht₀J hr (by linarith) : f (t₀ + η) < 0)⟩
  -- each part of the segment lies in one disc
  have hpart : ∀ {lo hi : ℝ}, Ioo lo hi ⊆ Ioo (0 : ℝ) 1 → t₀ ∉ Ioo lo hi → ∀ {c}, c ∈ Ioo lo hi →
      (L c ∈ D \ C → L '' Ioo lo hi ⊆ D \ C) ∧ (L c ∈ D' \ C → L '' Ioo lo hi ⊆ D' \ C) := by
    intro lo hi hsub' h0 c hc
    have hd : Disjoint (L '' Ioo lo hi) C := disjoint_left.2 <| by
      rintro _ ⟨t, ht, rfl⟩ hm
      have : L t ∈ ({L t₀} : Set (V → ℝ)) := honce ▸ ⟨by
        rw [openSegment_eq_image_lineMap]; exact mem_image_of_mem _ (hsub' ht),
        hτC ⟨hLτ (Ioo_subset_Icc_self (hsub' ht)), hm⟩⟩
      exact h0 (AffineMap.lineMap_injective ℝ hab (mem_singleton_iff.1 this) ▸ ht)
    rcases NormalSurfaces.subset_or_subset_of_sides
        (isPreconnected_Ioo.image L hL.continuousOn) hD hD'
        (fun z ⟨t, ht, hz⟩ => hun.symm.subset (hz ▸ hτA (hLτ (Ioo_subset_Icc_self (hsub' ht)))))
        hint.subset hd with h | h
    · exact ⟨fun _ => subset_sdiff.2 ⟨h.1, hd⟩,
        fun hc' => absurd hc'.1 (disjoint_left.1 h.2 (mem_image_of_mem L hc))⟩
    · exact ⟨fun hc' => absurd hc'.1 (disjoint_left.1 h.2 (mem_image_of_mem L hc)),
        fun _ => subset_sdiff.2 ⟨h.1, hd⟩⟩
  have e₁ : openSegment ℝ a (L t₀) = L '' Ioo 0 t₀ := by
    have e := image_openSegment ℝ (AffineMap.lineMap a b) 0 t₀
    rw [openSegment_eq_Ioo ht₀.1, AffineMap.lineMap_apply_zero] at e
    exact e.symm
  have e₂ : openSegment ℝ (L t₀) b = L '' Ioo t₀ 1 := by
    have e := image_openSegment ℝ (AffineMap.lineMap a b) t₀ 1
    rw [openSegment_eq_Ioo ht₀.2, AffineMap.lineMap_apply_one] at e
    exact e.symm
  have k₁ := hpart (Ioo_subset_Ioo_right ht₀.2.le) (fun h => h.2.false)
    (show t₀ - η ∈ Ioo 0 t₀ from ⟨(hball hl).2.1, by linarith⟩)
  have k₂ := hpart (Ioo_subset_Ioo_left ht₀.1.le) (fun h => h.1.false)
    (show t₀ + η ∈ Ioo t₀ 1 from ⟨by linarith, (hball hr).2.2⟩)
  rw [e₁, e₂]
  rcases hsplit with ⟨hp', hn'⟩ | ⟨hp', hn'⟩ <;> rcases hsign with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [Or.inr ⟨k₁.2 (hn' h₁), k₂.1 (hp' h₂)⟩, Or.inl ⟨k₁.1 (hp' h₁), k₂.2 (hn' h₂)⟩,
    Or.inl ⟨k₁.1 (hn' h₁), k₂.2 (hp' h₂)⟩, Or.inr ⟨k₁.2 (hp' h₁), k₂.1 (hn' h₂)⟩]

/-- A fill lies in the polyhedron. -/
private theorem fill_subset_polyhedron (hd : IsFillData T τ q r) :
    fill T τ q r ⊆ polyhedron T := fun z hz => by
  obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨t, ht, w, hw, rfl, -⟩ := exists_radial_of_mem_piece hd hs hx hz
  exact cell_subset_polyhedron hs
    (radial_mem_cell hw.1 ((hd.depth_mem s hs x hx).1.le.trans ht.1) ht.2)

/-- **The first trace changes discs** at a crossing on the circle. -/
theorem IsDiscExchange.crossing_side
    (hx : IsDiscExchange (fill T τ q r) (fill T τ' q r') C D D' E E') (hT : IsManifoldComplex T)
    (h : IsCrossingPair T τ τ' q r r') (hp : p ∈ C) (hpτ : p ∈ τ) (hpτ' : p ∈ τ') (hab : a ≠ b)
    (hpab : p ∈ openSegment ℝ a b) (hsub : segment ℝ a b ⊆ τ)
    (honce : openSegment ℝ a b ∩ τ' = {p}) :
    openSegment ℝ a p ⊆ D \ C ∧ openSegment ℝ p b ⊆ D' \ C ∨
      openSegment ℝ a p ⊆ D' \ C ∧ openSegment ℝ p b ⊆ D \ C := by
  obtain ⟨ψ, hψ, h0, h₁, h₂, h₃⟩ := h.exists_pair_chart_skeleton hT ⟨hpτ, hpτ'⟩
  exact sides_of_chart hx.isClosed_left hx.isClosed_left' hx.union_left hx.inter_left
    hx.subset_inter hx.component hx.dense_left (h.isTrace.subset_fill hT h.data)
    h.isTrace.subset_skeleton (fill_subset_polyhedron h.data) hab
    (fun z hz => (h.isTrace'.isRadialNear_fill hT h.data').1.subset
      ⟨(hx.subset_inter hz.2).2, h.isTrace.subset_skeleton hz.1⟩)
    hψ h0 h₁ h₂ h₃ hp hpab hsub honce

/-- **The second trace changes discs** at a crossing on the circle. -/
theorem IsDiscExchange.crossing_side'
    (hx : IsDiscExchange (fill T τ q r) (fill T τ' q r') C D D' E E') (hT : IsManifoldComplex T)
    (h : IsCrossingPair T τ τ' q r r') (hp : p ∈ C) (hpτ' : p ∈ τ') (hpτ : p ∈ τ) (hab : a ≠ b)
    (hpab : p ∈ openSegment ℝ a b) (hsub : segment ℝ a b ⊆ τ')
    (honce : openSegment ℝ a b ∩ τ = {p}) :
    openSegment ℝ a p ⊆ E \ C ∧ openSegment ℝ p b ⊆ E' \ C ∨
      openSegment ℝ a p ⊆ E' \ C ∧ openSegment ℝ p b ⊆ E \ C := by
  obtain ⟨ψ, hψ, h0, h₁, h₂, h₃⟩ := h.symm.exists_pair_chart_skeleton hT ⟨hpτ', hpτ⟩
  exact sides_of_chart hx.isClosed_right hx.isClosed_right' hx.union_right hx.inter_right
    (hx.subset_inter.trans (inter_comm _ _).subset)
    (fun z hz => by rw [inter_comm]; exact hx.component z hz) hx.dense_right
    (h.isTrace'.subset_fill hT h.data') h.isTrace'.subset_skeleton
    (fill_subset_polyhedron h.data') hab
    (fun z hz => (h.isTrace.isRadialNear_fill hT h.data).1.subset
      ⟨(hx.subset_inter hz.2).1, h.isTrace'.subset_skeleton hz.1⟩)
    hψ h0 h₁ h₂ h₃ hp hpab hsub honce

end EquivariantSphere

end
