/-
Any two all-A state surfaces of one plane diagram differ by a homeomorphism of space.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.MatchingBoxes
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.BoxMatching

/-!
# Uniqueness of the all-A state surface

The all-`A` state surfaces of one plane diagram, for all links in diagram position over it and all
choices of boxes and discs, are carried to each other by homeomorphisms of space, with their links.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_homeomorph_allAStateSurface`
-/

open Set Filter Topology Metric Diagram Diagram.PlaneDiagram SkeinStructure.StateSurface
open scoped ContDiff Manifold

noncomputable section

namespace StatementNotions.StateSurfaceGuts

variable {n : ℕ} {D : PlaneDiagram n}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link in diagram position is made of the diagram off the boxes and of two arcs in each box. -/
theorem carrier_eq (hp : D.IsProjectionOf L)
    {φ : D.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : D.crossings → ℝ → ℝ}
    (h : ∀ x : D.crossings, IsCrossingBox L.carrier x (φ x) (a x) (b x))
    (h0 : ∀ p ∈ L.carrier, (∀ x, vertProj p ∉ φ x '' square) → p 2 = 0) :
    L.carrier = (fun q => lift q 0) '' ((⋃ i, range (D i)) \ ⋃ x, φ x '' square) ∪
      ⋃ x, ((fun s => lift (φ x (s, 0)) (a x s)) '' Icc (-1) 1 ∪
        (fun s => lift (φ x (0, s)) (b x s)) '' Icc (-1) 1) := by
  have hx := fun x => (h x).2.2.2.2.2.2.2.2.2.2.2
  refine Subset.antisymm (fun p hpL => ?_) (union_subset ?_ (iUnion_subset fun x => ?_))
  · by_cases hpx : ∃ x, vertProj p ∈ φ x '' square
    · obtain ⟨x, hpx⟩ := hpx
      exact Or.inr (mem_iUnion.2 ⟨x, hx x ▸ ⟨hpL, hpx⟩⟩)
    · refine Or.inl ⟨vertProj p, ⟨?_, fun hq => hpx (mem_iUnion.1 hq)⟩, ?_⟩
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hpL
        exact mem_iUnion.2 ⟨i, t, hp.1 i t⟩
      · rw [← h0 p hpL (not_exists.1 hpx)]
        exact lift_vertProj p
  · rintro _ ⟨q, ⟨hq, hqx⟩, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    have hL : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
    have h2 := h0 _ hL fun x hx => hqx (mem_iUnion.2 ⟨x, by rwa [hp.1 i t]⟩)
    rw [hp.1 i t, ← h2]
    simpa only [lift_vertProj] using hL
  · rw [← hx x]
    exact inter_subset_left

/-- A half turn or not. -/
def halfTurn {E : Type*} [Neg E] (σ : Bool) (w : E) : E := bif σ then -w else w

/-- A system of discs and bands with some of the boxes turned by half turns. -/
def turn {ι : Type*} {m : ℕ} (S : LowerSystem ι m) (σ : ι → Bool) : LowerSystem ι m where
  φ x w := S.φ x (halfTurn (σ x) w)
  a x s := S.a x (halfTurn (σ x) s)
  b x s := S.b x (halfTurn (σ x) s)
  Δ := S.Δ
  box x := by
    cases σ x
    exacts [S.box x, (S.box x).neg]
  disjoint_box x y hxy := by
    have h : ∀ x, (fun w => S.φ x (halfTurn (σ x) w)) '' square ⊆ S.φ x '' square := fun x => by
      rintro _ ⟨w, hw, rfl⟩
      cases σ x
      exacts [⟨w, hw, rfl⟩, ⟨-w, neg_mem_square hw, rfl⟩]
    exact (S.disjoint_box hxy).mono (h x) (h y)
  isEmbedding := S.isEmbedding
  flat := S.flat
  disjoint_disc := S.disjoint_disc
  rim := S.rim
  meet j x := by
    cases σ x
    · exact S.meet j x
    · have := S.meet j x
      rwa [← band_neg] at this

/-- Half turns of the boxes do not change the surface. -/
theorem surface_turn {ι : Type*} {m : ℕ} (S : LowerSystem ι m) (σ : ι → Bool) :
    (turn S σ).surface = S.surface := by
  rw [LowerSystem.surface, LowerSystem.surface]
  congr 1
  refine iUnion_congr fun x => ?_
  have h : ∀ τ : Bool, band (fun w => S.φ x (halfTurn τ w)) (fun s => S.a x (halfTurn τ s))
      (fun s => S.b x (halfTurn τ s)) = band (S.φ x) (S.a x) (S.b x) := by
    rintro (_ | _)
    exacts [rfl, band_neg _ _ _]
  exact h (σ x)

/-- A crossing box is the box of a band. -/
theorem isFinBox_of_isCrossingBox {K : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 2)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}
    (h : IsCrossingBox K x φ a b) : IsFinBox φ a b := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  exact ⟨h1, h2, fun p hp => (h3 p hp).ne', h4, h5, h6, h7, h8, h9, h10⟩

/-- In a box the state circles are the corner segments. -/
theorem mem_stateCircles_iff {ι : Type*} {φ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hinj : ∀ x, InjOn (φ x) square)
    (hd : Pairwise fun x y => Disjoint (φ x '' square) (φ y '' square))
    (P : Set (EuclideanSpace ℝ (Fin 2))) (x : ι) {q : ℝ × ℝ} (hq : q ∈ square) :
    φ x q ∈ (P \ ⋃ x, φ x '' square) ∪ ⋃ x, φ x '' cornerSegments ↔ q ∈ cornerSegments := by
  refine ⟨?_, fun h => Or.inr (mem_iUnion_of_mem x (mem_image_of_mem _ h))⟩
  rintro (⟨-, h⟩ | h)
  · exact (h (mem_iUnion_of_mem x ⟨q, hq, rfl⟩)).elim
  · obtain ⟨y, r, hr, he⟩ := mem_iUnion.1 h
    have hr' : r ∈ square := by
      obtain ⟨s, u, hs, hu, rfl⟩ := hr
      exact model_mem_square (by rcases hs with rfl | rfl <;> norm_num) hu
    obtain rfl : x = y := by
      by_contra hxy
      exact disjoint_left.1 (hd hxy) ⟨q, hq, rfl⟩ ⟨r, hr', he⟩
    rwa [← hinj x hr' hq he]

/-- **Uniqueness of the all-`A` state surface.** -/
theorem exists_homeomorph_allAStateSurface {F F' : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : D.IsAllAStateSurface L F) (hF' : D.IsAllAStateSurface L' F') :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      H '' F = F' ∧ H '' L.carrier = L'.carrier := by
  have : Finite D.crossings := D.finite_crossings.to_subtype
  obtain ⟨hp, φ, a, b, hbox, hdis, h0, m, Δ, hemb, hflat, hΔd, hlow, hrim, hmeet, rfl⟩ := hF
  obtain ⟨hp', φ', a', b', hbox', hdis', h0', m', Δ', hemb', hflat', hΔd', hlow', hrim', hmeet',
    rfl⟩ := hF'
  rw [carrier_eq hp hbox h0, carrier_eq hp' hbox' h0']
  obtain ⟨β, hβ, -, hβφ⟩ :=
    exists_homeomorph_crossingBox hp hp' hbox hbox' hdis hdis'
  have hσ : ∀ x, ∃ τ : Bool, ∀ p ∈ square, β (φ x p) = φ' x (halfTurn τ p) := fun x =>
    (hβφ x).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  choose σ hσ using hσ
  have hflat0 : ∀ {ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)},
      (fun q => lift q 0) '' (ψ '' cornerSegments) ⊆ {p | p 2 = 0} := by
    rintro ψ _ ⟨q, -, rfl⟩
    simp [lift]
  let S : LowerSystem D.crossings m := ⟨φ, a, b, Δ, fun x => isFinBox_of_isCrossingBox (hbox x),
    hdis, hemb, hflat, hΔd, hlow, fun j x => (hmeet j x).trans hflat0⟩
  let S' : LowerSystem D.crossings m' := ⟨φ', a', b', Δ', fun x =>
    isFinBox_of_isCrossingBox (hbox' x), hdis', hemb', hflat', hΔd', hlow',
    fun j x => (hmeet' j x).trans hflat0⟩
  have hturn : ∀ (τ : Bool) (q : ℝ × ℝ), q ∈ square →
      halfTurn τ q ∈ square ∧ (halfTurn τ q ∈ cornerSegments ↔ q ∈ cornerSegments) := by
    rintro (_ | _) q hq
    exacts [⟨hq, Iff.rfl⟩, ⟨neg_mem_square hq, neg_mem_cornerSegments⟩]
  have hinv : ∀ (τ : Bool) {E : Type} [InvolutiveNeg E] (q : E), halfTurn τ (halfTurn τ q) = q := by
    rintro (_ | _) E _ q
    exacts [rfl, neg_neg q]
  have hβA : ∀ x (A : Set (ℝ × ℝ)), A ⊆ square → (∀ τ q, q ∈ A → halfTurn τ q ∈ A) →
      β '' (φ x '' A) = φ' x '' A := by
    refine fun x A hA hτ => Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨_, hτ (σ x) q hq, (hσ x q (hA hq)).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, ⟨_, hτ (σ x) q hq, rfl⟩, by rw [hσ x _ (hA (hτ (σ x) q hq)), hinv]⟩
  have hcs : cornerSegments ⊆ square := by
    rintro _ ⟨s, u, hs, hu, rfl⟩
    exact model_mem_square (by rcases hs with rfl | rfl <;> norm_num) hu
  have hβP : β '' ((⋃ i, range (D i)) \ ⋃ x, φ x '' square) =
      (⋃ i, range (D i)) \ ⋃ x, φ' x '' square := by
    rw [image_sdiff β.injective, hβ, image_iUnion]
    simp only [hβA _ _ Subset.rfl fun τ q hq => (hturn τ q hq).1]
  have hβΓ : β '' (((⋃ i, range (D i)) \ ⋃ x, φ x '' square) ∪ ⋃ x, φ x '' cornerSegments) =
      ((⋃ i, range (D i)) \ ⋃ x, φ' x '' square) ∪ ⋃ x, φ' x '' cornerSegments := by
    rw [image_union, hβP, image_iUnion]
    simp only [hβA _ _ hcs fun τ q hq => (hturn τ q (hcs hq)).2.2 hq]
  obtain ⟨H, hH, hHΓ, hHB⟩ := exists_homeomorph_surface S (turn S' σ) hrim hrim'
    (fun x q hq => mem_stateCircles_iff (fun x => (S.box x).injOn) hdis _ x hq)
    (fun x q hq => (mem_stateCircles_iff (fun x => (S'.box x).injOn) hdis' _ x
      (hturn (σ x) q hq).1).trans (hturn (σ x) q hq).2) β hβΓ hσ
  rw [surface_turn] at hH
  refine ⟨H, hH, ?_⟩
  -- the link
  have hI : ∀ (τ : Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 → halfTurn τ s ∈ Icc (-1 : ℝ) 1 := by
    rintro (_ | _) s hs
    exacts [hs, ⟨neg_le_neg hs.2, neg_le.2 hs.1⟩]
  have hover : ∀ x, ∀ s ∈ Icc (-1 : ℝ) 1, H (lift (φ x (s, 0)) (a x s)) =
      lift (φ' x (halfTurn (σ x) s, 0)) (a' x (halfTurn (σ x) s)) := fun x s hs => by
    have h := hHB x s hs 0 ⟨le_rfl, zero_le_one⟩
    cases hx : σ x <;> simpa [S, S', turn, halfTurn, hx] using h
  have hunder : ∀ x, ∀ s ∈ Icc (-1 : ℝ) 1, H (lift (φ x (0, s)) (b x s)) =
      lift (φ' x (0, halfTurn (σ x) s)) (b' x (halfTurn (σ x) s)) := fun x s hs => by
    have h := hHB x (-s) (hI true s hs) 1 ⟨zero_le_one, le_rfl⟩
    cases hx : σ x <;> simpa [S, S', turn, halfTurn, hx] using h
  have harc : ∀ (τ : Bool) (f f' : ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ s ∈ Icc (-1 : ℝ) 1, H (f s) = f' (halfTurn τ s)) →
      H '' (f '' Icc (-1) 1) = f' '' Icc (-1) 1 := fun τ f f' h => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨_, hI τ s hs, (h s hs).symm⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, ⟨_, hI τ s hs, rfl⟩, by rw [h _ (hI τ s hs), hinv]⟩
  rw [image_union, image_iUnion]
  congr 1
  · rw [← hβP, image_image, image_image]
    exact image_congr fun q hq => hHΓ q (Or.inl hq)
  · refine iUnion_congr fun x => ?_
    rw [image_union, harc (σ x) _ (fun s => lift (φ' x (s, 0)) (a' x s)) (hover x),
      harc (σ x) _ (fun s => lift (φ' x (0, s)) (b' x s)) (hunder x)]

end StatementNotions.StateSurfaceGuts

end
