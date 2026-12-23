/-
The equivalence of edge paths of a pulled piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkClasses
import Canon.Lemmas.LowDimensionalTopology.Tower.PathEquivalence

/-!
# The equivalence of a piece

The clauses on paths of a pulled piece say that its map by walks is an equivalence of edge paths.
Every label of the piece is joined to a label of the frontier, as every component of the piece has
one, so its image is a label of the target.

## Main results

* `LowDimensionalTopology.Tower.isPathEquivalence_iff`: equivalences of lists through the clauses on paths.
* `LowDimensionalTopology.Tower.mem_flatten_of_tracks`: values of labels of a piece with tracks at its
  frontier are labels.
* `LowDimensionalTopology.Tower.IsPulledPiece.isPathEquivalence`: the equivalence of a piece.
-/

open Set Function Manifold3
open NormalSurfaces (mem_tetraList)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d dY : ℕ × List (List ℕ)} {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}

/-- A label of a list is a label of a member. -/
theorem listFace_self_iff {c : ℕ × List (List ℕ)} {a : Fin (c.1 + 1)} :
    listFace c a a a ↔ (a : ℕ) ∈ c.2.flatten :=
  ⟨fun ⟨m, hm, ha, _⟩ => List.mem_flatten.2 ⟨m, hm, ha⟩, fun h =>
    let ⟨m, hm, ha⟩ := List.mem_flatten.1 h
    ⟨m, hm, ha, ha, ha⟩⟩

/-- **Equivalences of lists** through the clauses on paths. -/
theorem isPathEquivalence_iff {L A : ℕ} (h : IsWalkMap (listFace d) (listFace dY) L A f π) :
    IsPathEquivalence (listFace d) (listFace dY) f π ↔
      (∀ a : Fin (d.1 + 1), (a : ℕ) ∈ d.2.flatten → (f a : ℕ) ∈ dY.2.flatten) ∧
      (∀ (a : Fin (d.1 + 1)) (w : List (Fin (d.1 + 1))),
        (a :: w).IsChain (fun x y => listFace d x x y) → (a :: w).getLast? = some a →
        IsNullPath dY (walkImage f π (a :: w)) → IsNullPath d (a :: w)) ∧
      (∀ (a b : Fin (d.1 + 1)) (v : List (Fin (dY.1 + 1))),
        (a : ℕ) ∈ d.2.flatten → (b : ℕ) ∈ d.2.flatten →
        (f a :: v).IsChain (fun x y => listFace dY x x y) →
        (f a :: v).getLast? = some (f b) →
        ∃ w, (a :: w).IsChain (fun x y => listFace d x x y) ∧ (a :: w).getLast? = some b ∧
          ∃ n, MovesWithin (listFace dY) n (walkImage f π (a :: w)) (f a :: v)) ∧
      ∀ y : Fin (dY.1 + 1), (y : ℕ) ∈ dY.2.flatten →
        ∃ (a : Fin (d.1 + 1)) (v : List (Fin (dY.1 + 1))), (a : ℕ) ∈ d.2.flatten ∧
          (f a :: v).IsChain (fun x y => listFace dY x x y) ∧
          (f a :: v).getLast? = some y := by
  constructor
  · intro e
    refine ⟨fun a ha => listFace_self_iff.1 (e.maps_vertex a (listFace_self_iff.2 ha)),
      fun a w hw hlast hnull => ?_, fun a b v ha hb hv hlast => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, hn⟩ := hnull
      obtain rfl : f a = x := by simpa [h.head?_walkImage a w] using hx
      exact ⟨a, rfl, e.null a _ _ (isTrack_of_isChain rfl hlast hw) hn⟩
    · obtain ⟨B, w, hw, hn⟩ := e.preimage a b _ _ (listFace_self_iff.2 ha)
        (listFace_self_iff.2 hb) (isTrack_of_isChain rfl hlast hv)
      obtain ⟨w, rfl⟩ := exists_eq_cons hw.head
      exact ⟨w, hw.edges isFaceRel_listFace, hw.last, hn⟩
    · obtain ⟨a, B, v, ha, hv⟩ := e.path_to y (listFace_self_iff.2 hy)
      obtain ⟨v, rfl⟩ := exists_eq_cons hv.head
      exact ⟨a, v, listFace_self_iff.1 ha, hv.edges isFaceRel_listFace, hv.last⟩
  · rintro ⟨hmaps, hnull, hpre, hto⟩
    refine ⟨fun a ha => listFace_self_iff.2 (hmaps a (listFace_self_iff.1 ha)),
      fun a B w hw hn => ?_, fun a b B v ha hb hv => ?_, fun y hy => ?_⟩
    · obtain ⟨w, rfl⟩ := exists_eq_cons hw.head
      obtain ⟨x, hx, hk⟩ := hnull a w (hw.edges isFaceRel_listFace) hw.last
        ⟨f a, h.head?_walkImage a w, hn⟩
      obtain rfl : a = x := by simpa using hx
      exact hk
    · obtain ⟨v, rfl⟩ := exists_eq_cons hv.head
      obtain ⟨w, hw, hlast, hn⟩ := hpre a b v (listFace_self_iff.1 ha) (listFace_self_iff.1 hb)
        (hv.edges isFaceRel_listFace) hv.last
      exact ⟨_, _, isTrack_of_isChain rfl hlast hw, hn⟩
    · obtain ⟨a, v, ha, hv, hlast⟩ := hto y (listFace_self_iff.1 hy)
      exact ⟨a, _, _, listFace_self_iff.2 ha, isTrack_of_isChain rfl hlast hv⟩

variable {c : ℕ × List (List ℕ)}

/-- A label with weight at a point of the space is in a member. -/
theorem mem_flatten_of_ne_zero {u : Fin (c.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace c)
    {i : Fin (c.1 + 1)} (hi : u i ≠ 0) : (i : ℕ) ∈ c.2.flatten :=
  let ⟨m, hm, _, h⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
  List.mem_flatten.2 ⟨m, hm, not_not.1 fun h' => hi (h i h')⟩

/-- A walk with one end in a member stays in the members. -/
theorem mem_flatten_iff_of_isChain : ∀ {w : List (Fin (c.1 + 1))} {a b : Fin (c.1 + 1)},
    (w.IsChain fun x y => listFace c x x y) → w.head? = some a → w.getLast? = some b →
      ((a : ℕ) ∈ c.2.flatten ↔ (b : ℕ) ∈ c.2.flatten)
  | [], _, _, _, h, _ => by simp at h
  | [x], a, b, _, ha, hb => by
    obtain rfl : x = a := by simpa using ha
    obtain rfl : x = b := by simpa using hb
    rfl
  | x :: y :: w, a, b, hw, ha, hb => by
    obtain rfl : x = a := by simpa using ha
    obtain ⟨⟨m, hm, hx, -, hy⟩, hrest⟩ := List.isChain_cons_cons.1 hw
    rw [← mem_flatten_iff_of_isChain (b := b) hrest rfl (by rwa [List.getLast?_cons_cons] at hb)]
    exact iff_of_true (List.mem_flatten.2 ⟨m, hm, hx⟩) (List.mem_flatten.2 ⟨m, hm, hy⟩)

variable {s : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- A label of a list placed in space is joined to a label of the support of a point on the
frontier of the image. -/
theorem exists_track_to_frontier_of_injOn (hinj : InjOn P (tetrahedraSpace d))
    (himage : P '' tetrahedraSpace d = X) {a : Fin (d.1 + 1)} (ha : (a : ℕ) ∈ d.2.flatten) :
    ∃ B w u i, IsTrack (listFace d) B w a i ∧ u ∈ tetrahedraSpace d ∧ P u ∈ frontier X ∧
      u i ≠ 0 := by
  classical
  let J : Fin (d.1 + 1) → Prop := fun b => ∃ B w, IsTrack (listFace d) B w a b
  have hJ : ∀ {l : List ℕ}, l ∈ d.2 → ∀ {b c : Fin (d.1 + 1)}, (b : ℕ) ∈ l → (c : ℕ) ∈ l →
      J b → J c := fun {l} hl b c hb hc ⟨B, w, hw⟩ => by
    have h2 : IsTrack (listFace d) 2 [b, c] b c :=
      ⟨rfl, rfl, List.IsChain.cons_cons ⟨⟨l, hl, hb, hc, hb⟩, ⟨l, hl, hc, hb, hc⟩⟩
        (List.isChain_singleton c), le_rfl⟩
    exact ⟨_, _, hw.append h2 ⟨l, hl, hb, hb, hb⟩⟩
  -- the part of the piece joined to the label, and the rest
  let S : Bool → List (List ℕ) := fun t =>
    d.2.filter fun l => decide (∃ b : Fin (d.1 + 1), (b : ℕ) ∈ l ∧ J b) == t
  let Z : Bool → Set (EuclideanSpace ℝ (Fin 3)) := fun t =>
    P '' ⋃ l ∈ S t, {u | u ∈ stdSimplex ℝ (Fin (d.1 + 1)) ∧ ∀ i : Fin (d.1 + 1),
      (i : ℕ) ∉ l → u i = 0}
  have hS : ∀ t, ∀ l ∈ S t, l ∈ d.2 := fun t l hl => (List.mem_filter.1 hl).1
  have hZ : ∀ t, IsCompact (Z t) := fun t => by
    refine IsCompact.image ?_ P.continuous_of_finiteDimensional
    refine (Set.Finite.subset (List.finite_toSet (S t)) fun l hl => hl).isCompact_biUnion
      fun l _ => ?_
    have hc : IsClosed {u : Fin (d.1 + 1) → ℝ | ∀ i : Fin (d.1 + 1), (i : ℕ) ∉ l → u i = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    exact (isCompact_stdSimplex ℝ _).inter_right hc
  have hcov : X = Z true ∪ Z false := by
    rw [← himage]
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨l, hl, hul⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
      by_cases h : ∃ b : Fin (d.1 + 1), (b : ℕ) ∈ l ∧ J b
      · exact Or.inl ⟨u, mem_iUnion₂.2 ⟨l, List.mem_filter.2 ⟨hl, by simp [h]⟩, hul⟩, rfl⟩
      · exact Or.inr ⟨u, mem_iUnion₂.2 ⟨l, List.mem_filter.2 ⟨hl, by simp [h]⟩, hul⟩, rfl⟩
    all_goals
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨l, hl, hul⟩ := mem_iUnion₂.1 hu
      exact mem_image_of_mem P (NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨l, hS _ l hl, hul⟩)
  obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 ha
  have haJ : J a := ⟨1, [a], IsTrack.refl a⟩
  have hne : (Z true).Nonempty := ⟨P (Pi.single a 1), Pi.single a 1, mem_iUnion₂.2
    ⟨l, List.mem_filter.2 ⟨hl, by simpa using ⟨a, hal, haJ⟩⟩, single_mem_stdSimplex ℝ a,
      fun i hi => Pi.single_eq_of_ne (M := fun _ => ℝ)
        (fun e : i = a => hi (by rw [e]; exact hal)) _⟩, rfl⟩
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.2
    ⟨hne, fun hu => noncompact_univ (EuclideanSpace ℝ (Fin 3)) (hu ▸ hZ true)⟩
  have hzt : z ∈ Z true := (hZ true).isClosed.frontier_subset hz
  -- the two parts do not meet
  have hzf : z ∉ Z false := by
    rintro ⟨v, hv, hvz⟩
    obtain ⟨u, hu, huz⟩ := hzt
    obtain ⟨l₁, hl₁, hul⟩ := mem_iUnion₂.1 hu
    obtain ⟨l₂, hl₂, hvl⟩ := mem_iUnion₂.1 hv
    obtain rfl := hinj (NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨l₁, hS _ _ hl₁, hul⟩)
      (NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨l₂, hS _ _ hl₂, hvl⟩) (huz.trans hvz.symm)
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h0
      simpa [h0] using hul.1.2
    obtain ⟨b, hb, hbJ⟩ : ∃ b : Fin (d.1 + 1), (b : ℕ) ∈ l₁ ∧ J b := by
      simpa using (List.mem_filter.1 hl₁).2
    have hfalse := (List.mem_filter.1 hl₂).2
    simp only [beq_false, Bool.not_eq_true', decide_eq_false_iff_not] at hfalse
    exact hfalse ⟨i, not_not.1 fun h => hi (hvl.2 i h),
      hJ (hS _ _ hl₁) hb (not_not.1 fun h => hi (hul.2 i h)) hbJ⟩
  have hzX : z ∈ frontier X := by
    refine ⟨subset_closure (hcov ▸ Or.inl hzt), fun hint => hz.2 ?_⟩
    rw [hcov] at hint
    exact mem_interior.2 ⟨interior (Z true ∪ Z false) ∩ (Z false)ᶜ, fun w hw =>
      (interior_subset hw.1).resolve_right hw.2,
      isOpen_interior.inter (hZ false).isClosed.isOpen_compl, hint, hzf⟩
  obtain ⟨u, hu, rfl⟩ := hzt
  obtain ⟨l₁, hl₁, hul⟩ := mem_iUnion₂.1 hu
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h0
    simpa [h0] using hul.1.2
  obtain ⟨b, hb, hbJ⟩ : ∃ b : Fin (d.1 + 1), (b : ℕ) ∈ l₁ ∧ J b := by
    simpa using (List.mem_filter.1 hl₁).2
  obtain ⟨B, w, hw⟩ := hJ (hS _ _ hl₁) hb (not_not.1 fun h => hi (hul.2 i h)) hbJ
  exact ⟨B, w, u, i, hw, NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨l₁, hS _ _ hl₁, hul⟩,
    hzX, hi⟩

/-- A label of a piece with tracks at its frontier has its value in a member of the target. -/
theorem mem_flatten_of_tracks {w L A : ℕ}
    (hinj : InjOn P (tetrahedraSpace d)) (himage : P '' tetrahedraSpace d = X)
    (hπ : IsWalkMap (listFace d) (listFace dY) L A f π)
    (htrack : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
      ∃ (j : Fin (d.1 + 1)) (k : Fin (dY.1 + 1)) (τ : List (Fin (dY.1 + 1))),
      u j ≠ 0 ∧
      (k : ℕ) ∈ dY.2.flatten ∧ IsTrack (listFace dY) w τ k (f j))
    {a : Fin (d.1 + 1)} (ha : (a : ℕ) ∈ d.2.flatten) : (f a : ℕ) ∈ dY.2.flatten := by
  obtain ⟨B, v, u, i, hv, hu, huX, hi⟩ := exists_track_to_frontier_of_injOn hinj himage ha
  obtain ⟨j, k, τ, hj, hk, hτ⟩ := htrack u hu huX
  obtain ⟨m, hm, -, hum⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
  have him : (i : ℕ) ∈ m := not_not.1 fun h => hi (hum i h)
  have hij := hv.edges isFaceRel_listFace
  have hstep : ∀ {p q}, listFace d p p q → (f q : ℕ) ∈ dY.2.flatten →
      (f p : ℕ) ∈ dY.2.flatten := fun h =>
    (mem_flatten_iff_of_isChain (hπ.walk _ _ h).1 (hπ.ends _ _).1 (hπ.ends _ _).2).2
  have hfi : (f i : ℕ) ∈ dY.2.flatten :=
    hstep ⟨m, hm, him, him, not_not.1 fun h => hj (hum j h)⟩ ((mem_flatten_iff_of_isChain
      (hτ.edges isFaceRel_listFace) hτ.head hτ.last).1 hk)
  exact (mem_flatten_iff_of_isChain (hπ.isChain_walkImage v hij)
    (by obtain ⟨r, rfl⟩ := exists_eq_cons hv.head; exact hπ.head?_walkImage a r)
    (by obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.1 hv.last
        exact hπ.getLast?_walkImage r i)).2 hfi

/-- A label of a piece goes to a label of the target. -/
theorem IsPulledPiece.map_mem_flatten (hp : IsPulledPiece s dY X g d P f π) {a : Fin (d.1 + 1)}
    (ha : (a : ℕ) ∈ d.2.flatten) : (f a : ℕ) ∈ dY.2.flatten := by
  refine mem_flatten_of_tracks (w := 1) hp.injOn hp.image_eq hp.isWalkMap (fun u hu huX => ?_) ha
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h0
    simpa [h0] using (NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu).choose_spec.2.1.2
  exact ⟨i, f i, [f i], hi, mem_flatten_of_ne_zero (edgeSet_subset _ (hp.bijOn.mapsTo huX))
    (hp.approximates u hu huX i hi), IsTrack.refl (f i)⟩

/-- **The equivalence of a piece.** -/
theorem IsPulledPiece.isPathEquivalence (hp : IsPulledPiece s dY X g d P f π) :
    IsPathEquivalence (listFace d) (listFace dY) f π :=
  (isPathEquivalence_iff hp.isWalkMap).2
    ⟨fun _ ha => hp.map_mem_flatten ha, hp.null_of_image, hp.exists_preimage, hp.exists_path_to⟩

end LowDimensionalTopology.Tower
