/-
The circles on the boundary of a surface in the cylinder.
-/
import Canon.Lemmas.BarNatan.Genus
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ChordSmoothing
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveSmoothing

/-!
# The circles on the boundary of a surface in the cylinder

The boundary of a surface in the cylinder over the disc consists of a curve at the bottom, a curve
at the top and the vertical segments between their ends.  Its components are the circles of the two
curves and the circles that run alternately through their arcs, as in `Smoothing.SameCircle`.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.rim p T T'`: the boundary of a surface from `T` to `T'`.

## Main results

* `ComparisonTheorems.WehrliEmbedded.ncard_pieces_rim`: the number of its components in a given set is the
  number `circleCount` of circles of the recorded smoothings.
-/

open Set Metric Function Topology Jordan FurtherNotions BarNatan BarNatan.CylinderCobordism Relation

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {p : Fin k → ℂ} {T T' : Set ℂ} {O O' : Smoothing k}

/-- The boundary of a surface in the cylinder from the curve `T` at the bottom to the curve `T'` at
the top, which both end in the points `p i`. -/
def rim (p : Fin k → ℂ) (T T' : Set ℂ) : Set (ℂ × ℝ) :=
  T ×ˢ {0} ∪ T' ×ˢ {1} ∪ range p ×ˢ Icc 0 1

/-- The part of a cobordism in the boundary of the cylinder is the rim. -/
theorem inter_boundary_eq_rim {C : Set (ℂ × ℝ)} (hC : IsCobordism (range p) T T' C) :
    {q ∈ C | ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1} = rim p T T' := by
  obtain ⟨hT, hT', -, -, -, h0, h1, hw⟩ := hC
  ext ⟨z, t⟩
  constructor
  · rintro ⟨hq, h | h | h⟩
    · exact Or.inr ((hw z t h).1 hq)
    · simp only at h
      subst h
      exact Or.inl (Or.inl ⟨(h0 z).1 hq, rfl⟩)
    · simp only at h
      subst h
      exact Or.inl (Or.inr ⟨(h1 z).1 hq, rfl⟩)
  · rintro ((⟨hz, ht⟩ | ⟨hz, ht⟩) | ⟨hz, ht⟩)
    · simp only [mem_singleton_iff] at ht
      subst ht
      exact ⟨(h0 z).2 hz, Or.inr (Or.inl rfl)⟩
    · simp only [mem_singleton_iff] at ht
      subst ht
      exact ⟨(h1 z).2 hz, Or.inr (Or.inr rfl)⟩
    · have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 (hT.2.2.2.2.ge hz).2
      exact ⟨(hw z t hz1).2 ⟨hz, ht⟩, Or.inl hz1⟩

/-- The component of a curve through a point on the circle is an arc to the paired point. -/
theorem isArc_of_pair (hinj : Injective p) (hT : IsSmoothing (range p) T)
    (hO : ∀ i, p (O.pair i) ∈ connectedComponentIn T (p i)) (i : Fin k) :
    IsArc (connectedComponentIn T (p i)) (p i) (p (O.pair i)) ∧
      connectedComponentIn T (p i) ∩ sphere 0 1 = {p i, p (O.pair i)} := by
  obtain ⟨-, hc, hT1, hneat, hTp⟩ := hT
  have hmem : ∀ i, p i ∈ T ∧ p i ∈ sphere (0 : ℂ) 1 := fun i => hTp.ge (mem_range_self i)
  have hi : p i ∈ connectedComponentIn T (p i) := mem_connectedComponentIn (hmem i).1
  have hne : p i ≠ p (O.pair i) := fun h => O.pair_ne i (hinj h).symm
  rcases isArc_or_isJordanCurve_of_mem_pieces hc hneat hT1 (mem_image_of_mem _ (hmem i).1) with
    ⟨a, b, hab, hends⟩ | ⟨-, hd⟩
  · rcases hends.le ⟨hi, (hmem i).2⟩ with h1 | h1 <;>
      rcases hends.le ⟨hO i, (hmem _).2⟩ with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [mem_singleton_iff] at h2
      subst h1 h2
      exact ⟨hab, hends⟩
    · rw [mem_singleton_iff] at h1
      subst h1 h2
      exact ⟨hab.symm, hends.trans (pair_comm _ _)⟩
    · exact absurd (h1.trans h2.symm) hne
  · exact absurd (mem_ball_zero_iff.1 (hd hi)) (mem_sphere_zero_iff_norm.1 (hmem i).2).not_lt

/-- The part of the boundary at the boundary point `i`: the arcs of the two curves that end there
and the vertical segment between them. -/
def corner (p : Fin k → ℂ) (T T' : Set ℂ) (i : Fin k) : Set (ℂ × ℝ) :=
  connectedComponentIn T (p i) ×ˢ {0} ∪ connectedComponentIn T' (p i) ×ˢ {1} ∪ {p i} ×ˢ Icc 0 1

/-- Where the points of a corner lie. -/
theorem mem_corner (hT : IsSmoothing (range p) T) (hT' : IsSmoothing (range p) T') {i : Fin k}
    {q : ℂ × ℝ} (hq : q ∈ corner p T T' i) :
    q.2 = 0 ∧ q.1 ∈ connectedComponentIn T (p i) ∨
      q.2 = 1 ∧ q.1 ∈ connectedComponentIn T' (p i) ∨ q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ q.1 = p i := by
  have h1 : p i ∈ connectedComponentIn T (p i) :=
    mem_connectedComponentIn (hT.2.2.2.2.ge (mem_range_self i)).1
  have h2 : p i ∈ connectedComponentIn T' (p i) :=
    mem_connectedComponentIn (hT'.2.2.2.2.ge (mem_range_self i)).1
  rcases hq with (⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, -⟩
  · exact Or.inl ⟨h', h⟩
  · exact Or.inr (Or.inl ⟨h', h⟩)
  · rw [mem_singleton_iff] at h
    by_cases h0 : q.2 = 0
    · exact Or.inl ⟨h0, h ▸ h1⟩
    by_cases h3 : q.2 = 1
    · exact Or.inr (Or.inl ⟨h3, h ▸ h2⟩)
    · exact Or.inr (Or.inr ⟨h0, h3, h⟩)

/-- A corner is compact and connected. -/
theorem isConnected_corner (hT : IsSmoothing (range p) T) (hT' : IsSmoothing (range p) T')
    (i : Fin k) : IsClosed (corner p T T' i) ∧ IsConnected (corner p T T' i) := by
  have h1 := (hT.2.2.2.2.ge (mem_range_self i)).1
  have h2 := (hT'.2.2.2.2.ge (mem_range_self i)).1
  refine ⟨(((isClosed_of_mem_pieces hT.2.1.isClosed (mem_image_of_mem _ h1)).prod
    isClosed_singleton).union ((isClosed_of_mem_pieces hT'.2.1.isClosed
      (mem_image_of_mem _ h2)).prod isClosed_singleton)).union
      (isClosed_singleton.prod isClosed_Icc), ?_⟩
  have h3 := isConnected_connectedComponentIn_iff.2 h1
  have h4 := isConnected_connectedComponentIn_iff.2 h2
  have h5 : IsConnected ({p i} ×ˢ Icc (0 : ℝ) 1) :=
    isConnected_singleton.prod (isConnected_Icc zero_le_one)
  rw [corner, union_right_comm]
  refine IsConnected.union ⟨(p i, 1), Or.inr ⟨rfl, zero_le_one, le_rfl⟩,
    mem_connectedComponentIn h2, rfl⟩ (IsConnected.union ⟨(p i, 0), ⟨mem_connectedComponentIn h1,
      rfl⟩, rfl, le_rfl, zero_le_one⟩ (h3.prod isConnected_singleton) h5)
    (h4.prod isConnected_singleton)

/-- Two arcs of a curve that meet have the same ends. -/
theorem eq_or_eq_pair (hinj : Injective p) (hT : IsSmoothing (range p) T)
    (hO : ∀ i, p (O.pair i) ∈ connectedComponentIn T (p i)) {i j : Fin k} {z : ℂ}
    (hi : z ∈ connectedComponentIn T (p i)) (hj : z ∈ connectedComponentIn T (p j)) :
    j = i ∨ j = O.pair i := by
  have h1 := hT.2.2.2.2.ge (mem_range_self j)
  have h2 : p j ∈ connectedComponentIn T (p i) := by
    rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hj]
    exact mem_connectedComponentIn h1.1
  exact ((isArc_of_pair hinj hT hO i).2.le ⟨h2, h1.2⟩).imp (fun h => hinj h) fun h => hinj h

/-- Corners that meet belong to one circle. -/
theorem sameCircle_of_mem_corner (hinj : Injective p) (hT : IsSmoothing (range p) T)
    (hT' : IsSmoothing (range p) T') (hO : ∀ i, p (O.pair i) ∈ connectedComponentIn T (p i))
    (hO' : ∀ i, p (O'.pair i) ∈ connectedComponentIn T' (p i)) {i j : Fin k} {q : ℂ × ℝ}
    (hi : q ∈ corner p T T' i) (hj : q ∈ corner p T T' j) : O.SameCircle O' i j := by
  have hr := (Smoothing.sameCircle_equivalence O O').refl i
  rcases mem_corner hT hT' hi with ⟨h, hi⟩ | ⟨h, hi⟩ | ⟨h, h', hi⟩ <;>
    rcases mem_corner hT hT' hj with ⟨g, hj⟩ | ⟨g, hj⟩ | ⟨g, g', hj⟩
  · rcases eq_or_eq_pair hinj hT hO hi hj with rfl | rfl
    exacts [hr, Smoothing.sameCircle_pair O O' i]
  · exact absurd (h.symm.trans g) zero_ne_one
  · exact absurd h g
  · exact absurd (g.symm.trans h) zero_ne_one
  · rcases eq_or_eq_pair hinj hT' hO' hi hj with rfl | rfl
    exacts [hr, Smoothing.sameCircle_pair' O O' i]
  · exact absurd h g'
  · exact absurd g h
  · exact absurd g h'
  · rwa [← hinj (hi.symm.trans hj)]

/-- Points on one circle are joined by arcs of the two smoothings. -/
theorem reflTransGen_of_sameCircle {i j : Fin k} (h : O.SameCircle O' i j) :
    ReflTransGen (fun a b => b = O.pair a ∨ b = O'.pair a) i j := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ m : ℕ, ReflTransGen (fun a b => b = O.pair a ∨ b = O'.pair a) i
      ((O.turn O')^[m] i) := fun m => by
    induction m with
    | zero => exact .refl
    | succ m ih =>
      rw [iterate_succ_apply']
      exact (ih.tail (Or.inl rfl)).tail (Or.inr rfl)
  rcases hn with rfl | rfl
  · exact key n
  · exact (key n).tail (Or.inl rfl)

/-- A point of a curve lies on an arc or on a circle of the curve. -/
theorem exists_mem_arc_or_loop (hT : IsSmoothing (range p) T) {γ : O.Loop → Set ℂ}
    (hγ : BijOn γ univ {K ∈ connectedComponentIn T '' T | K ⊆ ball 0 1}) {z : ℂ} (hz : z ∈ T) :
    (∃ i, z ∈ connectedComponentIn T (p i)) ∨ ∃ l, z ∈ γ l := by
  obtain ⟨-, hc, hT1, hneat, hTp⟩ := hT
  have hK : connectedComponentIn T z ∈ connectedComponentIn T '' T := mem_image_of_mem _ hz
  rcases isArc_or_isJordanCurve_of_mem_pieces hc hneat hT1 hK with ⟨a, b, hab, hends⟩ | ⟨-, hd⟩
  · obtain ⟨ha, ha1⟩ := hends.ge (Or.inl rfl)
    obtain ⟨i, rfl⟩ := hTp.le ⟨connectedComponentIn_subset _ _ ha, ha1⟩
    exact Or.inl ⟨i, connectedComponentIn_eq ha ▸ mem_connectedComponentIn hz⟩
  · obtain ⟨l, -, hl⟩ := hγ.surjOn ⟨hK, hd⟩
    exact Or.inr ⟨l, hl ▸ mem_connectedComponentIn hz⟩

/-- The circles of two smoothings: those through boundary points, then the loops. -/
abbrev CircleIndex (O O' : Smoothing k) : Type :=
  {Q : Finset (Fin k) // Q ∈ Finset.univ.image fun i => Finset.univ.filter (O.SameCircle O' i)} ⊕
    O.Loop ⊕ O'.Loop

/-- The circles on the boundary of the cylinder. -/
def circ (p : Fin k → ℂ) (T T' : Set ℂ) (γ : O.Loop → Set ℂ) (γ' : O'.Loop → Set ℂ) :
    CircleIndex O O' → Set (ℂ × ℝ)
  | .inl Q => ⋃ i ∈ (Q.1 : Set (Fin k)), corner p T T' i
  | .inr (.inl l) => γ l ×ˢ {0}
  | .inr (.inr l) => γ' l ×ˢ {1}

/-- **The components of the boundary of a surface in the cylinder.** -/
theorem pieces_rim (hinj : Injective p) (hT : IsSmoothing (range p) T)
    (hT' : IsSmoothing (range p) T') (hO : ∀ i, p (O.pair i) ∈ connectedComponentIn T (p i))
    (hO' : ∀ i, p (O'.pair i) ∈ connectedComponentIn T' (p i)) {γ : O.Loop → Set ℂ}
    {γ' : O'.Loop → Set ℂ} (hγ : BijOn γ univ {K ∈ connectedComponentIn T '' T | K ⊆ ball 0 1})
    (hγ' : BijOn γ' univ {K ∈ connectedComponentIn T' '' T' | K ⊆ ball 0 1}) :
    Injective (circ p T T' γ γ') ∧ pieces (rim p T T') = range (circ p T T' γ γ') := by
  have hEq := Smoothing.sameCircle_equivalence O O'
  have hQ : ∀ Q ∈ Finset.univ.image fun i => Finset.univ.filter (O.SameCircle O' i),
      ∀ i ∈ Q, ∀ j, j ∈ Q ↔ O.SameCircle O' i j := fun Q hQ i hi j => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨fun h => hEq.trans (hEq.symm hi) h, fun h => hEq.trans hi h⟩
  have hne : ∀ Q ∈ Finset.univ.image fun i => Finset.univ.filter (O.SameCircle O' i),
      Q.Nonempty := fun Q hQ => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, hEq.refl a⟩⟩
  have hclosed : ∀ x, IsClosed (circ p T T' γ γ' x) := by
    rintro (Q | l | l)
    · exact Q.1.finite_toSet.isClosed_biUnion fun i _ => (isConnected_corner hT hT' i).1
    · exact (isClosed_of_mem_pieces hT.2.1.isClosed (hγ.mapsTo (mem_univ l)).1).prod
        isClosed_singleton
    · exact (isClosed_of_mem_pieces hT'.2.1.isClosed (hγ'.mapsTo (mem_univ l)).1).prod
        isClosed_singleton
  have hconn : ∀ x, IsConnected (circ p T T' γ γ' x) := by
    rintro (⟨Q, hQm⟩ | l | l)
    · refine IsConnected.biUnion_of_reflTransGen (hne Q hQm)
        (fun i _ => (isConnected_corner hT hT' i).2) fun i hi j hj => ?_
      have h1 := reflTransGen_of_sameCircle ((hQ Q hQm i hi j).1 hj)
      have hmem : ∀ a, p a ∈ T ∧ p a ∈ T' := fun a =>
        ⟨(hT.2.2.2.2.ge (mem_range_self a)).1, (hT'.2.2.2.2.ge (mem_range_self a)).1⟩
      suffices H : ∀ b, ReflTransGen (fun a b => b = O.pair a ∨ b = O'.pair a) i b →
          O.SameCircle O' i b ∧ ReflTransGen (fun i j =>
            (corner p T T' i ∩ corner p T T' j).Nonempty ∧ i ∈ (Q : Set (Fin k))) i b from
        (H j h1).2
      intro b hb
      induction hb with
      | refl => exact ⟨hEq.refl i, .refl⟩
      | @tail b c _ hbc ih =>
        have hbQ : b ∈ (Q : Set (Fin k)) := (hQ Q hQm i hi b).2 ih.1
        rcases hbc with rfl | rfl
        · exact ⟨hEq.trans ih.1 (Smoothing.sameCircle_pair O O' b), ih.2.tail
            ⟨⟨(p (O.pair b), 0), Or.inl (Or.inl ⟨hO b, rfl⟩),
              Or.inl (Or.inl ⟨mem_connectedComponentIn (hmem _).1, rfl⟩)⟩, hbQ⟩⟩
        · exact ⟨hEq.trans ih.1 (Smoothing.sameCircle_pair' O O' b), ih.2.tail
            ⟨⟨(p (O'.pair b), 1), Or.inl (Or.inr ⟨hO' b, rfl⟩),
              Or.inl (Or.inr ⟨mem_connectedComponentIn (hmem _).2, rfl⟩)⟩, hbQ⟩⟩
    · obtain ⟨z, hz, hl⟩ := (hγ.mapsTo (mem_univ l)).1
      show IsConnected (γ l ×ˢ {0})
      rw [← hl]
      exact (isConnected_connectedComponentIn_iff.2 hz).prod isConnected_singleton
    · obtain ⟨z, hz, hl⟩ := (hγ'.mapsTo (mem_univ l)).1
      show IsConnected (γ' l ×ˢ {1})
      rw [← hl]
      exact (isConnected_connectedComponentIn_iff.2 hz).prod isConnected_singleton
  -- loops are disjoint from the arcs and from each other
  have hloop : ∀ {T : Set ℂ} {K L : Set ℂ} {z : ℂ}, K ∈ connectedComponentIn T '' T →
      L ∈ connectedComponentIn T '' T → z ∈ K → z ∈ L → K = L := by
    rintro T _ _ z ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h h'
    rw [connectedComponentIn_eq h, connectedComponentIn_eq h']
  have hball : ∀ {K : Set ℂ} {i : Fin k}, K ⊆ ball 0 1 → p i ∉ K := fun {K i} hK hi =>
    (mem_ball_zero_iff.1 (hK hi)).ne
      (mem_sphere_zero_iff_norm.1 (hT.2.2.2.2.ge (mem_range_self i)).2)
  have harc : ∀ l {i} {z : ℂ}, z ∈ γ l → z ∉ connectedComponentIn T (p i) := fun l {i z} h h' => by
    have hi := (hT.2.2.2.2.ge (mem_range_self i)).1
    have h1 := hloop (hγ.mapsTo (mem_univ l)).1 (mem_image_of_mem _ hi) h h'
    exact hball (hγ.mapsTo (mem_univ l)).2 (h1 ▸ mem_connectedComponentIn hi)
  have harc' : ∀ l {i} {z : ℂ}, z ∈ γ' l → z ∉ connectedComponentIn T' (p i) :=
    fun l {i z} h h' => by
    have hi := (hT'.2.2.2.2.ge (mem_range_self i)).1
    have h1 := hloop (hγ'.mapsTo (mem_univ l)).1 (mem_image_of_mem _ hi) h h'
    exact hball (hγ'.mapsTo (mem_univ l)).2 (h1 ▸ mem_connectedComponentIn hi)
  have huniq : ∀ x y (q : ℂ × ℝ), q ∈ circ p T T' γ γ' x → q ∈ circ p T T' γ γ' y → x = y := by
    have h1 : ∀ Q l (q : ℂ × ℝ), q ∈ circ p T T' γ γ' (.inl Q) →
        q ∉ circ p T T' γ γ' (.inr l) := by
      rintro Q l q h h'
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
      rcases l with l | l <;> obtain ⟨hl, hq⟩ := h' <;>
        rcases mem_corner hT hT' hi with ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, h0', -⟩
      · exact harc l hl hi
      · exact zero_ne_one (hq.symm.trans h0)
      · exact h0 hq
      · exact zero_ne_one (h0.symm.trans hq)
      · exact harc' l hl hi
      · exact h0' hq
    rintro (Q | l | l) (Q' | l' | l') q h h'
    · obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 h
      obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 h'
      have h2 := sameCircle_of_mem_corner hinj hT hT' hO hO' hqi hqj
      refine congrArg _ (Subtype.ext (Finset.ext fun a => ?_))
      rw [hQ _ Q.2 i hi, hQ _ Q'.2 j hj]
      exact ⟨fun h => hEq.trans (hEq.symm h2) h, fun h => hEq.trans h2 h⟩
    · exact (h1 _ _ q h h').elim
    · exact (h1 _ _ q h h').elim
    · exact (h1 _ _ q h' h).elim
    · rw [hγ.injOn (mem_univ l) (mem_univ l')
        (hloop (hγ.mapsTo (mem_univ l)).1 (hγ.mapsTo (mem_univ l')).1 h.1 h'.1)]
    · exact absurd (h.2.symm.trans h'.2) zero_ne_one
    · exact (h1 _ _ q h' h).elim
    · exact absurd (h'.2.symm.trans h.2) zero_ne_one
    · rw [hγ'.injOn (mem_univ l) (mem_univ l')
        (hloop (hγ'.mapsTo (mem_univ l)).1 (hγ'.mapsTo (mem_univ l')).1 h.1 h'.1)]
  have hcorner : ∀ i, corner p T T' i ⊆ ⋃ x, circ p T T' γ γ' x := fun i q hq =>
    mem_iUnion.2 ⟨.inl ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, mem_iUnion₂.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hEq.refl i⟩, hq⟩⟩
  have hun : rim p T T' = ⋃ x, circ p T T' γ γ' x := by
    refine Subset.antisymm ?_ (iUnion_subset ?_)
    · rintro ⟨z, t⟩ ((⟨hz, ht⟩ | ⟨hz, ht⟩) | ⟨⟨i, rfl⟩, ht⟩)
      · rcases exists_mem_arc_or_loop hT hγ hz with ⟨i, hi⟩ | ⟨l, hl⟩
        exacts [hcorner i (Or.inl (Or.inl ⟨hi, ht⟩)), mem_iUnion.2 ⟨.inr (.inl l), hl, ht⟩]
      · rcases exists_mem_arc_or_loop hT' hγ' hz with ⟨i, hi⟩ | ⟨l, hl⟩
        exacts [hcorner i (Or.inl (Or.inr ⟨hi, ht⟩)), mem_iUnion.2 ⟨.inr (.inr l), hl, ht⟩]
      · exact hcorner i (Or.inr ⟨rfl, ht⟩)
    · rintro (Q | l | l) q hq
      · obtain ⟨i, -, (hi | hi) | hi⟩ := mem_iUnion₂.1 hq
        exacts [Or.inl (Or.inl ⟨connectedComponentIn_subset _ _ hi.1, hi.2⟩),
          Or.inl (Or.inr ⟨connectedComponentIn_subset _ _ hi.1, hi.2⟩),
          Or.inr ⟨⟨i, hi.1.symm⟩, hi.2⟩]
      · exact Or.inl (Or.inl ⟨subset_of_mem_pieces (hγ.mapsTo (mem_univ l)).1 hq.1, hq.2⟩)
      · exact Or.inl (Or.inr ⟨subset_of_mem_pieces (hγ'.mapsTo (mem_univ l)).1 hq.1, hq.2⟩)
  refine ⟨fun x y hxy => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := (hconn x).nonempty
    exact huniq x y q hq (hxy ▸ hq)
  · rw [hun, pieces_iUnion hclosed hconn fun x y hxy =>
      disjoint_left.2 fun q hx hy => hxy (huniq x y q hx hy)]

/-- **The number of circles on the boundary of a part of a surface.**  If each component of the
boundary lies in the set `K` or misses it, then the number of those in `K` is the number of circles
that the recorded smoothings have through the boundary points and the loops in `K`. -/
theorem ncard_pieces_rim (hinj : Injective p) (hT : IsSmoothing (range p) T)
    (hT' : IsSmoothing (range p) T') (hO : ∀ i, p (O.pair i) ∈ connectedComponentIn T (p i))
    (hO' : ∀ i, p (O'.pair i) ∈ connectedComponentIn T' (p i)) {γ : O.Loop → Set ℂ}
    {γ' : O'.Loop → Set ℂ} (hγ : BijOn γ univ {K ∈ connectedComponentIn T '' T | K ⊆ ball 0 1})
    (hγ' : BijOn γ' univ {K ∈ connectedComponentIn T' '' T' | K ⊆ ball 0 1}) {K : Set (ℂ × ℝ)}
    (hK : ∀ L ∈ pieces (rim p T T'), L ⊆ K ∨ Disjoint L K) {S : Finset (Port O O')}
    (hS : ∀ i, Sum.inl i ∈ S ↔ {p i} ×ˢ Icc (0 : ℝ) 1 ⊆ K)
    (hS0 : ∀ l, Sum.inr (Sum.inl l) ∈ S ↔ γ l ×ˢ {(0 : ℝ)} ⊆ K)
    (hS1 : ∀ l, Sum.inr (Sum.inr l) ∈ S ↔ γ' l ×ˢ {(1 : ℝ)} ⊆ K) :
    {L ∈ pieces (rim p T T') | L ⊆ K}.ncard = circleCount O O' S := by
  classical
  obtain ⟨hci, hpc⟩ := pieces_rim hinj hT hT' hO hO' hγ hγ'
  have hEq := Smoothing.sameCircle_equivalence O O'
  have h1 : {L ∈ pieces (rim p T T') | L ⊆ K} =
      circ p T T' γ γ' '' ↑(Finset.univ.filter fun x => circ p T T' γ γ' x ⊆ K) := by
    ext L
    simp only [hpc, Finset.coe_filter, Finset.mem_univ, true_and, mem_image, mem_ofPred_eq,
      mem_range]
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hx⟩
  have h2 : ∀ Q : {Q : Finset (Fin k) //
      Q ∈ Finset.univ.image fun i => Finset.univ.filter (O.SameCircle O' i)}, ∀ i ∈ Q.1,
      (circ p T T' γ γ' (.inl Q) ⊆ K ↔ Sum.inl i ∈ S) := fun Q i hi => by
    have h3 : {p i} ×ˢ Icc (0 : ℝ) 1 ⊆ circ p T T' γ γ' (.inl Q) := fun q hq =>
      mem_iUnion₂.2 ⟨i, hi, Or.inr hq⟩
    refine ⟨fun h => (hS i).2 (h3.trans h), fun h => ?_⟩
    refine (hK _ (hpc.ge (mem_range_self _))).resolve_right fun hd => ?_
    have h4 : (p i, (0 : ℝ)) ∈ {p i} ×ˢ Icc (0 : ℝ) 1 := ⟨rfl, le_rfl, zero_le_one⟩
    exact hd.le_bot ⟨h3 h4, (hS i).1 h h4⟩
  rw [h1, ncard_image_of_injective _ hci, ncard_coe_finset, Finset.card_filter,
    Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter, circleCount]
  congr 1
  · rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext Q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 Q.2
      refine ⟨i, (h2 Q i ?_).1 hQ, hi⟩
      rw [← hi]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hEq.refl i⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
        (h2 _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hEq.refl i⟩)).2 hi, rfl⟩
  · refine congrArg _ (Finset.filter_congr fun l _ => ?_)
    rcases l with l | l
    exacts [(hS0 l).symm, (hS1 l).symm]

end ComparisonTheorems.WehrliEmbedded
