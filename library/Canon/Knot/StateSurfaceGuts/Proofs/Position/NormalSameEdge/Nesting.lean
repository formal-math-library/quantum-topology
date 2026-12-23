/-
The half discs of the returning chords are disjoint, and so are the cubes.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSameEdge.Cube

/-!
# No nesting

The squares that start inside the half disc of a chord end inside that of the following chord,
so the numbers of chords inside the half discs do not fall along the annulus, and so are equal;
as nested chords would have different numbers, none are nested.  The cubes beside the squares are
then disjoint.

## Main results

* `SkeinStructure.Guts.SpanningBand.Halves.disjoint_half`.
* `SkeinStructure.Guts.SpanningBand.Halves.exists_disjoint_cubes`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.SpanningBand.Halves

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {c : C(Circle × I, X)} {K : SpanningBand D c} (H : K.Halves)

/-- **The half discs in one disc are disjoint.** -/
theorem disjoint_half (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hD : D.IsPrime)
    (hA : Manifold3.IsEssentialAnnulus P (range c)) {w v : K.times} (hne : w ≠ v)
    (hd : K.disc w = K.disc v) : Disjoint (range (H.half w)) (range (H.half v)) := by
  classical
  have := K.finite.to_subtype
  let N : K.times → Set K.times := fun w =>
    {v | v ≠ w ∧ K.disc v = K.disc w ∧ K.chord v 0 ∈ range (H.half w)}
  have hend : ∀ w u, K.chord w u ∈ range (H.half w) := fun w u => ⟨_, H.half_bottom w u⟩
  have hchord : ∀ {w v}, v ≠ w → K.disc v = K.disc w →
      (range (K.chord v) ∩ range (H.half w)).Nonempty →
      range (K.chord v) ⊆ range (H.half w) := fun h1 h2 h3 =>
    H.subset_half _ _ (isPreconnected_range (K.chord _).continuous) (K.disjoint_chord h1 h2) h3
  have hapart : ∀ {w v}, v ∈ N w → Disjoint (range (H.half v)) (range (K.chord w)) := by
    intro w v ⟨h1, h2, h3⟩
    by_contra hmeet
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hmeet
    have hwv := hchord h1.symm h2.symm ⟨z, hz', hz⟩
    have hvw := hchord h1 h2 ⟨_, mem_range_self 0, h3⟩
    rcases H.antisymm w v h2.symm (hvw (mem_range_self 0)) (hvw (mem_range_self 1))
      (hwv (mem_range_self 0)) (hwv (mem_range_self 1)) with e | e <;>
      exact disjoint_left.1 (K.disjoint_chord h1 h2) (mem_range_self 0) (e ▸ mem_range_self _)
  have hnest : ∀ {w v}, v ∈ N w → range (H.half v) ⊆ range (H.half w) := fun {w v} hv =>
    H.subset_half w _ (isPreconnected_range (H.half v).continuous) (hapart hv)
      ⟨_, hend v 0, hv.2.2⟩
  -- the squares carry the chords inside on to the following half disc
  have hle : ∀ w, (N w).ncard ≤ (N (K.next w)).ncard := by
    intro w
    obtain ⟨G, -, -, hG0, hG1, hGs, -, -, hGsep⟩ := H.exists_cube hX hP hD hA w
    have hstep : ∀ v ∈ N w, ∃ v' ∈ N (K.next w), ∃ (p : K.times) (x : I), (x = 0 ∨ x = 1) ∧
        K.piece p (x, 0) = D.side (K.disc w) (K.post w) (K.chord v 0) ∧
        K.piece p (unitInterval.symm x, 0) =
          D.side (K.disc (K.next w)) (!K.post (K.next w)) (K.chord v' 0) := by
      rintro v ⟨hvw, hdv, y, hy⟩
      have hs : |K.sign v * DiscSystem.height (K.post w)| ≤ 2 := by
        rw [K.height_post]
        rcases K.sign_eq v with e | e <;> rcases K.sign_eq w with e' | e' <;> norm_num [e, e']
      have hslab := K.eq_slab v _ hs 0
      rw [← mul_assoc (K.sign v), show K.sign v * K.sign v = 1 by
        rcases K.sign_eq v with e | e <;> simp [e], one_mul, hdv] at hslab
      change _ = D.side (K.disc w) (K.post w) (K.chord v 0) at hslab
      obtain ⟨p, x, hpx⟩ := K.exists_piece_eq
        (p := ((v : Circle) * Circle.exp (K.width * (K.sign v * DiscSystem.height (K.post w))), 0))
        (hslab ▸ DiscSystem.range_side_subset_cut _ _ (mem_range_self _))
      rw [hslab] at hpx
      dsimp only at hpx
      have hpw : p ≠ w := by
        rintro rfl
        rcases K.eq_of_piece_eq_side hpx with ⟨-, -, -, h⟩ | ⟨-, h1, h2, -⟩
        · exact disjoint_left.1 (K.disjoint_chord hvw hdv) (mem_range_self 0)
            (h ▸ mem_range_self _)
        · exact K.side_ne p (Prod.ext h1 h2)
      have hsub : range (K.piece p) ⊆ range G := by
        refine hGsep _ (K.isPreconnected_piece p) ?_ (disjoint_left.2 ?_)
          ⟨_, mem_range_self (x, (0 : I)), ?_⟩
        · rintro _ ⟨q, rfl⟩
          exact K.piece_mem_cut p q
        · rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
          exact hpw (K.eq_of_piece_eq hq').1.symm
        · exact ⟨(0, y), by rw [hG0, hy]; exact hpx.symm⟩
      obtain ⟨v', x', hx', hpx'⟩ : ∃ (v' : K.times) (x' : I), x' = unitInterval.symm x ∧
          ∃ i b, K.disc v' = i ∧ K.piece p (x', 0) = D.side i b (K.chord v' 0) ∧
            (i, b) ≠ (K.disc w, K.post w) := by
        rcases K.eq_of_piece_eq_side hpx with ⟨e, h1, h2, -⟩ | ⟨e, h1, h2, -⟩ <;> dsimp only at e
        · exact ⟨K.next p, 1, by simp [e], _, _, rfl, K.piece_one p 0,
            fun he => K.side_ne p ((Prod.ext h1 h2).symm.trans he.symm)⟩
        · exact ⟨p, 0, by simp [e], _, _, rfl, K.piece_zero p 0,
            fun he => K.side_ne p (he.trans (Prod.ext h1 h2))⟩
      obtain ⟨i, b, hi, hpv, hib⟩ := hpx'
      obtain ⟨⟨a, y'⟩, hq⟩ := hsub (mem_range_self (x', (0 : I)))
      rw [hpv] at hq
      rcases hGs _ _ _ _ hq with ha | ha <;> dsimp only at ha <;> subst ha
      · rw [hG0] at hq
        exact absurd (DiscSystem.side_inj hq).1.symm hib
      rw [hG1] at hq
      obtain ⟨h1, h2⟩ := DiscSystem.side_inj hq
      have hdv' : K.disc v' = K.disc (K.next w) := hi.trans (congrArg Prod.fst h1).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      refine ⟨v', ⟨?_, hdv', h2 ▸ mem_range_self y'⟩, p, x, ?_, hpx, hx' ▸ hpv⟩
      · rintro rfl
        rw [← K.piece_one] at hpv
        exact hpw (K.eq_of_piece_eq hpv).1
      · rcases K.eq_of_piece_eq_side hpx with ⟨e, -⟩ | ⟨e, -⟩
        exacts [Or.inl e, Or.inr e]
    choose! f hf p x hx hfx hfx' using hstep
    refine ncard_le_ncard_of_injOn f hf fun v hv v' hv' e => ?_
    have h1 := hfx' v hv
    rw [e, ← hfx' v' hv'] at h1
    obtain ⟨hp, hxx⟩ := K.eq_of_piece_eq h1
    have h2 := hfx v hv
    rw [hp, show x v = x v' from unitInterval.symm_bijective.1 (congrArg Prod.fst hxx),
      hfx v' hv'] at h2
    by_contra hvv
    exact disjoint_left.1 (K.disjoint_chord hvv (hv.2.1.trans hv'.2.1.symm)) (mem_range_self 0)
      ((DiscSystem.side_inj h2).2 ▸ mem_range_self 0)
  -- so no chord is inside another half disc
  have hconst : ∀ w v, (N w).ncard = (N v).ncard := by
    obtain ⟨⟨w₀, hw₀⟩, -, hmax⟩ := Set.exists_max_image (univ : Set K.times)
      (fun w => (N w).ncard) finite_univ ⟨⟨_, K.nonempty.some_mem⟩, trivial⟩
    have h := K.forall_of_next (Q := fun w => (N w).ncard = (N ⟨w₀, hw₀⟩).ncard) rfl
      fun w hw => le_antisymm (hmax _ trivial) (hw ▸ hle w)
    exact fun w v => (h w).trans (h v).symm
  have hempty : ∀ w v, v ∉ N w := fun w v hv => (hconst v w).not_lt <| ncard_lt_ncard
    (ssubset_iff_subset_ne.2 ⟨fun u hu =>
      ⟨fun e => disjoint_left.1 (hapart hv) (e ▸ hu.2.2 : K.chord w 0 ∈ range (H.half v))
        (mem_range_self 0), hu.2.1.trans hv.2.1, hnest hv hu.2.2⟩,
      fun e => (e.symm ▸ hv : v ∈ N v).1 rfl⟩) (toFinite _)
  by_contra hmeet
  obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hmeet
  by_cases hcw : Disjoint (range (H.half v)) (range (K.chord w))
  · exact hempty w v ⟨hne.symm, hd.symm,
      H.subset_half w _ (isPreconnected_range (H.half v).continuous) hcw ⟨z, hz', hz⟩ (hend v 0)⟩
  · obtain ⟨z', h1, h2⟩ := not_disjoint_iff.1 hcw
    exact hempty v w ⟨hne, hd, hchord hne hd ⟨z', h2, h1⟩ (mem_range_self 0)⟩

/-- **Cubes beside the squares, disjoint.** -/
theorem exists_disjoint_cubes (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (hA : Manifold3.IsEssentialAnnulus P (range c)) :
    ∃ G : K.times → C(I × (I × I), X), (∀ w, Function.Injective (G w)) ∧
      (∀ w x u, G w (x, u, 0) = K.piece w (x, u)) ∧
      (∀ w y, G w (0, y) = D.side (K.disc w) (K.post w) (H.half w y)) ∧
      (∀ w y, G w (1, y) =
        D.side (K.disc (K.next w)) (!K.post (K.next w)) (H.half (K.next w) y)) ∧
      (∀ w q i b z, G w q = D.side i b z → q.1 = 0 ∨ q.1 = 1) ∧
      (∀ w x y, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) → G w (x, y) ∈ P) ∧
      (∀ w, range (G w) ⊆ D.cut) ∧ Pairwise fun w v => Disjoint (range (G w)) (range (G v)) := by
  choose G hGi hGb hG0 hG1 hGs hGP hGc hGsep using H.exists_cube hX hP hD hA
  refine ⟨G, hGi, hGb, hG0, hG1, hGs, hGP, hGc, ?_⟩
  have hoff : ∀ {w v}, w ≠ v → K.piece v (0, 0) ∉ range (G w) := by
    rintro w v hne ⟨⟨a, y⟩, hq⟩
    rw [K.piece_zero] at hq
    have hmem : K.chord v 0 ∈ range (H.half v) := ⟨_, H.half_bottom v 0⟩
    rcases hGs w _ _ _ _ hq with ha | ha <;> dsimp only at ha <;> subst ha
    · rw [hG0] at hq
      obtain ⟨h1, h2⟩ := DiscSystem.side_inj hq
      exact disjoint_left.1 (H.disjoint_half hX hP hD hA hne (congrArg Prod.fst h1))
        (mem_range_self y) (h2 ▸ hmem)
    · rw [hG1] at hq
      obtain ⟨h1, h2⟩ := DiscSystem.side_inj hq
      rcases eq_or_ne (K.next w) v with rfl | hne'
      · simp at h1
      · exact disjoint_left.1 (H.disjoint_half hX hP hD hA hne' (congrArg Prod.fst h1))
          (mem_range_self y) (h2 ▸ hmem)
  intro w v hne
  show Disjoint (range (G w)) (range (G v))
  have hd : Disjoint (range (G v)) (range (K.piece w)) := by
    by_contra hmeet
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hmeet
    refine hoff hne.symm ((hGsep v _ (K.isPreconnected_piece w) ?_ ?_ ⟨x, hx', hx⟩)
      (mem_range_self _))
    · rintro _ ⟨q, rfl⟩
      exact K.piece_mem_cut w q
    · exact disjoint_left.2 fun _ ⟨q, hq⟩ ⟨q', hq'⟩ =>
        hne (K.eq_of_piece_eq (hq.trans hq'.symm)).1
  by_contra hmeet
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hmeet
  exact hoff hne (hGsep w _ (isPreconnected_range (G v).continuous) (hGc v) hd ⟨x, hx', hx⟩
    ⟨_, hGb v 0 0⟩)

end SkeinStructure.Guts.SpanningBand.Halves

end
