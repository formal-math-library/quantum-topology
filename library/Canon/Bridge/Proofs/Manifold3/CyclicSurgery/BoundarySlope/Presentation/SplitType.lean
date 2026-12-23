/-
The types of the surface of a flat split and of the surface tubed along one annulus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.TubedType
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Setting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.FlatSplit
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.FillingOrientable
import Canon.Lemmas.Manifold3.FillingInterior

/-!
# The surfaces of a flat split as surfaces of finite type

In a compact orientable manifold bounded by the torus the surface of a flat split is a surface
with the circles as boundary, and the surface tubed along one annulus is one with the other
circles as boundary: in a filling both are parts of the closed orientable tubed surface.

## Main results

* `CyclicSurgery.Split.exists_isOfType_closed_part`: a closed part of the surface.
* `CyclicSurgery.Split.exists_isOfType_surface`: the surface.
* `CyclicSurgery.Split.exists_isOfType_tubedAt`: the surface with one tube.
-/

open Set Function Metric Topology Real Surface
open scoped NNReal

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M)

/-- Equal angles differ by whole turns. -/
theorem exists_eq_add_of_exp_eq {t t' : ℝ}
    (h : Circle.exp (π * t / S.num) = Circle.exp (π * t' / S.num)) :
    ∃ m : ℤ, t = t' + m * (2 * S.num) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hn : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
  refine ⟨m, ?_⟩
  field_simp at hm
  linarith

/-- The height test vanishes only at the angles of the circles. -/
theorem exists_lt_exp_eq {θ : Circle} (h : ((θ : ℂ) ^ S.num).im = 0) :
    ∃ i < 2 * S.num, θ = Circle.exp (π * (i : ℝ) / S.num) := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective θ
  rw [TubedPosition.im_exp_pow] at h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  have hn : (0 : ℤ) < 2 * S.num := by exact_mod_cast Nat.mul_pos two_pos S.num_pos
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hn.ne')
  refine ⟨i, ?_, Circle.exp_eq_exp.2 ⟨k / (2 * (S.num : ℤ)), ?_⟩⟩
  · have := hi ▸ Int.emod_lt_of_pos k hn
    exact_mod_cast this
  · have hq := congrArg (fun z : ℤ => (z : ℝ)) (Int.emod_def k (2 * S.num))
    rw [hi] at hq
    push_cast at hq
    have hn' : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
    rw [hq]
    field_simp
    linarith

/-- Next to a circle the height test does not vanish. -/
theorem sin_near_ne_zero {i : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 3) :
    sin (π * ((i : ℝ) + (-1) ^ (i + 1) * a)) ≠ 0 := fun e => by
  rw [show π * ((i : ℝ) + (-1) ^ (i + 1) * a) = π * ((-1) ^ (i + 1) * a) + i * π by ring,
    sin_add_nat_mul_pi, mul_eq_zero] at e
  have hpa : sin (π * a) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
  rcases neg_one_pow_eq_or ℝ (i + 1) with hs | hs <;> rcases e with e | e <;>
    simp [hs] at e <;> exact hpa e

/-- The circles come round again after `2 * num` steps. -/
theorem circle_eq_of_modEq {k l : ℕ} (h : k ≡ l [MOD 2 * S.num]) : S.circle k = S.circle l := by
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd).1 h
  have hn : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
  have hr : (l : ℝ) = k + m * (2 * S.num) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hm
    push_cast at this
    linarith
  ext u
  show S.torus _ = S.torus _
  refine congrArg (fun θ => S.torus (u, θ)) (Circle.exp_eq_exp.2 ⟨-m, ?_⟩)
  field_simp
  push_cast
  linarith

/-- Two circles with a common point are the same. -/
theorem modEq_of_circle_eq {k l : ℕ} {u v : Circle} (h : S.circle k u = S.circle l v) :
    k ≡ l [MOD 2 * S.num] := by
  obtain ⟨m, hm⟩ := S.exists_eq_add_of_exp_eq
    (congrArg (fun q : (Circle × Circle) × ℝ≥0 => q.1.2) (S.isOpenEmbedding_collar.injective h))
  refine Nat.modEq_iff_dvd.2 ⟨-m, ?_⟩
  have hm' : ((l : ℤ) - k : ℝ) = ((2 * S.num : ℕ) : ℝ) * ((-m : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hm'

/-- An annulus comes round again after `2 * num` steps. -/
theorem annulus_add_period (l : ℕ) : S.annulus (l + 2 * S.num) = S.annulus l := by
  have hn : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
  have e : ∀ (u : Circle) (t : ℝ), S.torus (u, Circle.exp (π * (t + 2 * S.num) / S.num)) =
      S.torus (u, Circle.exp (π * t / S.num)) := fun u t =>
    congrArg (fun θ => S.torus (u, θ)) (Circle.exp_eq_exp.2 ⟨1, by field_simp; push_cast; ring⟩)
  ext x
  constructor
  · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    push_cast at ht
    exact ⟨(u, t - 2 * S.num), ⟨trivial, by linarith [ht.1], by linarith [ht.2]⟩,
      by simpa using (e u (t - 2 * S.num)).symm⟩
  · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(u, t + 2 * S.num), ⟨trivial, by push_cast; linarith [ht.1],
      by push_cast; linarith [ht.2]⟩, e u t⟩

/-- The annuli of the exchanged split are those of the split, moved on by one. -/
theorem swap_annulus (l : ℕ) : S.swap.annulus l = S.annulus (l + 1) := by
  have e : ∀ (u : Circle) (t : ℝ), S.swap.torus (u, Circle.exp (π * t / S.num)) =
      S.torus (u, Circle.exp (π * (t + 1) / S.num)) := fun u t => by
    show S.collar ((u, Circle.exp (π * t / S.num) * Circle.exp (π / S.num)), 0) = _
    rw [← Circle.exp_add]
    exact congrArg (fun θ => S.torus (u, θ)) (congrArg _ (by ring))
  ext x
  constructor
  · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(u, t + 1), ⟨trivial, by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩,
      (e u t).symm⟩
  · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    push_cast at ht
    refine ⟨(u, t - 1), ⟨trivial, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    show S.swap.torus (u, Circle.exp (π * (t - 1) / S.num)) = _
    rw [e, sub_add_cancel]

/-- The surface tubed along an annulus is closed. -/
theorem isClosed_tubedAt [T2Space M] (l : ℕ) : IsClosed (S.tubedAt l) :=
  (S.isClosed_pieceOne.inter S.isClosed_pieceTwo).union
    (((isCompact_univ.prod isCompact_Icc).image (S.torus.continuous.comp
      (by fun_prop : Continuous fun p : Circle × ℝ =>
        (p.1, Circle.exp (π * p.2 / S.num))))).isClosed)

/-- The surface tubed along an annulus is path connected. -/
theorem isPathConnected_tubedAt (hsurf : IsPathConnected S.surface) (l : ℕ) :
    IsPathConnected (S.tubedAt l) := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  refine hsurf.union ((isPathConnected_univ.prod ((convex_Icc (l : ℝ) (l + 1)).isPathConnected
    (nonempty_Icc.2 (by linarith)))).image (S.torus.continuous.comp (by fun_prop)))
    ⟨S.circle l 1, S.circle_mem_surface l 1, ⟨(1, (l : ℝ)), ⟨trivial, by simp⟩, rfl⟩⟩

variable (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hsurf : IsPathConnected S.surface)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))

include hor hbd hflat

/-- A flat split has a tubed position in an orientable closed filling. -/
theorem exists_filling_position [CompactSpace M] :
    ∃ (W : Type) (_ : TopologicalSpace W) (j : M → W) (P : TubedPosition W),
      T2Space W ∧ CompactSpace W ∧ SecondCountableTopology W ∧
      Canon.manifoldInterior 3 W = univ ∧ Canon.IsOrientableManifold 3 W ∧
      IsClosedEmbedding j ∧ P.num = S.num ∧ P.pieceOne = j '' S.pieceOne ∧
      P.surface = j '' S.surface ∧
      (∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r))) ∧
      (∀ x ∈ P.surface, x ∉ range P.chart →
        ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
          ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0)) := by
  have := hor.1.t2Space
  obtain ⟨W, _, hW⟩ := Manifold3.exists_isDehnFilling_zpow (ι := Unit)
    (TopManifold.IsTopologicalManifold.ofOther hor.1) (fun _ => S.torus)
    (fun _ => S.torus.continuous.isClosedEmbedding
      (S.isOpenEmbedding_collar.injective.comp fun p q h => congrArg Prod.fst h))
    (fun i k h => absurd (Subsingleton.elim i k) h) (fun _ => hbd.subset) (fun _ => 1) (fun _ => 0)
    (fun _ => isCoprime_one_left)
  obtain ⟨j, g, hg⟩ := hW.exists_gluing
  obtain ⟨P, Ψ, hnum, hsolid, h₁, h₂, hpos, -, -⟩ := S.exists_position hg ⟨fun u => (u ^ (1 : ℤ), u ^ (0 : ℤ)), by fun_prop⟩
    (fun u => rfl)
  have hpre : j ⁻¹' range (g ()) = range S.torus := hg.preimage_range ()
  have hj : IsClosedEmbedding j := hg.1
  have hWm := hW.isTopologicalManifold_filling
  have := hWm.t2Space
  refine ⟨W, _, j, P, inferInstance, hW.compactSpace_filling, hWm.secondCountableTopology,
    eq_univ_of_forall (hWm.boundary_eq_empty_iff.1
      (hW.boundary_eq_empty (by rw [iUnion_const, hbd]))),
    hW.isOrientableManifold hor, hj, hnum, h₁, ?_, hpos,
    S.exists_flat_chart_image hj h₁ h₂ ?_ hpos hflat⟩
  · rw [TubedPosition.surface, h₁, h₂, ← image_inter hj.injective]
    rfl
  · rw [hsolid, ← hpre, image_preimage_eq_inter_range]

omit hor hbd hflat in
/-- A closed part of the surface off which the surface is closed contains each circle or misses
it. -/
theorem circle_mem_closed_part {A : Set M} (hA : IsClosed A) (hrest : IsClosed (S.surface \ A))
    {i : ℕ} {u : Circle} (hu : S.circle i u ∈ A) (v : Circle) : S.circle i v ∈ A := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  by_contra hv
  obtain ⟨y, -, hyA, hy⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range (S.circle i).continuous) A _ hA hrest
    (by rintro _ ⟨w, rfl⟩; exact (em _).imp id fun h => ⟨S.circle_mem_surface i w, h⟩)
    ⟨_, mem_range_self u, hu⟩ ⟨_, mem_range_self v, S.circle_mem_surface i v, hv⟩
  exact hy.2 hyA

/-- **The type of a part of the surface.**  A connected closed part of the surface of a flat
split, off which the surface is closed, is a surface with the circles in it as boundary. -/
theorem exists_isOfType_closed_part [CompactSpace M] {A : Set M} (hA : IsClosed A)
    (hAc : IsConnected A) (hAS : A ⊆ S.surface) (hrest : IsClosed (S.surface \ A)) {R : Finset ℕ}
    (hR : ∀ i, i ∈ R ↔ i < 2 * S.num ∧ S.circle i 1 ∈ A) :
    ∃ g, IsOfType A g R.card 0 ∧ ∀ y : A, ¬ IsPlanarAt y ↔ ∃ l u, S.circle l u = y := by
  obtain ⟨W, _, j, P, _, _, _, hW, hWor, hj, hnum, -, hsurfP, hpos, hflatP⟩ :=
    S.exists_filling_position hor hbd hflat
  have := hor.1.t2Space
  have hrim : ∀ t u, P.rimPoint t u = j (S.torus (u, Circle.exp (π * t / S.num))) := fun t u => by
    simpa [TubedPosition.rimPoint, hnum, Split.torus] using
      hpos (u, Circle.exp (π * t / S.num)) 0
  have hmem : ∀ {i : ℕ} {u : Circle}, S.circle i u ∈ A → ∀ v, S.circle i v ∈ A := fun hu v =>
    S.circle_mem_closed_part hA hrest hu v
  have hRQ : ∀ i ∈ R, ∀ u, P.rimPoint i u ∈ j '' A := fun i hi u => by
    rw [hrim]
    exact mem_image_of_mem j (hmem ((hR i).1 hi).2 u)
  have hQs : j '' A ⊆ P.surface := hsurfP ▸ image_mono hAS
  obtain ⟨g, hg, hb⟩ := P.exists_isOfType_part hW hWor hflatP (Q := j '' A)
    (hj.isClosedMap _ hA) (hAc.image j hj.continuous.continuousOn)
    (by rw [hsurfP, ← image_sdiff hj.injective]; exact hj.isClosedMap _ hrest)
    (hQs.trans subset_union_left) R (fun i hi => hnum ▸ ((hR i).1 hi).1) hRQ
    (fun i _ u a ha ha' h => sin_near_ne_zero ha ha' (by
      rw [← P.im_exp_pow_rim]
      exact le_antisymm ((P.chart_mem_pieceOne _).1 (hQs h).1).2
        ((P.chart_mem_pieceTwo _).1 (hQs h).2).2))
    fun y hyA hys => Or.inl (by
      obtain ⟨x, hx, rfl⟩ := hyA
      have hy := hQs (mem_image_of_mem j hx)
      obtain ⟨⟨⟨u, θ⟩, r⟩, hq⟩ := P.solid_inter ⟨hys, Or.inl hy.1⟩
      rw [← hq] at hy hys
      have h1 := (P.chart_mem_pieceOne _).1 hy.1
      obtain rfl : r = 0 := le_antisymm ((P.chart_mem_solid _).1 hys) h1.1
      obtain ⟨i, hi, rfl⟩ := S.exists_lt_exp_eq (θ := θ) (by
        rw [← hnum]
        exact le_antisymm h1.2 ((P.chart_mem_pieceTwo _).1 hy.2).2)
      have hiu : P.rimPoint i u = j x := by
        rw [← hq]
        simp [TubedPosition.rimPoint, hnum]
      exact ⟨i, (hR i).2 ⟨hi, hmem (u := u)
        ((show S.circle i u = x from hj.injective ((hrim i u).symm.trans hiu)) ▸ hx) 1⟩, u, hiu⟩)
  let e : A ≃ₜ ↥(j '' A) := hj.isEmbedding.homeomorphImage A
  refine ⟨g, hg.of_homeomorph e.symm, fun y => ?_⟩
  rw [← isPlanarAt_homeomorph_iff e, hb]
  constructor
  · rintro ⟨i, -, u, hu⟩
    exact ⟨i, u, hj.injective ((hrim i u).symm.trans hu)⟩
  · rintro ⟨i, u, hu⟩
    have hmod := S.circle_eq_of_modEq (Nat.mod_modEq i (2 * S.num))
    refine ⟨i % (2 * S.num), (hR _).2 ⟨Nat.mod_lt _ (by linarith [S.num_pos]), ?_⟩, u, ?_⟩
    · rw [hmod]
      exact hmem (hu ▸ y.2) 1
    · rw [hrim, show S.torus _ = (y : M) from (congrArg (fun c => c u) hmod).trans hu]
      rfl

include hsurf

/-- **The type of the surface.**  The surface of a flat split is a surface with the `2 * num`
circles as boundary. -/
theorem exists_isOfType_surface [CompactSpace M] :
    ∃ g, IsOfType S.surface g (2 * S.num) 0 ∧
      ∀ y : S.surface, ¬ IsPlanarAt y ↔ ∃ l u, S.circle l u = y := by
  have := hor.1.t2Space
  obtain ⟨g, hg, hb⟩ := S.exists_isOfType_closed_part hor hbd hflat
    (A := S.surface) (S.isClosed_pieceOne.inter S.isClosed_pieceTwo) hsurf.isConnected subset_rfl
    (by rw [sdiff_self]; exact isClosed_empty) (R := Finset.range (2 * S.num)) fun i =>
      ⟨fun h => ⟨Finset.mem_range.1 h, S.circle_mem_surface i 1⟩, fun h => Finset.mem_range.2 h.1⟩
  exact ⟨g, by simpa using hg, hb⟩

omit hsurf in
/-- The type of the surface tubed along an annulus of the first piece, which only has to be path
connected itself. -/
theorem exists_isOfType_tubedAt_odd [CompactSpace M] {l : ℕ} (hl : Odd l)
    (hpc : IsPathConnected (S.tubedAt l)) :
    ∃ g, IsOfType (S.tubedAt l) g (2 * S.num - 2) 0 ∧
      ∀ y : S.tubedAt l, ¬ IsPlanarAt y ↔ ∃ k u, S.circle k u = y ∧
        ¬ k ≡ l [MOD 2 * S.num] ∧ ¬ k ≡ l + 1 [MOD 2 * S.num] := by
  obtain ⟨W, _, j, P, _, _, _, hW, hWor, hj, hnum, h₁, hsurfP, hpos, hflatP⟩ :=
    S.exists_filling_position hor hbd hflat
  have := hor.1.t2Space
  have hrim : ∀ t u, P.rimPoint t u = j (S.torus (u, Circle.exp (π * t / S.num))) := fun t u => by
    simpa [TubedPosition.rimPoint, hnum, Split.torus] using
      hpos (u, Circle.exp (π * t / S.num)) 0
  have hn : 2 ≤ 2 * S.num := by linarith [S.num_pos]
  classical
  set R := (Finset.range (2 * S.num)).filter fun k =>
    ¬ k ≡ l [MOD 2 * S.num] ∧ ¬ k ≡ l + 1 [MOD 2 * S.num] with hR
  have hcard : R.card = 2 * S.num - 2 := by
    have e : R = ((Finset.range (2 * S.num)).erase (l % (2 * S.num))).erase
        ((l + 1) % (2 * S.num)) := by
      ext k
      rw [hR, Finset.mem_erase, Finset.mem_erase, Finset.mem_range, Finset.mem_filter,
        Finset.mem_range]
      simp only [Nat.ModEq]
      exact ⟨fun ⟨hk, h1, h2⟩ => ⟨fun h => h2 (by rw [Nat.mod_eq_of_lt hk, h]),
        fun h => h1 (by rw [Nat.mod_eq_of_lt hk, h]), hk⟩,
        fun ⟨h2, h1, hk⟩ => ⟨hk, fun h => h1 (by rw [← h, Nat.mod_eq_of_lt hk]),
          fun h => h2 (by rw [← h, Nat.mod_eq_of_lt hk])⟩⟩
    have hne : (l + 1) % (2 * S.num) ≠ l % (2 * S.num) := fun h => by
      have h1 := (Nat.modEq_iff_dvd' (Nat.le_add_right l 1)).1 (Nat.ModEq.symm h)
      simp at h1
    rw [e, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_range.2
        (Nat.mod_lt _ (by omega))⟩),
      Finset.card_erase_of_mem (Finset.mem_range.2 (Nat.mod_lt _ (by omega))), Finset.card_range]
    omega
  let Q : Set W := j '' S.tubedAt l
  have hann : ∀ t ∈ Icc (l : ℝ) (l + 1), ∀ u, P.rimPoint t u ∈ Q := fun t ht u =>
    hrim t u ▸ mem_image_of_mem j (Or.inr ⟨(u, t), ⟨trivial, ht⟩, rfl⟩)
  obtain ⟨g, hg, hb⟩ := P.exists_isOfType_part hW hWor hflatP (Q := Q)
    (hj.isClosedMap _ (S.isClosed_tubedAt l))
    (hpc.image hj.continuous).isConnected
    (by rw [sdiff_eq_empty.2 (hsurfP ▸ image_mono subset_union_left : P.surface ⊆ Q)]
        exact isClosed_empty)
    (by
      rintro _ ⟨x, hx | hx, rfl⟩
      · exact Or.inl (hsurfP ▸ mem_image_of_mem j hx)
      · refine Or.inr ⟨h₁ ▸ mem_image_of_mem j (S.annulus_subset_pieceOne hl hx), ?_⟩
        obtain ⟨q, -, rfl⟩ := hx
        rw [← hrim]
        exact (P.chart_mem_solid _).2 le_rfl)
    R (fun i hi => hnum ▸ Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
    (fun i _ u => hrim i u ▸ mem_image_of_mem j (Or.inl (S.circle_mem_surface i u)))
    (fun i hi u a ha ha' h => by
      obtain ⟨x, hx, hxe⟩ := h
      rw [hrim] at hxe
      obtain rfl := hj.injective hxe
      have hs : S.torus (u, Circle.exp (π * ((i : ℝ) + (-1) ^ (i + 1) * a) / S.num)) ∉
          S.surface := fun hs => by
        have h1 := (S.collar_mem_pieceOne _).1 hs.1
        have h2 := (S.collar_mem_pieceTwo _).1 hs.2
        rw [S.im_exp_pow_num] at h1 h2
        exact sin_near_ne_zero ha ha' (le_antisymm h1 h2)
      obtain ⟨⟨v, t⟩, ⟨-, ht⟩, hvt⟩ := hx.resolve_left hs
      obtain ⟨m, hm⟩ := S.exists_eq_add_of_exp_eq
        (congrArg (fun q : (Circle × Circle) × ℝ≥0 => q.1.2)
          (S.isOpenEmbedding_collar.injective hvt)).symm
      obtain ⟨hi1, hi2, hi3⟩ := Finset.mem_filter.1 hi |>.imp_right id
      have hb : |(-1 : ℝ) ^ (i + 1) * a| < 1 / 3 := by
        rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_pos ha]; exact ha'
      obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
      have hd1 : -1 < ((i : ℤ) - l - m * (2 * S.num) : ℝ) := by push_cast; linarith [ht.1]
      have hd2 : ((i : ℤ) - l - m * (2 * S.num) : ℝ) < 2 := by push_cast; linarith [ht.2]
      have hd1' : -1 < (i : ℤ) - l - m * (2 * S.num) := by exact_mod_cast hd1
      have hd2' : (i : ℤ) - l - m * (2 * S.num) < 2 := by exact_mod_cast hd2
      rcases (show (i : ℤ) - l - m * (2 * S.num) = 0 ∨ (i : ℤ) - l - m * (2 * S.num) = 1 by omega)
        with h | h
      · exact hi2 (Nat.modEq_iff_dvd.2 ⟨-m, by push_cast; linarith⟩)
      · exact hi3 (Nat.modEq_iff_dvd.2 ⟨-m, by push_cast; linarith⟩))
    (by
      rintro _ ⟨x, hx, rfl⟩ hys
      by_cases hxA : x ∈ S.annulus l
      · refine Or.inr ⟨P.chart '' {q | q.1.2 ∈ Circle.exp ''
            ((fun t : ℝ => π * t / S.num) '' Ioo ((l : ℝ) - 1 / 2) (l + 3 / 2))}, ?_, ?_, ?_⟩
        · refine P.isOpenEmbedding_chart.isOpenMap _ (IsOpen.preimage (by fun_prop)
            (isLocalHomeomorph_circleExp.isOpenMap _ ?_))
          have hn' : π / (S.num : ℝ) ≠ 0 :=
            div_ne_zero pi_ne_zero (Nat.cast_ne_zero.2 S.num_pos.ne')
          simpa [mul_div_right_comm] using
            (Homeomorph.mulLeft₀ _ hn').isOpenMap _ isOpen_Ioo
        · obtain ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩ := hxA
          rw [← hrim]
          exact ⟨_, ⟨_, ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, by simp [hnum]⟩, rfl⟩
        · rintro _ ⟨⟨⟨⟨v, θ⟩, r⟩, ⟨_, ⟨t, ht, rfl⟩, hθ⟩, rfl⟩, hq⟩
          obtain rfl : Circle.exp (π * t / S.num) = θ := hθ
          rcases hq with hq | ⟨hq1, hq2⟩
          · exact image_mono subset_union_left (hsurfP ▸ hq)
          · have h1 := (P.chart_mem_pieceOne _).1 hq1
            obtain rfl : r = 0 := le_antisymm ((P.chart_mem_solid _).1 hq2) h1.1
            have hsin : sin (π * t) ≤ 0 := by
              rw [← S.im_exp_pow_num]; simpa [hnum] using h1.2
            have hw : sin (π * t) = -sin (π * (t - l)) := by
              rw [show π * t = π * (t - l) + l * π by ring, sin_add_nat_mul_pi, hl.neg_one_pow,
                neg_one_mul]
            have := hann t ⟨?_, ?_⟩ v
            · simpa [TubedPosition.rimPoint, hnum] using this
            · by_contra hlt
              have : sin (π * (t - l)) < 0 := sin_neg_of_neg_of_neg_pi_lt
                (by nlinarith [pi_pos, not_le.1 hlt]) (by nlinarith [pi_pos, ht.1])
              linarith
            · by_contra hlt
              have : 0 < sin (π * (t - l) - π) := sin_pos_of_pos_of_lt_pi
                (by nlinarith [pi_pos, not_le.1 hlt]) (by nlinarith [pi_pos, ht.2])
              rw [sin_sub_pi] at this
              linarith
      · have hxs : x ∈ S.surface := hx.resolve_right hxA
        obtain ⟨⟨⟨u, θ⟩, r⟩, hq⟩ :=
          P.solid_inter ⟨hys, Or.inl (h₁ ▸ mem_image_of_mem j hxs.1)⟩
        rw [← hq] at hys
        have hr : 0 ≤ r := ((P.chart_mem_pieceOne _).1 (hq ▸ h₁ ▸ mem_image_of_mem j hxs.1)).1
        obtain rfl : r = 0 := le_antisymm ((P.chart_mem_solid _).1 hys) hr
        have hx0 : x = S.torus (u, θ) := hj.injective
          (hq.symm.trans (by simpa [Split.torus] using hpos (u, θ) 0))
        have h1 := (S.collar_mem_pieceOne _).1 (hx0 ▸ hxs.1)
        have h2 := (S.collar_mem_pieceTwo _).1 (hx0 ▸ hxs.2)
        obtain ⟨i, hil, rfl⟩ := S.exists_lt_exp_eq (θ := θ) (le_antisymm h1 h2)
        have hxi : S.circle i u = x := hx0.symm
        have hne : ∀ k', i ≡ k' [MOD 2 * S.num] → (k' = l ∨ k' = l + 1) → False := by
          intro k' hk' hk''
          refine hxA ⟨(u, (k' : ℝ)), ⟨trivial, ?_⟩, ?_⟩
          · rcases hk'' with rfl | rfl <;> simp
          · rw [← hxi, S.circle_eq_of_modEq hk']; rfl
        exact Or.inl ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hil,
          fun h => hne _ h (Or.inl rfl), fun h => hne _ h (Or.inr rfl)⟩, u,
          by rw [hrim, ← hxi]; rfl⟩)
  let e : S.tubedAt l ≃ₜ Q := hj.isEmbedding.homeomorphImage _
  refine ⟨g, hcard ▸ hg.of_homeomorph e.symm, fun y => ?_⟩
  rw [← isPlanarAt_homeomorph_iff e, hb]
  constructor
  · rintro ⟨i, hi, u, hu⟩
    refine ⟨i, u, hj.injective ((hrim _ _).symm.trans hu), ?_⟩
    exact (Finset.mem_filter.1 hi).2
  · rintro ⟨i, u, hu, h1, h2⟩
    refine ⟨i % (2 * S.num), Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)),
      fun h => h1 ((Nat.mod_modEq i _).symm.trans h),
      fun h => h2 ((Nat.mod_modEq i _).symm.trans h)⟩, u, ?_⟩
    rw [hrim]
    show _ = j y
    rw [← hu, ← S.circle_eq_of_modEq (Nat.mod_modEq i _)]
    rfl

/-- **The type of the surface with one tube.**  The surface tubed along the annulus `l` is a
surface with the circles other than the two of that annulus as boundary. -/
theorem exists_isOfType_tubedAt [CompactSpace M] (l : ℕ) :
    ∃ g, IsOfType (S.tubedAt l) g (2 * S.num - 2) 0 ∧
      ∀ y : S.tubedAt l, ¬ IsPlanarAt y ↔ ∃ k u, S.circle k u = y ∧
        ¬ k ≡ l [MOD 2 * S.num] ∧ ¬ k ≡ l + 1 [MOD 2 * S.num] := by
  rcases Nat.even_or_odd l with hl | hl
  swap
  · exact S.exists_isOfType_tubedAt_odd hor hbd hflat hl (S.isPathConnected_tubedAt hsurf l)
  have hn := S.num_pos
  obtain ⟨l', hl'⟩ : ∃ l', l' + 1 = l + 2 * S.num := ⟨l + 2 * S.num - 1, by omega⟩
  have hodd : Odd l' := by
    rw [Nat.odd_iff]; obtain ⟨a, rfl⟩ := hl; omega
  have hset : S.swap.tubedAt l' = S.tubedAt l := by
    rw [tubedAt, tubedAt, S.swap_surface, S.swap_annulus, hl', S.annulus_add_period]
  obtain ⟨g, hg, hb⟩ := S.swap.exists_isOfType_tubedAt_odd hor
    (by
      rw [← hbd]
      exact Surjective.range_comp (g := fun q => S.torus q)
        (f := fun q : Circle × Circle => (q.1, q.2 * Circle.exp (π / S.num)))
        fun q => ⟨(q.1, q.2 * (Circle.exp (π / S.num))⁻¹), by simp⟩)
    (fun n hn hnc => by
      have hr : range S.swap.collar = range S.collar := EquivLike.range_comp _ _
      obtain ⟨Φ, hnΦ, hΦ⟩ := hflat n (S.swap_surface ▸ hn) (hr ▸ hnc)
      refine ⟨Φ.transHomeomorph ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)), hnΦ,
        fun y hy => ⟨?_, ?_⟩⟩
      · show y ∈ S.pieceTwo ↔ 0 ≤ -(Φ y).2
        rw [(hΦ y hy).2, neg_nonneg]
      · show y ∈ S.pieceOne ↔ -(Φ y).2 ≤ 0
        rw [(hΦ y hy).1, neg_nonpos]) hodd
    (S.swap.isPathConnected_tubedAt (S.swap_surface.symm ▸ hsurf) l')
  let e : S.tubedAt l ≃ₜ S.swap.tubedAt l' := Homeomorph.setCongr hset.symm
  refine ⟨g, hg.of_homeomorph e.symm, fun y => ?_⟩
  rw [← isPlanarAt_homeomorph_iff e, hb]
  have hmod : ∀ a k, k + 1 ≡ l + a [MOD 2 * S.num] ↔ k ≡ l' + a [MOD 2 * S.num] := fun a k => by
    refine (Iff.trans ?_ (Nat.ModEq.add_iff_right (Nat.ModEq.refl 1)))
    exact ⟨fun h => h.trans (by
        rw [show l' + a + 1 = l + a + 2 * S.num by omega]
        exact (Nat.add_modEq_right).symm),
      fun h => h.trans (by
        rw [show l' + a + 1 = l + a + 2 * S.num by omega]
        exact Nat.add_modEq_right)⟩
  constructor
  · rintro ⟨k, u, hu, h1, h2⟩
    rw [S.swap_circle] at hu
    exact ⟨k + 1, u, hu, fun h => h1 ((hmod 0 k).1 h), fun h => h2 ((hmod 1 k).1 h)⟩
  · rintro ⟨k, u, hu, h1, h2⟩
    refine ⟨k + 2 * S.num - 1, u, ?_, fun h => h1 ?_, fun h => h2 ?_⟩
    · rw [S.swap_circle, show k + 2 * S.num - 1 + 1 = k + 2 * S.num by omega,
        S.circle_eq_of_modEq Nat.add_modEq_right]
      exact hu
    · have := (hmod 0 _).2 h
      rw [show k + 2 * S.num - 1 + 1 = k + 2 * S.num by omega] at this
      exact Nat.add_modEq_right.symm.trans this
    · have := (hmod 1 _).2 h
      rw [show k + 2 * S.num - 1 + 1 = k + 2 * S.num by omega] at this
      exact Nat.add_modEq_right.symm.trans this

end CyclicSurgery.Split

end
