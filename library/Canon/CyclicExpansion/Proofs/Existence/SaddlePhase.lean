import Canon.CyclicExpansion.Proofs.Existence.SaddleLift

/-!
# Two wound arcs beside coloured fibres

A link over a curve system which is flat but for two arcs in a window, each with an angle that is
that of its curve up to turns, has beside coloured fibres the value of the system times the phases
of the two arcs.

## Main results

* `Canon.CurveSystem.projValue_two_arcs`
-/

noncomputable section

open Set Filter Function Topology Polynomial
open scoped Manifold ContDiff Real

namespace Canon.CurveSystem

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {C : CurveSystem X}

omit [IsManifold (𝓡 2) ∞ X] in
/-- A point of one curve is on no other. -/
theorem eq_of_mem_range {i j : Fin C.numCurves} {x : X} (hi : x ∈ (C.curve i).range)
    (hj : x ∈ (C.curve j).range) : i = j :=
  by_contra fun h => Set.disjoint_left.1 (C.disjoint h) hi hj

/-- The framed point over a point of the surface with a given angle and the velocity of the
circle. -/
def angledPoint (x : X) (a : ℝ) : TangentBundle ((𝓡 2).prod (𝓡 1)) (X × Circle) :=
  (equivTangentBundleProd (𝓡 2) X (𝓡 1) Circle).symm
    (⟨x, (0 : EuclideanSpace ℝ (Fin 2))⟩, circlePush a)

omit [IsManifold (𝓡 2) ∞ X] in
/-- At an integral angle the point is the flat point. -/
theorem angledPoint_eq_flatPoint (x : X) {a : ℝ} (h : ∃ k : ℤ, a = k) :
    angledPoint x a = circleTangentPoint x := by
  obtain ⟨k, rfl⟩ := h
  rw [angledPoint, circleTangentPoint, ← zero_add ((k : ℤ) : ℝ), circlePush_add_intCast]

omit [IsManifold (𝓡 2) ∞ X] in
/-- Angles that differ by an integer give one point. -/
theorem angledPoint_eq_of_sub_int (x : X) {a a' : ℝ} (h : ∃ k : ℤ, a = a' + k) :
    angledPoint x a = angledPoint x a' := by
  obtain ⟨k, rfl⟩ := h
  rw [angledPoint, angledPoint, circlePush_add_intCast]

variable [T2Space X] {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ} {r : ℕ}
  {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}

/-- A link over the curves which is flat outside a piece `R` and wound on two arcs inside has
beside the fibres the value of the system times the phases of the arcs. -/
theorem projValue_two_arcs (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r)
    (hΨ : SkeinModule.KillsTop r Ψ) {σ : X → ℤ} (hσ : C.IsColouring σ)
    (hσr : ∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ)) {S : Finset X} (hS : ↑S ⊆ C.supportᶜ)
    (hSm : ∀ x ∉ C.support, ∃ j ∈ S, j ∈ connectedComponentIn C.supportᶜ x)
    {R : Set X} {γ : Fin 2 → ℝ → X} {η : Fin 2 → ℝ → ℝ} {J : Fin 2 → Set ℝ}
    (hdisj : ∀ u v, γ 0 u ≠ γ 1 v) (hR : C.support ∩ R ⊆ range (γ 0) ∪ range (γ 1))
    (hJ : ∀ k u, γ k u ∈ R ↔ u ∈ J k) (hη : ∀ k, ∀ u ∉ J k, ∃ n : ℤ, η k u = n)
    {i : Fin 2 → Fin C.numCurves} {θ : Fin 2 → ℝ → ℝ} {b : Fin 2 → ℤ} {q : ℂ}
    (hθ : ∀ k, ContDiff ℝ ∞ (θ k)) (hθb : ∀ k t, θ k (t + 1) = θ k t + b k)
    (hγC : ∀ k, range (γ k) ⊆ (C.curve (i k)).range)
    (hon : ∀ k t u, C.curve (i k) t = γ k u → ∃ n : ℤ, θ k t = η k u + n)
    (hoff : ∀ k t, C.curve (i k) t ∉ range (γ k) → ∃ n : ℤ, θ k t = n)
    (hq : ∀ k l s, C.IsSideColours o σ (i k) l s → windingPhase A (b k) l s = q)
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)}
    (hd : Disjoint L.image (fibreMarksOf C.support S).link.image)
    (hL : L.support = circleTangentPoint '' (C.support \ R) ∪
      ((fun u => angledPoint (γ 0 u) (η 0 u)) '' J 0 ∪
        (fun u => angledPoint (γ 1 u) (η 1 u)) '' J 1)) :
    projValue Ψ (L.union (fibreMarksOf C.support S).link hd)
        (C.liftColour fun x => colourIdempotent A r (σ x)) =
      q * q * sectorValue r Ψ C σ := by
  classical
  set c : X → ℂ[X] := fun x => colourIdempotent A r (σ x)
  set m := fibreMarksOf C.support S
  -- the angles along the curves
  let φ : Fin C.numCurves → ℝ → ℝ := fun j t =>
    (if j = i 0 then θ 0 t else 0) + if j = i 1 then θ 1 t else 0
  let β : Fin C.numCurves → ℤ := fun j =>
    (if j = i 0 then b 0 else 0) + if j = i 1 then b 1 else 0
  have hφ : ∀ j, ContDiff ℝ ∞ (φ j) := fun j => by
    refine ContDiff.add ?_ ?_ <;> split_ifs
    exacts [hθ 0, contDiff_const, hθ 1, contDiff_const]
  have hβ : ∀ j t, φ j (t + 1) = φ j t + β j := fun j t => by
    simp only [φ, β]
    split_ifs <;> simp [hθb]
    all_goals ring
  -- the angle at a point of an arc, and elsewhere
  have hterm : ∀ k j t, C.curve j t ∉ range (γ k) →
      ∃ n : ℤ, (if j = i k then θ k t else 0) = n := fun k j t h => by
    split_ifs with hj
    · subst hj; exact hoff k t h
    · exact ⟨0, by simp⟩
  have hflat : ∀ j t, C.curve j t ∉ range (γ 0) → C.curve j t ∉ range (γ 1) →
      ∃ n : ℤ, φ j t = n := fun j t h0 h1 => by
    obtain ⟨n, hn⟩ := hterm 0 j t h0
    obtain ⟨n', hn'⟩ := hterm 1 j t h1
    exact ⟨n + n', by simp only [φ, hn, hn']; push_cast; rfl⟩
  have harc : ∀ k j t u, C.curve j t = γ k u →
      angledPoint (C.curve j t) (φ j t) = angledPoint (γ k u) (η k u) := fun k j t u h => by
    obtain rfl : j = i k := eq_of_mem_range ⟨t, rfl⟩ (hγC k ⟨u, h.symm⟩)
    obtain ⟨n, hn⟩ := hon k t u h
    rw [h]
    refine angledPoint_eq_of_sub_int _ ?_
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · obtain ⟨n', hn'⟩ := hterm 1 _ t fun ⟨v, hv⟩ => hdisj u v (h.symm.trans hv.symm)
      exact ⟨n + n', by simp only [φ] at hn hn' ⊢; simp [hn, hn']; ring⟩
    · obtain ⟨n', hn'⟩ := hterm 0 _ t fun ⟨v, hv⟩ => hdisj v u (hv.trans h)
      exact ⟨n + n', by simp only [φ] at hn hn' ⊢; simp [hn, hn']; ring⟩
  -- the same framed points
  set L' := C.angleLift φ hφ β hβ
  have hsupp : L.support = L'.support := by
    rw [hL]
    ext z
    constructor
    · rintro (⟨x, ⟨hx, hxR⟩, rfl⟩ | hz)
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
        refine mem_iUnion.2 ⟨j, t, ?_⟩
        change angledPoint (C.curve j t) (φ j t) = _
        by_cases h : ∃ k u, C.curve j t = γ k u
        · obtain ⟨k, u, h⟩ := h
          rw [harc k j t u h, h]
          refine angledPoint_eq_flatPoint _ (hη k u fun hu => hxR ?_)
          rw [h]
          exact (hJ k u).2 hu
        · refine angledPoint_eq_flatPoint _ (hflat j t ?_ ?_) <;>
            rintro ⟨u, hu⟩ <;> exact h ⟨_, u, hu.symm⟩
      · have key : ∀ k, (fun u => angledPoint (γ k u) (η k u)) '' J k ⊆ L'.support := by
          rintro k _ ⟨u, -, rfl⟩
          obtain ⟨t, ht⟩ := hγC k ⟨u, rfl⟩
          exact mem_iUnion.2 ⟨i k, t, (harc k _ t u ht :)⟩
        rcases hz with hz | hz <;> exact key _ hz
    · intro hz
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hz
      change angledPoint (C.curve j t) (φ j t) ∈ _
      by_cases hxR : C.curve j t ∈ R
      · rcases hR ⟨mem_iUnion.2 ⟨j, t, rfl⟩, hxR⟩ with ⟨u, hu⟩ | ⟨u, hu⟩
        · rw [harc 0 j t u hu.symm]
          exact .inr (.inl ⟨u, (hJ 0 u).1 (hu ▸ hxR), rfl⟩)
        · rw [harc 1 j t u hu.symm]
          exact .inr (.inr ⟨u, (hJ 1 u).1 (hu ▸ hxR), rfl⟩)
      · refine .inl ⟨C.curve j t, ⟨mem_iUnion.2 ⟨j, t, rfl⟩, hxR⟩, ?_⟩
        by_cases h : ∃ k u, C.curve j t = γ k u
        · obtain ⟨k, u, h⟩ := h
          rw [harc k j t u h, h]
          exact (angledPoint_eq_flatPoint _ (hη k u fun hu => hxR (h ▸ (hJ k u).2 hu))).symm
        · refine (angledPoint_eq_flatPoint _ (hflat j t ?_ ?_)).symm <;>
            rintro ⟨u, hu⟩ <;> exact h ⟨_, u, hu.symm⟩
  have hcol : ∀ a t, C.liftColour c
      ((L'.union m.link (C.disjoint_angleLift_link φ hφ β hβ m)).curve a t).1 =
      (Fin.append (fun _ => Polynomial.X) fun a => c (m.frame a).proj :
        Fin (C.numCurves + m.num) → ℂ[X]) a :=
    FramedLink.apply_curve_union _ (fun a t => liftColour_of_mem c (mem_iUnion.2 ⟨a, t, rfl⟩))
      fun a t => liftColour_of_notMem c (m.notMem a)
  rw [projValue_eq_of_support_eq (L' := L'.union m.link (C.disjoint_angleLift_link φ hφ β hβ m))
    (by rw [FramedLink.support_union, FramedLink.support_union, hsupp])
    fun a t => (hcol a t).trans (hcol a 0).symm, projValue_angleLift]
  change pointsValue Ψ C β S c = _
  -- the phases
  obtain ⟨B, hB0, hBd⟩ := C.exists_annuli o
  rw [pointsValue_eq_prod hB0 hBd hA hr hΨ hσ.eventually_eq hσr hS hSm,
    if_pos ((isColouring_iff hB0 hBd hσ.eventually_eq).1 hσ)]
  congr 1
  simp only [β, windingPhase_add, Finset.prod_mul_distrib]
  have hone : ∀ k, ∏ j, windingPhase A (if j = i k then b k else 0)
      (leftColour B σ j) (rightColour B σ j) = q := fun k => by
    rw [Finset.prod_eq_single (i k) (fun j _ hj => by rw [if_neg hj, windingPhase_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    obtain ⟨l, s, hls, -⟩ := C.exists_isSideColours o hσ (i k)
    obtain ⟨h1, h2⟩ := IsSideColours.eq_colours hB0 hBd hσ.eventually_eq hls
    rw [← h1, ← h2]
    exact hq k l s hls
  rw [hone 0, hone 1]

end Canon.CurveSystem

end
