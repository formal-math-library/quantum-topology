/-
The triangles on the surface of a target as the complex of its crossed edges.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.NullInSurface
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetFilling

/-!
# Crossed edges as vertices of a triangulated surface

The surface of a cut of a target, triangulated with the midpoints of the crossed edges as vertices:
a vertex is a crossed edge directed to the positive side, a slide is an edge of the triangles, a
walk in the triangles is a walk of slides, and one whose starts make a null walk is null in the
triangles.

## Main results

* `LowDimensionalTopology.Tower.IsTargetCut.exists_surfacePairs`.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface Canon.Chartwise
open NormalSurfaces.Conjugacy (faceSet faceSet_subset mem_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Midpoints of two pairs of vertices agree for the same pairs only. -/
theorem halfSum_single_eq {N : ℕ} {a b a' b' : Fin N}
    (h : (1 / 2 : ℝ) • (Pi.single a 1 : Fin N → ℝ) + (1 / 2 : ℝ) • Pi.single b 1 =
      (1 / 2 : ℝ) • Pi.single a' 1 + (1 / 2 : ℝ) • Pi.single b' 1) :
    a = a' ∧ b = b' ∨ a = b' ∧ b = a' := by
  have ha := congrFun h a
  have hb := congrFun h b
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, if_pos, smul_eq_mul] at ha hb
  by_cases h1 : a = a' <;> by_cases h2 : a = b' <;> by_cases h3 : b = a' <;>
    by_cases h4 : b = b' <;> simp_all
  all_goals split_ifs at hb <;> norm_num at *

/-- The placing of a midpoint. -/
theorem placeMap_halfSum {d : ℕ × List (List ℕ)}
    (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)) (t : Fin (tetraList d).length)
    (a b : Fin 4) :
    placeMap V t ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) =
      (1 / 2 : ℝ) • Pi.single (V t a) 1 + (1 / 2 : ℝ) • Pi.single (V t b) 1 := by
  have hsingle : ∀ c, placeMap V t (Pi.single c 1) = Pi.single (V t c) 1 := fun c => by
    rw [placeMap, LinearMap.sum_apply,
      Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
    simp
  simp only [map_add, map_smul, hsingle]

namespace IsTargetCut

variable {s j : ℕ} {d : ℕ × List (List ℕ)}
  {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsTargetCut s j d V y)
include hy

/-- A point of the surface on an edge is the midpoint of a crossed edge. -/
theorem exists_crossed_of_edgePoint {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ placedBand V y {0})
    {a b : Fin (d.1 + 1)} (hab : ∀ i, z i ≠ 0 → i = a ∨ i = b) :
    ∃ a' b', IsCrossed V y a' b' ∧
      z = (1 / 2 : ℝ) • Pi.single a' 1 + (1 / 2 : ℝ) • Pi.single b' 1 := by
  obtain ⟨t, k, hk, w, hw, hhalf, rfl⟩ := hy.mem_placedBand_zero.1 hz
  have hinj := hy.numbers.label_injective
  have hother : ∑ c ∈ (separatedCorners k)ᶜ, w c = 1 / 2 := by
    have := (Finset.sum_add_sum_compl (separatedCorners k) w).trans hw.2
    linarith
  obtain ⟨a₀, ha₀, hwa⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hhalf.trans_ne (by norm_num))
  obtain ⟨b₀, hb₀, hwb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hother.trans_ne (by norm_num))
  rw [Finset.mem_compl] at hb₀
  have honly : ∀ c, w c ≠ 0 → c = a₀ ∨ c = b₀ := fun c hc => by
    have hsupp : ∀ c', w c' ≠ 0 → V t c' = a ∨ V t c' = b := fun c' hc' =>
      hab _ (by rwa [placeMap_apply_label hinj])
    have hne : V t a₀ ≠ V t b₀ := fun e => hb₀ (hinj t e ▸ ha₀)
    rcases hsupp c hc with h | h <;> rcases hsupp a₀ hwa with h' | h' <;>
      rcases hsupp b₀ hwb with h'' | h'' <;>
      first
      | exact absurd (h'.trans h''.symm) hne
      | exact .inl (hinj t (h.trans h'.symm))
      | exact .inr (hinj t (h.trans h''.symm))
  have ha : w a₀ = 1 / 2 := by
    rw [← hhalf, Finset.sum_eq_single a₀ (fun c hc hne => by_contra fun h =>
      (honly c h).elim hne fun e => hb₀ (e ▸ hc)) fun h => absurd ha₀ h]
  have hb : w b₀ = 1 / 2 := by
    rw [← hother, Finset.sum_eq_single b₀ (fun c hc hne => by_contra fun h =>
      (honly c h).elim (fun e => Finset.mem_compl.1 hc (e ▸ ha₀)) hne)
      fun h => absurd (Finset.mem_compl.2 hb₀) h]
  refine ⟨V t a₀, V t b₀, (hy.isCrossed_disc_iff hk).2 (iff_of_true ha₀ hb₀), ?_⟩
  rw [← placeMap_halfSum]
  refine congrArg _ (funext fun c => ?_)
  have hne : a₀ ≠ b₀ := fun e => hb₀ (e ▸ ha₀)
  by_cases hc : c = a₀
  · subst hc
    simp [ha, hne]
  · by_cases hc' : c = b₀
    · subst hc'
      simp [hb, Ne.symm hne]
    · have : w c = 0 := by_contra fun h => (honly c h).elim hc hc'
      simp [this, hc, hc']

/-- Midpoints of crossed edges of one tetrahedron are joined in the surface. -/
theorem segment_subset_band {t : Fin (tetraList d).length} {a b a' b' : Fin (d.1 + 1)}
    (ha : a ∈ range (V t)) (hb : b ∈ range (V t)) (ha' : a' ∈ range (V t))
    (hb' : b' ∈ range (V t)) (h : IsCrossed V y a b) (h' : IsCrossed V y a' b') :
    segment ℝ ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1)
      ((1 / 2 : ℝ) • Pi.single a' 1 + (1 / 2 : ℝ) • Pi.single b' 1) ⊆ placedBand V y {0} := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨i', rfl⟩ := hb
  obtain ⟨l, rfl⟩ := ha'
  obtain ⟨l', rfl⟩ := hb'
  obtain ⟨k, hk, hs⟩ := hy.isCrossed_iff.1 h
  have hs' := (hy.isCrossed_disc_iff hk).1 h'
  rw [← placeMap_halfSum, ← placeMap_halfSum]
  have hpt : ∀ {i i' : Fin 4}, (i ∈ separatedCorners k ↔ i' ∉ separatedCorners k) →
      (1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single i' 1 ∈
        stdSimplex ℝ (Fin 4) ∩ {w | ∑ b ∈ separatedCorners k, w b = 1 / 2} := fun {i i'} hi => by
    refine ⟨convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ i')
      (by norm_num) (by norm_num) (by norm_num), ?_⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single']
    by_cases h1 : i ∈ separatedCorners k
    · simp [h1, hi.1 h1]
    · simp [h1, show i' ∈ separatedCorners k by tauto]
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (image_segment ℝ (placeMap V t).toAffineMap _ _).superset hz
  have hconv : Convex ℝ
      (stdSimplex ℝ (Fin 4) ∩ {w | ∑ b ∈ separatedCorners k, w b = 1 / 2}) := by
    refine (convex_stdSimplex ℝ _).inter ?_
    intro p (hp : ∑ b ∈ _, p b = 1 / 2) q (hq : ∑ b ∈ _, q b = 1 / 2) a b _ _ hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]
    rw [← add_mul, hab, one_mul]
  obtain ⟨hw1, hw2⟩ := hconv.segment_subset (hpt hs) (hpt hs') hw
  exact hy.mem_placedBand_zero.2 ⟨t, k, hk, w, hw1, hw2, rfl⟩

/-- **Crossed edges and the vertices of a triangulated surface of a target.** -/
theorem exists_surfacePairs {pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop}
    (hY : IsTetrahedronList d)
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p r, IsSlide (listFace d) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2))
    {R : Finset (Finset (Fin (d.1 + 1) → ℝ))} (hRP : HasUniqueWeights R)
    (hcover : (⋃ r ∈ R, convexHull ℝ (r : Set (Fin (d.1 + 1) → ℝ))) = placedBand V y {0})
    (hverts : ∀ z : Fin (d.1 + 1) → ℝ, z ∈ TriangleSurface.vertices R ↔
      z ∈ placedBand V y {0} ∧ ∃ a b, ∀ i, z i ≠ 0 → i = a ∨ i = b)
    (htetra : ∀ r ∈ R, ∃ u : Fin (tetraList d).length, ∀ z ∈ r, ∀ i, z i ≠ 0 → i ∈ range (V u))
    (hedges : ∀ z ∈ TriangleSurface.vertices R, ∀ z' ∈ TriangleSurface.vertices R, z ≠ z' →
      segment ℝ z z' ⊆ placedBand V y {0} →
      (∃ a b c, ∀ i, z i ≠ 0 ∨ z' i ≠ 0 → i = a ∨ i = b ∨ i = c) →
        ({z, z'} : Finset (Fin (d.1 + 1) → ℝ)) ∈ edges R) :
    ∃ κ : (Fin (d.1 + 1) → ℝ) → Fin (d.1 + 1) × Fin (d.1 + 1),
      (∀ r ∈ TriangleSurface.vertices R, IsCrossed V y (κ r).1 (κ r).2 ∧ pos (κ r).1 (κ r).2 ∧
        r = (1 / 2 : ℝ) • Pi.single (κ r).1 1 + (1 / 2 : ℝ) • Pi.single (κ r).2 1) ∧
      (∀ a b, IsCrossed V y a b → pos a b →
        (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 ∈ TriangleSurface.vertices R ∧
        κ ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1) = (a, b)) ∧
      (∀ p r, IsSlide (listFace d) (IsCrossed V y) p r → pos p.1 p.2 →
        triangleFill R ((1 / 2 : ℝ) • Pi.single p.1 1 + (1 / 2 : ℝ) • Pi.single p.2 1)
          ((1 / 2 : ℝ) • Pi.single p.1 1 + (1 / 2 : ℝ) • Pi.single p.2 1)
          ((1 / 2 : ℝ) • Pi.single r.1 1 + (1 / 2 : ℝ) • Pi.single r.2 1)) ∧
      (∀ z₁ z₂ z₃, triangleFill R z₁ z₂ z₃ → listFace d (κ z₁).1 (κ z₂).1 (κ z₃).1) ∧
      (∀ v : List (Fin (d.1 + 1) → ℝ), ∀ z z', triangleFill R z z z → v.head? = some z →
        v.getLast? = some z' → v.IsChain (fun p q => triangleFill R p p q) →
        ∃ k ≤ 2 * v.length, ∃ l r, SlideWalk (listFace d) (IsCrossed V y) (κ z) (κ z') k l r ∧
          ∃ n, MovesWithin (listFace d) n (v.map fun p => (κ p).1) l) ∧
      ∀ (v : List (Fin (d.1 + 1) → ℝ)) z, triangleFill R z z z → v.head? = some z →
        v.getLast? = some z → v.IsChain (fun p q => triangleFill R p p q) →
        (∃ n, MovesWithin (listFace d) n (v.map fun p => (κ p).1) [(κ z).1]) →
        ∃ n, MovesWithin (triangleFill R) n v [z] := by
  classical
  let mid : Fin (d.1 + 1) × Fin (d.1 + 1) → Fin (d.1 + 1) → ℝ := fun p =>
    (1 / 2 : ℝ) • Pi.single p.1 1 + (1 / 2 : ℝ) • Pi.single p.2 1
  have hM := hy.isMarking hY
  have huniq : ∀ {a b a' b'}, IsCrossed V y a b → pos a b → pos a' b' →
      mid (a, b) = mid (a', b') → (a, b) = (a', b') := fun {a b a' b'} h hp hp' e => by
    rcases halfSum_single_eq e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, absurd hp ((hswap _ _ h).1 hp')]
  have hpair : ∀ r, ∃ p : Fin (d.1 + 1) × Fin (d.1 + 1), r ∈ TriangleSurface.vertices R →
      IsCrossed V y p.1 p.2 ∧ pos p.1 p.2 ∧ r = mid p := fun r => by
    by_cases hr : r ∈ TriangleSurface.vertices R
    · obtain ⟨hrb, a₁, b₁, hab⟩ := (hverts r).1 hr
      obtain ⟨a, b, hX, he⟩ := hy.exists_crossed_of_edgePoint hrb hab
      by_cases hp : pos a b
      · exact ⟨(a, b), fun _ => ⟨hX, hp, he⟩⟩
      · exact ⟨(b, a), fun _ => ⟨hM.symm hX, (hswap _ _ hX).2 hp, he.trans (add_comm _ _)⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hr⟩
  choose κ hκ using hpair
  have hvert : ∀ {a b}, IsCrossed V y a b → mid (a, b) ∈ TriangleSurface.vertices R := by
    intro a b hX
    obtain ⟨t, i, i', rfl, rfl, h2⟩ := id hX
    refine (hverts _).2 ⟨hy.segment_subset_band ⟨i, rfl⟩ ⟨i', rfl⟩ ⟨i, rfl⟩ ⟨i', rfl⟩ hX hX
      (left_mem_segment ℝ _ _), V t i, V t i', fun v hv => ?_⟩
    by_contra hne
    push Not at hne
    simp [mid, hne.1, hne.2] at hv
  have hκmid : ∀ {a b}, IsCrossed V y a b → pos a b → κ (mid (a, b)) = (a, b) :=
    fun {a b} hX hp => by
      obtain ⟨h1, h2, h3⟩ := hκ _ (hvert hX)
      exact (huniq hX hp h2 h3).symm
  have hof : ∀ {r t}, t ∈ R → r ∈ t → r ∈ TriangleSurface.vertices R := fun ht hr =>
    TriangleSurface.mem_vertices.2 ⟨_, ht, hr⟩
  have hhalf : ∀ {r}, r ∈ TriangleSurface.vertices R →
      r (κ r).1 ≠ 0 ∧ r (κ r).2 ≠ 0 := fun {r} hr => by
    obtain ⟨hX, -, he⟩ := hκ r hr
    have hne : (κ r).1 ≠ (κ r).2 := fun e => hM.irrefl _ (e ▸ hX)
    constructor <;> rw [congrFun he] <;> simp [mid, hne, hne.symm]
  have hin : ∀ {z₁ z₂}, triangleFill R z₁ z₁ z₂ → ∃ t : Fin (tetraList d).length,
      (κ z₁).1 ∈ range (V t) ∧ (κ z₁).2 ∈ range (V t) ∧
      (κ z₂).1 ∈ range (V t) ∧ (κ z₂).2 ∈ range (V t) := fun {z₁ z₂} ⟨r, hr, h1, _, h2⟩ => by
    obtain ⟨u, hu⟩ := htetra r hr
    exact ⟨u, hu _ h1 _ (hhalf (hof hr h1)).1, hu _ h1 _ (hhalf (hof hr h1)).2,
      hu _ h2 _ (hhalf (hof hr h2)).1, hu _ h2 _ (hhalf (hof hr h2)).2⟩
  refine ⟨κ, hκ, fun a b hX hp => ⟨hvert hX, hκmid hX hp⟩, ?_, ?_, ?_, ?_⟩
  · -- slides are edges
    rintro ⟨a, b⟩ ⟨a', b'⟩ hs hp
    obtain ⟨hX, hX', hcase⟩ := id hs
    by_cases he : mid (a, b) = mid (a', b')
    · obtain ⟨r, hr, hmr⟩ := TriangleSurface.mem_vertices.1 (hvert hX)
      exact ⟨r, hr, hmr, hmr, show mid (a', b') ∈ r from he ▸ hmr⟩
    obtain ⟨t, hat, hbt, ha't, hb't, c, hc⟩ : ∃ t : Fin (tetraList d).length, a ∈ range (V t) ∧
        b ∈ range (V t) ∧ a' ∈ range (V t) ∧ b' ∈ range (V t) ∧
        ∃ c, ∀ i, i = a' ∨ i = b' → i = a ∨ i = b ∨ i = c := by
      rcases hcase with ⟨e, hF⟩ | ⟨e, hF⟩
      · obtain rfl : a = a' := e
        obtain ⟨t, h1, h2, h3⟩ := (listFace_iff_exists hY hy.label).1 hF
        exact ⟨t, h1, h2, h1, h3, b', fun i => by
          rintro (rfl | rfl)
          exacts [.inl rfl, .inr (.inr rfl)]⟩
      · obtain rfl : b = b' := e
        obtain ⟨t, h1, h2, h3⟩ := (listFace_iff_exists hY hy.label).1 hF
        exact ⟨t, h1, h3, h2, h3, a', fun i => by
          rintro (rfl | rfl)
          exacts [.inr (.inr rfl), .inr (.inl rfl)]⟩
    obtain ⟨-, r, hr, hsub⟩ := TriangleSurface.mem_edges.1 (hedges _ (hvert hX) _ (hvert hX') he
      (hy.segment_subset_band hat hbt ha't hb't hX hX') ⟨a, b, c, fun i hi => by
        have : i = a ∨ i = b ∨ i = a' ∨ i = b' := by
          by_contra hne
          push Not at hne
          simp [mid, hne] at hi
        rcases this with h | h | h | h
        exacts [.inl h, .inr (.inl h), hc i (.inl h), hc i (.inr h)]⟩)
    exact ⟨r, hr, hsub (Finset.mem_insert_self _ _), hsub (Finset.mem_insert_self _ _),
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · rintro z₁ z₂ z₃ ⟨r, hr, h1, h2, h3⟩
    obtain ⟨u, hu⟩ := htetra r hr
    exact (listFace_iff_exists hY hy.label).2 ⟨u, hu _ h1 _ (hhalf (hof hr h1)).1,
      hu _ h2 _ (hhalf (hof hr h2)).1, hu _ h3 _ (hhalf (hof hr h3)).1⟩
  · -- walks are walks of slides
    intro v
    induction v with
    | nil => intro z z' _ h; simp at h
    | cons x v ih =>
      intro z z' hz h₀ h₁ hc
      obtain rfl : x = z := by simpa using h₀
      obtain ⟨r, hr, hxr, -⟩ := id hz
      obtain ⟨hX, hp, -⟩ := hκ x (hof hr hxr)
      cases v with
      | nil =>
        obtain rfl : x = z' := by simpa using h₁
        exact ⟨0, by omega, [(κ x).1], [(κ x).2], .single _ _ hX, 0, .refl _ _⟩
      | cons x' v =>
        obtain ⟨hxx, hc'⟩ := List.isChain_cons_cons.1 hc
        rw [List.getLast?_cons_cons] at h₁
        obtain ⟨r', hr', -, -, hx'r⟩ := id hxx
        obtain ⟨k, hk, l, rt, hl, n, hn⟩ := ih x' z' ⟨r', hr', hx'r, hx'r, hx'r⟩ rfl h₁ hc'
        obtain ⟨hX', hp', -⟩ := hκ x' (hof hr' hx'r)
        obtain ⟨t, h1, h2, h3, h4⟩ := hin hxx
        have hmix : IsCrossed V y (κ x).1 (κ x').2 := by
          have hno := (hy.not_isCrossed_of_member hY hswap hside
            ((mem_tetraPairs (x := crossingCode (κ x)) (t := t)).2 (by simp [hX, hp, h1, h2]))
            ((mem_tetraPairs (x := crossingCode (κ x')) (t := t)).2 (by simp [hX', hp', h3, h4]))).2
          simp only [crossingPair_code] at hno
          exact (hM.even ((listFace_iff_exists hY hy.label).2 ⟨t, h1, h2, h4⟩)).2
            (iff_of_true hX hno)
        have hs₁ : IsSlide (listFace d) (IsCrossed V y) ((κ x).1, (κ x).2) ((κ x).1, (κ x').2) :=
          ⟨hX, hmix, .inl ⟨rfl, (listFace_iff_exists hY hy.label).2 ⟨t, h1, h2, h4⟩⟩⟩
        have hs₂ : IsSlide (listFace d) (IsCrossed V y) ((κ x).1, (κ x').2) (κ x') :=
          ⟨hmix, hX', .inr ⟨rfl, (listFace_iff_exists hY hy.label).2 ⟨t, h1, h3, h4⟩⟩⟩
        refine ⟨k + 1 + 1, by simp only [List.length_cons] at hk ⊢; omega, _, _,
          .cons hs₁ (.cons hs₂ hl), n + 1, ?_⟩
        rw [List.map_cons]
        exact (show MovesWithin (listFace d) n
            ((κ x).1 :: (x' :: v).map fun p => (κ p).1) ((κ x).1 :: l) by
          simpa using hn.congr [(κ x).1] []).trans
          (MovesWithin.of_move (.repeated [] l _)).symm
  · -- null beside is null in the surface
    intro v z hz h₀ h₁ hc hnull
    refine exists_movesWithin_of_null_in_space (fun p hp => ?_) hy.discsRetreat hRP hcover
      (fun p => (κ p).1) (fun t ht p hpt => (hhalf (hof ht hpt)).1) (fun t ht => ?_)
      hz h₀ h₁ hc hnull
    · obtain ⟨t, k, hk, w, hw, -, rfl⟩ := hy.mem_placedBand_zero.1 hp
      obtain ⟨l, hl, hlv⟩ := exists_member_of_tetrahedron hY hy.label t
      exact faceSet_subset (c := d) hl (List.Subset.refl l) (mem_faceSet.2
        ⟨placeMap_mem_stdSimplex t hw, fun v hv =>
          placeMap_apply_of_notMem _ _ fun b e => hv ((hlv v).2 ⟨b, e⟩)⟩)
    · obtain ⟨u, hu⟩ := htetra t ht
      obtain ⟨l, hl, hlv⟩ := exists_member_of_tetrahedron hY hy.label u
      exact ⟨l, hl, fun p hp i hi => (hlv i).2 (hu p hp i hi)⟩

end IsTargetCut

end LowDimensionalTopology.Tower
