/-
Walks of one side over segments and squares of the surface of a pulled cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.BandFaces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.NullInSurface
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings
import Canon.Lemmas.LowDimensionalTopology.Tower.MoveClasses

/-!
# Walks on one side of a pulled cut

The band faces fill the surface and two of them meet in the hull of common vertices.  So a segment
of the surface is followed by a simple walk of the lifts of one side with vertices over the
carriers of the ends, and a closed walk of these lifts over one tetrahedron is null, since discs
retreat into the surface.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_sheetWalks`: **walks over segments; those over one
  tetrahedron are null.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon Canon.TriangleSurface Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Related points are joined by a walk without repetition. -/
theorem exists_nodup_isChain {α : Type*} [DecidableEq α] {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ l : List α, (a :: l).IsChain r ∧ (a :: l).getLast? = some b ∧ (a :: l).Nodup := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.isChain_singleton b, rfl, List.nodup_singleton b⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hl, hlast, hnd⟩ := ih
    by_cases ha : a ∈ c :: l
    · obtain ⟨s, t, e⟩ := List.append_of_mem ha
      rw [e] at hl hlast hnd
      exact ⟨t, hl.right_of_append, by simpa [List.getLast?_append] using hlast,
        (List.nodup_append.1 hnd).2.1⟩
    · exact ⟨c :: l, List.isChain_cons_cons.2 ⟨hac, hl⟩, by rw [List.getLast?_cons_cons, hlast],
        List.nodup_cons.2 ⟨ha, hnd⟩⟩

/-- A closed walk in one member of a list is null. -/
theorem exists_movesWithin_of_forall_mem {c : ℕ × List (List ℕ)} {m : List ℕ} (hm : m ∈ c.2)
    {z : Fin (c.1 + 1)} : ∀ l : List (Fin (c.1 + 1)), (∀ i ∈ z :: l, (i : ℕ) ∈ m) →
      (z :: l).getLast? = some z → ∃ n, MovesWithin (listFace c) n (z :: l) [z]
  | [], _, _ => ⟨0, .refl _ _⟩
  | [i], _, h => by
    obtain rfl : i = z := by simpa using h
    exact ⟨_, .of_move (PathMove.repeated [] [] i)⟩
  | i :: j :: l, hl, h => by
    obtain ⟨n, hn⟩ := exists_movesWithin_of_forall_mem hm (z := z) (j :: l)
      (fun k hk => hl k (by simp only [List.mem_cons] at hk ⊢; tauto)) (by simpa using h)
    refine ⟨n + 1, .head (Or.inl ?_) hn⟩
    exact .face [] l z i j ⟨m, hm, hl z (by simp), hl i (by simp), hl j (by simp)⟩

/-- A point of a space has no negative coordinate, and some coordinate is positive. -/
theorem nonneg_of_mem_tetrahedraSpace {c : ℕ × List (List ℕ)} {u : Fin (c.1 + 1) → ℝ}
    (hu : u ∈ tetrahedraSpace c) : (∀ i, 0 ≤ u i) ∧ ∃ i, u i ≠ 0 := by
  obtain ⟨m, -, hu1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu1.2.trans_ne one_ne_zero)
  exact ⟨hu1.1, i, hi⟩

section

variable {w : ℕ} {dY d d₁ : ℕ × List (List ℕ)}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}

/-- A weighting of the first lifts of one band face is the point of that side over its sum. -/
theorem IsPulledCut.sum_lift_mem_endSheet
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    {t : Finset (Fin (d.1 + 1) → ℝ)} {a a' : (Fin (d.1 + 1) → ℝ) → Fin (d₁.1 + 1)}
    (ht : ∀ z ∈ t, q (Pi.single (a z) 1) = z ∧ q (Pi.single (a' z) 1) = z ∧
      a z ≠ a' z ∧ pos (f₁ (a z)) (f₁ (a' z)) ∧
      (a z : ℕ) ∈ d₁.2.flatten ∧ (a' z : ℕ) ∈ d₁.2.flatten)
    (hband : ∀ z ∈ t, z ∈ placedBand Vd x {0}) {m : List ℕ} (hm : m ∈ d₁.2)
    (ham : ∀ z ∈ t, (a z : ℕ) ∈ m) {μ : (Fin (d.1 + 1) → ℝ) → ℝ} (hμ : IsWeight t μ) :
    (∑ z ∈ t, μ z • (Pi.single (a z) 1 : Fin (d₁.1 + 1) → ℝ)) ∈
        endSheet d₁ q (placedBand Vd x {0}) f₁ pos ∧
      q (∑ z ∈ t, μ z • (Pi.single (a z) 1 : Fin (d₁.1 + 1) → ℝ)) = ∑ z ∈ t, μ z • z := by
  classical
  set A : Fin (d₁.1 + 1) → ℝ := ∑ z ∈ t, μ z • Pi.single (a z) 1
  have hsupp : ∀ b, A b ≠ 0 → ∃ z ∈ t, a z = b := fun b hb => by
    simp only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hb
    obtain ⟨z, hz, hzb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact ⟨z, hz, by_contra fun h =>
      right_ne_zero_of_mul hzb (Pi.single_eq_of_ne (M := fun _ => ℝ) (Ne.symm h) _)⟩
  have hqA : q A = ∑ z ∈ t, μ z • z := by
    simp only [A, map_sum, map_smul]
    exact Finset.sum_congr rfl fun z hz => by rw [(ht z hz).1]
  have hA0 : A ∈ tetrahedraSpace d₁ := by
    refine NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨m, hm,
      (convex_stdSimplex ℝ _).sum_mem (fun z _ => hμ.nonneg z) hμ.sum
        (fun z _ => single_mem_stdSimplex ℝ _), fun b hb => not_not.1 fun h => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hsupp b h
    exact hb (ham z hz)
  have hAU : q A ∈ placedBand Vd x {0} := (hU.band_collapse A hA0).2.2 fun b hb => by
    obtain ⟨z, hz, rfl⟩ := hsupp b hb
    rw [(ht z hz).1]
    exact hband z hz
  refine ⟨⟨hA0, hAU, fun b b' hb hne hb' htw => ?_⟩, hqA⟩
  obtain ⟨z, hz, rfl⟩ := hsupp b hb
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht z hz
  rwa [hU.twin_unique h5 (by rw [h1]; exact hband z hz) hb' hne htw h6 h3 (h1.trans h2.symm)]

/-- **Walks of one side.**  Over a segment of the surface there is a short walk of that side with
vertices over the carriers of the ends, and a closed one over a tetrahedron is null. -/
theorem IsPulledCut.exists_sheetWalks (hd : IsTetrahedronList d)
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2))
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) :
    (∀ u ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos,
      ∀ u' ∈ endSheet d₁ q (placedBand Vd x {0}) f₁ pos,
      segment ℝ (q u) (q u') ⊆ placedBand Vd x {0} → ∀ a b, u a ≠ 0 → u' b ≠ 0 →
      ∃ v : List (Fin (d₁.1 + 1)), v.head? = some a ∧ v.getLast? = some b ∧
        v.IsChain (fun i i' => listFace d₁ i i i') ∧ v.length ≤ 4 * w + 2 ∧
        ∀ c ∈ v, (Pi.single c 1 : Fin (d₁.1 + 1) → ℝ) ∈
            endSheet d₁ q (placedBand Vd x {0}) f₁ pos ∧
          ∀ i, q (Pi.single c 1) i ≠ 0 → q u i ≠ 0 ∨ q u' i ≠ 0) ∧
    ∀ (t : Fin (tetraList d).length) (v : List (Fin (d₁.1 + 1))) (a : Fin (d₁.1 + 1)),
      v.head? = some a → v.getLast? = some a → v.IsChain (fun i i' => listFace d₁ i i i') →
      (∀ c ∈ v, (Pi.single c 1 : Fin (d₁.1 + 1) → ℝ) ∈
          endSheet d₁ q (placedBand Vd x {0}) f₁ pos ∧
        ∀ i, q (Pi.single c 1) i ≠ 0 → i ∈ range (Vd t)) →
      ∃ n, MovesWithin (listFace d₁) n v [a] := by
  classical
  obtain ⟨T, a₀, a₀', hT, -, hcover, hlift, hmem, -, -⟩ := hU.exists_bandFaces hswap hside
  set U := placedBand Vd x {0}
  set S := endSheet d₁ q U f₁ pos
  have hvert : ∀ {s}, s ∈ T → ∀ z ∈ s, z ∈ U := fun hs z hz =>
    hcover ▸ mem_biUnion hs (subset_convexHull ℝ _ hz)
  have hUd : ∀ z ∈ U, z ∈ tetrahedraSpace d := fun z hz => by
    obtain ⟨e, ⟨he, rfl⟩, -⟩ := hU.existsUnique_endSheet hside hswap hz
    exact hU.mapsTo_collapse he.1
  have hnn : ∀ z ∈ U, ∀ i, 0 ≤ z i := fun z hz => (nonneg_of_mem_tetrahedraSpace (hUd z hz)).1
  have hweight : ∀ {s}, s ∈ T → ∀ {μ}, IsWeight s μ →
      (∑ z ∈ s, μ z • (Pi.single (a₀ z) 1 : Fin (d₁.1 + 1) → ℝ)) ∈ S ∧
      q (∑ z ∈ s, μ z • (Pi.single (a₀ z) 1 : Fin (d₁.1 + 1) → ℝ)) = ∑ z ∈ s, μ z • z :=
    fun {s} hs {μ} hμ => by
      obtain ⟨m, hm, ham⟩ := hmem s hs
      exact hU.sum_lift_mem_endSheet (hlift s hs) (hvert hs) hm ham hμ
  -- the carrier of a vertex of positive weight
  have hcarrier : ∀ {s}, s ∈ T → ∀ {μ}, IsWeight s μ → ∀ {ζ}, ζ ∈ s → μ ζ ≠ 0 →
      ∀ i, ζ i ≠ 0 → (∑ z ∈ s, μ z • z) i ≠ 0 := fun {s} hs {μ} hμ {ζ} hζ hne i hi h0 => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact mul_ne_zero hne hi ((Finset.sum_eq_zero_iff_of_nonneg fun z hz =>
      mul_nonneg (hμ.nonneg z) (hnn z (hvert hs z hz) i)).1 h0 ζ hζ)
  -- labels of a point of the side are lifts in every face through its image
  have hlabel : ∀ {u}, u ∈ S → ∀ {s}, s ∈ T → q u ∈ convexHull ℝ (s : Set _) → ∀ {c}, u c ≠ 0 →
      ∃ ζ ∈ s, a₀ ζ = c ∧ q (Pi.single c 1) = ζ ∧ ∀ i, ζ i ≠ 0 → q u i ≠ 0 := by
    intro u hu s hs hus c hc
    obtain ⟨μ, hμ, hsum⟩ := mem_convexHull_iff_exists_weight.1 hus
    obtain ⟨e, -, huniq⟩ := hU.existsUnique_endSheet hside hswap (z := q u) hu.2.1
    have he := (huniq u ⟨hu, rfl⟩).trans
      (huniq _ ⟨(hweight hs hμ).1, (hweight hs hμ).2.trans hsum⟩).symm
    rw [he, Finset.sum_apply] at hc
    obtain ⟨ζ, hζ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    simp only [Pi.smul_apply, smul_eq_mul] at hne
    obtain rfl : a₀ ζ = c := by_contra fun h =>
      right_ne_zero_of_mul hne (Pi.single_eq_of_ne (M := fun _ => ℝ) (Ne.symm h) _)
    exact ⟨ζ, hζ, rfl, (hlift s hs ζ hζ).1, fun i hi =>
      hsum ▸ hcarrier hs hμ hζ (left_ne_zero_of_mul hne) i hi⟩
  refine ⟨fun u hu u' hu' hseg a b ha hb => ?_, fun t v a h₀ h₁ hv hc => ?_⟩
  · let Good : Fin (d₁.1 + 1) → Prop := fun c => (Pi.single c 1 : Fin (d₁.1 + 1) → ℝ) ∈ S ∧
      ∀ i, q (Pi.single c 1) i ≠ 0 → q u i ≠ 0 ∨ q u' i ≠ 0
    let r : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → Prop := fun i j =>
      listFace d₁ i i j ∧ Good i ∧ Good j
    have hgood : ∀ {s}, s ∈ T → ∀ ζ ∈ s, (∀ i, ζ i ≠ 0 → q u i ≠ 0 ∨ q u' i ≠ 0) →
        Good (a₀ ζ) := fun {s} hs ζ hζ h => by
      refine ⟨?_, by rw [(hlift s hs ζ hζ).1]; exact h⟩
      simpa [ite_smul, hζ] using (hweight hs (isWeight_single hζ).1).1
    have hstep : ∀ {s}, s ∈ T → ∀ ζ ∈ s, ∀ ξ ∈ s, Good (a₀ ζ) → Good (a₀ ξ) →
        r (a₀ ζ) (a₀ ξ) := fun {s} hs ζ hζ ξ hξ g g' => by
      obtain ⟨m, hm, ham⟩ := hmem s hs
      exact ⟨⟨m, hm, ham ζ hζ, ham ζ hζ, ham ξ hξ⟩, g, g'⟩
    -- the faces reached
    let R : Finset (Finset (Fin (d.1 + 1) → ℝ)) := T.filter fun s =>
      ∃ ζ ∈ s, Good (a₀ ζ) ∧ Relation.ReflTransGen r a (a₀ ζ)
    have hclosed : ∀ F : Finset (Finset (Fin (d.1 + 1) → ℝ)),
        IsClosed (⋃ s ∈ F, convexHull ℝ (s : Set (Fin (d.1 + 1) → ℝ))) := fun F =>
      isClosed_biUnion_finset fun s _ => s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
    obtain ⟨s₀, hs₀, hus₀⟩ := mem_iUnion₂.1 (hcover.symm ▸ hu.2.1)
    obtain ⟨s₁, hs₁, hus₁⟩ := mem_iUnion₂.1 (hcover.symm ▸ hu'.2.1)
    obtain ⟨ζ₀, hζ₀, rfl, -, hsupp₀⟩ := hlabel hu hs₀ hus₀ ha
    obtain ⟨ζ₁, hζ₁, rfl, -, hsupp₁⟩ := hlabel hu' hs₁ hus₁ hb
    have hg₀ := hgood hs₀ ζ₀ hζ₀ fun i hi => Or.inl (hsupp₀ i hi)
    have hg₁ := hgood hs₁ ζ₁ hζ₁ fun i hi => Or.inr (hsupp₁ i hi)
    have hR₀ : s₀ ∈ R := Finset.mem_filter.2 ⟨hs₀, ζ₀, hζ₀, hg₀, .refl⟩
    have hR₁ : s₁ ∈ R := by
      by_contra hn
      obtain ⟨z, hz, hz₀, hz₁⟩ := isPreconnected_closed_iff.1
        (convex_segment (q u) (q u')).isPreconnected _ _ (hclosed R) (hclosed (T \ R))
        (fun z hz => by
          obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hcover.symm ▸ hseg hz)
          by_cases hsR : s ∈ R
          · exact Or.inl (mem_biUnion hsR hzs)
          · exact Or.inr (mem_biUnion (Finset.mem_sdiff.2 ⟨hs, hsR⟩) hzs))
        ⟨q u, left_mem_segment ℝ _ _, mem_biUnion hR₀ hus₀⟩
        ⟨q u', right_mem_segment ℝ _ _, mem_biUnion (Finset.mem_sdiff.2 ⟨hs₁, hn⟩) hus₁⟩
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hz₀
      obtain ⟨s', hs', hzs'⟩ := mem_iUnion₂.1 hz₁
      obtain ⟨hsT, ξ, hξ, hgξ, hreach⟩ := Finset.mem_filter.1 hs
      obtain ⟨hsT', hsR'⟩ := Finset.mem_sdiff.1 hs'
      obtain ⟨μ, hμ, hsum⟩ := mem_convexHull_iff_exists_weight.1 hzs
      obtain ⟨ν, hν, hsum'⟩ := mem_convexHull_iff_exists_weight.1 hzs'
      have hμν := hT hsT hsT' hμ hν (hsum.trans hsum'.symm)
      obtain ⟨ζ, hζ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hμ.sum.trans_ne one_ne_zero)
      have hζ' : ζ ∈ s' := by_contra fun h => hne (by rw [hμν]; exact hν.support ζ h)
      have hgζ := hgood hsT ζ hζ fun i hi => by
        have hzi : z i ≠ 0 := hsum ▸ hcarrier hsT hμ hζ hne i hi
        by_contra hcon
        simp only [not_or, not_not] at hcon
        obtain ⟨p, r, -, -, -, rfl⟩ := hz
        simp [hcon.1, hcon.2] at hzi
      exact hsR' (Finset.mem_filter.2
        ⟨hsT', ζ, hζ', hgζ, hreach.tail (hstep hsT ξ hξ ζ hζ hgξ hgζ)⟩)
    obtain ⟨-, ξ, hξ, hgξ, hreach⟩ := Finset.mem_filter.1 hR₁
    obtain ⟨l, hl, hlast, hnd⟩ :=
      exists_nodup_isChain (hreach.tail (hstep hs₁ ξ hξ ζ₁ hζ₁ hgξ hg₁))
    refine ⟨_, rfl, hlast, hl.imp fun i j h => h.1, ?_, fun c hc => ?_⟩
    · have := hnd.length_le_card
      simp only [Fintype.card_fin] at this
      have := hU.card_label_le
      omega
    · exact List.IsChain.induction Good _ hl (fun _ _ h _ => h.2.2) (fun _ => hg₀) c hc
  · obtain ⟨l, rfl⟩ : ∃ l, v = a :: l := exists_eq_cons h₀
    -- the images form a walk of band faces
    have hpair : ∀ i j, listFace d₁ i i j → (Pi.single i 1 : Fin (d₁.1 + 1) → ℝ) ∈ S →
        (Pi.single j 1 : Fin (d₁.1 + 1) → ℝ) ∈ S →
        triangleFill T (q (Pi.single i 1)) (q (Pi.single i 1)) (q (Pi.single j 1)) ∧
          a₀ (q (Pi.single i 1)) = i := by
      rintro i j ⟨m, hm, him, -, hjm⟩ hi hj
      set A : Fin (d₁.1 + 1) → ℝ :=
        (1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1
      have hAS : A ∈ S := by
        have hA0 : A ∈ tetrahedraSpace d₁ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2
          ⟨m, hm, convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ j)
            (by norm_num) (by norm_num) (by norm_num), fun c hc => by
            have hci : c ≠ i := fun h => hc (h ▸ him)
            have hcj : c ≠ j := fun h => hc (h ▸ hjm)
            simp [A, hci, hcj]⟩
        have hor : ∀ c, A c ≠ 0 → c = i ∨ c = j := fun c hc => by
          by_contra hcon
          simp only [not_or] at hcon
          simp [A, hcon.1, hcon.2] at hc
        refine ⟨hA0, (hU.band_collapse A hA0).2.2 fun c hc => ?_, fun c c' hc => ?_⟩
        · rcases hor c hc with rfl | rfl
          exacts [hi.2.1, hj.2.1]
        · rcases hor c hc with rfl | rfl
          exacts [hi.2.2 c c' (by simp), hj.2.2 c c' (by simp)]
      obtain ⟨s, hs, hAs⟩ := mem_iUnion₂.1 (hcover.symm ▸ hAS.2.1)
      obtain ⟨ζ, hζ, hζi, hqi, -⟩ := hlabel hAS hs hAs (c := i) (by
        simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
        have := (single_mem_stdSimplex ℝ j).1 i
        positivity)
      obtain ⟨ξ, hξ, -, hqj, -⟩ := hlabel hAS hs hAs (c := j) (by
        simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
        have := (single_mem_stdSimplex ℝ i).1 j
        positivity)
      exact ⟨⟨s, hs, hqi ▸ hζ, hqi ▸ hζ, hqj ▸ hξ⟩, hqi ▸ hζi⟩
    have hself : ∀ i ∈ a :: l, listFace d₁ i i i := fun i hi => by
      obtain ⟨m, hm, hi1, hsupp⟩ :=
        NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hc i hi).1.1
      have : (i : ℕ) ∈ m := not_not.1 fun h => by simpa using hsupp i h
      exact ⟨m, hm, this, this, this⟩
    have hback : (a :: l).map (fun c => a₀ (q (Pi.single c 1))) = a :: l :=
      (List.map_congr_left fun i hi => (hpair i i (hself i hi) (hc i hi).1 (hc i hi).1).2).trans
        (List.map_id' _)
    set σ : (Fin (d.1 + 1) → ℝ) → Fin (d.1 + 1) := fun z =>
      if h : ∃ i, z i ≠ 0 then h.choose else 0
    have hσ : ∀ z ∈ U, z (σ z) ≠ 0 := fun z hz => by
      have h := (nonneg_of_mem_tetrahedraSpace (hUd z hz)).2
      simp only [σ, dif_pos h]
      exact h.choose_spec
    obtain ⟨k, hk, he⟩ := mem_tetraList.1 (List.getElem_mem (l := tetraList d) t.isLt)
    have hk' : ∀ i, i ∈ range (Vd t) → (i : ℕ) ∈ k := fun i hi => by
      have h := (mem_range_label_iff hd hU.label t i).1 hi
      rw [← he, mem_sortLabels] at h
      exact h.2
    have hsupp : ∀ s ∈ T, ∃ m ∈ d.2, ∀ z ∈ s, ∀ i, z i ≠ 0 → (i : ℕ) ∈ m := fun s hs => by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨k, hk, fun z hz => absurd hz (Finset.notMem_empty z)⟩
      · obtain ⟨z₀, hz₀⟩ := hne
        have hc0 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨z₀, hz₀⟩
        have hμ : IsWeight s fun z => if z ∈ s then (s.card : ℝ)⁻¹ else 0 :=
          ⟨fun z => by split_ifs <;> positivity, fun z hz => if_neg hz, by
            rw [Finset.sum_congr rfl fun z hz => if_pos hz, Finset.sum_const, nsmul_eq_mul,
              mul_inv_cancel₀ hc0.ne']⟩
        obtain ⟨hA, hqA⟩ := hweight hs hμ
        obtain ⟨m, hm, -, hz⟩ :=
          NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hqA ▸ hUd _ hA.2.1)
        refine ⟨m, hm, fun z hzs i hi => not_not.1 fun h => ?_⟩
        refine hcarrier hs hμ hzs ?_ i hi (hz i h)
        rw [if_pos hzs]
        positivity
    obtain ⟨n, hn⟩ := exists_movesWithin_of_null_in_space (w := (a :: l).map fun c =>
        q (Pi.single c 1)) (z := q (Pi.single a 1))
      (fun z hz => hUd z hz) hU.discsRetreat hT hcover σ (fun s hs z hz => hσ z (hvert hs z hz))
      hsupp (hpair a a (hself a (by simp)) (hc a (by simp)).1 (hc a (by simp)).1).1
      (by simp) (by rw [List.getLast?_map, h₁]; rfl)
      ((List.isChain_map _).2 (hv.imp_of_mem_imp fun i j hi hj h =>
        (hpair i j h (hc i hi).1 (hc j hj).1).1))
      (by
        rw [List.map_map, List.map_cons]
        refine exists_movesWithin_of_forall_mem hk _ (fun i hi => ?_) ?_
        · rw [← List.map_cons (f := σ ∘ fun c => q (Pi.single c 1))] at hi
          obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hi
          exact hk' _ ((hc c hcm).2 _ (hσ _ (hc c hcm).1.2.1))
        · rw [← List.map_cons (f := σ ∘ fun c => q (Pi.single c 1)), List.getLast?_map, h₁]
          rfl)
    refine ⟨n, ?_⟩
    have := hn.map (F' := listFace d₁) (g := a₀) fun p p' p'' ⟨s, hs, hp, hp', hp''⟩ => by
      obtain ⟨m, hm, ham⟩ := hmem s hs
      exact ⟨m, hm, ham p hp, ham p' hp', ham p'' hp''⟩
    rw [List.map_map, List.map_singleton] at this
    rwa [Function.comp_def, hback,
      (hpair a a (hself a (by simp)) (hc a (by simp)).1 (hc a (by simp)).1).2] at this

end

end LowDimensionalTopology.Tower
