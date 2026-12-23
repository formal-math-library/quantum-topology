/-
Running several times around a closed braid: the flow of the slice of the page.
-/
import Canon.Lemmas.Braid.WordPower
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Running several times around a closed braid

Let `L` be the closed braid of a non-empty word `w`, and let the slice of the page at the depth
`1 / 4` carry the page into the complement of `L`. Following the strands of the braid, a point of
the slice can be carried around the axis as often as one likes: `N` turns are one run through the
word `w` repeated `N` times. This gives a homotopy from the slice to the slice preceded by the
`N`-th iterate of the map of the whole word, and the track of a point under this homotopy is a
curve that runs `N` times around the closed braid next to its strands. The homotopy computes the
class of such a curve in the group of `L` from a loop of the page.

## Main results

* `Braid.IsClosedBraid.cylMap_wordMap_flatten_replicate_notMem`: a point of the page carried
  along a power of the word stays off the closed braid.
* `Braid.IsClosedBraid.sliceFlow`: the homotopy from the slice to the slice preceded by the
  `N`-th iterate of the map of the whole word.
* `Braid.IsClosedBraid.homotopic_slice_flow`: the track of a point `q₀` under `N` turns, closed up
  by a path `a` of the page from the base point, is the slice of the loop `a' * a⁻¹` of the
  page, where `a'` is the image of `a` under the `N`-th iterate of the map of the whole word.
-/

open scoped Manifold unitInterval

namespace Braid

open Straighten

variable {n : ℕ}

/-- A point of the page, carried along the `N`-th power of a word down to a depth between `0`
and `N` times the length of the word and wound around the axis, does not lie on the closed braid
of the word. -/
theorem IsClosedBraid.cylMap_wordMap_flatten_replicate_notMem {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) (N : ℕ) {q : ℂ} (hq : q ∈ page n) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ N * w.length) :
    cylMap n w.length (wordMap (List.replicate N w).flatten s q, s) ∉ L.carrier := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  induction N generalizing q s with
  | zero =>
    have hs : s = 0 := by
      rw [Nat.cast_zero, zero_mul] at h1
      exact le_antisymm h1 h0
    subst hs
    intro hmem
    have hre : (wordMap (List.replicate 0 w).flatten 0 q).re < n := hq.1
    obtain ⟨k, hk⟩ := (hL.cylMap_mem_carrier_iff hw hre le_rfl (by linarith)).1 hmem
    rw [strand_zero] at hk
    exact hq.2 k hk
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, wordMap_append]
    rcases le_total s w.length with hs | hs
    · rw [wordMap_of_nonpos _ (by linarith)]
      intro hmem
      have hre : (wordMap w s q).re < n := (wordMap_re_lt_iff w s q n (by linarith)).2 hq.1
      obtain ⟨k, hk⟩ := (hL.cylMap_mem_carrier_iff hw hre h0 hs).1 hmem
      rw [← wordMap_natCast] at hk
      exact hq.2 k (wordMap_injective w s hk)
    · rw [wordMap_of_length_le w hs]
      have hq' : wordMap w w.length q ∈ page n := (wordMap_mem_page_iff w q).2 hq
      have h1' : s - w.length ≤ N * w.length := by
        push_cast at h1
        linarith
      have h := ih hq' (s := s - w.length) (by linarith) h1'
      have e := cylMap_add_int_mul (n := n) (w.length : ℝ) (by linarith)
        (wordMap (List.replicate N w).flatten (s - w.length) (wordMap w w.length q))
        (s - w.length) 1
      rw [show s - (w.length : ℝ) + ((1 : ℤ) : ℝ) * w.length = s by push_cast; ring] at e
      rw [e]
      exact h

namespace Straighten

/-- The iterates of the homeomorphism of the page induced by the map of a whole word are the
iterates of this map. -/
theorem coe_iterate_pageHomeomorph (w : List (Fin (n - 1) × Bool)) (N : ℕ) (q : ↥(page n)) :
    (((pageHomeomorph w)^[N] q : ↥(page n)) : ℂ) = (wordMap w w.length)^[N] q := by
  induction N generalizing q with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

end Straighten

/-- The flow of the slice of the page at the depth `1 / 4` that runs `N` times around the closed
braid of a non-empty word `w`: a homotopy, inside the complement of the closed braid, from the
slice to the slice preceded by the `N`-th iterate of the map of the whole word. At the time `t`
the point `q` of the page has been carried along the `(N + 1)`-st power of the word down to the
depth `1 / 4 + N * length w * t`. -/
noncomputable def IsClosedBraid.sliceFlow {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) (N : ℕ)
    (ζ : C(↥(page n), ↥(L.carrierᶜ)))
    (hζ : ∀ q, (ζ q : EuclideanSpace ℝ (Fin 3)) = wordChart w (q, 1 / 4)) :
    ζ.Homotopy (ζ.comp ⟨(pageHomeomorph w)^[N], (pageHomeomorph w).continuous.iterate N⟩) where
  toFun x := ⟨cylMap n w.length (wordMap (List.replicate (N + 1) w).flatten
      (1 / 4 + N * w.length * x.1) x.2, 1 / 4 + N * w.length * x.1), by
    have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
    have hN : (0 : ℝ) ≤ N * w.length := by positivity
    refine hL.cylMap_wordMap_flatten_replicate_notMem hw (N + 1) x.2.2 ?_ ?_
    · nlinarith [x.1.2.1]
    · push_cast
      nlinarith [x.1.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hd : Continuous fun x : I × ↥(page n) => (1 / 4 + N * w.length * (x.1 : ℝ) : ℝ) := by
      fun_prop
    exact (continuous_cylMap n w.length).comp
      (((continuous_wordMap_prod _).comp
        (hd.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk hd)
  map_zero_left q := by
    have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
    refine Subtype.ext ?_
    have h := wordMap_flatten_replicate w (Nat.succ_pos N) (τ := 1 / 4) (by norm_num)
      (by linarith) (q : ℂ)
    simp only [Nat.cast_zero, zero_mul, zero_add, Function.iterate_zero, id_eq] at h
    simp only [Set.Icc.coe_zero, mul_zero, add_zero, h, hζ, wordChart]
  map_one_left q := by
    have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
    refine Subtype.ext ?_
    have h := wordMap_flatten_replicate w (Nat.lt_succ_self N) (τ := 1 / 4) (by norm_num)
      (by linarith) (q : ℂ)
    have e := cylMap_add_int_mul (n := n) (w.length : ℝ) (by linarith)
      (wordMap w (1 / 4) ((wordMap w w.length)^[N] q)) (1 / 4) N
    simp only [Set.Icc.coe_one, mul_one, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hζ,
      wordChart, coe_iterate_pageHomeomorph]
    rw [show (1 / 4 : ℝ) + N * w.length = N * w.length + 1 / 4 by ring, h]
    rw [show (N : ℝ) * w.length + 1 / 4 = 1 / 4 + ((N : ℤ) : ℝ) * w.length by push_cast; ring, e]

/-- **Running `N` times around a closed braid.** Let `ζ` be the slice of the page at the depth
`1 / 4` in the complement of the closed braid of a non-empty word `w`, let `a` be a path of the
page from its base point to a point `q₀`, and let `a'` be the image of `a` under the `N`-th
iterate of the map of the whole word, again a path from the base point to `q₀`. Then the loop
that runs along the slice of `a`, carries `q₀` along the `(N + 1)`-st power of the word from the
depth `1 / 4` to the depth `1 / 4 + N * length w`, that is `N` times around the closed braid, and
comes back along the slice of `a`, is homotopic in the complement to the slice of the loop
`a' * a⁻¹` of the page. -/
theorem IsClosedBraid.homotopic_slice_flow {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) (N : ℕ)
    (ζ : C(↥(page n), ↥(L.carrierᶜ)))
    (hζ : ∀ q, (ζ q : EuclideanSpace ℝ (Fin 3)) = wordChart w (q, 1 / 4))
    {q₀ : ↥(page n)} (a a' : Path (⟨base n, base_mem_page n⟩ : ↥(page n)) q₀)
    (ha' : ∀ t, (a' t : ℂ) = (wordMap w w.length)^[N] (a t))
    (Λ : Path (ζ q₀) (ζ q₀))
    (hΛ : ∀ t : I, (Λ t : EuclideanSpace ℝ (Fin 3)) =
      cylMap n w.length (wordMap (List.replicate (N + 1) w).flatten
        (1 / 4 + N * w.length * t) q₀, 1 / 4 + N * w.length * t)) :
    Path.Homotopic ((a.map ζ.continuous).trans (Λ.trans (a.map ζ.continuous).symm))
      ((a'.trans a.symm).map ζ.continuous) := by
  set ΦN : C(↥(page n), ↥(page n)) :=
    ⟨(pageHomeomorph w)^[N], (pageHomeomorph w).continuous.iterate N⟩
  set F : ζ.Homotopy (ζ.comp ΦN) := hL.sliceFlow hw N ζ hζ
  -- the iterate of the map of the whole word carries `a` to `a'`
  have hΦa : ∀ t, ΦN (a t) = a' t := fun t =>
    Subtype.ext ((coe_iterate_pageHomeomorph w N (a t)).trans (ha' t).symm)
  have hΦb : ΦN ⟨base n, base_mem_page n⟩ = ⟨base n, base_mem_page n⟩ := by
    simpa using hΦa 0
  -- the trajectory of the base point
  set β : Path (ζ ⟨base n, base_mem_page n⟩) (ζ ⟨base n, base_mem_page n⟩) :=
    (F.evalAt ⟨base n, base_mem_page n⟩).cast rfl (by rw [ContinuousMap.comp_apply, hΦb])
  -- the two ways around the square of the flow along `a`
  have h₁ : ((a.map ζ.continuous).trans Λ).Homotopic (β.trans (a'.map ζ.continuous)) := by
    refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_)
      (Path.Homotopic.map_trans_evalAt F a)
    · simp only [Path.trans_apply]
      split_ifs
      · rfl
      · exact Subtype.ext (hΛ _)
    · simp only [Path.trans_apply]
      split_ifs
      · rfl
      · exact congrArg ζ (hΦa _).symm
  -- the trajectory of the base point stays in the tube around the axis
  have hβt : ∀ t, (β t : EuclideanSpace ℝ (Fin 3)) ∈ axisTube := by
    intro t
    change cylMap n w.length (wordMap (List.replicate (N + 1) w).flatten
      (1 / 4 + N * w.length * t) (base n), 1 / 4 + N * w.length * t) 0 ^ 2 +
      cylMap n w.length (wordMap (List.replicate (N + 1) w).flatten
      (1 / 4 + N * w.length * t) (base n), 1 / 4 + N * w.length * t) 1 ^ 2 < 1 / 4
    rw [cylMap_sq_add_sq, wordMap_base]
    norm_num [base]
  have hβ₀ : β.Homotopic (Path.refl _) := by
    have : SimplyConnectedSpace ↥axisTube := isSimplyConnected_axisTube
    have h := (SimplyConnectedSpace.paths_homotopic
      ((β.map continuous_subtype_val).subtypeMk hβt) (Path.refl _)).map
      (⟨Set.inclusion (hL.axisTube_subset_compl_carrier hw),
        continuous_inclusion (hL.axisTube_subset_compl_carrier hw)⟩ :
        C(↥axisTube, ↥(L.carrierᶜ)))
    exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) h
  have h₂ : ((a.map ζ.continuous).trans Λ).Homotopic (a'.map ζ.continuous) :=
    h₁.trans ((hβ₀.hcomp (Path.Homotopic.refl _)).trans ⟨Path.Homotopy.reflTrans _⟩)
  have e : (a'.trans a.symm).map ζ.continuous =
      (a'.map ζ.continuous).trans (a.map ζ.continuous).symm := by
    rw [Path.map_trans, Path.map_symm]
  rw [e]
  exact (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans
    (h₂.hcomp (Path.Homotopic.refl _))

end Braid
