import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Storeys
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangleClasses

/-!
# The lists of slices of a labelled tangle

A labelled tangle in the standard box belongs to a list of slices if it is isotopic to a drawing of
this list. Such tangles are cut out of storeys.

## Main definitions

* `Checks.BoxTangle.HasWord`: a tangle belongs to a list of slices.
* `Checks.BoxTangle.cut`: what is left of a drawing when its boxes are cut out.

## Main results

* `Checks.BoxTangle.HasWord.isotopic`: the list determines the tangle up to isotopy.
* `Checks.BoxTangle.IsStorey.eventually_exists_hasWord`: storeys are drawings of tangles.
* `Checks.BoxTangle.exists_isStorey_middle`: every list of slices has a drawing away from the
  boundary of the standard box.
-/

open Set Metric Filter Topology PlanarAlgebra
open ShadedPlanar (discs Slice)
open Checks.LabelledTangle

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {k : ℕ} {T T' : LabelledBoxTangle L k}
  {w : List (PlanarAlgebraB.Slice L)} {ι κ : Type} {f : ι → Sigma L} {m : ι → ℕ} {v : ι → ℂ}
  {s t : ℝ} {x : List (Slice ι)} {S S' : Set ℂ}

/-- The tangle `T` belongs to the list of slices `w`: it is isotopic to a drawing of `w`. -/
def HasWord (T : LabelledBoxTangle L k) (w : List (PlanarAlgebraB.Slice L)) : Prop :=
  ∃ T', T.Isotopic T' ∧ IsDrawnAs T' w

namespace HasWord

/-- Isotopic tangles belong to the same lists. -/
theorem of_isotopic (h : HasWord T w) (h' : T'.Isotopic T) : HasWord T' w :=
  let ⟨T₁, h1, h2⟩ := h
  ⟨T₁, h'.trans h1, h2⟩

/-- Tangles that belong to the same list are isotopic. -/
theorem isotopic (h : HasWord T w) (h' : HasWord T' w) (hw : PlanarAlgebraB.Valid false k w k) :
    T.Isotopic T' :=
  let ⟨_, h1, h2⟩ := h
  let ⟨_, h1', h2'⟩ := h'
  (h1.trans ((ofWord_eq_iff_isotopic hw hw h2 h2').1 rfl)).trans h1'.symm

end HasWord

/-- The part of the set `S` that lies in the standard `k`-box and not inside the boxes `c i`, which
have the sizes `m i`. -/
def cut (k : ℕ) (m : ι → ℕ) (c : ι → ℂ ≃ₜ ℂ) (S : Set ℂ) : Set ℂ :=
  {z ∈ S ∩ standardBox k | ∀ i, z ∉ c i '' interior (standardBox (m i))}

/-- **A storey is the drawing of a tangle** with boxes of any small size. -/
theorem IsStorey.eventually_exists_hasWord
    (h : IsStorey (fun i => (f i).1) v s t (((k : ℝ) + 1) / 2) (places k) x (places k) S)
    (hs : 0 < s) (ht : t < 1) (hx : PlanarAlgebraB.Valid false k (label f x) k)
    (hxd : (discs x).Nodup) (hxm : ∀ i, i ∈ discs x) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ c : ι → ℂ ≃ₜ ℂ, (∀ i z, c i z =
        v i + (((k : ℝ) + 1) / 2 : ℝ) + l * (z - centre (f i).1)) →
      ∃ T : LabelledBoxTangle L k, HasWord T (label f x) ∧ ConsistsOf T f c
        (cut k (fun i => (f i).1) c ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' S)) := by
  filter_upwards [h.eventually_isUprightBoxDrawing hs ht hxm] with l hl c hc
  obtain ⟨T, d, hT, hd⟩ := hl.exists_consistsOf hx hxm
  have h1 : ∀ i, ∀ z ∈ standardBox (f i).1, d i z = c i z := fun i z hz =>
    (hd i z hz).trans (hc i z).symm
  have h2 : ∀ i, c i '' interior (standardBox (f i).1) = d i '' interior (standardBox (f i).1) :=
    fun i => image_congr fun z hz => (h1 i z (interior_subset hz)).symm
  refine ⟨T, ⟨T, .refl T, hT.isDrawnAs hl hd hxd hxm⟩, ?_⟩
  simp only [cut, h2]
  exact hT.congr (fun i => (image_congr (h1 i)).symm) fun i j =>
    (h1 i _ (standardBoxMark_mem j)).symm

/-- Small boxes about the points `v i` lie in given neighbourhoods of these points. -/
theorem eventually_forall_mem_box [Finite ι] {U : Set ℂ} (hU : ∀ i, U ∈ 𝓝 (v i)) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ i, ∀ z ∈ standardBox (m i), v i + l * (z - centre (m i)) ∈ U := by
  refine eventually_all.2 fun i => ?_
  have h1 : ∀ᶠ l : ℝ in 𝓝 0, ∀ z ∈ standardBox (m i), v i + l * (z - centre (m i)) ∈ U := by
    refine (isCompact_convex_standardBox (m i)).1.eventually_forall_of_forall_eventually
      fun z _ => ?_
    have h2 : Tendsto (fun p : ℝ × ℂ => v i + p.1 * (p.2 - centre (m i))) (𝓝 (0, z)) (𝓝 (v i)) := by
      refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h2.eventually (hU i)
  exact nhdsWithin_le_nhds h1

/-- Standard boxes are made smaller and moved. -/
theorem exists_box (v : ℂ) {l : ℝ} (hl : 0 < l) (m : ℕ) :
    ∃ c : ℂ ≃ₜ ℂ, IsOrientedDiffeo c ∧ ∀ z, c z = v + l * (z - centre m) :=
  let ⟨c, h1, h2⟩ := exists_similarity (v - l * centre m) hl
  ⟨c, h1, fun z => by rw [h2]; ring⟩

/-- **Every list of slices is drawn in the middle of the standard box.** -/
theorem exists_isStorey_middle {w : List (PlanarAlgebraB.Slice L)}
    (hw : PlanarAlgebraB.Valid false k w k) :
    ∃ (n : ℕ) (f : Fin n → Sigma L) (x : List (Slice (Fin n))) (v : Fin n → ℂ) (S : Set ℂ),
      label f x = w ∧ (discs x).Nodup ∧ (∀ i, i ∈ discs x) ∧
      IsStorey (fun i => (f i).1) v (1 / 4) (3 / 4) (((k : ℝ) + 1) / 2 - 1 / 4) (places k) x
        (places k) S ∧ ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l ∧
        (∀ i, ∀ z ∈ standardBox (f i).1, v i + l * (z - centre (f i).1) ∈
          {z : ℂ | |z.re| < ((k : ℝ) + 1) / 2 - 1 / 4 ∧ z.im ∈ Ioo (1 / 4 : ℝ) (3 / 4)}) ∧
        ∀ c : Fin n → ℂ ≃ₜ ℂ, (∀ i z, c i z =
          v i + (((k : ℝ) + 1) / 2 : ℝ) + l * (z - centre (f i).1)) →
          ∃ T : LabelledBoxTangle L k, HasWord T w ∧ ConsistsOf T f c
            (cut k (fun i => (f i).1) c ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' S)) := by
  obtain ⟨n, f, x, rfl, hd, hm⟩ := exists_label_eq w
  have h1 : ∀ x ∈ places k, |x| < ((k : ℝ) + 1) / 2 - 1 / 4 := by
    rintro _ ⟨j, hj, rfl⟩
    have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨v, S, h, -⟩ := exists_isStorey_lines hw hd (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by linarith [k.cast_nonneg (α := ℝ)]) (finite_places k) h1 (ncard_places k) (finite_places k)
    h1 (ncard_places k) (empty_subset _) (empty_subset _) nofun
  have h2 : IsStorey (fun i => (f i).1) v (1 / 4) (3 / 4) (((k : ℝ) + 1) / 2) (places k) x
      (places k) S := { h with abs_re_lt := fun z hz => (h.abs_re_lt z hz).trans (by linarith) }
  have h3 : IsOpen {z : ℂ | |z.re| < ((k : ℝ) + 1) / 2 - 1 / 4 ∧ z.im ∈ Ioo (1 / 4 : ℝ) (3 / 4)} :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  have h4 := h2.eventually_exists_hasWord (by norm_num) (by norm_num) hw hd hm
  refine ⟨n, f, x, v, S, rfl, hd, hm, h, eventually_mem_nhdsWithin.and
    ((eventually_forall_mem_box fun i => h3.mem_nhds ?_).and h4)⟩
  obtain ⟨h5, h6, h7, -⟩ := (h.vertex hm).2 i
  exact ⟨h.abs_re_lt _ h5, h6, h7⟩

end Checks.BoxTangle

end
