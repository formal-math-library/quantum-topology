import Canon.Lemmas.DefectTQFT.Gray.Drawing.SphereFlat
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Strips
import Canon.Lemmas.DefectTQFT.Gray.Engine.Normal
import Canon.Lemmas.DefectTQFT.Gray.Rigid.LineMotion

/-!
# Rigidity of straight pictures

A homeomorphism of the square, fixed near its boundary, that keeps the strata of parallel lines
keeps each line and is isotopic to the identity through such homeomorphisms. Run through in a
collar, the isotopy moves the end of a bordism pictured by parallel surfaces: such a homeomorphism
on the bottom or on the top of the end does not change the morphism.

## Main definitions and results

* `DefectTQFT.turnFace c g`: `g` on the face `q 2 = 0` or `q 2 = 1`.
* `DefectTQFT.IsPicturedHom.turn_straight`: rigidity.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

open Classical in
/-- The homeomorphism `g` of the plane on the horizontal face on the side `c`, the identity off
this face. -/
def turnFace (c : Bool) (g : ℝ × ℝ → ℝ × ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if q 2 = if c then 1 else 0 then ![(g (q 0, q 1)).1, (g (q 0, q 1)).2, q 2] else q

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  (f : SurfaceWord A.data a b)

namespace SurfaceWord

/-- The heights of the surfaces of a word. -/
def levels : Finset ℝ := (Finset.range f.letters.length).image fun i : ℕ => spot f.letters.length i

theorem levels_subset : (levels f : Set ℝ) ⊆ Ioo 0 1 := fun c hc => by
  simp only [levels, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  have h := spot_natCast_mem_margin hi le_rfl
  have h0 : (0 : ℝ) < ((f.letters.length : ℝ) + 1)⁻¹ := by positivity
  exact ⟨h0.trans_le h.1, h.2.trans_lt (by linarith)⟩

theorem drawing_eq_placed (x : ℝ) : f.drawing x =
    stackMark A.source A.target a (placed f.letters fun i => spot f.letters.length i) x :=
  congrArg (fun l => stackMark A.source A.target a l x) (evenlySpaced_eq f.letters)

/-- A word shows the same marks at points in the same position among its surfaces. -/
theorem drawing_eq_of_compare {x x' : ℝ}
    (h : ∀ c ∈ levels f, (x < c ↔ x' < c) ∧ (c < x ↔ c < x')) : f.drawing x = f.drawing x' := by
  rw [drawing_eq_placed, drawing_eq_placed]
  refine stackMark_congr_compare a _ fun p hp => ?_
  obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
  rw [e]
  exact h _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)

/-- A word shows a bulk or, exactly at its levels, a surface. -/
theorem drawing_cases (x : ℝ) : (x ∉ levels f ∧ f.drawing x ∈ range Mark.bulk) ∨
    (x ∈ levels f ∧ f.drawing x ∈ range Mark.surface) := by
  have hh : StrictAntiOn (fun i : ℕ => spot f.letters.length i) (Iio f.letters.length) :=
    fun i _ j _ hij => spot_lt_spot _ (Nat.cast_lt.2 hij)
  rw [drawing_eq_placed]
  by_cases hx : x ∈ levels f
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    refine .inr ⟨hx, ?_⟩
    erw [stackMark_placed_level a hh (Finset.mem_range.1 hi)]
    exact ⟨_, rfl⟩
  · obtain ⟨k, hk, habove, hbelow⟩ := exists_between (l := f.letters) hh (x := x)
      fun i hi e => hx (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e⟩)
    refine .inl ⟨hx, ?_⟩
    erw [stackMark_placed_between a hk habove hbelow]
    exact ⟨_, rfl⟩

/-- Parallel surfaces form a regular picture. -/
theorem isRegularPicture_straight (S : Set (Fin 3 → ℝ)) :
    IsRegularPicture (fun q => f.drawing (q 0)) S := by
  have := isRegularPicture_stack (s := A.source) (t := A.target) a f.letters
    (h := fun i _ => spot f.letters.length i) (fun _ => continuous_const) (S := S)
    fun q _ i j _ _ e e' => Nat.cast_injective (R := ℝ)
      (spot_injective (e.trans e'.symm))
  exact this.congr fun q _ => drawing_eq_placed f (q 0)
where
  spot_injective {N : ℕ} {i j : ℝ} (e : spot N i = spot N j) : i = j :=
    le_antisymm (not_lt.1 fun h => (spot_lt_spot N h).ne e)
      (not_lt.1 fun h => (spot_lt_spot N h).ne e.symm)

/-- Parallel surfaces are flat with all small margins, and the boundary shows a sphere diagram. -/
theorem exists_margin_straight : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧
    ∀ δ, δ ≤ δ₀ → IsSphereDiagram δ fun q => f.drawing (q 0) := by
  obtain ⟨η, hη, hη', h⟩ := f.exists_margin
  refine ⟨min (η / 2) (1 / 8), lt_min (by linarith) (by norm_num), min_le_right _ _,
    fun δ hδ => isSphereDiagram_of_eqOn (G := fun _ _ => PEmpty) (glyph := fun _ _ _ _ e => e.elim)
      (fun e => e.elim) (fun q _ => ?_) (X := .nil (f := f)) (X' := .nil (f := f)) fun q _ => ?_⟩
  · exact h (2 * δ) (by linarith [hδ.trans (min_le_left _ _)]) (q 0)
  · simp only [sphereMark]
    split_ifs <;> rfl

/-- A homeomorphism of the square that is fixed on its boundary and keeps the strata keeps each
surface. -/
theorem apply_fst_eq_of_stratum_eq {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → g p = p)
    (hstr : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 →
      (f.drawing (g p).1).stratum = (f.drawing p.1).stratum)
    {c : ℝ} (hc : c ∈ levels f) (y : ℝ) : (g (c, y)).1 = c := by
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  swap
  · rw [hfix (c, y) (.inr hy)]
  have hc01 := levels_subset f hc
  let F : ℝ → ℝ := fun y => (g (c, y)).1
  have hF : Continuous F :=
    continuous_fst.comp (g.continuous.comp (continuous_const.prodMk continuous_id))
  have hsub : F '' Icc 0 y ⊆ levels f := by
    rintro _ ⟨t, ht, rfl⟩
    have h := hstr (c, t) ⟨hc01.1.le, hc01.2.le⟩ ⟨ht.1, ht.2.trans hy.2.le⟩
    rcases drawing_cases f (F t) with ⟨-, u, hu⟩ | ⟨h', -⟩
    · rcases drawing_cases f c with ⟨h', -⟩ | ⟨-, x, hx⟩
      · exact absurd hc h'
      · rw [show (g (c, t)).1 = F t from rfl, ← hu, show (c, t).1 = c from rfl, ← hx] at h
        exact absurd (congrArg Sigma.fst h) (by simp [Mark.stratum])
    · exact h'
  have h0 : c ∈ F '' Icc 0 y :=
    ⟨0, left_mem_Icc.2 hy.1.le, by simp only [F, hfix (c, 0) (.inr fun h => lt_irrefl _ h.1)]⟩
  have hmem : F y ∈ F '' Icc 0 y := ⟨y, right_mem_Icc.2 hy.1.le, rfl⟩
  have hconn : IsPreconnected (F '' Icc 0 y) := isPreconnected_Icc.image _ hF.continuousOn
  by_contra hne
  have hinf := fun {u v : ℝ} (huv : u < v) (hu : u ∈ F '' Icc 0 y) (hv : v ∈ F '' Icc 0 y) =>
    (Icc_infinite huv) ((levels f).finite_toSet.subset ((hconn.Icc_subset hu hv).trans hsub))
  rcases lt_or_gt_of_ne (show F y ≠ c from hne) with h | h
  exacts [hinf h hmem h0, hinf h h0 hmem]

end SurfaceWord

variable {M N : DefectObj D}

/-- Rigidity: in parallel surfaces a symmetry of the bottom or of the top, fixed on the edges,
does not change the morphism. -/
theorem IsPicturedHom.turn_straight {φ : M ⟶ N} {ρ : M.complex.Space → Fin 3 → ℝ}
    {σ : N.complex.Space → Fin 3 → ℝ}
    (hφ : IsPicturedHom φ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} (fun q => f.drawing (q 0)) ρ σ)
    (c : Bool) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hg : IsPiecewiseAffine g)
    (hg' : IsPiecewiseAffine g.symm)
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → g p = p)
    (hstr : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 →
      (f.drawing (g p).1).stratum = (f.drawing p.1).stratum)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    (hρ : ∀ x, δ ≤ if c then 1 - ρ x 2 else ρ x 2)
    (hσ : ∀ x, σ x ∈ cubeBoundary) :
    IsPicturedHom φ {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} (fun q => f.drawing (q 0)) ρ
      fun x => turnFace c g (σ x) := by
  obtain ⟨T, hT⟩ := exists_lineTrack f.levels (SurfaceWord.levels_subset f) g hg hg' hfix
    fun x hx => SurfaceWord.apply_fst_eq_of_stratum_eq f hfix hstr hx
  let τ : ℝ → ℝ := fun z => 1 - δ⁻¹ * (if c then 1 - z else z)
  have hτ : IsPiecewiseAffine τ := (IsPiecewiseAffine.const 1).sub (IsPiecewiseAffine.const_mul
    (by
      cases c
      · exact IsPiecewiseAffine.id
      · exact (IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.id) δ⁻¹)
  have still : ∀ q : Fin 3 → ℝ, δ ≤ (if c then 1 - q 2 else q 2) → hT.motion hτ q = q :=
    fun q hq => hT.motion_of_nonpos hτ (by
      simp only [τ, sub_nonpos]
      rwa [← div_eq_inv_mul, one_le_div h0])
  set X : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}
  have hz : ∀ q, hT.motion hτ q 2 = q 2 := fun q => by
    show motionMap T τ q 2 = q 2
    simp [motionMap]
  have inX : ∀ q, hT.motion hτ q ∈ X ↔ q ∈ X := fun q => by
    by_cases hq : q 0 ∈ Ioo (0 : ℝ) 1 ∧ q 1 ∈ Ioo (0 : ℝ) 1
    swap
    · rw [hT.motion_outside hτ (not_and_or.1 hq)]
    -- the open rectangle is carried to itself
    have hr : hT.motion hτ q 0 ∈ Ioo (0 : ℝ) 1 ∧ hT.motion hτ q 1 ∈ Ioo (0 : ℝ) 1 := by
      by_contra hn
      have h' := hT.motion_outside hτ (not_and_or.1 hn)
      rw [(hT.motion hτ).injective h'] at hn
      exact hn hq
    constructor <;> intro h i <;> fin_cases i <;>
      first
        | exact Ioo_subset_Icc_self hq.1 | exact Ioo_subset_Icc_self hq.2
        | exact Ioo_subset_Icc_self hr.1 | exact Ioo_subset_Icc_self hr.2
        | exact hz q ▸ h 2
  have hvol := (SurfaceWord.isRegularPicture_straight f X).isTame.isVolume
  have hkeep := hT.keepsMarks_motion hτ (d := f.drawing)
    (fun x x' h => SurfaceWord.drawing_eq_of_compare f h) f.levels.finite_toSet
    (fun x => (SurfaceWord.drawing_cases f x).imp (·.2) id) (X := X) (fun q hq => (inX q).2 hq) hvol
  obtain ⟨W, rfl, hW⟩ := hφ
  refine ⟨W, rfl, (hW.push hkeep ?_ hvol).congr_places (fun x => still _ (hρ x)) fun x => ?_⟩
  · exact subset_antisymm (image_subset_iff.2 fun q hq => (inX q).2 hq) fun q hq =>
      ⟨(hT.motion hτ).symm q, (inX _).1 (by rwa [Homeomorph.apply_symm_apply]),
        Homeomorph.apply_symm_apply _ _⟩
  · simp only [turnFace]
    by_cases he : σ x 2 = if c then 1 else 0
    · rw [if_pos he]
      exact hT.motion_of_one_le hτ (by cases c <;> simp [τ, he])
    · rw [if_neg he]
      obtain ⟨hmem, i, hi⟩ := hσ x
      fin_cases i
      · exact hT.motion_outside hτ (.inl (by rcases hi with h | h <;> simp at h <;> simp [h]))
      · exact hT.motion_outside hτ (.inr (by rcases hi with h | h <;> simp at h <;> simp [h]))
      · refine still _ ?_
        rcases hi with h | h <;> simp at h <;> cases c <;> simp_all

end DefectTQFT

end
