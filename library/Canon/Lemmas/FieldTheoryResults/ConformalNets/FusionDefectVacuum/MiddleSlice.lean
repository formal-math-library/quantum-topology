/-
The slice of the gluing algebra of a fusion onto the junction.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.CircleSlice
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeResolution

/-!
# The slice onto the junction

On the vacuum circle of a finite net the commutant of the two gluing arcs `[-3/4, 3/4]` and
`[5/4, 11/4]` is compressed onto the junction `[3/4, 5/4]` by a resolution in the opposite arc
`[21/8, 27/8]`, faithfully on the commutant of the two short arcs at the ends of this arc.

## Main results

* `FieldTheoryResults.ConformalNets.exists_middleSlice`: the slice.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {B : Net} {V : B.CircleRep}

/-- A compressed operator commutes with what commutes with the family and with the operator. -/
theorem Compresses.commute {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {R : κ → (E →L[ℂ] E)} {g n a : E →L[ℂ] E} (h : Compresses R g n)
    (hRa : ∀ k, R k * a = a * R k) (hRa' : ∀ k, R k * star a = star a * R k)
    (hga : g * a = a * g) : a * n = n * a := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  show ⟪w, a (n v)⟫_ℂ = ⟪w, n (a v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left a, ← ContinuousLinearMap.star_eq_adjoint]
  refine (h v (star a w)).unique ((h (a v) w).congr_fun fun k => ?_)
  show ⟪R k (star a w), g (R k v)⟫_ℂ = ⟪R k w, g (R k (a v))⟫_ℂ
  rw [show R k (star a w) = star a (R k w) from DFunLike.congr_fun (hRa' k) w,
    show R k (a v) = a (R k v) from DFunLike.congr_fun (hRa k) v,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    show g (a (R k v)) = a (g (R k v)) from DFunLike.congr_fun hga (R k v)]

/-- **The slice onto the junction.** -/
theorem exists_middleSlice (hB : B.IsConformal) (hf : B.IsFinite) (hV : V.IsVacuum)
    {Jl Jr Ju Jd Ja Jb : Interval} (hl : Jl.hi - Jl.lo < 4) (hr : Jr.hi - Jr.lo < 4)
    (hu : Ju.hi - Ju.lo < 4) (hd : Jd.hi - Jd.lo < 4) (ha : Ja.hi - Ja.lo < 4)
    (hb : Jb.hi - Jb.lo < 4)
    (hl₀ : Jl.lo = -(3 / 4)) (hl₁ : Jl.hi = 3 / 4) (hr₀ : Jr.lo = 5 / 4) (hr₁ : Jr.hi = 11 / 4)
    (hu₀ : Ju.lo = 3 / 4) (hu₁ : Ju.hi = 5 / 4) (hd₀ : Jd.lo = 21 / 8) (hd₁ : Jd.hi = 27 / 8)
    (ha₀ : Ja.lo = 21 / 8) (ha₁ : Ja.hi = 11 / 4) (hb₀ : Jb.lo = 13 / 4) (hb₁ : Jb.hi = 27 / 8) :
    ∃ (κ : Type) (R : κ → (V.space →L[ℂ] V.space)), IsResolution R ∧
      (∀ k, R k ∈ V.algebra Jd hd) ∧
      (∀ g ∈ (V.twoArcs Ja Jb ha hb).commutant, (∀ k, g ∘L R k = 0) → g = 0) ∧
      ∀ y ∈ (V.twoArcs Jl Jr hl hr).commutant, ∃ n ∈ V.algebra Ju hu, Compresses R y n := by
  obtain ⟨κ, R, hR, hR1, hg⟩ := exists_circleSlice hV hB hf (p := -(5 / 8)) (q := 21 / 8)
    (r := 11 / 4) (s := 13 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain rfl : Jd = ⟨21 / 8, -(5 / 8) + 4, by norm_num⟩ :=
    Interval.ext hd₀ (by rw [hd₁]; norm_num)
  obtain rfl : Ja = ⟨21 / 8, 11 / 4, by norm_num⟩ := Interval.ext ha₀ ha₁
  obtain rfl : Jb = ⟨13 / 4, -(5 / 8) + 4, by norm_num⟩ :=
    Interval.ext hb₀ (by rw [hb₁]; norm_num)
  refine ⟨κ, R, IsResolution.of_hasSum hR1, hR, fun g hg' => (hg g hg').2, fun y hy => ?_⟩
  have hy' : y ∈ (V.twoArcs _ _ ha hb).commutant := by
    refine mem_commutant_iff.2 fun z hz => mem_commutant_iff.1 hy z (generated_le ?_ hz)
    rintro x (hx | hx)
    · exact subset_generated _ (Or.inr (Net.CircleRep.algebra_mono ha hr
        (by rw [hr₀]; norm_num) (by rw [hr₁]) hx))
    · let J₀ : Interval := ⟨-(3 / 4), -(5 / 8), by norm_num⟩
      have hJ₀ : J₀.hi - J₀.lo < 4 := by norm_num [J₀]
      rw [Net.CircleRep.algebra_translate hJ₀ hb (by norm_num [J₀]) (by norm_num [J₀])] at hx
      exact subset_generated _ (Or.inl (Net.CircleRep.algebra_mono hJ₀ hl
        (by rw [hl₀]) (by rw [hl₁]; norm_num [J₀]) hx))
  obtain ⟨n, hn, hcomp⟩ := (hg y hy').1
  refine ⟨n, ?_, hcomp⟩
  let K : Interval := ⟨5 / 4, 19 / 4, by norm_num⟩
  let K₁ : Interval := ⟨5 / 4, 27 / 8, by norm_num⟩
  have hK : K.hi - K.lo < 4 := by norm_num [K]
  have hK₁ : K₁.hi - K₁.lo < 4 := by norm_num [K₁]
  rw [← commutant_commutant (V.algebra Ju hu), hV.commutant_algebra hB hu hK hu₁.symm
    (by rw [hu₀]; norm_num [K]), Net.CircleRep.algebra_eq_generated hB K hK (m := 27 / 8)
      (by norm_num [K]) (by norm_num [K]) (by norm_num [K, Interval.initial])
      (by norm_num [K, Interval.final]),
    show V.algebra (K.initial (m := 27 / 8) (by norm_num [K])) (by norm_num [K, Interval.initial]) =
      V.algebra K₁ hK₁ from rfl,
    Net.CircleRep.algebra_eq_generated hB K₁ hK₁ (m := 21 / 8) (by norm_num [K₁])
      (by norm_num [K₁]) (by norm_num [K₁, Interval.initial]) (by norm_num [K₁, Interval.final]),
    mem_commutant_iff]
  have key : ∀ {J : Interval} (hJ : J.hi - J.lo < 4) {hJd : _}
      (_ : V.algebra ⟨21 / 8, -(5 / 8) + 4, hJd⟩ hd ≤ (V.algebra J hJ).commutant)
      (_ : V.algebra J hJ ≤ V.twoArcs Jl Jr hl hr), ∀ x ∈ V.algebra J hJ, x * n = n * x :=
    fun hJ _ hJR hJy x hx => hcomp.commute
      (fun k => (mem_commutant_iff.1 (hJR (hR k)) _ hx).symm)
      (fun k => (mem_commutant_iff.1 (hJR (hR k)) _ (star_mem hx)).symm)
      (mem_commutant_iff.1 hy x (hJy hx)).symm
  have hgen : ∀ x ∈ generated
      ((V.algebra (K₁.initial (m := 21 / 8) (by norm_num [K₁])) (by norm_num [K₁, Interval.initial]) :
          Set (V.space →L[ℂ] V.space)) ∪
        V.algebra (K₁.final (m := 21 / 8) (by norm_num [K₁])) (by norm_num [K₁, Interval.final])),
      x * n = n * x := by
    intro x hx
    refine mem_commutant_iff.1 (mem_commutant_generated_iff.2 ?_) x hx
    rintro z (hz | hz)
    · let J₀ : Interval := ⟨5 / 4, 21 / 8, by norm_num⟩
      have hJ₀ : J₀.hi - J₀.lo < 4 := by norm_num [J₀]
      have h1 := key hJ₀ (Net.CircleRep.algebra_le_commutant hJ₀ hd (by norm_num [J₀])
        (by norm_num [J₀])) (fun w hw => subset_generated _ (Or.inr
          (Net.CircleRep.algebra_mono hJ₀ hr (by rw [hr₀]) (by rw [hr₁]; norm_num [J₀]) hw)))
      exact ⟨h1 z hz, h1 _ (star_mem hz)⟩
    · have h1 : ∀ w ∈ V.algebra (K₁.final (m := 21 / 8) (by norm_num [K₁]))
          (by norm_num [K₁, Interval.final]), w * n = n * w := fun w hw =>
        (mem_commutant_iff.1 (Net.CircleRep.algebra_le_commutant _ _
          (by norm_num [K₁, Interval.final]) (by norm_num [K₁, Interval.final]) hw) n hn).symm
      exact ⟨h1 z hz, h1 _ (star_mem hz)⟩
  intro x hx
  refine mem_commutant_iff.1 (mem_commutant_generated_iff.2 ?_) x hx
  rintro z (hz | hz)
  · exact ⟨hgen z hz, hgen _ (star_mem hz)⟩
  · let Jc : Interval := ⟨-(5 / 8), 3 / 4, by norm_num⟩
    have hJc : Jc.hi - Jc.lo < 4 := by norm_num [Jc]
    rw [Net.CircleRep.algebra_translate hJc (by norm_num [K, Interval.final] :
        (K.final (m := 27 / 8) _).hi - _ < 4)
      (by norm_num [K, Jc, Interval.final]) (by norm_num [K, Jc, Interval.final])] at hz
    have h1 := key hJc (Net.CircleRep.algebra_le_commutant hJc hd (by norm_num [Jc])
      (by norm_num [Jc]))
      (fun w hw => subset_generated _ (Or.inl
          (Net.CircleRep.algebra_mono hJc hl (by rw [hl₀]; norm_num [Jc])
            (by rw [hl₁]) hw)))
    exact ⟨h1 z hz, h1 _ (star_mem hz)⟩

end FieldTheoryResults.ConformalNets

end
