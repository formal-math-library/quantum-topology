/-
Lemmas only: functions of links in the two rings of the standard tube.
-/
import Canon.Lemmas.BareCurves.SkeinProduct
import Canon.Lemmas.BareCurves.Tube.Rings

/-!
# Functions of links in the two rings of the standard tube

## Main definitions

* `BareCurves.tubeIndex`: the number of the ring over which a point lies.

## Main results

* `BareCurves.IsSkeinValue.push`: embeddings of thickened surfaces carry functions of links back.
* `BareCurves.exists_isSkeinValue_openRing`: the product of a function of links in a ring and one of
  links over another surface.
* `BareCurves.exists_isSkeinValue_tube`: products of functions of links in the two rings.
-/

open Homfly hiding thickening
open Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An embedding of thickened surfaces carries functions of links back. -/
theorem IsSkeinValue.push {F F' : Set ℂ} {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ : Fin 1 => F) F' fun _ => E) {a : Rˣ} {z : R}
    {g : ClosedLink F' → V} (hg : IsSkeinValue (fun _ => ()) (fun _ => a) z g) :
    IsSkeinValue (fun _ => ()) (fun _ => a) z fun D : ClosedLink F => g (hE.push fun _ => D) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro D D' h
    exact congrArg (Quot.lift g hg.isotopic) (hE.mk_pushUnion_eq fun _ => Quot.sound h)
  · intro φ T T' hφ h h' h1
    obtain ⟨φ', hφ', hs, ha⟩ := hE.exists_chart 0 hφ
    exact hg.curl φ' _ _ hφ' (hs (fun _ => T) _ h) (hs (fun _ => T') _ h')
      (ha (fun _ => T) (fun _ => T') (fun j hj => (hj (Subsingleton.elim _ _)).elim) h1)
  · intro φ Tp Tm Tz hφ hp hm hz h1 h2
    obtain ⟨φ', hφ', hs, ha⟩ := hE.exists_chart 0 hφ
    exact hg.crossing φ' _ _ _ hφ' (hs (fun _ => Tp) _ hp) (hs (fun _ => Tm) _ hm)
      (hs (fun _ => Tz) _ hz)
      (ha (fun _ => Tp) (fun _ => Tm) (fun j hj => (hj (Subsingleton.elim _ _)).elim) h1)
      (ha (fun _ => Tp) (fun _ => Tz) (fun j hj => (hj (Subsingleton.elim _ _)).elim) h2)
  · intro φ T T' hφ h h' h1
    obtain ⟨φ', hφ', hs, ha⟩ := hE.exists_chart 0 hφ
    exact hg.circle φ' _ _ hφ' (hs (fun _ => T) _ h) (hs (fun _ => T') _ h')
      (ha (fun _ => T) (fun _ => T') (fun j hj => (hj (Subsingleton.elim _ _)).elim) h1)

/-- Links with the same framed points have the same value. -/
theorem IsSkeinValue.eq_of_points_eq {F : Set ℂ} {ι : Type*} {part : EuclideanSpace ℝ (Fin 3) → ι}
    {a : ι → Rˣ} {z : R} {g : ClosedLink F → V} (hg : IsSkeinValue part a z g) {D D' : ClosedLink F}
    (h : D.1.points = D'.1.points) : g D = g D' :=
  hg.isotopic _ _ (AnnulusLoop.isotopic_of_points_eq _ _ h)

/-- A function of links in the annulus is one of links in a ring. -/
theorem IsSkeinValue.openRing {r : ℝ} (hr : 0 < r) {a : Rˣ} {z : R}
    {g : ClosedLink Annulus.region → V} (hg : IsSkeinValue (fun _ => ()) (fun _ => a) z g) :
    ∃ h : ClosedLink (openRing r) → V, IsSkeinValue (fun _ => ()) (fun _ => a) z h ∧
      ∀ (D : ClosedLink Annulus.region) (L : ClosedLink (openRing r)),
        L.1.points = pushPoints (scale r) '' D.1.points → h L = g D := by
  refine ⟨_, hg.push (isEmbeddingFamily_scale_inv hr), fun D L hL => hg.eq_of_points_eq ?_⟩
  refine ((isEmbeddingFamily_scale_inv hr).points_pushUnion fun _ => L.2).trans ?_
  rw [iUnion_const, hL, image_pushPoints_scale (inv_mul_cancel₀ hr.ne')]

open Classical in
/-- The product of a function of links in a ring and one of links over another surface. -/
theorem exists_isSkeinValue_openRing {r : ℝ} (hr : 0 < r) {F : Set ℂ} (hF : IsOpen F)
    (hd : Disjoint (openRing r) F) {ι ι' : Type*} {part : EuclideanSpace ℝ (Fin 3) → ι}
    {part' : EuclideanSpace ℝ (Fin 3) → ι'} {a : Rˣ} {b : ι → Rˣ} {b' : ι' → Rˣ} {z : R}
    {g : ClosedLink Annulus.region → R} {h : ClosedLink F → V}
    (hg : IsSkeinValue (fun _ => ()) (fun _ => a) z g) (hh : IsSkeinValue part b z h)
    (h1 : ∀ p, shadow p ∈ openRing r → b' (part' p) = a)
    (h2 : ∀ p, shadow p ∈ F → b' (part' p) = b (part p)) :
    ∃ Φ : ClosedLink (openRing r ∪ F) → V, IsSkeinValue part' b' z Φ ∧
      ∀ (D : ClosedLink Annulus.region) (D' : ClosedLink F) (L : ClosedLink (openRing r ∪ F)),
        L.1.points = pushPoints (scale r) '' D.1.points ∪ D'.1.points → Φ L = g D • h D' := by
  obtain ⟨g', hg', hgg'⟩ := hg.openRing hr
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isSkeinValue_prod (isOpen_openRing r) hF hd hg' hh
  have ha : ∀ φ, IsChartIn (Homfly.thickening (openRing r ∪ F)) φ →
      Sum.elim (fun _ : Unit => a) b (if shadow (φ 0) ∈ openRing r then Sum.inl ()
        else Sum.inr (part (φ 0))) = b' (part' (φ 0)) := by
    intro φ hφ
    have h3 := interior_subset (hφ.2 (mem_image_of_mem _ Skein.zero_mem_standardBall))
    split_ifs with h4
    · exact (h1 _ h4).symm
    · exact (h2 _ (h3.resolve_left h4)).symm
  refine ⟨Φ, ⟨⟨hΦ.isotopic, fun φ T T' hφ => ha φ hφ ▸ hΦ.curl φ T T' hφ⟩, hΦ.crossing,
    fun φ T T' hφ => ha φ hφ ▸ hΦ.circle φ T T' hφ⟩, fun D D' L hL => ?_⟩
  have hE := isEmbeddingFamily_openRing hr
  have h3 : (hE.push fun _ => D).1.points = pushPoints (scale r) '' D.1.points :=
    (hE.points_pushUnion fun _ => D.2).trans (iUnion_const _)
  rw [← h3] at hL
  rw [hΦ' _ _ _ hL, hgg' D _ h3]

/-! ### The two rings -/

/-- The number of the ring. -/
def tubeIndex (p : EuclideanSpace ℝ (Fin 3)) : Fin 2 :=
  if ‖shadow p‖ < 3 / 4 then 0 else 1

/-- **Products of functions of links in the two rings** of the standard tube. -/
theorem exists_isSkeinValue_tube {a : Fin 2 → Rˣ} {z : R} {g : ClosedLink Annulus.region → R}
    {h : ClosedLink Annulus.region → V} (hg : IsSkeinValue (fun _ => ()) (fun _ => a 0) z g)
    (hh : IsSkeinValue (fun _ => ()) (fun _ => a 1) z h) : ∃ Φ : ClosedLink tubeRegion → V,
      IsSkeinValue tubeIndex a z Φ ∧
      ∀ (D : Fin 2 → ClosedLink Annulus.region) (L : ClosedLink tubeRegion),
        L.1.points = (pushUnion tubePart fun j => (D j).1).points → Φ L = g (D 0) • h (D 1) := by
  obtain ⟨h', hh', hhh'⟩ := hh.openRing one_pos
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isSkeinValue_openRing (r := 1 / 4) (by norm_num)
    (isOpen_openRing 1) (disjoint_openRing (by norm_num)) (b' := a) (part' := tubeIndex) hg hh'
    (fun p hp => by rw [tubeIndex, if_pos (by linarith [hp.2])])
    fun p hp => by rw [tubeIndex, if_neg (by linarith [hp.1])]
  have hE := isEmbeddingFamily_tubePart
  rw [tubeRegion_eq] at hE ⊢
  refine ⟨Φ, hΦ, fun D L hL => ?_⟩
  have h1 := isEmbeddingFamily_openRing one_pos
  have h2 : (h1.push fun _ => D 1).1.points = pushPoints (scale 1) '' (D 1).1.points :=
    (h1.points_pushUnion fun _ => (D 1).2).trans (iUnion_const _)
  rw [hΦ' (D 0) (h1.push fun _ => D 1) L, hhh' (D 1) _ h2]
  rw [hL, hE.points_pushUnion fun j => (D j).2, h2, tubePart_eq]
  ext q
  simp [Fin.exists_fin_two]

end BareCurves
