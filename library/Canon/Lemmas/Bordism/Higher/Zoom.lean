import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.Reparametrize

/-!
# Zooming in on a slice of a family of bordisms

A family of bordisms with a single interval in the last direction is submersive onto that
direction.  The map that brings the last coordinate of a point by the proportion `t s` nearer to a
value `c` is transverse to it, and the preimage is a family of bordisms again: at `t = 0` the
family itself, at `t = 1` the product of its slice at `c` with an open interval.

## Main definitions

* `HigherBord.Total.zoom t c i`: the map that brings the coordinate in the direction `i` nearer to
  `c`.
* `HigherBord.PBordSimplex.zoom`: the family that zooms in on a slice.
-/

open scoped ContDiff

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The unit vector in the direction `i` of the box. -/
def Ambient.boxVector (r l : ℕ) {d : ℕ} (i : Fin d) : Ambient r d l := (0, Pi.single i 1, 0)

section Maps

variable (t : (Fin (l + 1) → ℝ) → ℝ) (c : ℝ) (i : Fin d)

/-- The map that brings the coordinate in the direction `i` by the proportion `t s` nearer to `c`,
on the ambient space. -/
def Ambient.zoom (e : Ambient r d l) : Ambient r d l :=
  e + (t e.2.2 * (c - e.2.1 i)) • Ambient.boxVector r l i

/-- The map that brings the coordinate in the direction `i` by the proportion `t s` nearer to
`c`. -/
def Total.zoom (x : Total r d l) : Total r d l :=
  (x.1, x.2.1 + (t x.2.2.1 * (c - x.2.1 i)) • Pi.single i 1, x.2.2)

theorem Total.toAmbient_zoom (x : Total r d l) :
    (x.zoom t c i).toAmbient = Ambient.zoom t c i x.toAmbient := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp [Total.zoom, Total.toAmbient, Ambient.zoom, Ambient.boxVector]
  · simp [Total.zoom, Total.toAmbient, Ambient.zoom, Ambient.boxVector]

theorem Total.zoom_snd_fst_self (x : Total r d l) :
    (x.zoom t c i).2.1 i = x.2.1 i + t x.2.2.1 * (c - x.2.1 i) := by
  simp [Total.zoom]

theorem Total.zoom_snd_fst_of_ne (x : Total r d l) {j : Fin d} (hj : j ≠ i) :
    (x.zoom t c i).2.1 j = x.2.1 j := by
  simp [Total.zoom, Pi.single_eq_of_ne hj]

/-- The preimage under the map on the ambient space. -/
theorem Ambient.zoom_preimage_image (M : Set (Total r d l)) :
    Ambient.zoom t c i ⁻¹' (Total.toAmbient '' M) =
      Total.toAmbient '' (Total.zoom t c i ⁻¹' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, hxe⟩
    have h2 : x.2.2.1 = e.2.2 := by
      have := congrArg (fun e => e.2.2) hxe
      simpa [Total.toAmbient, Ambient.zoom, Ambient.boxVector] using this
    let z : Total r d l := (e.1, e.2.1, ⟨e.2.2, h2 ▸ x.2.2.2⟩)
    have hz : z.zoom t c i = x :=
      Total.toAmbient_injective ((Total.toAmbient_zoom ..).trans hxe.symm)
    exact ⟨z, Set.mem_preimage.2 (hz.symm ▸ hx), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, Total.toAmbient_zoom ..⟩

variable {t}

theorem Total.continuous_zoom (ht : Continuous t) : Continuous (Total.zoom (r := r) t c i) := by
  unfold Total.zoom
  fun_prop

theorem Ambient.contDiff_zoom (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (Ambient.zoom (r := r) t c i) := by
  have h1 : ContDiff ℝ ∞ fun e : Ambient r d l => e.2.1 i :=
    (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
  exact contDiff_id.add (((ht.comp (contDiff_snd.comp contDiff_snd)).mul
    (contDiff_const.sub h1)).smul contDiff_const)

/-- The derivative of the map that brings the coordinate in the direction `i` nearer to `c`. -/
theorem Ambient.fderiv_zoom (ht : ContDiff ℝ ∞ t) (e e' : Ambient r d l) :
    fderiv ℝ (Ambient.zoom t c i) e e' =
      e' + (fderiv ℝ t e.2.2 e'.2.2 * (c - e.2.1 i) - t e.2.2 * e'.2.1 i) •
        Ambient.boxVector r l i := by
  let S : Ambient r d l →L[ℝ] (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let B : Ambient r d l →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have h1 : HasFDerivAt (fun e : Ambient r d l => e.2.1 i) B e := B.hasFDerivAt
  have h2 : HasFDerivAt (fun e : Ambient r d l => t e.2.2) ((fderiv ℝ t e.2.2).comp S) e :=
    (ht.differentiable (by simp) _).hasFDerivAt.comp e S.hasFDerivAt
  have h3 := (hasFDerivAt_id e).add
    ((h2.mul (h1.const_sub c)).smul_const (Ambient.boxVector r l i))
  rw [show Ambient.zoom t c i = fun e : Ambient r d l =>
    id e + (t e.2.2 * (c - e.2.1 i)) • Ambient.boxVector r l i from rfl]
  have key : t e.2.2 * (-e'.2.1 i) + (c - e.2.1 i) * fderiv ℝ t e.2.2 e'.2.2 =
      fderiv ℝ t e.2.2 e'.2.2 * (c - e.2.1 i) - t e.2.2 * e'.2.1 i := by ring
  exact (congrArg (fun L => L e') h3.fderiv).trans
    (congrArg (fun a : ℝ => e' + a • Ambient.boxVector r l i) key)

end Maps

/-- The map that brings the coordinate in the direction `i` nearer to a value is transverse to every
subspace that contains a vector with entry `1` there and without a part along the simplex. -/
theorem Ambient.exists_eq_fderiv_zoom_add {t : (Fin (l + 1) → ℝ) → ℝ} (ht : ContDiff ℝ ∞ t) (c : ℝ)
    {i : Fin d} {K : Submodule ℝ (Ambient r d l)} {ξ : Ambient r d l} (hξ : ξ ∈ K)
    (hξ1 : ξ.2.1 i = 1) (hξ2 : ξ.2.2 = 0) (e y : Ambient r d l) :
    ∃ e', ∃ v ∈ K, y = fderiv ℝ (Ambient.zoom t c i) e e' + v := by
  set u := Ambient.boxVector r l i
  have hu1 : u.2.1 i = 1 := Pi.single_eq_same ..
  have hu2 : u.2.2 = 0 := rfl
  set θ := fderiv ℝ t e.2.2 y.2.2 * (c - e.2.1 i)
  refine ⟨(y - y.2.1 i • u) - (y.2.1 i - θ) • (ξ - u), (y.2.1 i - θ) • ξ, K.smul_mem _ hξ, ?_⟩
  rw [Ambient.fderiv_zoom c i ht]
  have h1 : ((y - y.2.1 i • u) - (y.2.1 i - θ) • (ξ - u)).2.1 i = 0 := by
    simp [hξ1, hu1]
  have h2 : ((y - y.2.1 i • u) - (y.2.1 i - θ) • (ξ - u)).2.2 = y.2.2 := by
    simp [hξ2, hu2]
  rw [h1, h2, mul_zero, sub_zero]
  module

section Family

variable {t : (Fin (l + 1) → ℝ) → ℝ} {c : ℝ} {i : Fin d}

/-- A subspace that maps onto the directions of the box from `i'` on, with the simplex, contains a
vector with entry `1` in the last direction and without a part along the simplex. -/
private theorem exists_vector (hi : ∀ j, j ≤ i) {i' : Fin d} {K : Submodule ℝ (Ambient r d l)}
    (hK : ∀ w ∈ Submodule.prod (⊤ : Submodule ℝ ({j : Fin d // i' ≤ j} → ℝ)) (simplexDirection l),
      ∃ e ∈ K, cutProj r d l i' e = w) :
    ∃ ξ ∈ K, ξ.2.1 i = 1 ∧ ξ.2.2 = 0 := by
  obtain ⟨ξ, hξ, h⟩ := hK (Pi.single ⟨i, hi i'⟩ 1, 0) ⟨trivial, Submodule.zero_mem _⟩
  refine ⟨ξ, hξ, ?_, congrArg Prod.snd h⟩
  exact (congrFun (congrArg Prod.fst h) ⟨i, hi i'⟩).trans (Pi.single_eq_same ..)

/-- A point of the box stays in it when its coordinate is brought nearer to a value in the box. -/
theorem Total.zoom_mem_boxFamily {I : ∀ i : Fin d, IntSimplex (k i) l} {x : Total r d l}
    (hx : x.2 ∈ boxFamily I) (ht01 : ∀ s, t s ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ s, c ∈ Set.Ioo ((I i).a 0 s) ((I i).b (Fin.last _) s)) :
    (x.zoom t c i).2 ∈ boxFamily I := fun j => by
  by_cases hj : j = i
  · subst hj
    have h := (convex_Ioo ((I j).a 0 x.2.2) ((I j).b (Fin.last _) x.2.2)) (hx j) (hc x.2.2)
      (a := 1 - t x.2.2.1) (b := t x.2.2.1) (sub_nonneg.2 (ht01 _).2) (ht01 _).1 (by ring)
    have e : (x.zoom t c j).2.1 j = (1 - t x.2.2.1) • x.2.1 j + t x.2.2.1 • c := by
      rw [Total.zoom_snd_fst_self, smul_eq_mul, smul_eq_mul]
      ring
    rw [← e] at h
    exact h
  · rw [Total.zoom_snd_fst_of_ne _ _ _ _ hj]
    exact hx j

/-- A family of bordisms with a single interval in the last direction stays submersive over its
intervals when the last coordinate is brought nearer to a value. -/
private theorem isSubmersiveOnAt_zoom (σ : PBordSimplex r n d k l) (hi : ∀ j, j ≤ i) (hk : k i = 0)
    (ht : ContDiff ℝ ∞ t) (i' : Fin d) (j : Fin (k i' + 1)) (x : Total r d l)
    (hx : x ∈ Total.zoom t c i ⁻¹' σ.M ∩ Prod.snd ⁻¹' boxFamily σ.I)
    (h1 : (σ.I i').a j x.2.2 ≤ x.2.1 i') (h2 : x.2.1 i' ≤ (σ.I i').b j x.2.2) :
    IsSubmersiveOnAt (n + l)
      (Total.toAmbient '' (Total.zoom t c i ⁻¹' σ.M ∩ Prod.snd ⁻¹' boxFamily σ.I))
      (cutProj r d l i') (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r σ.I
  rw [Total.image_inter_box _ _ hW]
  refine IsSubmersiveOnAt.inter_open ?_ hWo ((hW x).2 hx.2)
  rw [← Ambient.zoom_preimage_image]
  have h3 : (σ.I i').a j x.2.2 ≤ (x.zoom t c i).2.1 i' ∧
      (x.zoom t c i).2.1 i' ≤ (σ.I i').b j x.2.2 := by
    by_cases hii : i' = i
    · subst hii
      have hb := σ.subset_box _ hx.1 i'
      have hj : j = 0 ∧ Fin.last (k i') = 0 :=
        ⟨Fin.ext (Nat.lt_one_iff.1 (j.2.trans_eq (congrArg (· + 1) hk))), Fin.ext (by simp [hk])⟩
      rw [hj.2] at hb
      rw [hj.1]
      exact ⟨hb.1.le, hb.2.le⟩
    · rw [Total.zoom_snd_fst_of_ne _ _ _ _ hii]
      exact ⟨h1, h2⟩
  have h := σ.cut_submersive i' j _ hx.1 h3.1 h3.2
  rw [Total.toAmbient_zoom] at h
  refine h.preimage_contDiff (Ambient.contDiff_zoom c i ht) rfl (fun K hK y => ?_)
    (fun K hK w hw => ?_) fun e he => ?_
  · obtain ⟨ξ, hξ, hξ1, hξ2⟩ := exists_vector hi hK
    exact Ambient.exists_eq_fderiv_zoom_add ht c hξ hξ1 hξ2 _ y
  · set u := Ambient.boxVector r l i
    set θ := fderiv ℝ t x.toAmbient.2.2 w.2 * (c - x.toAmbient.2.1 i) -
      t x.toAmbient.2.2 * w.1 ⟨i, hi i'⟩
    obtain ⟨e, he, hew⟩ := hK (w.1 + θ • Pi.single ⟨i, hi i'⟩ 1, w.2) ⟨trivial, hw.2⟩
    have he2 : e.2.2 = w.2 := congrArg Prod.snd hew
    have he1 : ∀ j : {j : Fin d // i' ≤ j}, e.2.1 j = w.1 j + θ * (Pi.single i 1 : Fin d → ℝ) j :=
      fun j => (congrFun (congrArg Prod.fst hew) j).trans (by
        by_cases hj : j.1 = i
        · obtain rfl : j = ⟨i, hi i'⟩ := Subtype.ext hj
          simp
        · have hj' : j ≠ ⟨i, hi i'⟩ := fun h => hj (congrArg Subtype.val h)
          simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj'])
    have h4 : ∀ j : {j : Fin d // i' ≤ j}, (e - θ • u).2.1 j = w.1 j := fun j => by
      refine (congrArg (· - θ * (Pi.single i 1 : Fin d → ℝ) j) (he1 j)).trans ?_
      ring
    have h5 : (e - θ • u).2.2 = w.2 := by
      rw [← he2]
      exact (congrArg (e.2.2 - ·) (smul_zero θ)).trans (sub_zero _)
    refine ⟨e - θ • u, ?_, Prod.ext (funext h4) h5⟩
    rw [Ambient.fderiv_zoom c i ht, h5, h4 ⟨i, hi i'⟩, sub_add_cancel]
    exact he
  · rw [Ambient.fderiv_zoom c i ht] at he
    refine ⟨trivial, ?_⟩
    have h6 := he.2
    change e.2.2 + _ • (0 : Fin (l + 1) → ℝ) ∈ simplexDirection l at h6
    rwa [smul_zero, add_zero] at h6

/-- The image in `ℝ^r` stays bounded when the last coordinate is brought nearer to a value. -/
private theorem isBounded_zoom (σ : PBordSimplex r n d k l) : Bornology.IsBounded
    (Prod.fst '' (Total.zoom t c i ⁻¹' σ.M ∩ Prod.snd ⁻¹' boxFamily σ.I)) :=
  σ.isBounded.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx.1, rfl⟩)

/-- A family of bordisms stays closed in the boxes when the last coordinate is brought nearer to a
value. -/
private theorem mem_zoom_of_mem_closure (σ : PBordSimplex r n d k l) (ht : Continuous t)
    (ht01 : ∀ s, t s ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ s, c ∈ Set.Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s)) (x : Total r d l)
    (hx : x ∈ closure (Total.zoom t c i ⁻¹' σ.M ∩ Prod.snd ⁻¹' boxFamily σ.I))
    (hbox : x.2 ∈ boxFamily σ.I) :
    x ∈ Total.zoom t c i ⁻¹' σ.M ∩ Prod.snd ⁻¹' boxFamily σ.I :=
  ⟨σ.isClosed _ ((Total.continuous_zoom c i ht).closure_preimage_subset _
    (closure_mono Set.inter_subset_left hx)) (Total.zoom_mem_boxFamily hbox ht01 hc), hbox⟩

/-- **Zooming in** on the slice of a family of bordisms with a single interval in the last direction
`i`: the family of the points that lie in it when their last coordinate is brought by the
proportion `t s` nearer to `c`. -/
def PBordSimplex.zoom (σ : PBordSimplex r n d k l) (hi : ∀ j, j ≤ i) (hk : k i = 0)
    (ht : ContDiff ℝ ∞ t) (ht01 : ∀ s, t s ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ s, c ∈ Set.Ioo ((σ.I i).a 0 s) ((σ.I i).b (Fin.last _) s)) :
    PBordSimplex r n d k l where
  I := σ.I
  M := Total.zoom t c i ⁻¹' σ.M ∩ Prod.snd ⁻¹' boxFamily σ.I
  subset_box x hx := hx.2
  isBounded := isBounded_zoom σ
  isClosed := mem_zoom_of_mem_closure σ ht.continuous ht01 hc
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded (isBounded_zoom σ)
    (mem_zoom_of_mem_closure σ ht.continuous ht01 hc) hK hKc
  submersion x hx := by
    have hb := hx.2 i
    have h : Fin.last (k i) = 0 := Fin.ext (by simp [hk])
    rw [h] at hb
    exact (isSubmersiveOnAt_zoom σ hi hk ht i 0 x hx hb.1.le hb.2.le).mono
      (LinearMap.snd ℝ _ _) (fun w hw => ⟨(0, w), ⟨trivial, hw⟩, rfl⟩) fun w hw => hw.2
  cut_submersive := isSubmersiveOnAt_zoom σ hi hk ht

end Family

end HigherBord
