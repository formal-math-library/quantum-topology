import Canon.Lemmas.Bordism.Higher.GammaSegal
import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Tangle.Higher.AffineFamily

/-!
# Moving the intervals of an object of the space of bordisms

With a single interval in each direction a family of bordisms is carried to any other family of
single intervals by the increasing affine maps of the box coordinates between the intervals. So
every object of the space of bordisms has, in its path component, one with any prescribed
intervals, and finitely many objects are, up to paths, the entries of one tuple of disjoint
bordisms.

## Main results

* `HigherBord.PBordSimplex.exists_scaleBox`: the family moved to other single intervals.
* `HigherBord.PBord.exists_π₀_eq_of_intervals`: objects with prescribed intervals.
* `HigherBord.PBordGamma.exists_π₀_entry_eq_of_forall_len_eq_zero`: any objects are, up to paths,
  the entries of a tuple.
-/

open CategoryTheory Opposite Simplicial
open scoped ContDiff

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The map of `ℝ^r × ℝ^d × ℝ^(l+1)` that applies to each box coordinate the affine map with
slope `ρ i` carrying `A' i` to `A i`, all three depending on the simplex coordinates. -/
private def Ambient.scaleBox (A A' ρ : Fin d → (Fin (l + 1) → ℝ) → ℝ) (e : Ambient r d l) :
    Ambient r d l :=
  (e.1, fun i => A i e.2.2 + (e.2.1 i - A' i e.2.2) * ρ i e.2.2, e.2.2)

private theorem Ambient.contDiff_scaleBox {A A' ρ : Fin d → (Fin (l + 1) → ℝ) → ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA' : ∀ i, ContDiff ℝ ∞ (A' i))
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) :
    ContDiff ℝ ∞ (Ambient.scaleBox (r := r) A A' ρ) := by
  have hs : ContDiff ℝ ∞ fun e : Ambient r d l => e.2.2 := contDiff_snd.comp contDiff_snd
  exact contDiff_fst.prodMk ((contDiff_pi.2 fun i => ((hA i).comp hs).add
    (((contDiff_pi.1 (contDiff_fst.comp contDiff_snd) i).sub ((hA' i).comp hs)).mul
      ((hρ i).comp hs))).prodMk hs)

private theorem Ambient.exists_fderiv_scaleBox {A A' ρ : Fin d → (Fin (l + 1) → ℝ) → ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hA' : ∀ i, ContDiff ℝ ∞ (A' i))
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (x : Ambient r d l) :
    ∃ D : Fin d → (Fin (l + 1) → ℝ) →L[ℝ] ℝ, ∀ e : Ambient r d l,
      fderiv ℝ (Ambient.scaleBox A A' ρ) x e =
        (e.1, fun i => ρ i x.2.2 * e.2.1 i + D i e.2.2, e.2.2) := by
  refine ⟨fun i => fderiv ℝ (A i) x.2.2 - ρ i x.2.2 • fderiv ℝ (A' i) x.2.2 +
    (x.2.1 i - A' i x.2.2) • fderiv ℝ (ρ i) x.2.2, fun e => ?_⟩
  let π : Ambient r d l →L[ℝ] (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
  let τ : Fin d → Ambient r d l →L[ℝ] ℝ := fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
  have hd : ∀ {f : (Fin (l + 1) → ℝ) → ℝ}, ContDiff ℝ ∞ f →
      HasFDerivAt (fun z : Ambient r d l => f z.2.2) ((fderiv ℝ f x.2.2).comp π) x := fun hf =>
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_snd.comp x hasFDerivAt_snd)
  have hc : ∀ i, HasFDerivAt
      (fun z : Ambient r d l => A i z.2.2 + (z.2.1 i - A' i z.2.2) * ρ i z.2.2)
      ((fderiv ℝ (A i) x.2.2).comp π +
        ((x.2.1 i - A' i x.2.2) • (fderiv ℝ (ρ i) x.2.2).comp π +
          ρ i x.2.2 • (τ i - (fderiv ℝ (A' i) x.2.2).comp π))) x := fun i =>
    (hd (hA i)).add (((τ i).hasFDerivAt.sub (hd (hA' i))).mul (hd (hρ i)))
  have h : HasFDerivAt (Ambient.scaleBox A A' ρ)
      ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))).prod
        ((ContinuousLinearMap.pi fun i => (fderiv ℝ (A i) x.2.2).comp π +
          ((x.2.1 i - A' i x.2.2) • (fderiv ℝ (ρ i) x.2.2).comp π +
            ρ i x.2.2 • (τ i - (fderiv ℝ (A' i) x.2.2).comp π))).prod π)) x :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_pi.2 hc).prodMk (hasFDerivAt_snd.comp x hasFDerivAt_snd))
  rw [h.fderiv]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  simp [π, τ]
  ring

/-- A family with a single interval in each direction moved to other such intervals `J` by the
increasing affine maps between them; the fibres are unchanged in `ℝ^r`. -/
theorem PBordSimplex.exists_scaleBox (σ : PBordSimplex r n d k l) (hk : ∀ i, k i = 0)
    (J : ∀ i : Fin d, IntSimplex (k i) l) :
    ∃ τ : PBordSimplex r n d k l, τ.I = J ∧
      τ.M = {x | (x.1, fun i => (σ.I i).a 0 x.2.2 + (x.2.1 i - (J i).a 0 x.2.2) *
          (((σ.I i).b 0 x.2.2 - (σ.I i).a 0 x.2.2) / ((J i).b 0 x.2.2 - (J i).a 0 x.2.2)),
        x.2.2) ∈ σ.M} := by
  have hlast : ∀ i, Fin.last (k i) = 0 := fun i => Fin.ext (by simp [hk i])
  have hj : ∀ i (j : Fin (k i + 1)), j = 0 := fun i j => Fin.ext (by
    have h1 := j.isLt
    have h2 := hk i
    simp only [Fin.val_zero]
    omega)
  choose A hA hAe using fun i => (σ.I i).smooth_a 0
  choose A' hA' hA'e using fun i => (J i).smooth_a 0
  choose W hW hWe hWr using fun i =>
    ExtSimplex.IsSmooth.exists_extension_mem_range
      (((σ.I i).smooth_b 0).sub ((σ.I i).smooth_a 0))
  choose W' hW' hW'e hW'r using fun i =>
    ExtSimplex.IsSmooth.exists_extension_mem_range
      (((J i).smooth_b 0).sub ((J i).smooth_a 0))
  have hW0 : ∀ i y, 0 < W i y := fun i y => by
    obtain ⟨s, hs⟩ := hWr i y
    rw [hs]
    exact sub_pos.2 ((σ.I i).lt 0 s)
  have hW'0 : ∀ i y, 0 < W' i y := fun i y => by
    obtain ⟨s, hs⟩ := hW'r i y
    rw [hs]
    exact sub_pos.2 ((J i).lt 0 s)
  let ρ : Fin d → (Fin (l + 1) → ℝ) → ℝ := fun i y => W i y / W' i y
  have hρ0 : ∀ i y, ρ i y ≠ 0 := fun i y => (div_pos (hW0 i y) (hW'0 i y)).ne'
  have hρ : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => (hW i).div (hW' i) fun y => (hW'0 i y).ne'
  let ψ : Total r d l → Total r d l := fun x => (x.1, fun i =>
    A i x.2.2.1 + (x.2.1 i - A' i x.2.2.1) * ρ i x.2.2.1, x.2.2)
  have hψA : ∀ x, (ψ x).toAmbient = Ambient.scaleBox A A' ρ x.toAmbient := fun _ => rfl
  have hψ : ∀ x, ψ x = (x.1, fun i => (σ.I i).a 0 x.2.2 + (x.2.1 i - (J i).a 0 x.2.2) *
      (((σ.I i).b 0 x.2.2 - (σ.I i).a 0 x.2.2) / ((J i).b 0 x.2.2 - (J i).a 0 x.2.2)),
        x.2.2) := fun x => by
    simp only [ψ, ρ, hAe, hA'e, hWe, hW'e]
  have hψc : Continuous ψ := by
    have hs : Continuous fun x : Total r d l => x.2.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact continuous_fst.prodMk ((continuous_pi fun i => ((hA i).continuous.comp hs).add
      ((((continuous_apply i).comp (continuous_fst.comp continuous_snd)).sub
        ((hA' i).continuous.comp hs)).mul ((hρ i).continuous.comp hs))).prodMk
      (continuous_snd.comp continuous_snd))
  have hbox : ∀ x : Total r d l, (ψ x).2 ∈ boxFamily σ.I ↔ x.2 ∈ boxFamily J := fun x => by
    refine forall_congr' fun i => ?_
    have h := div_pos (sub_pos.2 ((σ.I i).lt 0 x.2.2)) (sub_pos.2 ((J i).lt 0 x.2.2))
    have hb : (σ.I i).a 0 x.2.2 + ((J i).b 0 x.2.2 - (J i).a 0 x.2.2) *
        (((σ.I i).b 0 x.2.2 - (σ.I i).a 0 x.2.2) / ((J i).b 0 x.2.2 - (J i).a 0 x.2.2)) =
        (σ.I i).b 0 x.2.2 := by
      rw [mul_div_cancel₀ _ (sub_pos.2 ((J i).lt 0 x.2.2)).ne']
      ring
    rw [hψ, hlast]
    show _ < _ + _ * _ ∧ _ + _ * _ < _ ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have himg : Total.toAmbient '' (ψ ⁻¹' σ.M) =
      Ambient.scaleBox A A' ρ ⁻¹' (Total.toAmbient '' σ.M) := by
    ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ψ x, hx, hψA x⟩
    · rintro ⟨y, hy, hye⟩
      have hs : y.2.2.1 = e.2.2 := congrArg (fun z : Ambient r d l => z.2.2) hye
      refine ⟨(e.1, e.2.1, y.2.2), ?_, Prod.ext rfl (Prod.ext rfl hs)⟩
      show ψ (e.1, e.2.1, y.2.2) ∈ σ.M
      have : ψ (e.1, e.2.1, y.2.2) = y := by
        refine Prod.ext (congrArg Prod.fst hye).symm (Prod.ext ?_ rfl)
        show (fun i => A i y.2.2.1 + (e.2.1 i - A' i y.2.2.1) * ρ i y.2.2.1) = y.2.1
        rw [hs]
        exact (congrArg (fun z : Ambient r d l => z.2.1) hye).symm
      rwa [this]
  have hclosed : ∀ x ∈ closure (ψ ⁻¹' σ.M), x.2 ∈ boxFamily J → x ∈ ψ ⁻¹' σ.M :=
    fun x hx hb => σ.isClosed _ (hψc.closure_preimage_subset σ.M hx) ((hbox x).2 hb)
  have hbdd : Bornology.IsBounded (Prod.fst '' (ψ ⁻¹' σ.M)) :=
    σ.isBounded.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨ψ x, hx, rfl⟩)
  refine ⟨{
    I := J
    M := ψ ⁻¹' σ.M
    subset_box := fun x hx => (hbox x).1 (σ.subset_box _ hx)
    isBounded := hbdd
    isClosed := hclosed
    proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbdd hclosed hK hKc
    submersion := fun x hx => ?_
    cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl, Set.ext fun x => by
      show ψ x ∈ σ.M ↔ _
      rw [hψ]
      rfl⟩
  · obtain ⟨D, hD⟩ := Ambient.exists_fderiv_scaleBox hA hA' hρ x.toAmbient
    rw [himg]
    refine IsSubmersiveOnAt.preimage_contDiff (Ambient.contDiff_scaleBox hA hA' hρ) rfl
      (σ.submersion _ hx) (fun K _ y => ⟨(y.1, fun i =>
        (y.2.1 i - D i y.2.2) / ρ i x.2.2.1, y.2.2), 0, K.zero_mem, ?_⟩) (fun K hK w hw => ?_)
      fun e he => by rw [hD] at he; exact he
    · rw [hD, add_zero]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      show y.2.1 i = ρ i x.2.2.1 * ((y.2.1 i - D i y.2.2) / ρ i x.2.2.1) + D i y.2.2
      field_simp [hρ0 i x.2.2.1]
      ring
    · obtain ⟨e, heK, he⟩ := hK w hw
      refine ⟨(e.1, fun i => (e.2.1 i - D i e.2.2) / ρ i x.2.2.1, e.2.2), ?_, he⟩
      rw [hD]
      convert heK using 1
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      show ρ i x.2.2.1 * ((e.2.1 i - D i e.2.2) / ρ i x.2.2.1) + D i e.2.2 = e.2.1 i
      field_simp [hρ0 i x.2.2.1]
      ring
  · obtain ⟨D, hD⟩ := Ambient.exists_fderiv_scaleBox hA hA' hρ x.toAmbient
    have hcut : (σ.I i).a j (ψ x).2.2 ≤ (ψ x).2.1 i ∧ (ψ x).2.1 i ≤ (σ.I i).b j (ψ x).2.2 := by
      have hb := σ.subset_box _ hx i
      rw [hlast] at hb
      rw [hj i j]
      exact ⟨hb.1.le, hb.2.le⟩
    rw [himg]
    refine IsSubmersiveOnAt.preimage_contDiff (Ambient.contDiff_scaleBox hA hA' hρ) rfl
      (σ.cut_submersive i j _ hx hcut.1 hcut.2) (fun K _ y => ⟨(y.1, fun i =>
        (y.2.1 i - D i y.2.2) / ρ i x.2.2.1, y.2.2), 0, K.zero_mem, ?_⟩) (fun K hK w hw => ?_)
      fun e he => by rw [hD] at he; exact ⟨trivial, he.2⟩
    · rw [hD, add_zero]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      show y.2.1 i = ρ i x.2.2.1 * ((y.2.1 i - D i y.2.2) / ρ i x.2.2.1) + D i y.2.2
      field_simp [hρ0 i x.2.2.1]
      ring
    · obtain ⟨e, heK, he⟩ := hK (fun q => ρ q.1 x.2.2.1 * w.1 q + D q.1 w.2, w.2)
        ⟨Submodule.mem_top, hw.2⟩
      have he2 : e.2.2 = w.2 := congrArg Prod.snd he
      refine ⟨(e.1, fun i => (e.2.1 i - D i e.2.2) / ρ i x.2.2.1, e.2.2), ?_,
        Prod.ext (funext fun q => ?_) he2⟩
      · rw [hD]
        convert heK using 1
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
        show ρ i x.2.2.1 * ((e.2.1 i - D i e.2.2) / ρ i x.2.2.1) + D i e.2.2 = e.2.1 i
        field_simp [hρ0 i x.2.2.1]
        ring
      · have he1 : e.2.1 q.1 = ρ q.1 x.2.2.1 * w.1 q + D q.1 w.2 :=
          congrFun (congrArg Prod.fst he) q
        show (e.2.1 q.1 - D q.1 e.2.2) / ρ q.1 x.2.2.1 = w.1 q
        rw [he1, he2, add_sub_cancel_right, mul_div_cancel_left₀ _ (hρ0 _ _)]

namespace PBord

/-- In a level with a single interval in each direction, the path component of every bordism
contains one with any prescribed intervals. -/
theorem exists_π₀_eq_of_intervals {K : (Fin d → SimplexCategory)ᵒᵖ}
    (hK : ∀ i, (K.unop i).len = 0) (q : ((PBord n d).obj K) _⦋0⦌)
    (J : ∀ i : Fin d, IntSimplex (K.unop i).len 0) :
    ∃ q' : ((PBord n d).obj K) _⦋0⦌, intervals q' = J ∧ SSet.π₀.mk q' = SSet.π₀.mk q := by
  obtain ⟨r, σ, hI, hM⟩ := q.2
  let w : Fin 2 → ℝ := fun j => ((j : ℕ) : ℝ)
  obtain ⟨τ, hτI, hτM⟩ := (σ.spatial fun _ : Fin 2 => 0).exists_scaleBox hK fun i =>
    IntSimplex.conv w ((σ.I i).spatial fun _ => 0) ((J i).spatial fun _ => 0)
  let e : ((PBord n d).obj K) _⦋1⦌ := ⟨(τ.I, Total.toInf '' τ.M), r, τ, rfl, rfl⟩
  have hid : ∀ f : Fin 1 → Fin 1, f = id := fun f => funext fun x => Subsingleton.elim _ _
  have h0 : ((PBord n d).obj K).δ 1 e = q := by
    refine PBord.ext ?_ ?_
    · funext i
      show (τ.I i).spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom = q.1.1 i
      rw [hτI, ← hI, IntSimplex.conv_spatial,
        IntSimplex.conv_eq_left (fun j => by
          fin_cases j; simp [w, SimplexCategory.δ, Fin.succAbove])]
      rw [← IntSimplex.spatial_comp, hid (_ ∘ _), IntSimplex.spatial_id]
    · show TotalInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom ⁻¹' (Total.toInf '' τ.M) = q.1.2
      rw [← Total.toInf_image_preimage_map, ← hM, hτM]
      congr 1
      ext x
      show _ ∈ Total.map _ ⁻¹' σ.M ↔ x ∈ σ.M
      have hs : ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1))
          (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom x.2.2) = x.2.2 := by
        rw [← ExtSimplex.map_comp, hid (_ ∘ _), ExtSimplex.map_id]
      have ha : ExtSimplex.affine w
          (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom x.2.2) = 0 := by
        rw [ExtSimplex.affine_map, show w ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom = fun _ => 0
          from funext fun j => by fin_cases j; simp [w, SimplexCategory.δ, Fin.succAbove],
          ExtSimplex.affine_zero]
      simp only [Set.mem_preimage, Total.map, IntSimplex.conv, IntSimplex.spatial_a,
        IntSimplex.spatial_b, PBordSimplex.spatial, ha, hs, Real.smoothTransition.zero, sub_zero,
        one_mul, zero_mul, add_zero]
      refine iff_of_eq (congrArg (· ∈ σ.M) (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)))
      show _ + _ * ((_ : ℝ) / _) = x.2.1 i
      rw [div_self (sub_pos.2 ((σ.I i).lt 0 x.2.2)).ne', mul_one, add_sub_cancel]
  refine ⟨((PBord n d).obj K).δ 0 e, funext fun i => ?_,
    (SSet.π₀.sound (SSet.Edge.mk e h0 rfl)).symm⟩
  show (τ.I i).spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom = J i
  rw [hτI, IntSimplex.conv_spatial,
    IntSimplex.conv_eq_right (fun j => by fin_cases j; simp [w, SimplexCategory.δ, Fin.succAbove])]
  rw [← IntSimplex.spatial_comp, hid (_ ∘ _), IntSimplex.spatial_id]

end PBord

/-- With a single interval in each direction, as for the objects, any bordisms are, up to paths,
the entries of one tuple of disjoint bordisms. -/
theorem PBordGamma.exists_π₀_entry_eq_of_forall_len_eq_zero {K : (Fin d → SimplexCategory)ᵒᵖ}
    (hK : ∀ i, (K.unop i).len = 0) (q : Fin m → ((PBord n d).obj K) _⦋0⦌) :
    ∃ x : (((PBordGamma n d).obj m).obj K) _⦋0⦌,
      ∀ β, SSet.π₀.mk ((PBordGamma.entry β K).app (op ⦋0⦌) x) = SSet.π₀.mk (q β) := by
  choose q' hq' hqq' using fun β => PBord.exists_π₀_eq_of_intervals hK (q β)
    fun i => IntSimplex.const (K.unop i).len 0 0 1 zero_lt_one
  obtain ⟨x, hx⟩ := PBordGamma.exists_π₀_entry_eq K _ q' hq'
  exact ⟨x, fun β => (hx β).trans (hqq' β)⟩

end HigherBord
