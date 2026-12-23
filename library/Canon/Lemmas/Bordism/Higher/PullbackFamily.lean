import Canon.Lemmas.Bordism.Higher.SlabTrack

/-!
# Pullbacks of families of bordisms

A family of bordisms cut along one direction is submersed onto heights and the simplex over its
cutting intervals. It can therefore be pulled back along smooth maps of heights and points of
simplices.

## Main definitions

* `HigherBord.pullMap`: the map of ambient spaces along which a family is pulled back.

## Main results

* `HigherBord.isSubmersiveOnAt_pullMap`: a family is transverse to the map of ambient spaces.
* `HigherBord.PBordSimplex.exists_pullback`: the pullback of a family is a family.
-/

open Set Function
open scoped ContDiff

namespace HigherBord

variable {r k l m : ℕ} {K K' : Fin 1 → ℕ}

/-- The map of ambient spaces that a map of heights and points of simplices gives. It preserves the
sum of the coordinates of the simplex. -/
def pullMap (r : ℕ) (h : ℝ × (Fin (m + 1) → ℝ) → ℝ) (q : ℝ × (Fin (m + 1) → ℝ) → ExtSimplex l)
    (e : Ambient r 1 m) : Ambient r 1 l :=
  (e.1, fun _ => h (e.2.1 0, e.2.2),
    (q (e.2.1 0, e.2.2)).1 + (∑ i, e.2.2 i - 1) • (Pi.single 0 1 : Fin (l + 1) → ℝ))

variable {h : ℝ × (Fin (m + 1) → ℝ) → ℝ} {q : ℝ × (Fin (m + 1) → ℝ) → ExtSimplex l}

/-- The map of ambient spaces is smooth. -/
theorem contDiff_pullMap (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun y => (q y).1) :
    ContDiff ℝ ∞ (pullMap r h q) := by
  have hc : ContDiff ℝ ∞ fun e : Ambient r 1 m => (e.2.1 0, e.2.2) := by fun_prop
  refine contDiff_fst.prodMk ((contDiff_pi.2 fun _ => hh.comp hc).prodMk ((hq.comp hc).add ?_))
  fun_prop

/-- The derivative of the map of ambient spaces. -/
theorem fderiv_pullMap (hh : ContDiff ℝ ∞ h) (hq : ContDiff ℝ ∞ fun y => (q y).1)
    (e e' : Ambient r 1 m) : fderiv ℝ (pullMap r h q) e e' =
      (e'.1, fun _ => fderiv ℝ h (e.2.1 0, e.2.2) (e'.2.1 0, e'.2.2),
        fderiv ℝ (fun y => (q y).1) (e.2.1 0, e.2.2) (e'.2.1 0, e'.2.2) +
          (∑ i, e'.2.2 i) • (Pi.single 0 1 : Fin (l + 1) → ℝ)) := by
  let C : Ambient r 1 m →L[ℝ] ℝ × (Fin (m + 1) → ℝ) :=
    ((ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
      (ContinuousLinearMap.snd ℝ _ _))).prod ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp
        (ContinuousLinearMap.snd ℝ _ _))
  let S : Ambient r 1 m →L[ℝ] ℝ := (∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hS : ∀ e, S e = ∑ i, e.2.2 i := fun e => by simp [S]
  have h1 : HasFDerivAt (fun e => h (C e)) _ e :=
    ((hh.differentiable (by simp)) (C e)).hasFDerivAt.comp e C.hasFDerivAt
  have h2 : HasFDerivAt (fun e => (q (C e)).1) _ e := HasFDerivAt.comp (g := fun y => (q y).1) e
    ((hq.differentiable (by simp)) (C e)).hasFDerivAt C.hasFDerivAt
  have h3 : HasFDerivAt (pullMap r h q) _ e := hasFDerivAt_fst.prodMk
    ((hasFDerivAt_pi.2 fun _ : Fin 1 => h1).prodMk (h2.add
      (((S.hasFDerivAt.sub_const 1).smul_const
        (Pi.single 0 1 : Fin (l + 1) → ℝ)).congr_of_eventuallyEq
          (.of_forall fun e => by simp only [hS]))))
  rw [h3.fderiv, ← hS]
  rfl

/-- The preimage of a family under the map of ambient spaces. -/
theorem pullMap_preimage_image (M : Set (Total r 1 l)) :
    pullMap r h q ⁻¹' (Total.toAmbient '' M) = Total.toAmbient '' {x : Total r 1 m |
      (x.1, (fun _ => h (x.2.1 0, x.2.2.1)), q (x.2.1 0, x.2.2.1)) ∈ M} := by
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨x, hx, hxe⟩
    have h1 : x.2.2.1 = (q (e.2.1 0, e.2.2)).1 +
        (∑ i, e.2.2 i - 1) • (Pi.single 0 1 : Fin (l + 1) → ℝ) :=
      congrArg (fun y : Ambient r 1 l => y.2.2) hxe
    have h0 : ∑ i, e.2.2 i = 1 := by
      have h2 := x.2.2.2
      rw [h1] at h2
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum, (q (e.2.1 0, e.2.2)).2, sub_eq_zero] using h2
    rw [h0, sub_self, zero_smul, add_zero] at h1
    have h2 : x = (e.1, (fun _ => h (e.2.1 0, e.2.2)), q (e.2.1 0, e.2.2)) :=
      Prod.ext (congrArg (fun y : Ambient r 1 l => y.1) hxe)
        (Prod.ext (congrArg (fun y : Ambient r 1 l => y.2.1) hxe) (Subtype.ext h1))
    rw [h2] at hx
    exact ⟨(e.1, e.2.1, ⟨e.2.2, h0⟩), hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, hx, Prod.ext rfl (Prod.ext rfl ?_)⟩
    show (q (x.2.1 0, x.2.2.1)).1 = (q (x.2.1 0, x.2.2.1)).1 + (∑ i, x.2.2.1 i - 1) • _
    rw [x.2.2.2, sub_self, zero_smul, add_zero]

/-- **Submersions are pulled back.** Where a family submerses onto heights and the simplex, so does
its preimage. -/
theorem isSubmersiveOnAt_pullMap {M : Set (Ambient r 1 l)} (hh : ContDiff ℝ ∞ h)
    (hq : ContDiff ℝ ∞ fun y => (q y).1) {e : Ambient r 1 m}
    (he : IsSubmersiveOnAt (1 + k + l) M (cutProj r 1 l 0) (Submodule.prod ⊤ (simplexDirection l))
      (pullMap r h q e)) {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : Ambient r 1 m →ₗ[ℝ] G} {T : Submodule ℝ G}
    (hT : ∀ w ∈ T, ∃ u : Ambient r 1 m, ∑ i, u.2.2 i = 0 ∧ ∀ v, p (v, u.2) = w)
    (hT' : ∀ u : Ambient r 1 m, ∑ i, u.2.2 i = 0 → p u ∈ T) :
    IsSubmersiveOnAt (1 + k + m) (pullMap r h q ⁻¹' M) p T e := by
  have hsum : ∀ y v, ∑ i, fderiv ℝ (fun y => (q y).1) y v i = 0 := fun y v =>
    (mem_simplexDirection _).1 (fderiv_mem_simplexDirection hq y v)
  have hD : ∀ u, ∑ i, (fderiv ℝ (pullMap r h q) e u).2.2 i = ∑ i, u.2.2 i := fun u => by
    rw [fderiv_pullMap hh hq]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  have hD' : ∀ u, (fderiv ℝ (pullMap r h q) e u).1 = u.1 := fun u => by rw [fderiv_pullMap hh hq]
  have hD2 : ∀ u v, (fderiv ℝ (pullMap r h q) e (v, u.2)).2 =
      (fderiv ℝ (pullMap r h q) e u).2 := fun u v => by
    rw [fderiv_pullMap hh hq, fderiv_pullMap hh hq]
  have hcut : ∀ u v : Ambient r 1 l, cutProj r 1 l 0 u = cutProj r 1 l 0 v → u.2 = v.2 :=
    fun u v huv => by
      have h1 := congrArg Prod.fst huv
      have h2 := congrArg Prod.snd huv
      exact Prod.ext (funext fun i => congrFun h1 ⟨i, Fin.zero_le i⟩) h2
  refine he.preimage_contDiff (contDiff_pullMap hh hq) ?_ ?_ ?_ fun u hu => hT' u ?_
  · rw [finrank_ambient, finrank_ambient]
    omega
  · intro K hK y
    let u : Ambient r 1 m := (0, 0, Pi.single 0 (∑ i, y.2.2 i))
    obtain ⟨v, hv, hvy⟩ := hK (cutProj r 1 l 0 (y - fderiv ℝ (pullMap r h q) e u))
      ⟨trivial, (mem_simplexDirection _).2 (by
        show ∑ i, (y.2.2 - (fderiv ℝ (pullMap r h q) e u).2.2) i = 0
        simp only [Pi.sub_apply, Finset.sum_sub_distrib]
        rw [hD]
        simp [u])⟩
    refine ⟨(y.1 - v.1, u.2), v, hv, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_add, hD', sub_add_cancel]
    · rw [Prod.snd_add, hD2, hcut _ _ hvy, Prod.snd_sub, add_sub_cancel]
  · intro K hK w hw
    obtain ⟨u, hu, huw⟩ := hT w hw
    obtain ⟨v, hv, hvu⟩ := hK (cutProj r 1 l 0 (fderiv ℝ (pullMap r h q) e u))
      ⟨trivial, (mem_simplexDirection _).2 ((hD u).trans hu)⟩
    refine ⟨(v.1, u.2), ?_, huw _⟩
    rwa [show fderiv ℝ (pullMap r h q) e (v.1, u.2) = v from
      Prod.ext (hD' _) ((hD2 u _).trans (hcut _ _ hvu).symm)]
  · exact (hD u).symm.trans ((mem_simplexDirection _).1 hu.2)

/-- **Pullbacks of families.** A family is pulled back along a smooth map that sends the box of the
intervals `J` to cut heights. -/
theorem PBordSimplex.exists_pullback (σ : PBordSimplex r (1 + k) 1 K l)
    (J : ∀ i : Fin 1, IntSimplex (K' i) m) (hh : ContDiff ℝ ∞ h)
    (hq : ContDiff ℝ ∞ fun y => (q y).1)
    (hbox : ∀ (c : ℝ) (s : ExtSimplex m), (J 0).a 0 s < c → c < (J 0).b (Fin.last (K' 0)) s →
      (σ.I 0).a 0 (q (c, s.1)) < h (c, s.1) ∧
        h (c, s.1) < (σ.I 0).b (Fin.last (K 0)) (q (c, s.1)) ∧
        (σ.I 0).IsCut (h (c, s.1)) (q (c, s.1))) :
    ∃ τ : PBordSimplex r (1 + k) 1 K' m, τ.I = J ∧ τ.M = {x | x.2 ∈ boxFamily J ∧
      (x.1, (fun _ => h (x.2.1 0, x.2.2.1)), q (x.2.1 0, x.2.2.1)) ∈ σ.M} := by
  let G : (Fin 1 → ℝ) × ExtSimplex m → (Fin 1 → ℝ) × ExtSimplex l := fun y =>
    (fun _ => h (y.1 0, y.2.1), q (y.1 0, y.2.1))
  have hc : Continuous fun y : (Fin 1 → ℝ) × ExtSimplex m => (y.1 0, y.2.1) := by fun_prop
  have hG : Continuous G := (continuous_pi fun _ => hh.continuous.comp hc).prodMk
    (Continuous.subtype_mk (hq.continuous.comp hc) _)
  have hGbox : ∀ y ∈ boxFamily J, G y ∈ boxFamily σ.I := fun y hy i => by
    rw [Subsingleton.elim i 0]
    exact ⟨(hbox _ _ (hy 0).1 (hy 0).2).1, (hbox _ _ (hy 0).1 (hy 0).2).2.1⟩
  obtain ⟨W, hW, hWJ⟩ := exists_isOpen_ambient_box r J
  have hM : Total.toAmbient '' {x : Total r 1 m | x.2 ∈ boxFamily J ∧ (x.1, G x.2) ∈ σ.M} =
      pullMap r h q ⁻¹' (Total.toAmbient '' σ.M) ∩ W := by
    rw [pullMap_preimage_image, ← Total.image_inter_box _ J hWJ]
    exact congrArg _ (Set.ext fun x => and_comm)
  have hsub : ∀ x : Total r 1 m, x.2 ∈ boxFamily J → (x.1, G x.2) ∈ σ.M →
      IsSubmersiveOnAt (1 + k + l) (Total.toAmbient '' σ.M) (cutProj r 1 l 0)
        (Submodule.prod ⊤ (simplexDirection l)) (pullMap r h q x.toAmbient) := fun x hx hxM => by
    obtain ⟨-, -, j, h1, h2⟩ := hbox _ _ (hx 0).1 (hx 0).2
    have h3 := σ.cut_submersive 0 j _ hxM h1 h2
    rwa [show pullMap r h q x.toAmbient = Total.toAmbient (x.1, G x.2) from
      Prod.ext rfl (Prod.ext rfl (by
        show (q (x.2.1 0, x.2.2.1)).1 + (∑ i, x.2.2.1 i - 1) • _ = (q (x.2.1 0, x.2.2.1)).1
        rw [x.2.2.2, sub_self, zero_smul, add_zero]))]
  refine ⟨⟨J, {x | x.2 ∈ boxFamily J ∧ (x.1, G x.2) ∈ σ.M}, fun x hx => hx.1, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl⟩
  · refine σ.isBounded.subset ?_
    rintro v ⟨x, hx, rfl⟩
    exact ⟨_, hx.2, rfl⟩
  · intro x hx hxJ
    refine ⟨hxJ, σ.isClosed _ ?_ (hGbox _ hxJ)⟩
    have h1 : Continuous fun x : Total r 1 m => (x.1, G x.2) :=
      continuous_fst.prodMk (hG.comp continuous_snd)
    exact h1.closure_preimage_subset _ (closure_mono (fun y hy => hy.2) hx)
  · intro C hC hCc
    have h1 := ((σ.proper (G '' C) (image_subset_iff.2 fun y hy => hGbox y (hC hy))
      (hCc.image hG)).prod hCc).inter_right (isClosed_eq (continuous_snd.comp continuous_fst)
        (hG.comp continuous_snd))
    have h2 := h1.image (f := fun z : Total r 1 l × (Fin 1 → ℝ) × ExtSimplex m => (z.1.1, z.2))
      (by fun_prop)
    refine (congrArg IsCompact (Set.ext fun x => Iff.intro ?_ fun hx => ?_)).mp h2
    · rintro ⟨z, ⟨⟨⟨hz, -⟩, hzC⟩, hzG⟩, rfl⟩
      refine ⟨⟨hC hzC, ?_⟩, hzC⟩
      rwa [show (z.1.1, G z.2) = z.1 from Prod.ext rfl hzG.symm]
    · exact ⟨((x.1, G x.2), x.2), ⟨⟨⟨hx.1.2, x.2, hx.2, rfl⟩, hx.2⟩, rfl⟩, rfl⟩
  · intro x hx
    rw [hM]
    exact (isSubmersiveOnAt_pullMap hh hq (hsub x hx.1 hx.2)
      (fun w hw => ⟨(0, 0, w), (mem_simplexDirection _).1 hw, fun _ => rfl⟩)
      fun u hu => (mem_simplexDirection _).2 hu).inter_open hW ((hWJ x).2 hx.1)
  · intro i j x hx h1 h2
    rw [hM]
    exact (isSubmersiveOnAt_pullMap (p := cutProj r 1 m i)
      (T := Submodule.prod ⊤ (simplexDirection m)) hh hq (hsub x hx.1 hx.2)
      (fun w hw => ⟨(0, fun j => w.1 ⟨j, (Subsingleton.elim i j).le⟩, w.2),
        (mem_simplexDirection _).1 hw.2, fun _ => rfl⟩)
      fun u hu => ⟨trivial, (mem_simplexDirection _).2 hu⟩).inter_open hW ((hWJ x).2 hx.1)

end HigherBord
