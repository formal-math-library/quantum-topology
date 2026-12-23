import Canon.Lemmas.CobordismSingularities.PlaneChange
import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Bordism.Higher.TangentPreimage

/-!
# Families of embedded bordisms after a change of a coordinate and a time

The pull-back of a family of embedded bordisms along a regular change of one coordinate and one time
is a family of embedded bordisms, and its vertical vectors are those that the derivative takes to
vertical vectors.

## Main definitions

* `CobordismSingularities.planeTotal`: the change of a point.
* `CobordismSingularities.planeVector`: the change of a vector.

## Main results

* `CobordismSingularities.exists_planeSimplex`: the pull-back.
-/

open Bundle Function HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {r n N l : ℕ} {K : Fin n → ℕ}

section Change

variable (c : Fin r) (e : Fin n) (g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ)

/-- The point whose coordinate `c` and whose time in the direction `e` are the values of `g`. -/
def planeTotal (x : Total r n l) : Total r n l :=
  (update x.1 c (g (x.1 c, x.2.1 e, x.2.2.1)).1,
    update x.2.1 e (g (x.1 c, x.2.1 e, x.2.2.1)).2, x.2.2)

/-- The vector `v` at the point `x` moved by the derivative of `g`. -/
def planeVector (x : Total r n l) (v : (Fin r → ℝ) × (Fin n → ℝ)) : (Fin r → ℝ) × (Fin n → ℝ) :=
  (update v.1 c (fderiv ℝ g (x.1 c, x.2.1 e, x.2.2.1) (v.1 c, v.2 e, 0)).1,
    update v.2 e (fderiv ℝ g (x.1 c, x.2.1 e, x.2.2.1) (v.1 c, v.2 e, 0)).2)

/-- The change of points in the vector space around a family. -/
def planeAmbient (z : Ambient r n l) : Ambient r n l :=
  (update z.1 c (g (z.1 c, z.2.1 e, z.2.2)).1, update z.2.1 e (g (z.1 c, z.2.1 e, z.2.2)).2, z.2.2)

/-- The preimage in the vector space of a set is the image of its preimage. -/
theorem planeAmbient_preimage_image (M : Set (Total r n l)) :
    planeAmbient c e g ⁻¹' (Total.toAmbient '' M) =
      Total.toAmbient '' (planeTotal c e g ⁻¹' M) := by
  ext z
  constructor
  · rintro ⟨y, hy, hyz⟩
    have hs : y.2.2.1 = z.2.2 := congrArg (fun z : Ambient r n l => z.2.2) hyz
    have hzy : planeTotal c e g (z.1, z.2.1, ⟨z.2.2, hs ▸ y.2.2.2⟩) = y :=
      Total.toAmbient_injective hyz.symm
    exact ⟨(z.1, z.2.1, _), Set.mem_preimage.2 (hzy ▸ hy), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩

variable {c e g}

/-- The change is smooth, and its derivative changes the same coordinates of a vector. -/
theorem contDiff_planeAmbient_and_fderiv (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (planeAmbient c e g) ∧ ∀ z u : Ambient r n l, fderiv ℝ (planeAmbient c e g) z u =
      (update u.1 c (fderiv ℝ g (z.1 c, z.2.1 e, z.2.2) (u.1 c, u.2.1 e, u.2.2)).1,
        update u.2.1 e (fderiv ℝ g (z.1 c, z.2.1 e, z.2.2) (u.1 c, u.2.1 e, u.2.2)).2, u.2.2) := by
  have hup : ∀ {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (a : ℝ),
      x + Pi.single i (a - x i) = update x i a := fun x i a => by
    rw [Pi.update_eq_sub_add_single, Pi.single_sub]
    abel
  let P : Ambient r n l →L[ℝ] ℝ × ℝ × (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.proj c).prodMap
      ((ContinuousLinearMap.proj e).prodMap (ContinuousLinearMap.id ℝ _))
  let Q : Ambient r n l →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj c).prodMap ((ContinuousLinearMap.proj e).comp (.fst ℝ _ _))
  let B : ℝ × ℝ →L[ℝ] Ambient r n l := (ContinuousLinearMap.single ℝ (fun _ => ℝ) c).prodMap
    ((ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.single ℝ (fun _ => ℝ) e))
  have hΦ : planeAmbient c e g = fun z => z + B (g (P z) - Q z) := funext fun z =>
    Prod.ext (hup _ _ _).symm (Prod.ext (hup _ _ _).symm (add_zero _).symm)
  rw [hΦ]
  refine ⟨contDiff_id.add (B.contDiff.comp ((hg.comp P.contDiff).sub Q.contDiff)), fun z u => ?_⟩
  have h := (hasFDerivAt_id z).add (B.hasFDerivAt.comp z
    (((hg.differentiable (by simp) (P z)).hasFDerivAt.comp z P.hasFDerivAt).sub Q.hasFDerivAt))
  refine (congrArg (fun L : Ambient r n l →L[ℝ] Ambient r n l => L u) h.fderiv).trans ?_
  exact Prod.ext (hup _ _ _) (Prod.ext (hup _ _ _) (add_zero _))

end Change

variable {e : Fin n} {g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ} {t₀ : ℝ}
  {I J : ∀ d, IntSimplex (K d) l} {M : Set (Total r n l)}

namespace IsPlaneChange

variable (hg : IsPlaneChange e g t₀ I J) (c : Fin r)
include hg

/-- The derivative of the change is onto. -/
theorem exists_fderiv_eq {x : Total r n l} (hx : x.2 ∈ boxFamily J)
    (ht : t₀ ≤ (planeTotal c e g x).2.1 e) (y : Ambient r n l) :
    ∃ u, fderiv ℝ (planeAmbient c e g) x.toAmbient u = y := by
  refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero
    (fderiv ℝ (planeAmbient c e g) x.toAmbient).toLinearMap).2 fun u hu => ?_) y
  have hu' := ((contDiff_planeAmbient_and_fderiv hg.smooth).2 _ _).symm.trans hu
  have h₁ : ∀ j ≠ c, u.1 j = 0 := fun j hj =>
    (update_of_ne hj _ _).symm.trans (congrArg (fun z : Ambient r n l => z.1 j) hu')
  have h₂ : ∀ d ≠ e, u.2.1 d = 0 := fun d hd =>
    (update_of_ne hd _ _).symm.trans (congrArg (fun z : Ambient r n l => z.2.1 d) hu')
  have h₃ : u.2.2 = 0 := congrArg (fun z : Ambient r n l => z.2.2) hu'
  have h₄ := (update_self _ _ _).symm.trans (congrArg (fun z : Ambient r n l => z.1 c) hu')
  have h₅ := (update_self _ _ _).symm.trans (congrArg (fun z : Ambient r n l => z.2.1 e) hu')
  rw [h₃] at h₄ h₅
  obtain ⟨h₆, h₇⟩ := hg.regular (x.1 c) (x.2.1 e) x.2.2 (hx e).1 (hx e).2
    (ht.trans_eq (update_self _ _ _)) _ _ (Prod.ext h₄ h₅)
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun d => ?_) h₃)
  · by_cases hj : j = c
    exacts [hj ▸ h₆, h₁ j hj]
  · by_cases hd : d = e
    exacts [hd ▸ h₇, h₂ d hd]

variable (ht₀ : ∀ x ∈ M, t₀ ≤ x.2.1 e)
include ht₀

/-- The pull-back of a bounded set is bounded. -/
theorem isBounded_preimage (hM : Bornology.IsBounded (Prod.fst '' M)) :
    Bornology.IsBounded (Prod.fst '' {x | x.2 ∈ boxFamily J ∧ planeTotal c e g x ∈ M}) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hM
  obtain ⟨R, hR⟩ := hg.bounded
  refine isBounded_iff_forall_norm_le.2 ⟨max C 0 + max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h := fun j => (norm_le_pi_norm (planeTotal c e g x).1 j).trans (hC _ ⟨_, hx.2, rfl⟩)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  by_cases hj : j = c
  · subst hj
    have h₁ := hR _ _ x.2.2 (hx.1 e).1 (hx.1 e).2 ((ht₀ _ hx.2).trans_eq (update_self _ _ _))
    have h₂ := h j
    simp only [planeTotal, update_self, Real.norm_eq_abs] at h₂ ⊢
    linarith [le_max_left C 0, le_max_left R 0]
  · have h₂ := h j
    simp only [planeTotal, update_of_ne hj] at h₂
    linarith [le_max_left C 0, le_max_right R 0]

/-- The pull-back of a set that is closed over the old boxes is closed over the new ones. -/
theorem mem_preimage_of_mem_closure (hM : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M)
    {x : Total r n l} (hx : x ∈ closure {x | x.2 ∈ boxFamily J ∧ planeTotal c e g x ∈ M})
    (hbox : x.2 ∈ boxFamily J) : planeTotal c e g x ∈ M := by
  have hcont : Continuous (planeTotal (r := r) c e g) := by
    have h : Continuous fun x : Total r n l => g (x.1 c, x.2.1 e, x.2.2.1) :=
      hg.smooth.continuous.comp (by fun_prop)
    exact (continuous_fst.update c h.fst).prodMk
      ((continuous_snd.fst.update e h.snd).prodMk continuous_snd.snd)
  have hx' : planeTotal c e g x ∈ closure M := map_mem_closure hcont hx fun y hy => hy.2
  have ht : t₀ ≤ (planeTotal c e g x).2.1 e :=
    closure_minimal (t := {y : Total r n l | t₀ ≤ y.2.1 e}) ht₀
      (isClosed_le continuous_const (by fun_prop)) hx'
  refine hM _ hx' fun d => ?_
  by_cases hd : d = e
  · subst hd
    have := hg.mapsTo _ _ x.2.2 (hbox d).1 (hbox d).2 (ht.trans_eq (update_self _ _ _))
    simpa [planeTotal] using this
  · have := hbox d
    rw [hg.eq_of_ne d hd] at this
    simpa [planeTotal, hd] using this

end IsPlaneChange

/-- **The pull-back of a family of embedded bordisms** along a regular change of one coordinate and
one time. -/
theorem exists_planeSimplex (σ : PBordSimplex r N n K l) (c : Fin r)
    (hg : IsPlaneChange e g t₀ σ.I J) (ht₀ : ∀ x ∈ σ.M, t₀ ≤ x.2.1 e)
    (hcut : ∀ d ≤ e, ∀ (a : Fin (K d + 1)) (x : Total r n l), x.2 ∈ boxFamily J →
      planeTotal c e g x ∈ σ.M → (J d).a a x.2.2 ≤ x.2.1 d → x.2.1 d ≤ (J d).b a x.2.2 →
      ∀ w : Fin n → ℝ, ∃ v, planeVector c e g x v ∈ verticalSpace σ.M (planeTotal c e g x) ∧
        ∀ d' ≥ d, v.2 d' = w d') :
    ∃ τ : PBordSimplex r N n K l, τ.I = J ∧
      τ.M = {x | x.2 ∈ boxFamily J ∧ planeTotal c e g x ∈ σ.M} ∧ ∀ x ∈ τ.M, ∀ v,
        v ∈ verticalSpace τ.M x ↔
          planeVector c e g x v ∈ verticalSpace σ.M (planeTotal c e g x) := by
  obtain ⟨hΦ, hdΦ⟩ := contDiff_planeAmbient_and_fderiv (c := c) (e := e) hg.smooth
  obtain ⟨W, hW, hWJ⟩ := exists_isOpen_ambient_box r J
  set M : Set (Total r n l) := {x | x.2 ∈ boxFamily J ∧ planeTotal c e g x ∈ σ.M}
  have himage : Total.toAmbient '' M = planeAmbient c e g ⁻¹' (Total.toAmbient '' σ.M) ∩ W := by
    rw [planeAmbient_preimage_image, ← Total.image_inter_box _ J hWJ, Set.inter_comm]
    rfl
  have hsurj : ∀ x ∈ M, ∀ y, ∃ u, fderiv ℝ (planeAmbient c e g) x.toAmbient u = y := fun x hx =>
    hg.exists_fderiv_eq c hx.1 (ht₀ _ hx.2)
  -- a projection that does not see the change stays submersive
  have hsub : ∀ x ∈ M, ∀ {G : Type} [AddCommGroup G] [Module ℝ G] {p : Ambient r n l →ₗ[ℝ] G}
      {T : Submodule ℝ G}, (∀ u, p (fderiv ℝ (planeAmbient c e g) x.toAmbient u) = p u) →
      IsSubmersiveOnAt (N + l) (Total.toAmbient '' σ.M) p T (planeTotal c e g x).toAmbient →
      IsSubmersiveOnAt (N + l) (Total.toAmbient '' M) p T x.toAmbient := by
    intro x hx G _ _ p T hp h
    rw [himage]
    refine IsSubmersiveOnAt.inter_open (IsSubmersiveOnAt.preimage_contDiff hΦ rfl h
      (fun _ _ y => ?_) (fun _ hK w hw => ?_) fun u hu => hp u ▸ hu) hW ((hWJ x).2 hx.1)
    · obtain ⟨u, hu⟩ := hsurj x hx y
      exact ⟨u, 0, zero_mem _, by rw [hu, add_zero]⟩
    · obtain ⟨y, hy, rfl⟩ := hK w hw
      obtain ⟨u, rfl⟩ := hsurj x hx y
      exact ⟨u, hy, (hp u).symm⟩
  have hsubm : ∀ x ∈ M, IsSubmersiveOnAt (N + l) (Total.toAmbient '' M) (simplexProj r n l)
      (simplexDirection l) x.toAmbient := fun x hx =>
    hsub x hx (fun u => by rw [hdΦ]; rfl) (σ.submersion _ hx.2)
  have hvert : ∀ x ∈ M, ∀ v, v ∈ verticalSpace M x ↔
      planeVector c e g x v ∈ verticalSpace σ.M (planeTotal c e g x) := by
    intro x hx v
    obtain ⟨-, _, F, -, hF, -⟩ := σ.submersion _ hx.2
    have h := tangentSpace_preimage_of_transverse hΦ (x' := x.toAmbient)
      (N := Total.toAmbient '' σ.M) ⟨_, hx.2, rfl⟩ hF
      (top_le_iff.1 fun y _ => Submodule.mem_sup_left (hsurj x hx y))
    change ((v.1, v.2, 0) : Ambient r n l) ∈ tangentSpace _ _ ↔ _
    rw [himage, tangentSpace_inter_of_isOpen hW ((hWJ x).2 hx.1), h, Submodule.mem_comap]
    exact (hdΦ _ _).symm ▸ Iff.rfl
  have hb := hg.isBounded_preimage c ht₀ σ.isBounded
  have hc : ∀ x ∈ closure M, x.2 ∈ boxFamily J → x ∈ M := fun x hx hbox =>
    ⟨hbox, hg.mem_preimage_of_mem_closure c ht₀ σ.isClosed hx hbox⟩
  refine ⟨{ I := J
            M := M
            subset_box := fun x hx => hx.1
            isBounded := hb
            isClosed := hc
            proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded hb hc hK hKc
            submersion := hsubm
            cut_submersive := fun d a x hx h₁ h₂ => ?_ }, rfl, rfl, hvert⟩
  by_cases hd : d ≤ e
  · have hxM : x.toAmbient ∈ Total.toAmbient '' M := ⟨x, hx, rfl⟩
    obtain ⟨hF, hT⟩ := (isSubmersiveOnAt_iff_map_tangentSpace hxM).1 (hsubm x hx)
    refine (isSubmersiveOnAt_iff_map_tangentSpace hxM).2 ⟨hF, le_antisymm ?_ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨trivial, hT.le ⟨u, hu, rfl⟩⟩
    · rintro ⟨w, s⟩ ⟨-, hs⟩
      obtain ⟨u, hu, rfl⟩ := hT.ge hs
      obtain ⟨v, hv, hvw⟩ := hcut d hd a x hx.1 hx.2 h₁ h₂
        fun d' => if h : d ≤ d' then w ⟨d', h⟩ - u.2.1 d' else 0
      refine ⟨u + (v.1, v.2, 0), add_mem hu ((hvert x hx v).2 hv),
        Prod.ext (funext fun d' => ?_) (add_zero _)⟩
      exact (congrArg (u.2.1 d' + ·) (hvw d' d'.2)).trans (by simp [d'.2])
  · have hde : d ≠ e := fun h => hd h.le
    rw [hg.eq_of_ne d hde] at h₁ h₂
    refine hsub x hx (fun u => ?_) (σ.cut_submersive d a _ hx.2 ?_ ?_)
    · rw [hdΦ]
      exact Prod.ext (funext fun d' => update_of_ne (fun h => hd (d'.2.trans_eq h)) _ _) rfl
    · simpa [planeTotal, hde] using h₁
    · simpa [planeTotal, hde] using h₂

end CobordismSingularities
