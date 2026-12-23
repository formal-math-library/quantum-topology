/-
The relative intersection number is symmetric.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Exists
import Canon.Lemmas.Manifold.IntersectionIsotopy
import Canon.Lemmas.Manifold3.ContactFrame

/-!
# The relative intersection number is symmetric

Instead of pushing the second curve along the frame one can push the first one against it.  A half
turn of the frame in the contact planes turns this into a push along the frame.

## Main results

* `EmbeddedContact.HasRelativeIntersection.symm`: symmetry of the relative intersection number.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

/-- Instead of pushing the second surface one can push the first one by the inverse map. -/
theorem exists_isPushed_symm [T2Space M] [CompactSpace M] [T2Space u.Domain] [T2Space v.Domain]
    (hα : Manifold3.IsContactForm o α) (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v)
    {φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => φ p.1 p.2)
    (hφ0 : φ 0 = Diffeomorph.refl (𝓡 3) M ∞)
    {Ψ : ℝ → (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × M)}
    (hΨ : Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ) {q : ℤ}
    (hq : IsCount α u.map (fun z => Ψ 1 ((v.map z).1, φ 1 (v.map z).2)) q) :
    ∃ g, IsPushed u (φ 1).symm g ∧ IsCount α v.map g q := by
  obtain ⟨hu1, hu2, -, hu4, -⟩ := id hu
  obtain ⟨hv1, hv2, -, hv4, -⟩ := id hv
  have hum := contMDiff_restrict hu4
  have hvm := contMDiff_restrict hv4
  let h : ℝ → (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × M) := fun t =>
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr (φ t)
  let F := (h 1).trans (Ψ 1)
  have hF : (productOrientation o).Preserves (productOrientation o) F :=
    (productOrientation o).preserves_of_diffeomorph_family (fun t => (h t).trans (Ψ t))
      (hΨ.1.comp (contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
        (hφ.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))))
      (by ext x <;> simp [h, hφ0, hΨ.2.1]) 1
  have hp := isPushed_of_isotopy (φ 1).symm.contMDiff hu4 (isProperMap_moved hu4.continuousOn
    hu.exists_isEnd (φ 1).symm.continuous) (hΨ.symm.conj (h 1))
  have hp' := isPushed_of_isotopy (φ 1).contMDiff hv4 (isProperMap_moved hv4.continuousOn
    hv.exists_isEnd (φ 1).continuous) hΨ
  set g := fun z : u.Domain => (((h 1).trans (Ψ 1).symm).trans (h 1).symm)
    ((u.map z).1, (φ 1).symm (u.map z).2)
  have hg : (fun z : u.surface => g z) = F.symm ∘ fun z : u.surface => u.map z := funext fun z =>
    congrArg (fun p => (h 1).symm ((Ψ 1).symm p)) ((h 1).apply_symm_apply (u.map z))
  have ht : Manifold.Transverse 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z : u.surface => g z)
      fun w : v.surface => v.map w := by
    rw [hg]
    exact (Manifold.transverse_diffeomorph_comp_iff F (hvm.mdifferentiable (by simp))
      (hum.mdifferentiable (by simp))).1 (hq.transverse hα hu4 hp'.1)
  obtain ⟨q', hq'⟩ := exists_isCount hα hv4 hp.1 ht (by
    obtain ⟨S, hS, -⟩ := hq
    refine (S.finite_toSet.preimage (f := Prod.map Subtype.val Subtype.val)
      (Subtype.val_injective.prodMap Subtype.val_injective).injOn).subset ?_
    rintro ⟨z, w⟩ he
    rw [mem_preimage, hS]
    exact ⟨⟨z.2, w.2⟩, F.toEquiv.symm_apply_eq.1 ((congrFun hg z).symm.trans he)⟩)
  refine ⟨g, hp, ?_⟩
  convert hq'
  rw [hq.eq_intersectionNumber hα hu4 hp'.1, hq'.eq_intersectionNumber hα hv4 hp.1, hg]
  refine (Manifold.intersectionNumber_diffeomorph_comp _ _ hF (hvm.mdifferentiable (by simp))
    (hum.mdifferentiable (by simp))).trans ?_
  rw [Manifold.intersectionNumber_swap, Complex.finrank_real_complex]
  norm_num

/-- The flow of a smooth vector field consists of diffeomorphisms. -/
def flowDiffeomorph {P : ℝ → M → M}
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun r : ℝ × M => P r.1 r.2)
    (hP0 : ∀ x, P 0 x = x) (hPg : ∀ s t x, P (s + t) x = P s (P t x)) (t : ℝ) :
    M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M where
  toFun := P t
  invFun := P (-t)
  left_inv x := by rw [← hPg, neg_add_cancel, hP0]
  right_inv x := by rw [← hPg, add_neg_cancel, hP0]
  contMDiff_toFun := hP.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := hP.comp (contMDiff_const.prodMk contMDiff_id)

/-- Half a turn of the frame in the contact planes: the number of intersections with copies pushed
against the frame is that with copies pushed along the frame. -/
theorem eventually_count_neg_eq [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) {P : ℝ → M → M}
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun r : ℝ × M => P r.1 r.2)
    (hP0 : ∀ x, P 0 x = x) (hP1 : ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (g g' : v.Domain → ℝ × M) (q q' : ℤ), IsPushed v (P (-ε)) g →
      IsPushed v (P ε) g' → IsCount α u.map g q → IsCount α u.map g' q' → q = q' := by
  obtain ⟨hv1, hv2, -, hv4, -⟩ := id hv
  have hψ := (isMotion_push hP hP0 hP1).contMDiff_velocity 0
  have hone : ∀ (x : M) (w : TangentSpace (𝓡 3) x), (fun _ : Fin 1 => w) = ![w] := fun x w => by
    funext k
    fin_cases k
    rfl
  choose! σ C m hC using hv.exists_isEnd
  obtain ⟨X, hX, hXα, hXpos⟩ := Manifold3.exists_second_field hα hψ
    (v.punctures.isCompact_biUnion fun p hp => (hC p hp).isCompact).isClosed fun x hx => by
      obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
      have h := hv.isFrameOn p hp _ _ _ (hC p hp) x hx
      exact ⟨hone x _ ▸ h.1, h.2⟩
  obtain ⟨Q, hQ, hQ0, -, hQ1⟩ := exists_flow hX
  have hf := ((isMotion_push hP hP0 hP1).scale (c := fun s => -Real.cos (Real.pi * s))
    (by fun_prop)).comp ((isMotion_push hQ hQ0 hQ1).scale (c := fun s => Real.sin (Real.pi * s))
      (by fun_prop))
  filter_upwards [eventually_count_eq hα hu hv hf fun p hp σ' D m' h s hs x hx => by
    have hψx := hv.isFrameOn p hp _ _ _ h x hx
    have hXx := hXpos x (mem_biUnion hp ((h.unique (hC p hp)).2.1 ▸ hx))
    obtain ⟨A, B, hA, hB, hBs⟩ :=
      ContactOpenBook.exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
    have hX0 := hXα x
    rw [hone, hA] at hψx ⊢
    rw [hA] at hX0
    rw [hB] at hXx
    refine ⟨by rw [map_add, map_smul, map_smul, hψx.1, hX0, smul_zero, smul_zero, add_zero],
      fun h0 => ?_⟩
    have h1 := congrArg (B (ψ x)) h0
    rw [map_add, map_smul, map_smul, self_eq_neg.1 (hBs (ψ x) (ψ x)), smul_zero, zero_add,
      smul_eq_mul, map_zero] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right hXx.ne'
    rw [h2, zero_smul, add_zero] at h0
    have h3 := (smul_eq_zero.1 h0).resolve_right hψx.2
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * s)]] with ε hε g g' q q' hg hg'
  refine hε g g' q q' ?_ ?_
  · simpa [hQ0] using hg
  · simpa [hQ0] using hg'

/-- **The relative intersection number is symmetric** on a closed contact manifold. -/
theorem HasRelativeIntersection.symm [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {q : ℤ} (h : HasRelativeIntersection α ψ u v q) :
    HasRelativeIntersection α ψ v u q := by
  obtain ⟨hu, hv, P₀, hP₀, hP₀0, hP₀1, -⟩ := id h
  obtain ⟨-, -, hu3, -⟩ := id hu
  obtain ⟨-, -, hv3, -⟩ := id hv
  obtain ⟨P, hP, hP0, hPg, hP1⟩ := exists_flow ((isMotion_push hP₀ hP₀0 hP₀1).contMDiff_velocity 0)
  obtain ⟨q', hq'⟩ := exists_hasRelativeIntersection_of_motion hα hv hu hP hP0 hP1
  obtain ⟨ε, h1, h2, h3, h4, h5⟩ := ((h.eventually_eq hα hP hP0 hP1).and
    ((hq'.eventually_eq hα hP hP0 hP1).and
    ((eventually_exists_isotopy_isCount hα hu hv hP hP0 hP1).and
    ((eventually_exists_isotopy_isCount hα hv hu hP hP0 hP1).and
      (eventually_count_neg_eq hα hv hu hP hP0 hP1))))).exists
  obtain ⟨-, Ψ, hΨ, hg, q₁, hq₁⟩ := h3
  obtain rfl := h1 _ _ hg hq₁
  obtain ⟨-, Ψ', -, hg', q₂, hq₂⟩ := h4
  obtain rfl := h2 _ _ hg' hq₂
  obtain ⟨g, hgP, hgq⟩ := exists_isPushed_symm hα hu hv
    (φ := fun t => flowDiffeomorph hP hP0 hPg (t * ε))
    (hP.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd))
    (Diffeomorph.ext fun x => (congrArg (P · x) (zero_mul ε)).trans (hP0 x)) hΨ (q := q₁) (by
      simp only [one_mul]
      exact hq₁)
  have hgP' : IsPushed u (P (-(1 * ε))) g := hgP
  rw [one_mul] at hgP'
  rw [h5 g _ q₁ q₂ hgP' hg' hgq hq₂]
  exact hq'

end EmbeddedContact
