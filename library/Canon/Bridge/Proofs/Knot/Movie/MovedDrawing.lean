import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.PlaneGerm

/-!
# Drawings moved by a vertical isotopy

A vertical isotopy moves the plane by diffeomorphisms that keep its orientation and space by
diffeomorphisms that keep the heights, so it carries a drawing of a code to a drawing of the same
code on the moved link, with the crossings at the moved places.

## Main definitions

* `Canon.VerticalIsotopy.plane`: the move of the plane.
* `Canon.Link.movedBy`, `Canon.LinkDiagram.Drawing.movedBy`: the moved link and drawing.

## Main results

* `Canon.VerticalIsotopy.det_plane_pos`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

namespace VerticalIsotopy

variable (P : VerticalIsotopy) (s : ℝ)

/-- The move of the plane at the parameter `s`. -/
def plane (v : ℝ × ℝ) : ℝ × ℝ :=
  (P.toEquiv s !₂[v.1, v.2, 0] 0, P.toEquiv s !₂[v.1, v.2, 0] 1)

theorem shadow_toEquiv (x : EuclideanSpace ℝ (Fin 3)) :
    (P.toEquiv s x 0, P.toEquiv s x 1) = P.plane s (x 0, x 1) :=
  Prod.ext (P.shadow s x _ (by simp) (by simp)).1 (P.shadow s x _ (by simp) (by simp)).2

theorem plane_symm_plane (v : ℝ × ℝ) : P.symm.plane s (P.plane s v) = v := by
  have h := P.symm.shadow_toEquiv s (P.toEquiv s !₂[v.1, v.2, 0])
  simpa [plane, VerticalIsotopy.symm] using h.symm

theorem plane_injective : Function.Injective (P.plane s) :=
  Function.LeftInverse.injective (P.plane_symm_plane s)

theorem contDiff_plane : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => P.plane q.1 q.2 := by
  have hlift : ContDiff ℝ ∞ fun v : ℝ × ℝ => (!₂[v.1, v.2, 0] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => P.toEquiv q.1 !₂[q.2.1, q.2.2, 0] :=
    P.smooth.comp (contDiff_fst.prodMk (hlift.comp contDiff_snd))
  exact (contDiff_euclidean.1 h1 0).prodMk (contDiff_euclidean.1 h1 1)

theorem differentiable_plane : Differentiable ℝ (P.plane s) :=
  (P.contDiff_plane.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem fderiv_plane_injective (v : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (P.plane s) v) := by
  refine Function.LeftInverse.injective (g := fderiv ℝ (P.symm.plane s) (P.plane s v)) fun u => ?_
  have h := (P.symm.differentiable_plane s (P.plane s v)).hasFDerivAt.comp v
    (P.differentiable_plane s v).hasFDerivAt
  rw [show P.symm.plane s ∘ P.plane s = id from funext (P.plane_symm_plane s)] at h
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L u) (h.unique (hasFDerivAt_id v))

/-- The move of the plane multiplies the cross products of velocities by a positive number. -/
theorem det_plane_pos (v : ℝ × ℝ) : ∃ d > 0, ∀ u w, Link.planeCross (fderiv ℝ (P.plane s) v u)
    (fderiv ℝ (P.plane s) v w) = d * Link.planeCross u w := by
  set D := fun r : ℝ => fderiv ℝ (P.plane r) v
  set d := fun r : ℝ => Link.planeCross (D r (1, 0)) (D r (0, 1))
  have hexp : ∀ r u w, Link.planeCross (D r u) (D r w) = d r * Link.planeCross u w := by
    intro r u w
    have key : ∀ x : ℝ × ℝ, D r x = x.1 • D r (1, 0) + x.2 • D r (0, 1) := fun x => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    simp only [d, key u, key w, Link.planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have hne : ∀ r, d r ≠ 0 := by
    intro r h0
    -- two images with vanishing cross product are dependent
    have hz : ∀ u w : ℝ × ℝ, Link.planeCross (D r u) (D r w) = 0 := fun u w => by
      rw [hexp, h0, zero_mul]
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective (f := (D r).toLinearMap)).1
      (P.fderiv_plane_injective r v) (1, 0)
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective (f := (D r).toLinearMap)).1
      (P.fderiv_plane_injective r v) (0, 1)
    have := hz u w
    rw [show D r u = (1, 0) from hu, show D r w = (0, 1) from hw] at this
    simp [Link.planeCross] at this
  have hc : Continuous d := by
    have h1 : Continuous fun r : ℝ => fderiv ℝ (fun q : ℝ × ℝ × ℝ => P.plane q.1 q.2) (r, v) :=
      (P.contDiff_plane.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
    have hD : ∀ r u, D r u = fderiv ℝ (fun q : ℝ × ℝ × ℝ => P.plane q.1 q.2) (r, v) (0, u) :=
      fun r u => by
        have h := ((P.contDiff_plane.differentiable (by simp) (r, v)).hasFDerivAt.comp v
          ((hasFDerivAt_const r v).prodMk (hasFDerivAt_id v))).fderiv
        exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L u) h
    simp only [d, hD, Link.planeCross]
    fun_prop
  have h0 : d 0 = 1 := by
    have : P.plane 0 = id := funext fun x => by simp [plane, P.apply_zero]
    simp [d, D, this, Link.planeCross]
  refine ⟨d s, ?_, fun u w => hexp s u w⟩
  by_contra hle
  obtain ⟨r, hr⟩ := intermediate_value_univ s 0 hc
    (show (0 : ℝ) ∈ Icc (d s) (d 0) from ⟨not_lt.1 hle, h0 ▸ zero_le_one⟩)
  exact hne r hr

end VerticalIsotopy

namespace Link

variable (L : Link) (P : VerticalIsotopy) (s : ℝ)

/-- The link moved by a member of a vertical isotopy. -/
def movedBy : Link where
  numComponents := L.numComponents
  curve i t := P.toEquiv s (L.curve i t)
  smooth i := P.smooth.comp (contDiff_const.prodMk (L.smooth i))
  periodic i t := congrArg (P.toEquiv s) (L.periodic i t)
  deriv_ne_zero i t := by
    intro h0
    refine L.deriv_ne_zero i t ?_
    have hs : ∀ Q : VerticalIsotopy, Differentiable ℝ fun x => Q.toEquiv s x := fun Q =>
      (Q.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have h := (hs P.symm (P.toEquiv s (L.curve i t))).hasFDerivAt.comp_hasDerivAt t
      ((P.smooth.comp (contDiff_const.prodMk (L.smooth i))).differentiable (by simp) t).hasDerivAt
    have hid : (fun x => P.symm.toEquiv s x) ∘ (fun u => P.toEquiv s (L.curve i u)) = L.curve i :=
      funext fun u => (P.toEquiv s).symm_apply_apply _
    have h' : HasDerivAt (L.curve i) _ t := hid ▸ h
    rw [h'.deriv, show deriv ((fun q => P.toEquiv q.1 q.2) ∘ fun x => (s, L.curve i x))
        t = 0 from h0,
      map_zero]
  eq_imp i j a b h := L.eq_imp i j a b ((P.toEquiv s).injective h)

@[simp] theorem curve_movedBy (i : Fin L.numComponents) (t : ℝ) :
    (L.movedBy P s).curve i t = P.toEquiv s (L.curve i t) := rfl

@[simp] theorem shadow_movedBy (i : Fin L.numComponents) (t : ℝ) :
    (L.movedBy P s).shadow i t = P.plane s (L.shadow i t) :=
  P.shadow_toEquiv s _

theorem image_movedBy : (L.movedBy P s).image = P.toEquiv s '' L.image := by
  simp only [image, image_iUnion, ← range_comp]
  rfl

theorem differentiableAt_shadow (i : Fin L.numComponents) (t : ℝ) :
    DifferentiableAt ℝ (L.shadow i) t := by
  have h := L.smooth i
  exact (((contDiff_euclidean.1 h 0).differentiable (by simp)) t).prodMk
    (((contDiff_euclidean.1 h 1).differentiable (by simp)) t)

theorem deriv_shadow_movedBy (i : Fin L.numComponents) (t : ℝ) :
    deriv ((L.movedBy P s).shadow i) t =
      fderiv ℝ (P.plane s) (L.shadow i t) (deriv (L.shadow i) t) := by
  rw [show (L.movedBy P s).shadow i = P.plane s ∘ L.shadow i from funext (L.shadow_movedBy P s i)]
  exact ((P.differentiable_plane s _).hasFDerivAt.comp_hasDerivAt t
    (L.differentiableAt_shadow i t).hasDerivAt).deriv

theorem isDoublePoint_movedBy (p : Fin L.numComponents × ℝ) :
    (L.movedBy P s).IsDoublePoint p ↔ L.IsDoublePoint p := by
  simp only [IsDoublePoint]
  refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => ?_
  erw [shadow_movedBy, shadow_movedBy, (P.plane_injective s).eq_iff]

theorem IsGeneric.movedBy {L : Link} (hg : L.IsGeneric) (P : VerticalIsotopy) (s : ℝ) :
    (L.movedBy P s).IsGeneric := by
  have hs : ∀ p q : Fin L.numComponents × ℝ,
      (L.movedBy P s).shadow p.1 p.2 = (L.movedBy P s).shadow q.1 q.2 ↔
        L.shadow p.1 p.2 = L.shadow q.1 q.2 := fun p q => by
    rw [shadow_movedBy, shadow_movedBy, (P.plane_injective s).eq_iff]
  refine ⟨fun i t h => hg.immersed i t ?_,
    fun p q r hp hq hr h₁ h₂ => hg.double p q r hp hq hr ((hs p q).1 h₁) ((hs p r).1 h₂),
    fun p q hp hq hne h => ?_⟩
  · erw [deriv_shadow_movedBy] at h
    exact P.fderiv_plane_injective s _ (h.trans (map_zero _).symm)
  · have hpq := (hs p q).1 h
    obtain ⟨d, hd, hA⟩ := P.det_plane_pos s (L.shadow p.1 p.2)
    erw [deriv_shadow_movedBy, deriv_shadow_movedBy]
    rw [← hpq]
    exact (hA _ _).trans_ne (mul_ne_zero hd.ne' (hg.transverse p q hp hq hne hpq))

end Link

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L) (P : VerticalIsotopy) (s : ℝ)

/-- The drawing moved along with its link. -/
def movedBy : D.Drawing (L.movedBy P s) where
  generic := V.generic.movedBy P s
  strand := V.strand
  injective := V.injective
  mem_range p := (V.mem_range p).trans
    (and_congr_right fun _ => (L.isDoublePoint_movedBy P s p).symm)
  meets c := by rw [Link.shadow_movedBy, Link.shadow_movedBy, V.meets c]
  higher c := by
    simpa only [Link.curve_movedBy, P.height] using V.higher c
  positive c := by
    obtain ⟨d, hd, hA⟩ :=
      P.det_plane_pos s (L.shadow (V.strand (c, true)).1 (V.strand (c, true)).2)
    rw [V.positive c, Link.deriv_shadow_movedBy, Link.deriv_shadow_movedBy, ← V.meets c, hA,
      mul_pos_iff_of_pos_left hd]
  next c b := by
    obtain ⟨c', b', he, h₁, δ, hδ, hδ₁, hk, hno⟩ := V.next c b
    exact ⟨c', b', he, h₁, δ, hδ, hδ₁, hk, fun u hu h =>
      hno u hu ((L.isDoublePoint_movedBy P s _).1 h)⟩
  free := V.free
  freeCircle := V.freeCircle

theorem crossingPoint_movedBy (c : Fin D.numCrossings) :
    (V.movedBy P s).crossingPoint c = P.plane s (V.crossingPoint c) :=
  L.shadow_movedBy P s _ _

theorem liesOn_movedBy (r : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
    (p : Fin L.numComponents × ℝ) : (V.movedBy P s).LiesOn r p ↔ V.LiesOn r p := by
  rcases r with x | k
  · refine and_congr_right fun _ => exists_congr fun δ => and_congr_right fun _ =>
      and_congr_right fun _ => forall₂_congr fun ε _ => not_congr (L.isDoublePoint_movedBy P s _)
  · exact Iff.rfl

end LinkDiagram.Drawing

end Canon

end
