/-
A column seen in the prism over a square, with the shear that straightens legs.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Column
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Shear
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Window

/-!
# The column in the prism

The prism over a coupon has the two parameters of the square and the distance in front as
coordinates.  The squeeze carries the column there, the upright square to the square; composed
with a shear it carries points next to the vertical over a place to points next to the line of
that place, by a formula in which the deviations enter linearly.

## Main definitions

* `FieldTheoryResults.Orbifold.Germs.squeezeMap`: the column in the prism.
* `FieldTheoryResults.Orbifold.Germs.placeOf`: the place in the column of a foot on the square.

## Main results

* `FieldTheoryResults.Orbifold.Germs.exists_feet`: the feet of the legs at a coupon, in their order.
* `FieldTheoryResults.Orbifold.Germs.shear_squeeze`, `FieldTheoryResults.Orbifold.Germs.fderiv_shear_squeeze`: points
  and fronts next to a foot.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold.Germs

/-- The determinant of a composite of differentials is positive when those of the two are. -/
theorem det3_pos_comp {L M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hL : 0 < det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)))
    (hM : 0 < det3 (M (1, 0, 0)) (M (0, 1, 0)) (M (0, 0, 1))) :
    0 < det3 (L (M (1, 0, 0))) (L (M (0, 1, 0))) (L (M (0, 0, 1))) :=
  (mul_pos hL hM).trans_eq (det3_map L _ _ _).symm

/-- The column in the prism: the squeeze of the two upright coordinates, and the front. -/
def squeezeMap (g : ℝ → ℝ) (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (g x.2.1, g x.2.2, ε * (2 * x.1 - 1))

variable {g : ℝ → ℝ} {ε : ℝ}

/-- The column in the prism is smooth. -/
theorem contDiff_squeezeMap (hg : ContDiff ℝ ∞ g) (ε : ℝ) : ContDiff ℝ ∞ (squeezeMap g ε) :=
  (hg.comp contDiff_snd.fst).prodMk ((hg.comp contDiff_snd.snd).prodMk
    (contDiff_const.mul ((contDiff_const.mul contDiff_fst).sub contDiff_const)))

/-- The differential of the column in the prism. -/
theorem fderiv_squeezeMap (hg : ContDiff ℝ ∞ g) (ε : ℝ) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (squeezeMap g ε) x v = (deriv g x.2.1 * v.2.1, deriv g x.2.2 * v.2.2, 2 * ε * v.1) := by
  have hl : HasDerivAt (fun t : ℝ => squeezeMap g ε (x + t • v))
      (fderiv ℝ (squeezeMap g ε) x v) 0 :=
    ((contDiff_squeezeMap hg ε).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
  refine hl.unique ?_
  have hd : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => g (c + t * d)) (deriv g c * d) 0 := fun c d => by
    have h2 : HasDerivAt (fun t : ℝ => c + t * d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
    simpa [Function.comp_def] using
      (hg.differentiable (by simp) (c + 0 * d)).hasDerivAt.comp (0 : ℝ) h2
  have h3 : HasDerivAt (fun t : ℝ => ε * (2 * (x.1 + t * v.1) - 1)) (2 * ε * v.1) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x.1).const_mul 2).sub_const 1
      |>.const_mul ε
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  simpa [squeezeMap] using (hd x.2.1 v.2.1).prodMk ((hd x.2.2 v.2.2).prodMk h3)

/-- The column is embedded in the prism. -/
theorem injective_squeezeMap (hg : StrictMono g) (hε : 0 < ε) :
    Function.Injective (squeezeMap g ε) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [squeezeMap, Prod.mk.injEq, mul_eq_mul_left_iff, hε.ne', or_false] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [hg.injective h1, hg.injective h2, show x = x' by linarith]

/-- The column keeps the orientation in the prism. -/
theorem det_squeezeMap_pos (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x) (hε : 0 < ε)
    (x : ℝ × ℝ × ℝ) : 0 < det3 (fderiv ℝ (squeezeMap g ε) x (1, 0, 0))
      (fderiv ℝ (squeezeMap g ε) x (0, 1, 0)) (fderiv ℝ (squeezeMap g ε) x (0, 0, 1)) := by
  have := hg' x.2.1
  have := hg' x.2.2
  simp [fderiv_squeezeMap hg, det3]
  positivity

/-- The place in the column of a foot on the square. -/
def placeOf (a : ℝ) : ℝ :=
  1 / 4 + a / 2

/-- The upright square is the square. -/
theorem squeezeMap_upright (hga : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), g x = 2 * x - 1 / 2)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) : squeezeMap g ε (upright q) = (q.1, q.2, 0) := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hq
  simp only [squeezeMap, upright, Prod.mk.injEq]
  rw [hga _ ⟨by linarith, by linarith⟩, hga _ ⟨by linarith, by linarith⟩]
  exact ⟨by ring, by ring, by ring⟩

variable {ι : Type*} [Fintype ι] {e r : ℝ} {side : ι → Bool} {a : ι → ℝ} {A B C : ι → ℝ → ℝ}

/-- **A point next to a foot**: the deviations `(dX, dY)` from the vertical over the place. -/
theorem shear_squeeze (hga : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), g x = 2 * x - 1 / 2) (he : 0 < e)
    (hr : 0 < r) (hsep : ∀ i i', i ≠ i' → side i = side i' → 3 * r ≤ |a i - a i'|) {i : ι}
    {z dX dY : ℝ} (hs : -1 ≤ toEnd (side i) (g z)) (hd : |2 * dY| ≤ r)
    (hy : placeOf (a i) + dY ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    shear e r side a A B C (squeezeMap g ε (1 / 2 + dX, placeOf (a i) + dY, z)) =
      (a i + 2 * dY + gate e (toEnd (side i) (g z)) *
          (A i (toEnd (side i) (g z)) + B i (toEnd (side i) (g z)) * (2 * ε * dX)),
        g z, 2 * ε * dX + gate e (toEnd (side i) (g z)) * C i (toEnd (side i) (g z))) := by
  have hx : squeezeMap g ε (1 / 2 + dX, placeOf (a i) + dY, z) =
      (a i + 2 * dY, g z, 2 * ε * dX) := by
    simp only [squeezeMap, Prod.mk.injEq, true_and]
    rw [hga _ hy, placeOf]
    exact ⟨by ring, by ring⟩
  rw [hx, shear_at (x := (a i + 2 * dY, g z, 2 * ε * dX)) he hr hsep hs
    (by simpa using hd)]

/-- **A front next to a foot**. -/
theorem fderiv_shear_squeeze (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hC : ∀ i, ContDiff ℝ ∞ (C i)) (hg : ContDiff ℝ ∞ g)
    (hga : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), g x = 2 * x - 1 / 2) (he : 0 < e) (hr : 0 < r)
    (hsep : ∀ i i', i ≠ i' → side i = side i' → 3 * r ≤ |a i - a i'|) {i : ι}
    {z dX dY : ℝ} (hs : -1 < toEnd (side i) (g z)) (hd : |2 * dY| < r)
    (hy : placeOf (a i) + dY ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (R : ℝ) :
    fderiv ℝ (shear e r side a A B C ∘ squeezeMap g ε) (1 / 2 + dX, placeOf (a i) + dY, z)
        (1, R, 0) =
      (2 * R + gate e (toEnd (side i) (g z)) * B i (toEnd (side i) (g z)) * (2 * ε), 0, 2 * ε) := by
  set x : ℝ × ℝ × ℝ := (1 / 2 + dX, placeOf (a i) + dY, z)
  have hl : HasDerivAt (fun t : ℝ => (shear e r side a A B C ∘ squeezeMap g ε) (x + t • (1, R, 0)))
      (fderiv ℝ (shear e r side a A B C ∘ squeezeMap g ε) x (1, R, 0)) 0 :=
    (((contDiff_shear hA hB hC).comp (contDiff_squeezeMap hg ε)).differentiable (by simp)
      x).hasFDerivAt.hasLineDerivAt _
  refine hl.unique ?_
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |2 * (dY + t * R)| < r ∧
      placeOf (a i) + (dY + t * R) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    refine (Continuous.continuousAt ?_).eventually_lt_const (by simpa using hd) |>.and
      ((Continuous.continuousAt ?_).eventually_mem (isOpen_Ioo.mem_nhds (by simpa using hy)))
    · fun_prop
    · fun_prop
  set s := toEnd (side i) (g z)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hev.mono fun t ht => ?_)
    (f := fun t : ℝ => (a i + 2 * (dY + t * R) + gate e s *
      (A i s + B i s * (2 * ε * (dX + t))), g z, 2 * ε * (dX + t) + gate e s * C i s))
  · have h1 : HasDerivAt (fun t : ℝ => dY + t * R) R 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const R).const_add dY
    have h2 : HasDerivAt (fun t : ℝ => 2 * ε * (dX + t)) (2 * ε) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add dX).const_mul (2 * ε)
    refine (((h1.const_mul 2).const_add (a i)).fun_add ?_).prodMk
      ((hasDerivAt_const _ _).prodMk (h2.add_const _))
    simpa [mul_assoc] using ((h2.const_mul (B i s)).const_add (A i s)).const_mul (gate e s)
  · show shear e r side a A B C (squeezeMap g ε (x + t • (1, R, 0))) = _
    rw [show x + t • ((1 : ℝ), R, (0 : ℝ)) = (1 / 2 + (dX + t), placeOf (a i) + (dY + t * R), z) by
      simp [x, Prod.ext_iff]; constructor <;> ring]
    exact shear_squeeze hga he hr hsep hs.le ht.1.le (Ioo_subset_Icc_self ht.2)

section Feet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The differential of a square shown by a map of space in the plane of the prism. -/
theorem fderiv_plaque_prism {D : Diagram A B} {c : Fin D.graph.coupons}
    {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hT : ContDiff ℝ ∞ T)
    (hpl : ∀ q ∈ unitSquare, D.plaque c q = T (q.1, q.2, 0)) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (z : ℝ × ℝ) : fderiv ℝ (D.plaque c) q z = fderiv ℝ T (q.1, q.2, 0) (z.1, z.2, 0) := by
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  have hL : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) L q := L.hasFDerivAt
  have h1 : HasFDerivWithinAt (D.plaque c) ((fderiv ℝ T (q.1, q.2, 0)).comp L) unitSquare q :=
    ((hT.differentiable (by simp) _).hasFDerivAt.comp q hL).hasFDerivWithinAt.congr
      (fun x hx => hpl x hx) (hpl q hq)
  rw [hu.eq ((D.plaque_contDiff c).differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt h1]
  rfl

/-- **The feet of the legs at a coupon**: inside its bases, in the order of the places, with the
framing on the side of the front. -/
theorem exists_feet (D : Diagram A B) (c : Fin D.graph.coupons) :
    ∃ x : Place D.graph c → ℝ, (∀ p, x p ∈ Ioo (0 : ℝ) 1) ∧
      (∀ top (j j' : Fin (D.graph.legs c top).length), j < j' → x ⟨top, j⟩ < x ⟨top, j'⟩) ∧
      ∀ p, D.strand (legAt p).1 (level (legAt p).2) = D.plaque c (x p, level p.1) ∧
        0 < det3 (fderiv ℝ (D.plaque c) (x p, level p.1) (1, 0))
          (fderiv ℝ (D.plaque c) (x p, level p.1) (0, 1))
          (D.framing (legAt p).1 (level (legAt p).2)) := by
  choose xs hsort hmem hall using D.legs_attached c
  have hlen : ∀ top, (D.graph.legs c top).length = (xs top).length := fun top => (hall top).length_eq
  refine ⟨fun p => (xs p.1).get (p.2.cast (hlen p.1)), fun p => hmem _ _ (List.get_mem _ _),
    fun top j j' h => (hsort top).strictMono_get h, fun p => ?_⟩
  obtain ⟨h1, -, h3⟩ := (List.forall₂_iff_get.1 (hall p.1)).2 p.2 p.2.2 (p.2.cast (hlen p.1)).2
  exact ⟨h1, h3⟩

end Feet

end FieldTheoryResults.Orbifold.Germs

end
