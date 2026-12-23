/-
Gluings of products with the circle.
-/
import Canon.Bordism.Gluing
import Canon.Surface.Torus
import Canon.Lemmas.Bordism.GluingDesc
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Gluings of products with the circle

Let `X` be a gluing of two bordisms `B₁` and `B₂` along `S'`, and let `Y` be a gluing of two
bordisms `Y₁` and `Y₂` of one dimension less along `N`.  If `B₁` is identified
with `Y₁ × S¹` and `B₂` with `Y₂ × S¹`, in such a way that near the common end the collars of
`B₁` and `B₂` are the collars of `Y₁` and `Y₂` times the circle, for one identification of `S'`
with `N × S¹`, then the two identifications glue to an identification of `X` with `Y × S¹`.

The glued map is a local diffeomorphism off the seam because the maps of the pieces into the
gluings are, and at the seam because it carries the bicollar of `X` to the bicollar of `Y` times
the circle.  It preserves orientation off the seam by the chain rule, and at the seam because the
points off the seam are dense there.

## Main results

* `BordismB.IsGluing.isLocalDiffeomorphAt_bicollarProdCircle`: the bicollar of a gluing times the
  circle is a local diffeomorphism along the seam.
* `BordismB.IsGluing.exists_diffeomorph_prodCircle`: the glued identification.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {S S' S'' : ClosedOrientedManifold (m + 1)}
  {B₁ : BordismB S S'} {B₂ : BordismB S' S''} {X : BordismB S S''}
  {Y₁ : BordismB M N} {Y₂ : BordismB N P} {Y : BordismB M P}
  {j₁ : B₁.carrier → X.carrier} {j₂ : B₂.carrier → X.carrier}
  {k₁ : Y₁.carrier → Y.carrier} {k₂ : Y₂.carrier → Y.carrier}

namespace IsGluing

section ProdCircle

variable {ψ₁ : B₁.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ (m + 1)).prod (𝓡 1)⟯ Y₁.carrier × Circle}
  {ψ₂ : B₂.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ (m + 1)).prod (𝓡 1)⟯ Y₂.carrier × Circle}
  {e' : S'.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ N.carrier × Circle}

/-- The bicollar of the seam of a gluing, times the circle: the map
`(s, (n, z)) ↦ (bicollar (s, n), z)` from `ℝ × (N × S¹)` to `Y × S¹`. -/
def bicollarProdCircle (Y₁ : BordismB M N) (Y₂ : BordismB N P) (k₁ : Y₁.carrier → Y.carrier)
    (k₂ : Y₂.carrier → Y.carrier) (q : ℝ × (N.carrier × Circle)) : Y.carrier × Circle :=
  (bicollar Y₁ Y₂ k₁ k₂ (q.1, q.2.1), q.2.2)

/-- The reassociation `(ℝ × N) × S¹ → ℝ × (N × S¹)` is a diffeomorphism. -/
def lineProdCircleAssoc (N : ClosedOrientedManifold m) :
    ((ℝ × N.carrier) × Circle) ≃ₘ^∞⟮(𝓘(ℝ, ℝ).prod (𝓡 m)).prod (𝓡 1),
      𝓘(ℝ, ℝ).prod ((𝓡 m).prod (𝓡 1))⟯ ℝ × (N.carrier × Circle) where
  toEquiv := Equiv.prodAssoc _ _ _
  contMDiff_toFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_invFun :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

/-- The bicollar of a gluing, times the circle, is a local diffeomorphism at the points of the
seam. -/
theorem isLocalDiffeomorphAt_bicollarProdCircle (hY : IsGluing Y₁ Y₂ Y k₁ k₂) (n : N.carrier)
    (z : Circle) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 m).prod (𝓡 1))) ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞
      (bicollarProdCircle Y₁ Y₂ k₁ k₂) (0, (n, z)) := by
  have h1 : IsLocalDiffeomorphAt ((𝓘(ℝ, ℝ).prod (𝓡 m)).prod (𝓡 1)) ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞
      (Prod.map (bicollar Y₁ Y₂ k₁ k₂) (id : Circle → Circle)) (((0 : ℝ), n), z) :=
    (hY.isLocalDiffeomorphAt_bicollar n).prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph z)
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 m).prod (𝓡 1)))
      ((𝓘(ℝ, ℝ).prod (𝓡 m)).prod (𝓡 1)) ∞
      (lineProdCircleAssoc N).symm (0, (n, z)) :=
    (lineProdCircleAssoc N).symm.isLocalDiffeomorph _
  exact IsLocalDiffeomorphAt.comp ((𝓡∂ (m + 1)).prod (𝓡 1)) (Y.carrier × Circle) h2 h1

/-- If the identifications of `B₁` with `Y₁ × S¹` and of `B₂` with `Y₂ × S¹` carry the common
end of `B₁` and `B₂` to the common end of `Y₁` and `Y₂` times the circle in the same way, then
the two maps `B₁ → Y × S¹` and `B₂ → Y × S¹` agree along the seam. -/
theorem prodCircle_compat (hY : IsGluing Y₁ Y₂ Y k₁ k₂)
    (hout : ∀ q : S'.carrier, ψ₁ (B₁.outCollar (halfLineMk 0, q)) =
      (Y₁.outCollar (halfLineMk 0, (e' q).1), (e' q).2))
    (hin : ∀ q : S'.carrier, ψ₂ (B₂.inCollar (halfLineMk 0, q)) =
      (Y₂.inCollar (halfLineMk 0, (e' q).1), (e' q).2)) (y : S'.carrier) :
    Prod.map k₁ (id : Circle → Circle) (ψ₁ (B₁.outCollar (halfLineMk 0, y))) =
      Prod.map k₂ (id : Circle → Circle) (ψ₂ (B₂.inCollar (halfLineMk 0, y))) := by
  rw [hout, hin]
  exact Prod.ext ((hY.eq_iff _ _).mpr ⟨(e' y).1, rfl, rfl⟩) rfl

/-- A point of `B₁` whose image in `Y₁ × S¹` lies over the outgoing boundary of `Y₁` is a point
of the outgoing boundary of `B₁`. -/
theorem eq_outCollar_of_prodCircle
    (hout : ∀ q : S'.carrier, ψ₁ (B₁.outCollar (halfLineMk 0, q)) =
      (Y₁.outCollar (halfLineMk 0, (e' q).1), (e' q).2)) {w : B₁.carrier} {n : N.carrier}
    (hw : (ψ₁ w).1 = Y₁.outCollar (halfLineMk 0, n)) :
    w = B₁.outCollar (halfLineMk 0, e'.symm (n, (ψ₁ w).2)) := by
  refine ψ₁.injective (?_ : ψ₁ w = ψ₁ (B₁.outCollar (halfLineMk 0, e'.symm (n, (ψ₁ w).2))))
  rw [hout, e'.apply_symm_apply]
  exact Prod.ext hw rfl

/-- A point of `B₂` whose image in `Y₂ × S¹` lies over the incoming boundary of `Y₂` is a point
of the incoming boundary of `B₂`. -/
theorem eq_inCollar_of_prodCircle
    (hin : ∀ q : S'.carrier, ψ₂ (B₂.inCollar (halfLineMk 0, q)) =
      (Y₂.inCollar (halfLineMk 0, (e' q).1), (e' q).2)) {w : B₂.carrier} {n : N.carrier}
    (hw : (ψ₂ w).1 = Y₂.inCollar (halfLineMk 0, n)) :
    w = B₂.inCollar (halfLineMk 0, e'.symm (n, (ψ₂ w).2)) := by
  refine ψ₂.injective (?_ : ψ₂ w = ψ₂ (B₂.inCollar (halfLineMk 0, e'.symm (n, (ψ₂ w).2))))
  rw [hin, e'.apply_symm_apply]
  exact Prod.ext hw rfl

/-- **Gluing of products with the circle.**  Let `X` be a gluing of the bordisms `B₁` and `B₂`, and
`Y` a gluing of the bordisms `Y₁` and `Y₂` of one dimension less.  If `B₁` is identified with
`Y₁ × S¹` and `B₂` with `Y₂ × S¹` by orientation-preserving diffeomorphisms which, near the
common end, carry the collars of `B₁` and `B₂` to the collars of `Y₁` and `Y₂` times the circle,
for one identification `e'` of the common end with `N × S¹`, then the two identifications glue
to an orientation-preserving diffeomorphism from `X` onto `Y × S¹`. -/
theorem exists_diffeomorph_prodCircle (hX : IsGluing B₁ B₂ X j₁ j₂) (hY : IsGluing Y₁ Y₂ Y k₁ k₂)
    (hψ₁ : B₁.orientation.Preserves (Y₁.orientation.prod Surface.circleOrientation) ψ₁)
    (hψ₂ : B₂.orientation.Preserves (Y₂.orientation.prod Surface.circleOrientation) ψ₂)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (q : S'.carrier), t.1 0 < ε →
      ψ₁ (B₁.outCollar (t, q)) = (Y₁.outCollar (t, (e' q).1), (e' q).2))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : EuclideanHalfSpace 1) (q : S'.carrier), t.1 0 < ε →
      ψ₂ (B₂.inCollar (t, q)) = (Y₂.inCollar (t, (e' q).1), (e' q).2)) :
    ∃ ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ (m + 1)).prod (𝓡 1)⟯ Y.carrier × Circle,
      X.orientation.Preserves (Y.orientation.prod Surface.circleOrientation) ψ ∧
      (∀ w, ψ (j₁ w) = (k₁ (ψ₁ w).1, (ψ₁ w).2)) ∧ ∀ w, ψ (j₂ w) = (k₂ (ψ₂ w).1, (ψ₂ w).2) := by
  obtain ⟨ε₁, hε₁, hout⟩ := hout
  obtain ⟨ε₂, hε₂, hin⟩ := hin
  have h0 : (halfLineMk 0).1 0 = 0 := by
    have := halfLineCoord_mk 0
    simpa [halfLineCoord] using this
  have hout0 : ∀ q : S'.carrier, ψ₁ (B₁.outCollar (halfLineMk 0, q)) =
      (Y₁.outCollar (halfLineMk 0, (e' q).1), (e' q).2) :=
    fun q => hout _ q (by rw [h0]; exact hε₁)
  have hin0 : ∀ q : S'.carrier, ψ₂ (B₂.inCollar (halfLineMk 0, q)) =
      (Y₂.inCollar (halfLineMk 0, (e' q).1), (e' q).2) :=
    fun q => hin _ q (by rw [h0]; exact hε₂)
  let f₁ : B₁.carrier → Y.carrier × Circle := Prod.map k₁ (id : Circle → Circle) ∘ ψ₁
  let f₂ : B₂.carrier → Y.carrier × Circle := Prod.map k₂ (id : Circle → Circle) ∘ ψ₂
  have hf : ∀ y, f₁ (B₁.outCollar (halfLineMk 0, y)) = f₂ (B₂.inCollar (halfLineMk 0, y)) :=
    prodCircle_compat hY hout0 hin0
  -- off the seams
  have hoff₁ : ∀ w, w ∉ B₁.outCollar '' {p | p.1.1 0 = 0} →
      (ψ₁ w).1 ∉ Y₁.outCollar '' {p | p.1.1 0 = 0} := by
    intro w hw hmem
    obtain ⟨n, hn⟩ := (mem_outSeam_iff Y₁ _).mp hmem
    exact hw ((mem_outSeam_iff B₁ w).mpr ⟨_, eq_outCollar_of_prodCircle hout0 hn⟩)
  have hoff₂ : ∀ w, w ∉ B₂.inCollar '' {p | p.1.1 0 = 0} →
      (ψ₂ w).1 ∉ Y₂.inCollar '' {p | p.1.1 0 = 0} := by
    intro w hw hmem
    obtain ⟨n, hn⟩ := (mem_inSeam_iff Y₂ _).mp hmem
    exact hw ((mem_inSeam_iff B₂ w).mpr ⟨_, eq_inCollar_of_prodCircle hin0 hn⟩)
  have hk₁ : ∀ w, w ∉ B₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ (m + 1)).prod (𝓡 1)) ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞
        (Prod.map k₁ (id : Circle → Circle)) (ψ₁ w) := fun w hw =>
    (hY.isLocalDiffeomorphAt_left _ (hoff₁ w hw)).prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)
  have hk₂ : ∀ w, w ∉ B₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ (m + 1)).prod (𝓡 1)) ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞
        (Prod.map k₂ (id : Circle → Circle)) (ψ₂ w) := fun w hw =>
    (hY.isLocalDiffeomorphAt_right _ (hoff₂ w hw)).prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)
  have hloc₁ : ∀ w, w ∉ B₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1 + 1)) ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞ f₁ w := fun w hw =>
    IsLocalDiffeomorphAt.comp ((𝓡∂ (m + 1)).prod (𝓡 1)) (Y.carrier × Circle)
      (ψ₁.isLocalDiffeomorph w) (hk₁ w hw)
  have hloc₂ : ∀ w, w ∉ B₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1 + 1)) ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞ f₂ w := fun w hw =>
    IsLocalDiffeomorphAt.comp ((𝓡∂ (m + 1)).prod (𝓡 1)) (Y.carrier × Circle)
      (ψ₂.isLocalDiffeomorph w) (hk₂ w hw)
  have hpres₁ : ∀ w, w ∉ B₁.outCollar '' {p | p.1.1 0 = 0} →
      B₁.orientation.PreservesAt (Y.orientation.prod Surface.circleOrientation) f₁ w := by
    intro w hw
    have hk : (Y₁.orientation.prod Surface.circleOrientation).PreservesAt
        (Y.orientation.prod Surface.circleOrientation) (Prod.map k₁ (id : Circle → Circle))
        (ψ₁ w) :=
      Manifold.Orientation.PreservesAt.prodMap (hY.preservesAt_left _ (hoff₁ w hw))
        (Surface.circleOrientation.preservesAt_id _)
        ((hY.isLocalDiffeomorphAt_left _ (hoff₁ w hw)).mdifferentiableAt (by simp))
        mdifferentiableAt_id
    exact Manifold.Orientation.PreservesAt.comp hk (hψ₁ w)
      ((hk₁ w hw).mdifferentiableAt (by simp)) (ψ₁.mdifferentiable (by simp) w)
  have hpres₂ : ∀ w, w ∉ B₂.inCollar '' {p | p.1.1 0 = 0} →
      B₂.orientation.PreservesAt (Y.orientation.prod Surface.circleOrientation) f₂ w := by
    intro w hw
    have hk : (Y₂.orientation.prod Surface.circleOrientation).PreservesAt
        (Y.orientation.prod Surface.circleOrientation) (Prod.map k₂ (id : Circle → Circle))
        (ψ₂ w) :=
      Manifold.Orientation.PreservesAt.prodMap (hY.preservesAt_right _ (hoff₂ w hw))
        (Surface.circleOrientation.preservesAt_id _)
        ((hY.isLocalDiffeomorphAt_right _ (hoff₂ w hw)).mdifferentiableAt (by simp))
        mdifferentiableAt_id
    exact Manifold.Orientation.PreservesAt.comp hk (hψ₂ w)
      ((hk₂ w hw).mdifferentiableAt (by simp)) (ψ₂.mdifferentiable (by simp) w)
  -- the seam
  have hseam : ∀ y, IsLocalDiffeomorphAt (𝓡∂ (m + 1 + 1)) ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞
      (hX.desc f₁ f₂) (j₁ (B₁.outCollar (halfLineMk 0, y))) := by
    intro y
    refine hX.isLocalDiffeomorphAt_desc_seam hf y ?_
    have hev : bicollarProdCircle Y₁ Y₂ k₁ k₂ ∘ Prod.map (id : ℝ → ℝ) e' =ᶠ[𝓝 ((0 : ℝ), y)]
        bicollar B₁ B₂ f₁ f₂ := by
      have hopen : IsOpen {p : ℝ × S'.carrier | |p.1| < min ε₁ ε₂} :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      have hmem : ((0 : ℝ), y) ∈ {p : ℝ × S'.carrier | |p.1| < min ε₁ ε₂} := by
        change |(0 : ℝ)| < min ε₁ ε₂
        rw [abs_zero]
        exact lt_min hε₁ hε₂
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hp' : |p.1| < min ε₁ ε₂ := hp
      have hL : (bicollarProdCircle Y₁ Y₂ k₁ k₂ ∘ Prod.map (id : ℝ → ℝ) e') p =
          (bicollar Y₁ Y₂ k₁ k₂ (p.1, (e' p.2).1), (e' p.2).2) := rfl
      rw [hL]
      by_cases hs : p.1 ≤ 0
      · have ht : (halfLineMk (-p.1)).1 0 < ε₁ := by
          have h1 : halfLineCoord (halfLineMk (-p.1)) = -p.1 :=
            halfLineCoord_mk_of_nonneg (by linarith)
          have h2 : -p.1 ≤ |p.1| := neg_le_abs p.1
          have h3 := min_le_left ε₁ ε₂
          change halfLineCoord (halfLineMk (-p.1)) < ε₁
          linarith
        have hB : bicollar B₁ B₂ f₁ f₂ p = f₁ (B₁.outCollar (halfLineMk (-p.1), p.2)) := by
          unfold bicollar
          rw [if_pos hs]
        have hYb : bicollar Y₁ Y₂ k₁ k₂ (p.1, (e' p.2).1) =
            k₁ (Y₁.outCollar (halfLineMk (-p.1), (e' p.2).1)) := by
          unfold bicollar
          rw [if_pos hs]
        rw [hB, hYb]
        change _ = Prod.map k₁ (id : Circle → Circle) (ψ₁ (B₁.outCollar (halfLineMk (-p.1), p.2)))
        rw [hout _ _ ht]
        rfl
      · have hs' : 0 < p.1 := not_le.mp hs
        have ht : (halfLineMk p.1).1 0 < ε₂ := by
          have h1 : halfLineCoord (halfLineMk p.1) = p.1 :=
            halfLineCoord_mk_of_nonneg hs'.le
          have h2 : p.1 ≤ |p.1| := le_abs_self p.1
          have h3 := min_le_right ε₁ ε₂
          change halfLineCoord (halfLineMk p.1) < ε₂
          linarith
        have hB : bicollar B₁ B₂ f₁ f₂ p = f₂ (B₂.inCollar (halfLineMk p.1, p.2)) := by
          unfold bicollar
          rw [if_neg hs]
        have hYb : bicollar Y₁ Y₂ k₁ k₂ (p.1, (e' p.2).1) =
            k₂ (Y₂.inCollar (halfLineMk p.1, (e' p.2).1)) := by
          unfold bicollar
          rw [if_neg hs]
        rw [hB, hYb]
        change _ = Prod.map k₂ (id : Circle → Circle) (ψ₂ (B₂.inCollar (halfLineMk p.1, p.2)))
        rw [hin _ _ ht]
        rfl
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ hev
    have hd : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) (𝓘(ℝ, ℝ).prod ((𝓡 m).prod (𝓡 1))) ∞
        (Prod.map (id : ℝ → ℝ) e') ((0 : ℝ), y) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap (e'.isLocalDiffeomorph y)
    exact IsLocalDiffeomorphAt.comp ((𝓡∂ (m + 1)).prod (𝓡 1)) (Y.carrier × Circle) hd
      (isLocalDiffeomorphAt_bicollarProdCircle hY (e' y).1 (e' y).2)
  have hloc : IsLocalDiffeomorph (𝓡∂ (m + 1 + 1)) ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞ (hX.desc f₁ f₂) := by
    intro x
    rcases hX.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ B₁.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_outSeam_iff B₁ w).mp hw
        exact hseam y
      · exact hX.isLocalDiffeomorphAt_desc_left hw (hloc₁ w hw)
    · by_cases hw : w ∈ B₂.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_inSeam_iff B₂ w).mp hw
        have h1 : j₂ (B₂.inCollar (halfLineMk 0, y)) = j₁ (B₁.outCollar (halfLineMk 0, y)) :=
          ((hX.eq_iff _ _).mpr ⟨y, rfl, rfl⟩).symm
        rw [h1]
        exact hseam y
      · exact hX.isLocalDiffeomorphAt_desc_right hf hw (hloc₂ w hw)
  have hinj : Injective (hX.desc f₁ f₂) := by
    refine hX.injective_desc hf ?_ ?_ ?_
    · exact (hY.injective_left.prodMap injective_id).comp ψ₁.injective
    · exact (hY.injective_right.prodMap injective_id).comp ψ₂.injective
    · intro w₁ w₂ h12
      have h1 : k₁ (ψ₁ w₁).1 = k₂ (ψ₂ w₂).1 := congrArg Prod.fst h12
      have h2 : (ψ₁ w₁).2 = (ψ₂ w₂).2 := congrArg Prod.snd h12
      obtain ⟨n, hn₁, hn₂⟩ := (hY.eq_iff _ _).mp h1
      refine ⟨e'.symm (n, (ψ₁ w₁).2), eq_outCollar_of_prodCircle hout0 hn₁, ?_⟩
      rw [h2]
      exact eq_inCollar_of_prodCircle hin0 hn₂
  have hsurj : Surjective (hX.desc f₁ f₂) := by
    rintro ⟨a, z⟩
    have hmem : (a, z) ∈ range (hX.desc f₁ f₂) := by
      rw [hX.range_desc hf]
      rcases hY.exists_eq a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · refine Or.inl ⟨ψ₁.symm (b, z), ?_⟩
        change Prod.map k₁ id (ψ₁ (ψ₁.symm (b, z))) = _
        rw [ψ₁.apply_symm_apply]
        rfl
      · refine Or.inr ⟨ψ₂.symm (b, z), ?_⟩
        change Prod.map k₂ id (ψ₂ (ψ₂.symm (b, z))) = _
        rw [ψ₂.apply_symm_apply]
        rfl
    exact hmem
  have hleft : ∀ w, w ∉ B₁.outCollar '' {p | p.1.1 0 = 0} →
      X.orientation.PreservesAt (Y.orientation.prod Surface.circleOrientation) (hX.desc f₁ f₂)
        (j₁ w) := by
    intro w hw
    refine Manifold.Orientation.PreservesAt.of_comp_right (hX.preservesAt_left w hw) ?_
      ((hloc (j₁ w)).mdifferentiableAt (by simp))
      ((hX.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))
    have h1 : hX.desc f₁ f₂ ∘ j₁ = f₁ := funext (hX.desc_left f₁ f₂)
    rw [h1]
    exact hpres₁ w hw
  have hright : ∀ w, w ∉ B₂.inCollar '' {p | p.1.1 0 = 0} →
      X.orientation.PreservesAt (Y.orientation.prod Surface.circleOrientation) (hX.desc f₁ f₂)
        (j₂ w) := by
    intro w hw
    refine Manifold.Orientation.PreservesAt.of_comp_right (hX.preservesAt_right w hw) ?_
      ((hloc (j₂ w)).mdifferentiableAt (by simp))
      ((hX.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp))
    have h1 : hX.desc f₁ f₂ ∘ j₂ = f₂ := funext (hX.desc_right hf)
    rw [h1]
    exact hpres₂ w hw
  have hpseam : ∀ y, X.orientation.PreservesAt (Y.orientation.prod Surface.circleOrientation)
      (hX.desc f₁ f₂) (j₁ (B₁.outCollar (halfLineMk 0, y))) := by
    intro y
    refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) (hloc _) ?_
    refine closure_mono ?_ (hX.seam_mem_closure y)
    rintro _ ⟨w, hw, rfl⟩
    exact hright w hw
  have hpres : X.orientation.Preserves (Y.orientation.prod Surface.circleOrientation)
      (hX.desc f₁ f₂) := by
    intro x
    rcases hX.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ B₁.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_outSeam_iff B₁ w).mp hw
        exact hpseam y
      · exact hleft w hw
    · by_cases hw : w ∈ B₂.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (mem_inSeam_iff B₂ w).mp hw
        have h1 : j₂ (B₂.inCollar (halfLineMk 0, y)) = j₁ (B₁.outCollar (halfLineMk 0, y)) :=
          ((hX.eq_iff _ _).mpr ⟨y, rfl, rfl⟩).symm
        rw [h1]
        exact hpseam y
      · exact hright w hw
  exact ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩, hpres, fun w => hX.desc_left f₁ f₂ w,
    fun w => hX.desc_right hf w⟩

end ProdCircle

end IsGluing

end BordismB
