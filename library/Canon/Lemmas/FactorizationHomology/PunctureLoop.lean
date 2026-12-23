/-
The loop of a disc around a puncture of a surface.
-/
import Canon.Lemmas.FactorizationHomology.PuncturePlane
import Canon.Lemmas.FactorizationHomology.CollarPush
import Canon.Lemmas.FactorizationHomology.LoopTime
import Canon.Lemmas.FactorizationHomology.SingleHom

/-!
# The loop of a disc around a puncture

Let `e` be a chart of a surface at a point `x`.  Two discs are attached near `x` along the
collar of the puncture, the second nearer to `x`; the loop moves the second one once around
`x`, counterclockwise in the chart and without turning it, while the first one stays.

* `Mfld2Op.twoNearHom`: the two discs, shrunk, at the angle `θ` of the loop.
* `Mfld2Op.nearDisjoint_loop`: they are disjoint at every time of the loop.
-/

universe u

open CategoryTheory
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

open IncreasingMap

namespace Surface

/-- The squared distance from the origin of a point of the plane. -/
def sqDist (p : Surface.plane.{u} false) : ℝ :=
  ModelDisk.toPlane p 0 ^ 2 + ModelDisk.toPlane p 1 ^ 2

theorem sqDist_planeRot (θ : ℝ) (p : Surface.plane.{u} false) :
    sqDist ((Surface.forget false).map (planeRot θ) p) = sqDist p := by
  change (Real.cos θ * ModelDisk.toPlane p 0 - Real.sin θ * ModelDisk.toPlane p 1) ^ 2 +
    (Real.sin θ * ModelDisk.toPlane p 0 + Real.cos θ * ModelDisk.toPlane p 1) ^ 2 = _
  unfold sqDist
  linear_combination
    (ModelDisk.toPlane p 0 ^ 2 + ModelDisk.toPlane p 1 ^ 2) * Real.cos_sq_add_sin_sq θ

theorem sqDist_punctureMap (q : Surface.plane.{u} false) :
    sqDist ((Surface.forget false).map punctureMap q) =
      Real.exp (-(ModelDisk.toPlane q 0 + ModelDisk.toPlane q 1 ^ 2)) ^ 2 *
        (1 + Real.arctan (ModelDisk.toPlane q 1) ^ 2) := by
  unfold sqDist
  rw [toPlane_punctureMap]
  simp
  ring

/-- The first disc of the loop stays farther from the origin than the second. -/
theorem sqDist_lt {q₁ q₂ : Surface.plane.{u} false} (h₁ : ModelDisk.toPlane q₁ 0 < 2)
    (h₁' : |ModelDisk.toPlane q₁ 1| < 1) (h₂ : 10 < ModelDisk.toPlane q₂ 0) :
    sqDist ((Surface.forget false).map punctureMap q₂) <
      sqDist ((Surface.forget false).map punctureMap q₁) := by
  rw [sqDist_punctureMap, sqDist_punctureMap]
  set a := ModelDisk.toPlane q₁ 0 + ModelDisk.toPlane q₁ 1 ^ 2
  set b := ModelDisk.toPlane q₂ 0 + ModelDisk.toPlane q₂ 1 ^ 2
  have ha : a < 3 := by
    have := abs_lt.1 h₁'
    nlinarith
  have hb : 10 < b := h₂.trans_le (le_add_of_nonneg_right (sq_nonneg _))
  have he : Real.exp (-b) * 8 ≤ Real.exp (-a) := by
    have h : (8 : ℝ) ≤ Real.exp (b - a) := (by linarith : (8 : ℝ) ≤ b - a + 1).trans
      (Real.add_one_le_exp _)
    calc Real.exp (-b) * 8 ≤ Real.exp (-b) * Real.exp (b - a) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = Real.exp (-a) := by rw [← Real.exp_add]; ring_nf
  have hc : Real.arctan (ModelDisk.toPlane q₂ 1) ^ 2 < 4 := by
    have h1 := Real.arctan_lt_pi_div_two (ModelDisk.toPlane q₂ 1)
    have h2 := Real.neg_pi_div_two_lt_arctan (ModelDisk.toPlane q₂ 1)
    have h3 := Real.pi_le_four
    nlinarith
  have h5 := Real.exp_pos (-b)
  have h6 : (Real.exp (-b) * 8) ^ 2 ≤ Real.exp (-a) ^ 2 := pow_le_pow_left₀ (by positivity) he 2
  nlinarith [sq_nonneg (Real.exp (-a) * Real.arctan (ModelDisk.toPlane q₁ 1))]

/-- A rotation whose angle has cosine `1` and sine `0` is the identity. -/
theorem planeRot_eq_id {θ : ℝ} (hc : Real.cos θ = 1) (hs : Real.sin θ = 0) :
    planeRot.{u} θ = 𝟙 _ := by
  refine (planeHom_congr ?_ _ _ _ contDiff_id Function.injective_id
    PlaneMap.det_fderiv_id_pos).trans (planeHom_id _ _ _)
  funext p
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [PlaneMap.rot, hc, hs]

end Surface

namespace Mfld2Op

open Surface

variable {S : Surface.{u} false}

/-- The family of two planes. -/
abbrev twoPlanes : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) :=
  Fam.pair _ _ (Surface.plane.{u} false) (Surface.plane.{u} false)

/-- The embeddings of two discs near a point: the first by a rectangle in the collar of the
puncture, the second by a rectangle that is moved by the angle `θ` around the point without
being turned. -/
def nearComponent (e : Surface.plane.{u} false ⟶ S) (a₁ b a₂ : IncreasingMap) (θ : ℝ) :
    ∀ i : Fin 2, twoPlanes.2 i ⟶ S
  | 0 => planeProd a₁ b ≫ punctureMap ≫ e
  | 1 => planeRot (-θ) ≫ planeProd a₂ b ≫ punctureMap ≫ planeRot θ ≫ e

/-- The condition under which the two discs are disjoint: they are separated in the collar,
or one stays in it and the other runs around nearer to the point. -/
def NearDisjoint (a₁ b a₂ : IncreasingMap) (θ : ℝ) : Prop :=
  ((Real.cos θ = 1 ∧ Real.sin θ = 0) ∧ ∀ x y, a₁ x < a₂ y) ∨ ((∀ x, a₁ x < 2) ∧ (∀ y, |b y| < 1) ∧ ∀ x, 10 < a₂ x)

theorem nearComponent_ne (e : Surface.plane.{u} false ⟶ S) {a₁ b a₂ : IncreasingMap} {θ : ℝ}
    (h : NearDisjoint a₁ b a₂ θ) (x x' : Surface.plane.{u} false) :
    (Surface.forget false).map (planeProd a₁ b ≫ punctureMap ≫ e) x ≠
      (Surface.forget false).map
        (planeRot (-θ) ≫ planeProd a₂ b ≫ punctureMap ≫ planeRot θ ≫ e) x' := by
  intro he
  rcases h with ⟨hθ, h⟩ | ⟨h₁, hb, h₂⟩
  · rw [planeRot_eq_id (by rw [Real.cos_neg]; exact hθ.1) (by rw [Real.sin_neg, hθ.2, neg_zero]),
      planeRot_eq_id hθ.1 hθ.2, Category.id_comp, Category.id_comp] at he
    exact Set.disjoint_left.1
      (disjoint_range_planeProd_of_fst (b := b) (b' := b) fun x y => (h x y).ne)
      ⟨x, rfl⟩ ⟨x', (injective_forget_false_map punctureMap
        (injective_forget_false_map e he)).symm⟩
  · have h' : (Surface.forget false).map punctureMap
          ((Surface.forget false).map (planeProd a₁ b) x) =
        (Surface.forget false).map (planeRot θ) ((Surface.forget false).map punctureMap
          ((Surface.forget false).map (planeProd a₂ b)
            ((Surface.forget false).map (planeRot (-θ)) x'))) :=
      injective_forget_false_map e he
    refine (sqDist_lt ?_ ?_ ?_).ne ((sqDist_planeRot θ _).symm.trans (congrArg sqDist h'.symm))
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        (toPlane_forget_map_planeProd a₁ b x)).trans_lt (h₁ _)
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => |v 1|)
        (toPlane_forget_map_planeProd a₁ b x)).trans_lt (hb _)
    · exact (h₂ _).trans_eq (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        (toPlane_forget_map_planeProd a₂ b _)).symm

/-- The two discs near a point, as a morphism of families. -/
def twoNearHom (e : Surface.plane.{u} false ⟶ S) (a₁ b a₂ : IncreasingMap) (θ : ℝ)
    (h : NearDisjoint a₁ b a₂ θ) : twoPlanes.{u} ⟶ single S :=
  Fam.Hom.ofIndexed (fun _ => 0) (nearComponent e a₁ b a₂ θ)
    (fun _ => injective_forget_false_map _) fun i i' hii' x x' => by
      obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
      exact Fam.sigma_mk_ne (nearComponent_ne e h x x')

/-- The two discs as they are attached along the collar. -/
abbrev farMap : IncreasingMap := beyond.comp squeeze

/-- The range of the first coordinate of the second disc during the loop. -/
abbrev nearMap : IncreasingMap := beyond.comp (translate 8)

theorem farMap_lt (x : ℝ) : farMap x < 2 := squeeze_lt _

theorem lt_nearMap (x : ℝ) : 10 < nearMap x := by
  have := two_lt_beyond x
  change 10 < beyond x + 8
  linarith

theorem twoNearHom_congr (e : Surface.plane.{u} false ⟶ S) {a₁ b b' a₂ a₂' : IncreasingMap}
    {θ θ' : ℝ} (hb : b = b') (ha : a₂ = a₂') (hθ : planeRot.{u} θ = planeRot θ')
    (hθ' : planeRot.{u} (-θ) = planeRot (-θ')) (h h') :
    twoNearHom e a₁ b a₂ θ h = twoNearHom e a₁ b' a₂' θ' h' := by
  subst hb ha
  refine Fam.Hom.ofIndexed_congr _ (fun i => ?_) _ _ _ _
  fin_cases i
  · rfl
  · simp only [nearComponent, hθ, hθ']

theorem nearDisjoint_loop (t : ℝ) :
    NearDisjoint farMap (mix (LoopTime.shrink t) IncreasingMap.id bounded)
      (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) := by
  rcases LoopTime.shrink_eq_one_or t with h | h
  · rw [h, mix_one, mix_one]
    exact Or.inr ⟨farMap_lt, abs_bounded_lt, lt_nearMap⟩
  · refine Or.inl ⟨h, fun x y => ?_⟩
    have h1 := lt_mix (t := LoopTime.shrink t) (a := beyond) (b := nearMap) (two_lt_beyond y)
      ((by norm_num : (2 : ℝ) < 10).trans (lt_nearMap y))
    have h2 := farMap_lt x
    linarith

/-- The embeddings of two planes in the last two members of a surface and two planes. -/
def discsComponent (S : Surface.{u} false) :
    ∀ i : Fin 2, twoPlanes.2 i ⟶ (withTwoDisks S).2 (![1, 2] i)
  | 0 => 𝟙 _
  | 1 => 𝟙 _

end Mfld2Op

end FactorizationHomology
