/-
Isotopies of half-planes beside one another and turned half-planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.RowMoves
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripStages

/-!
# Half-planes moved and turned

Two planes are moved into half-planes, each in its own plane, by strips. A turned half-plane is
contracted to the plane along the turned isotopies, so turning the half-plane of the right unit to
that of the left one is homotopic to shrinking back and growing again.

## Main definitions

* `FactorizationHomology.Bridge.stripPair`: two isotopies of half-planes beside one another.

## Main results

* `FactorizationHomology.Bridge.pathClass_unitTurn`.
* `FactorizationHomology.Bridge.isAxial_spreadConfig_standard`.
-/

universe u

open CategoryTheory
open scoped unitInterval Real

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {l m n : ℕ}

/-- A standard configuration, with the planes in order, is in a row. -/
theorem isAxial_spreadConfig_standard (c : Canon.DiscConfiguration m n)
    (hm : StrictMono c.target) (hc : ∀ i, c.centre i = 0) (hs : ∀ i, c.scale i = 1) :
    IsAxial (spreadConfig c) :=
  isAxial_spreadConfig c hm.monotone 0 1 (fun i => by simp [hc]) (fun i => by simp [hs])
    (fun _ => one_pos) fun _ _ h e => absurd e (hm h).ne

/-- Two planes moved towards half-planes, each in its own plane. -/
def stripPair (a b : IncreasingMap) (t : I) : PlanesEmbedding 2 2 :=
  strips id (fun i => IncreasingMap.mix t .id (![a, b] i)) fun _ _ h e => absurd e h.ne

theorem isTame_stripPair (a b : IncreasingMap) : IsTame (stripPair a b) :=
  isTame_strips_mix _ _ _ continuous_id _

theorem isAxial_stripPair (a b : IncreasingMap) (t : I) : IsAxial (stripPair a b t) :=
  isAxial_strips _ _ _ monotone_id fun _ _ h e => absurd e h.ne

theorem stripPair_zero (a b : IncreasingMap) : stripPair a b 0 = PlanesEmbedding.refl 2 := by
  refine eq_of_complexMap rfl fun i z => ?_
  rw [stripPair, complexMap_strips]
  simp [complexMap, PlanesEmbedding.refl, Complex.re_add_im]

theorem stripPair_comp_planeProj (a b : IncreasingMap) (t : I) (j : Fin 2) :
    (stripPair a b t).toHom.{u} ≫ planeProj j =
      planeProj j ≫ (unitIsotopy (![a, b] j) t).toHom :=
  toHom_comp_planeProj_eq_pick _ _ (Function.injective_of_subsingleton _) (fun _ => rfl)
    (fun i h e => h 0 e.symm) fun k => map_eq_of_complexMap (funext fun z => by
      rw [stripPair, unitIsotopy, complexMap_strips, complexMap_strips])

/-- The isotopy of a half-plane, turned. -/
def turnedIsotopy (a : IncreasingMap) (x : I × I) : PlanesEmbedding 1 1 :=
  (turn 1 (-(π * x.1))).comp ((unitIsotopy a x.2).comp (turn 1 (π * x.1)))

theorem isTame_turnedIsotopy (a : IncreasingMap) : IsTame (turnedIsotopy a) :=
  (isTame_turn (by fun_prop)).comp
    (((isTame_unitIsotopy a).comp_right continuous_snd).comp (isTame_turn (by fun_prop)))

theorem complexMap_turnedIsotopy (a : IncreasingMap) (x : I × I) (i : Fin 1) (z : ℂ) :
    complexMap (turnedIsotopy a x) i z = Complex.exp ((π * x.1 : ℝ) * Complex.I) *
      complexMap (unitIsotopy a x.2) i (Complex.exp ((-(π * x.1) : ℝ) * Complex.I) * z) := by
  have hi : ∀ θ, (turn 1 θ).index = id := fun θ => rfl
  simp [turnedIsotopy, complexMap_comp, complexMap_turn, hi]

theorem turnedIsotopy_zero (a : IncreasingMap) (s : I) :
    turnedIsotopy a (0, s) = unitIsotopy a s :=
  eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
    simp [complexMap_turnedIsotopy]

theorem turnedIsotopy_one {a b : IncreasingMap} (h : ∀ x, b x = -a (-x)) (s : I) :
    turnedIsotopy a (1, s) = unitIsotopy b s :=
  eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
    rw [complexMap_turnedIsotopy, unitIsotopy, unitIsotopy, complexMap_strips, complexMap_strips]
    simp [Complex.exp_neg, Complex.exp_pi_mul_I, h]
    ring

theorem turnedIsotopy_start (a : IncreasingMap) (θ : I) :
    turnedIsotopy a (θ, 0) = PlanesEmbedding.refl 1 :=
  eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
    rw [complexMap_turnedIsotopy, unitIsotopy_zero]
    simp [complexMap, PlanesEmbedding.refl, Complex.exp_neg]

/-- Growing a half-plane and turning it is homotopic to growing the opposite one. -/
theorem pathClass_unitTurn {a b : IncreasingMap} (h : ∀ x, b x = -a (-x))
    {x y z : planes.{u} 1 ⟶ planes.{u} 1} (p : Path x y) (q : Path y z) (r : Path x z)
    (hp : ∀ t, p t = (unitIsotopy a t).toHom) (hq : ∀ t, q t = (turnedIsotopy a (t, 1)).toHom)
    (hr : ∀ t, r t = (unitIsotopy b t).toHom) :
    pathClass p ≫ pathClass q = pathClass r := by
  have hK := isTame_turnedIsotopy a
  have hKc : Continuous fun x => (turnedIsotopy a x).toHom.{u} :=
    PlanesEmbedding.continuous_toHom (turnedIsotopy a) (turnedIsotopy a (0, 0)).index
      (fun x => funext (hK.index_eq x (0, 0))) (continuous_planesMap hK)
  have hx : x = (PlanesEmbedding.refl 1).toHom := by
    rw [← p.source, hp, unitIsotopy_zero]
  rw [← pathClass_trans]
  refine pathClass_eq (((Canon.trans_homotopic_trans_of_square
    ⟨fun x => (turnedIsotopy a x).toHom, hKc⟩ (Path.refl x) q p r (fun t => ?_) hq
    (fun s => (hp s).trans (congrArg _ (turnedIsotopy_zero a s).symm))
    fun s => (hr s).trans (congrArg _ (turnedIsotopy_one h s).symm)).symm).trans ?_)
  · rw [Path.refl_apply, hx]
    exact (congrArg PlanesEmbedding.toHom (turnedIsotopy_start a t)).symm
  · exact ⟨Path.Homotopy.reflTrans r⟩

theorem exp_eq_neg_negExp (x : ℝ) :
    IncreasingMap.exp x = -IncreasingMap.negExp (-x) := by
  simp

theorem negExp_eq_neg_exp (x : ℝ) :
    IncreasingMap.negExp x = -IncreasingMap.exp (-x) := by
  simp

/-- The unit on the left during the braiding is the turned right half-plane. -/
theorem unitLeftMap_comp_braidIsotopy (t : I) :
    unitLeftMap.comp (braidIsotopy t) = turnedIsotopy .exp (t, 1) :=
  eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
    have hi : ∀ θ, (turn 2 θ).index = id := fun θ => rfl
    have hu : unitLeftMap.index = fun _ => 1 := rfl
    have hz : ∀ z, complexMap unitLeftMap i z = z := fun z => by
      rw [unitLeftMap, complexMap_strips]
      simp [Complex.re_add_im]
    simp [complexMap_turnedIsotopy, braidIsotopy, complexMap_comp, complexMap_turn, hi, hu,
      hz, unitIsotopy, mulMap, complexMap_strips, -Complex.ofReal_exp]

/-- The unit on the right during the braiding is the turned left half-plane. -/
theorem unitRightMap_comp_braidIsotopy (t : I) :
    unitRightMap.comp (braidIsotopy t) = turnedIsotopy .negExp (t, 1) :=
  eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
    have hi : ∀ θ, (turn 2 θ).index = id := fun θ => rfl
    have hu : unitRightMap.index = fun _ => 0 := rfl
    have hz : ∀ z, complexMap unitRightMap i z = z := fun z => by
      rw [unitRightMap, complexMap_strips]
      simp [Complex.re_add_im]
    simp [complexMap_turnedIsotopy, braidIsotopy, complexMap_comp, complexMap_turn, hi, hu,
      hz, unitIsotopy, mulMap, complexMap_strips, -Complex.ofReal_exp]

end FactorizationHomology.Bridge

end
