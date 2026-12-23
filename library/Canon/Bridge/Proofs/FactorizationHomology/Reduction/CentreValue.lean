/-
The values of the data on planes at the attachment and at the loop round the centre.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesReadings
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesTurns
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CentreSpin

/-!
# The values at the attachment and round the centre

The attachment of a plane to a plane is joined to the multiplication by strips, so its value is
the tensor product.  The loop round the centre is the attachment turned once clockwise, so its
value is the inverse double braiding, and the clockwise turn of one plane is the inverse twist.

* `attachBack`, `HalfPlane.attachRead`: the value at the attachment.
* `planes_eq_centreLoopPlanes`: the loop round the centre read on planes.
* `HalfPlane.ValComparison.centreLoop_read`, `acts_clockwise`: the values of the loop and turn.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve MonoidalCategory Canon
open FactorizationHomology.Disk2Op
open scoped Real

noncomputable section

namespace FactorizationHomology.Bridge

open IncreasingMap CentreSpin FactorizationHomology.Surface Mfld2Op

universe w u

/-- The strips between those of the attachment and those of the multiplication. -/
def attachStrips (t : unitInterval) : PlanesEmbedding 2 1 :=
  strips (fun _ => 0)
    (fun i => mix t ((![IncreasingMap.squeeze, beyond] : Fin 2 → IncreasingMap) i)
      ((![negExp, exp] : Fin 2 → IncreasingMap) i))
    fun i i' h _ x y => by
      obtain ⟨rfl, rfl⟩ := fin_two_lt h
      exact ((mix_lt (squeeze_lt x) (negExp_neg x)).trans
        (lt_mix (two_lt_beyond y) (exp_pos y))).ne

theorem isTame_attachStrips : IsTame attachStrips :=
  isTame_strips_mix _ _ _ continuous_id _

theorem isAxial_attachStrips (t : unitInterval) : IsAxial (attachStrips t) :=
  isAxial_strips _ _ _ monotone_const fun i i' h _ x y => by
    obtain ⟨rfl, rfl⟩ := fin_two_lt h
    exact (mix_lt (squeeze_lt x) (negExp_neg x)).trans (lt_mix (two_lt_beyond y) (exp_pos y))

theorem attachStrips_zero : attachStrips 0 = attachPlanes := by
  refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
  have hbend : bend 0 = 0 := by simp [bend]
  rw [attachStrips, complexMap_strips, attachPlanes, complexMap_spinEmbedding]
  fin_cases i <;> refine Complex.ext ?_ ?_ <;>
    simp [stateMap, attachState, rectMap, hbend, squeeze_zero_left, IncreasingMap.mix_apply]

theorem attachStrips_one : attachStrips 1 = mulMap := by
  refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
  rw [attachStrips, mulMap, complexMap_strips, complexMap_strips]
  simp

/-- The attachment joined to the multiplication. -/
def attachBack : Path attachPlanes.toHom.{u} mulMap.toHom :=
  (tamePath isTame_attachStrips).cast (congrArg PlanesEmbedding.toHom attachStrips_zero.symm)
    (congrArg PlanesEmbedding.toHom attachStrips_one.symm)

/-- A morphism of two planes in one with the components of the loop round the centre is that
loop. -/
theorem planes_eq_centreLoopPlanes {t : unitInterval} (g : planes.{u} 2 ⟶ planes.{u} 1)
    (h₀ : g.1 0 = Sum.inr ⟨0, Surface.planeProd
      (mix (LoopTime.shrink t) IncreasingMap.squeeze bounded)
      (mix (LoopTime.shrink t) IncreasingMap.id bounded)⟩)
    (h₁ : g.1 1 = Sum.inr ⟨0, Surface.planeProd
      ((mix (LoopTime.shrink t) beyond (boxAround 4)).comp
        (translate (4 * Real.cos (LoopTime.angle t) - 4)))
      ((mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
        (translate (-(4 * Real.sin (LoopTime.angle t)))))⟩) :
    g = centreLoopPlanes t := by
  refine planes_hom_ext (fun i => ?_) fun i => ?_
  · refine Eq.trans ?_ (index_toHom _ i).symm
    change Sum.elim (fun _ => none) (fun p => some p.1) (g.1 i) = _
    fin_cases i
    · exact (congrArg _ h₀).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    · exact (congrArg _ h₁).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  · refine Eq.trans ?_ (planeMemberMap_toHom (spinEmbedding (roundingState (0, t))) i).symm
    change Sum.elim (fun _ => id) (fun p => planeComplexMap p.2) (g.1 i) = _
    fin_cases i
    · exact (congrArg _ h₀).trans (complexMap_centreLoopPlanes_zero.{u} t).symm
    · exact (congrArg _ h₁).trans (complexMap_centreLoopPlanes_one.{u} t).symm

namespace HalfPlane

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

variable (σ ψ) in
/-- The reading at the attachment. -/
def attachRead :
    (Val σ 2 1).obj ⟨planesMor attachPlanes.toHom.{w + 1}⟩ ≅ DiscTuple.merge A.carrier 0 :=
  moveRead (planesPath attachBack) (mulRead σ ψ)

/-- The clockwise double braiding, from the twists. -/
theorem twist_quotient (a b : A.carrier) :
    ((BalancedBraided.twist a).hom ⊗ₘ (BalancedBraided.twist b).hom) ≫
        (BalancedBraided.twist (a ⊗ b)).inv = (β_ b a).inv ≫ (β_ a b).inv := by
  rw [Iso.comp_inv_eq, BalancedBraided.twist_tensor, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- A plane turned once round clockwise acts by the inverse twist. -/
theorem acts_clockwise (δ : Path (𝟙 (planes.{w + 1} 1)) (𝟙 _))
    (hδ : ∀ t : unitInterval, δ t = (turn 1 (-(2 * π * t))).toHom) :
    V.planesPseudo.Acts δ fun x => (twists x).inv := by
  let rot : Path (𝟙 (planes.{w + 1} 1)) (𝟙 _) :=
    (tamePath isTame_rotationIsotopy).cast rotationIsotopy_zero.symm rotationIsotopy_one.symm
  have e : δ = rot.symm := Path.ext (funext fun t => by
    rw [hδ]
    show _ = (turn 1 (2 * π * (unitInterval.symm t : ℝ))).toHom
    refine congrArg PlanesEmbedding.toHom (eq_of_complexMap rfl fun i z => ?_)
    rw [complexMap_turn, complexMap_turn,
      show ((2 * π * (unitInterval.symm t : ℝ) : ℝ) : ℂ) * Complex.I =
          ((-(2 * π * t) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by
        rw [unitInterval.coe_symm_eq]
        push_cast
        ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  rw [e]
  exact PlanesPseudo.Acts.symm (τ := fun x => twists x) (V.acts_rotation rot fun _ => rfl)

/-- The value at the loop round the centre, through the twists. -/
theorem centreLoop_value (x : (planesPower A 2).total) :
    cellApp ((V.planesPseudo.val 2 1).map (X := ⟨attachPlanes.toHom⟩) (Y := ⟨attachPlanes.toHom⟩)
        (Path.Homotopic.Quotient.mk centreLoopPlanes.{w + 1})) x =
      (PrOp.Fam.Hom.functor
          ((V.planesPseudo.val 2 1).obj ⟨attachPlanes.toHom⟩)).map (twists x).hom ≫
        (twists ((PrOp.Fam.Hom.functor
          ((V.planesPseudo.val 2 1).obj ⟨attachPlanes.toHom⟩)).obj x)).inv := by
  rw [Path.Homotopic.Quotient.eq.2 centreLoopPlanes_homotopic.{w + 1}]
  let γ : Path (𝟙 (planes.{w + 1} 2)) (𝟙 _) :=
    (tamePath (H := fun t : unitInterval => turn 2 (2 * π * t)) (isTame_turn (by fun_prop))).cast
      (turn_full (by simp)).symm (turn_full (by simp [Complex.exp_two_pi_mul_I])).symm
  let δ : Path (𝟙 (planes.{w + 1} 1)) (𝟙 _) :=
    (tamePath (H := fun t : unitInterval => turn 1 (-(2 * π * t)))
      (isTame_turn (by fun_prop))).cast
      (turn_full (by simp)).symm
      (turn_full (by simp [Complex.exp_neg, Complex.exp_two_pi_mul_I])).symm
  refine PlanesPseudo.map_conj (V.acts_turn γ fun _ => rfl) (V.acts_clockwise δ fun _ => rfl) _ _
    (fun t => ?_) x
  show (turnedPair (-(2 * π * t)) attachPlanes).toHom = _
  rw [turnedPair, PlanesEmbedding.toHom_comp, PlanesEmbedding.toHom_comp, neg_neg]
  rfl

/-- Read at the attachment, the loop round the centre is the inverse double braiding. -/
theorem centreLoop_read (x : Fin 2 → A.carrier) :
    cellApp ((V.planesPseudo.val 2 1).map (X := ⟨attachPlanes.toHom⟩) (Y := ⟨attachPlanes.toHom⟩)
        (Path.Homotopic.Quotient.mk centreLoopPlanes.{w + 1})) x 0 ≫
          (attachRead σ ψ).hom.app x 0 =
      (attachRead σ ψ).hom.app x 0 ≫ (β_ (x 1) (x 0)).inv ≫ (β_ (x 0) (x 1)).inv := by
  have hm := congrFun ((attachRead σ ψ).hom.naturality (twists (A := A) x).hom) 0
  have hn : ∀ {a b : A.carrier} (f : a ⟶ b),
      (BalancedBraided.twist a).inv ≫ f = f ≫ (BalancedBraided.twist b).inv := fun f => by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, BalancedBraided.twist_naturality]
  refine (congrArg (fun c => c 0 ≫ (attachRead σ ψ).hom.app x 0) (V.centreLoop_value x)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hn _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))))
  exact twist_quotient (x 0) (x 1)

end ValComparison

end HalfPlane

end FactorizationHomology.Bridge

end
