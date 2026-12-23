import Canon.DerivedGeometry.DG.DifferentialsMap
import Canon.Lemmas.DerivedGeometry.DGExamples.KaehlerDifferentials

/-!
# Tests of the maps of differentials

The map sends `D a` to `D (f a)`, and it is the only additive map with this property that is
semilinear over the map of algebras; it keeps the degrees, commutes with the differentials and is
functorial.  For algebras in degree zero it is the map of Kähler differentials.  The map of the
line that squares the coordinate sends `p(x) dx` to `2 x p(x²) dx`, so that it is injective on
differentials and does not reach `dx`.
-/

noncomputable section

namespace DerivedGeometry.DifferentialsMapSanity

open CategoryTheory CommDGAlgCat DG DGExamples Polynomial SatakeTheory.DerivedFoundations

open scoped KaehlerDifferential

section Laws

variable {k : Type} [CommRing k] {A B C : CommDGAlgCat.{0} k} (f : A ⟶ B)

/-- It sends the differential of `a` to that of `f a`. -/
theorem differentialsMap_D (a : A.obj.carrier) :
    differentialsMap f (universalDerivation A a) = universalDerivation B (f.hom.toAlgHom a) :=
  differentialsMap_universalDerivation f a

/-- It is semilinear over the map of algebras. -/
theorem differentialsMap_smul (a : A.obj.carrier) (w : (differentials A).carrier) :
    differentialsMap f (a • w) = f.hom.toAlgHom a • differentialsMap f w := by
  refine Subtype.ext ((map_mul (neighbourhoodHom f) _ _).trans ?_)
  refine congrArg (fun z => z * neighbourhoodHom f w.1) ?_
  show DGQuotient.mk (tensor B B).obj (diagonalSquare B) (tensorMapLinear f f (tm a 1)) = _
  rw [tensorMapLinear_tm, map_one]
  rfl

/-- No other semilinear map sends every `D a` to `D (f a)`. -/
theorem eq_differentialsMap (g : (differentials A).carrier →+ (differentials B).carrier)
    (hg : ∀ (a : A.obj.carrier) w, g (a • w) = f.hom.toAlgHom a • g w)
    (hD : ∀ a, g (universalDerivation A a) = universalDerivation B (f.hom.toAlgHom a)) :
    g = differentialsMap f := by
  refine AddMonoidHom.eq_of_eqOn_dense closure_universalDerivation ?_
  rintro _ ⟨a, b, rfl⟩
  rw [hg, hD, differentialsMap_smul, differentialsMap_D]

/-- The identity gives the identity. -/
theorem differentialsMap_id : differentialsMap (𝟙 A) = AddMonoidHom.id _ :=
  (eq_differentialsMap (𝟙 A) _ (fun _ _ => rfl) fun _ => rfl).symm

/-- A composite gives the composite. -/
theorem differentialsMap_comp (g : B ⟶ C) :
    differentialsMap (f ≫ g) = (differentialsMap g).comp (differentialsMap f) := by
  refine (eq_differentialsMap (f ≫ g) _ (fun a w => ?_) fun a => ?_).symm
  · rw [AddMonoidHom.comp_apply, differentialsMap_smul, differentialsMap_smul]
    rfl
  · rw [AddMonoidHom.comp_apply, differentialsMap_D, differentialsMap_D]
    rfl

/-- It commutes with the differentials. -/
theorem differentialsMap_d (w : (differentials A).carrier) :
    differentialsMap f ((differentials A).d w) = (differentials B).d (differentialsMap f w) := by
  obtain ⟨t, ht⟩ := DGQuotient.mk_surjective w.1
  have h : neighbourhoodHom f ((firstNeighbourhood A).obj.d w.1) =
      (firstNeighbourhood B).obj.d (neighbourhoodHom f w.1) :=
    ht ▸ congrArg (DGQuotient.mk (tensor B B).obj (diagonalSquare B)) ((tensorMap f f).hom.map_d t)
  exact Subtype.ext h

/-- It keeps the degrees. -/
theorem differentialsMap_mem {n : ℤ} {w : (differentials A).carrier}
    (hw : w ∈ (differentials A).deg n) : differentialsMap f w ∈ (differentials B).deg n := by
  obtain ⟨t, ht, e⟩ := (hw : w.1 ∈ (firstNeighbourhood A).obj.deg n)
  exact ⟨_, (tensorMap f f).hom.map_mem ht, congrArg (neighbourhoodHom f) e⟩

end Laws

/-- For algebras in degree zero it is the map of Kähler differentials. -/
theorem differentialsMap_kaehlerEquiv {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (w : Ω[A⁄k]) :
    differentialsMap (ofAlgebraMap (Algebra.algHom k A B)) (kaehlerEquiv k A w) =
      kaehlerEquiv k B (KaehlerDifferential.map k k A B w) := by
  let g : (differentials (ofAlgebra k A)).carrier →+ (differentials (ofAlgebra k B)).carrier :=
    (kaehlerEquiv k B).toAddMonoidHom.comp
      ((KaehlerDifferential.map k k A B).toAddMonoidHom.comp (kaehlerEquiv k A).symm.toAddMonoidHom)
  have hg (v : Ω[A⁄k]) : g (kaehlerEquiv k A v) =
      kaehlerEquiv k B (KaehlerDifferential.map k k A B v) :=
    congrArg (fun v => kaehlerEquiv k B (KaehlerDifferential.map k k A B v))
      ((kaehlerEquiv k A).symm_apply_apply v)
  refine (DFunLike.congr_fun (eq_differentialsMap _ g (fun a v => ?_) fun a => ?_) _).symm.trans
    (hg w)
  · obtain ⟨v, rfl⟩ := (kaehlerEquiv k A).surjective v
    rw [← kaehlerEquiv_smul, hg, hg, map_smul, algebra_compatible_smul B, kaehlerEquiv_smul]
    rfl
  · rw [← kaehlerEquiv_D, hg, KaehlerDifferential.map_D, kaehlerEquiv_D]
    rfl

/-- Squaring the coordinate `x` of the line, as a map `f`, sends `p dx` to `f(p) 2x dx`. -/
theorem differentialsMap_square (p : (line ℚ).obj.carrier) :
    differentialsMap (squareCoordinate ℚ)
        (p • universalDerivation (line ℚ) (lineCoordinate ℚ)) =
      ((squareCoordinate ℚ).hom.toAlgHom p * (2 * lineCoordinate ℚ)) •
        universalDerivation (line ℚ) (lineCoordinate ℚ) := by
  rw [differentialsMap_smul, differentialsMap_D, squareCoordinate_lineCoordinate,
    universalDerivation_lineCoordinate_sq, smul_smul]

/-- So it sends nothing to `dx`, and nothing but zero to zero. -/
theorem differentialsMap_square_ne (w : (differentials (line ℚ)).carrier) :
    differentialsMap (squareCoordinate ℚ) w ≠
        universalDerivation (line ℚ) (lineCoordinate ℚ) ∧
      (differentialsMap (squareCoordinate ℚ) w = 0 → w = 0) := by
  obtain ⟨p, rfl⟩ := (bijective_smul_lineCoordinate ℚ).2 w
  have h := differentialsMap_square p
  have hinj := (bijective_smul_lineCoordinate ℚ).1
  have h₀ := zero_smul (line ℚ).obj.carrier (universalDerivation (line ℚ) (lineCoordinate ℚ))
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h : expand ℚ 2 p * (2 * X) = 1 := hinj ((h.symm.trans e).trans (one_smul _ _).symm)
    simpa using congrArg (eval 0) h
  · have h : expand ℚ 2 p * (2 * X) = 0 := hinj ((h.symm.trans e).trans h₀.symm)
    obtain rfl : p = 0 := (expand_eq_zero two_pos).1 (by simpa using h)
    exact h₀

end DerivedGeometry.DifferentialsMapSanity

end
