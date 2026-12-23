import Canon.AlgebraicGeometry.Hitchin.Map
import Canon.Lemmas.ComplementaryLemmas.CameralPresentation.TraceDet

/-!
# The Chevalley quotient of `2 × 2` matrices

Trace and determinant make the affine plane the categorical quotient of the scheme of `2 × 2`
matrices by conjugation, for all schemes over the base field (`chevalleyQuotient`).
-/

noncomputable section

universe v u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj MatrixGroups

namespace ComplementaryLemmas.CameralPresentation

/-- An invariant morphism is a categorical quotient if every invariant morphism to a scheme over
the base factors uniquely through it. -/
theorem isCategoricalQuotient_of_factors {S : Scheme.{u}} {G Z Y : Over S} {act : G ⊗ Z ⟶ Z}
    {φ : Z ⟶ Y} (h : act ≫ φ = snd G Z ≫ φ)
    (hu : ∀ {W : Over S} (ψ : Z ⟶ W), act ≫ ψ = snd G Z ≫ ψ → ∃! f : Y ⟶ W, φ ≫ f = ψ) :
    IsCategoricalQuotient act φ := by
  refine ⟨h, fun W ψ' => ?_⟩
  obtain ⟨ψ, hψ'⟩ : ∃ ψ : Z ⟶ W,
      yoneda.map ψ = coequalizer.π (yoneda.map act) (yoneda.map (snd G Z)) ≫ ψ' :=
    ⟨_, yoneda.map_preimage _⟩
  have hψ : act ≫ ψ = snd G Z ≫ ψ := yoneda.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hψ']
    exact coequalizer.condition_assoc _ _ _)
  have key (f : Y ⟶ W) : quotientFunctor.desc act φ h ≫ yoneda.map f = ψ' ↔ φ ≫ f = ψ := by
    refine ⟨fun e => yoneda.map_injective ?_, fun e => coequalizer.hom_ext ?_⟩
    · rw [Functor.map_comp, hψ', ← e, quotientFunctor.desc, coequalizer.π_desc_assoc]
    · rw [quotientFunctor.desc, coequalizer.π_desc_assoc, ← Functor.map_comp, e, hψ']
  simpa only [key] using hu ψ hψ

section Weights

variable {k : Type u} [CommRing k] {T : Over (Spec (.of k))}

variable (k) in
/-- The scalars act on the trace with weight one and on the determinant with weight two. -/
def weighted : affineLineOver (Spec (.of k)) ⊗ specOver k (MvPolynomial (Fin 2) k) ⟶
    specOver k (MvPolynomial (Fin 2) k) :=
  ofCoords ![lineCoord (fst _ _) * coords (snd _ _) 0, lineCoord (fst _ _) ^ 2 * coords (snd _ _) 1]

theorem coords_comp_weighted
    (f : T ⟶ affineLineOver (Spec (.of k)) ⊗ specOver k (MvPolynomial (Fin 2) k)) :
    coords (f ≫ weighted k) = ![lineCoord (f ≫ fst _ _) * coords (f ≫ snd _ _) 0,
      lineCoord (f ≫ fst _ _) ^ 2 * coords (f ≫ snd _ _) 1] := by
  have h : lineCoord (f ≫ fst _ _) = pullFunctions f (lineCoord (fst _ _)) := lineCoord_comp _ _
  funext i
  rw [coords_comp, weighted, coords_ofCoords, h, coords_comp, coords_comp]
  fin_cases i
  · exact map_mul _ _ _
  · exact (map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _))

/-- The action of the scalars on the affine plane with weights one and two. -/
@[reducible]
def weightedAction :
    ModObj (affineLineOver (Spec (.of k))) (specOver k (MvPolynomial (Fin 2) k)) :=
  modObjOfPoints (weighted k)
    (fun x => coords_injective (by
      rw [coords_comp_weighted, lift_fst, lift_snd, lineCoord_one]
      funext i
      fin_cases i <;> simp))
    (fun a b x => coords_injective (by
      rw [coords_comp_weighted, coords_comp_weighted, lift_fst, lift_snd, lift_fst,
        lift_snd, coords_comp_weighted, lift_fst, lift_snd, lineCoord_mul]
      funext i
      fin_cases i <;> simp [mul_pow, mul_assoc]))

end Weights

theorem scaling_comp_invariants {k : Type u} [CommRing k] :
    scaling k ≫ invariants k = affineLineOver (Spec (.of k)) ◁ invariants k ≫ weighted k := by
  apply coords_injective
  rw [coords_comp_invariants, coords_comp_weighted, whiskerLeft_fst, whiskerLeft_snd,
    coords_comp_invariants, ← Category.id_comp (scaling k), toMatrix_comp_scaling,
    Category.id_comp, Category.id_comp, Matrix.trace_smul, Matrix.det_smul]
  rfl

/-- The Chevalley quotient of the scheme of `2 × 2` matrices by `GL₂`: the affine plane, with the
trace and the determinant. -/
def chevalleyQuotient {k : Type u} [Field k] {S : Scheme.{u}} {p : Spec (.of k) ⟶ S}
    {x : Γ(Spec (.of k), ⊤)} (hx : HiggsForms.IsCoordinate p x) :
    (higgsCoefficient hx).ChevalleyQuotient where
  quot := specOver k (MvPolynomial (Fin 2) k)
  scalarAction := weightedAction
  map := invariants k
  isModHom_map := letI := weightedAction (k := k); ⟨scaling_comp_invariants⟩
  isCategoricalQuotient := isCategoricalQuotient_of_factors conjugation_comp_invariants
    fun ψ hψ => ⟨companion k ≫ ψ, (eq_comp_companion hψ).symm, fun g hg =>
      (Category.id_comp g).symm.trans ((companion_comp_invariants =≫ g).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (companion k ≫ ·) hg)))⟩

end ComplementaryLemmas.CameralPresentation
