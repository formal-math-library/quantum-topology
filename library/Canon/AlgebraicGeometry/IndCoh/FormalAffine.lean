import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Linear
import Mathlib.CategoryTheory.Functor.OfSequence

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.FormalAffine

variable {R : Type u} [CommRing R]

/-- `M ↦ cone(r · 𝟙_M)`, `M ⊗_R [R --r--> R]` in degrees `[-1, 0]`, on complexes of
`R`-modules.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.7.4, unnumbered, eq. (7.23).
Catalogue: rt-con-explicit-colimit-formula. -/
noncomputable def coneFunctor (r : R) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj M := CochainComplex.mappingCone (r • 𝟙 M)
  map {M N} g := CochainComplex.mappingCone.map (r • 𝟙 M) (r • 𝟙 N) g g
    (by simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  map_id M := CochainComplex.mappingCone.map_id _
  map_comp g h := CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- The transition `cone(rⁿ · 𝟙) → cone(r^{n+1} · 𝟙)`, `𝟙` on the source and `r · 𝟙`
on the target, induced by `K(r^{n+1}) → K(rⁿ)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.7.4, unnumbered, eq. (7.23).
Catalogue: rt-con-explicit-colimit-formula. -/
noncomputable def coneSucc (r : R) (n : ℕ) : coneFunctor (r ^ n) ⟶ coneFunctor (r ^ (n + 1)) where
  app M := CochainComplex.mappingCone.map _ _ (𝟙 M) (r • 𝟙 M)
    (by
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, pow_succ,
        mul_comm])
  naturality M N g := by
    dsimp only [coneFunctor]
    rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
    congr 1
    all_goals simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- The Koszul cone `M ↦ M ⊗_R K(f₁ⁿ, …, fₘⁿ)`, the iterated cone of the `fᵢⁿ · 𝟙`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.7.4, unnumbered, eq. (7.23).
Catalogue: rt-con-explicit-colimit-formula. -/
noncomputable def koszulCone : {m : ℕ} → (Fin m → R) → ℕ →
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ
  | 0, _, _ => 𝟭 _
  | _ + 1, f, n => koszulCone (Fin.tail f) n ⋙ coneFunctor (f 0 ^ n)

/-- The transition `koszulCone f n ⟶ koszulCone f (n + 1)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.7.4, unnumbered, eq. (7.23).
Catalogue: rt-con-explicit-colimit-formula. -/
noncomputable def koszulConeSucc : {m : ℕ} → (f : Fin m → R) → (n : ℕ) →
    koszulCone f n ⟶ koszulCone f (n + 1)
  | 0, _, _ => 𝟙 _
  | _ + 1, f, n => koszulConeSucc (Fin.tail f) n ◫ coneSucc (f 0) n

/-- The tower `n ↦ (iₙ)_*(iₙ)^!`, `M ↦ RHom_R(K(fⁿ), M) = (M ⊗_R K(fⁿ))[-m]`, for the presentation
`Yₙ = Spec(R ⊗_{e[t]} e)`, `tᵢ ↦ fᵢⁿ`, of the formal affine scheme `Y` (§7.1.9).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.7.4, unnumbered, eq. (7.23).
Catalogue: rt-con-explicit-colimit-formula. -/
noncomputable def shriekTower {m : ℕ} (f : Fin m → R) :
    ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  Functor.ofSequence fun n =>
    Functor.whiskerRight (koszulConeSucc f n) (shiftFunctor _ (-(m : ℤ)))

/-- `Γ(Spec R, −) : QCoh(Spec R) → Vect_e`, restriction of scalars along `e → R`, degreewise.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.7.1-7.7.3, unnumbered, eq. (7.21)-(7.22).
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
noncomputable def globalSections (e : Type u) [CommRing e] [Algebra e R] :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} e) ℤ :=
  (ModuleCat.restrictScalars (algebraMap e R)).mapHomologicalComplex _

/-- `(i∞)_!(i∞)^! = colimₙ (iₙ)_*(iₙ)^!` (7.2): sections with support on `Y`, the right adjoint
of `QCoh(Spec R)_Y ⊆ QCoh(Spec R)`; under `QCoh(Y) ≃ QCoh(Spec R)_Y` it is `(i∞)^!`.
Not Mathlib's `_root_.localCohomology J i`, a degreewise functor `ModuleCat R ⥤ ModuleCat R`
(`colimₙ Ext^i(R ⧸ Jⁿ, −)`): for Noetherian `R` it is the comparison target of `Hⁱ` of this one.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.7.1-7.7.3, unnumbered, eq. (7.21)-(7.22).
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
noncomputable def localCohomology {m : ℕ} (f : Fin m → R) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  colimit (shriekTower f)

/-- `Γ_!(Y, −)` for the formal affine scheme `Y` of a presentation `(R, f)`, in the form (7.21)
`Γ(Spec R, −) ∘ (i∞)^!`, on `M ∈ QCoh(Spec R)` (standing for `(i∞)^! M ∈ QCoh(Y)`). It is not the
discontinuous `Γ(Y, −)` corepresented by `O_Y`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.7.1-7.7.3, unnumbered, eq. (7.21)-(7.22).
Catalogue: rt-con-formal-affine-scheme-y-terms-presentation. -/
noncomputable def gammaShriek (e : Type u) [CommRing e] [Algebra e R] {m : ℕ} (f : Fin m → R) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} e) ℤ :=
  localCohomology f ⋙ globalSections e

/-- The explicit colimit formula (7.23) for `Γ_!(Y, −)`: `colimₙ Γ(Yₙ, (i_{n,∞})^!(−))`, with
`Γ(Yₙ, −)` the `e`-complex underlying an `Rₙ`-complex, on `M ∈ QCoh(Spec R)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.7.4, unnumbered, eq. (7.23).
Catalogue: rt-con-explicit-colimit-formula. -/
noncomputable def gammaShriekColimit (e : Type u) [CommRing e] [Algebra e R] {m : ℕ}
    (f : Fin m → R) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} e) ℤ :=
  colimit (shriekTower f ⋙ (Functor.whiskeringRight _ _ _).obj (globalSections e))

end AlgebraicGeometry.FormalAffine
