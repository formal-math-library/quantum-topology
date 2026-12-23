import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Base change from the projection formula

A square of monoidal left adjoints `P : A ⥤ B`, `Q : A ⥤ A'`, `P' : A' ⥤ B'`, `Q' : B ⥤ B'`
commuting up to a monoidal isomorphism, such as the pullbacks along the maps of a cartesian
square of stacks, has exchange maps `Q (R M) ⟶ R' (Q' M)` and `P (S N) ⟶ S' (P' N)` between the
adjoints. If the right adjoint `S` of `Q` detects isomorphisms and satisfies the projection
formula, as pushforward along an affine map does, then the first exchange map is invertible as
soon as the projection maps of `P` and `Q'` and the second exchange map at the unit object are.

## Main results

* `CategoryTheory.Adjunction.exchangeMap`: the exchange map of a square of left adjoints.
* `CategoryTheory.Adjunction.exchangeMap_unit_comparison`: the two ways of comparing agree.
* `CategoryTheory.Adjunction.isIso_exchangeMap`: base change.
-/

namespace CategoryTheory.Adjunction

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'}
  {R : B ⥤ A} {S : A' ⥤ A} {R' : B' ⥤ A'} {S' : B' ⥤ B}

section

variable (adjP : P ⊣ R) (adjP' : P' ⊣ R') (e : Q ⋙ P' ⟶ P ⋙ Q')

/-- The exchange map of a square of left adjoints, from `Q` of the right adjoint of `P` to the
right adjoint of `P'` applied to `Q'`. -/
def exchangeMap (M : B) : Q.obj (R.obj M) ⟶ R'.obj (Q'.obj M) :=
  adjP'.homEquiv _ _ (e.app (R.obj M) ≫ Q'.map (adjP.counit.app M))

/-- The exchange map is natural. -/
theorem exchangeMap_naturality {M M' : B} (f : M ⟶ M') :
    Q.map (R.map f) ≫ exchangeMap adjP adjP' e M' =
      exchangeMap adjP adjP' e M ≫ R'.map (Q'.map f) := by
  have h := e.naturality (R.map f)
  simp only [Functor.comp_map] at h
  rw [exchangeMap, exchangeMap, ← homEquiv_naturality_left, ← homEquiv_naturality_right,
    assoc, reassoc_of% h, ← Q'.map_comp, ← Q'.map_comp, adjP.counit_naturality]

end

variable (adjP : P ⊣ R) (adjP' : P' ⊣ R') (adjQ : Q ⊣ S) (adjQ' : Q' ⊣ S')

/-- Composites of right adjoints of isomorphic composites are isomorphic; this is the comparison
from `R ∘ S'` to `S ∘ R'`. -/
def rightAdjointsComparison (e : Q ⋙ P' ≅ P ⋙ Q') : S' ⋙ R ≅ R' ⋙ S :=
  conjugateIsoEquiv (adjP.comp adjQ') (adjQ.comp adjP') e

/-- Maps into the two composites of right adjoints which correspond to the same map agree. -/
theorem homEquiv_comp_rightAdjointsComparison (e : Q ⋙ P' ≅ P ⋙ Q') {Z : A} {W : B'}
    (h : Q'.obj (P.obj Z) ⟶ W) :
    adjP.homEquiv _ _ (adjQ'.homEquiv _ _ h) ≫
        (rightAdjointsComparison adjP adjP' adjQ adjQ' e).hom.app W =
      adjQ.homEquiv _ _ (adjP'.homEquiv _ _ (e.hom.app Z ≫ h)) := by
  have hu := unit_conjugateEquiv (adjP.comp adjQ') (adjQ.comp adjP') e.hom Z
  have hn := (rightAdjointsComparison adjP adjP' adjQ adjQ' e).hom.naturality h
  simp only [Functor.comp_obj, Functor.comp_map, Adjunction.comp_unit_app, assoc] at hu
  simp only [Adjunction.homEquiv_unit, Functor.comp_obj, Functor.comp_map, Functor.map_comp,
    assoc] at hn ⊢
  rw [hn]
  exact (reassoc_of% hu) (S.map (R'.map h))

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  [P.Monoidal] [Q.Monoidal] [P'.Monoidal] [Q'.Monoidal]

/-- The map from `R M ⊗ S 1` to `R (S' (Q' M))` through the projection maps of `P` and `Q'` and
the exchange map at the unit object. -/
def baseChangeAux (e : Q ⋙ P' ≅ P ⋙ Q') (M : B) :
    R.obj M ⊗ S.obj (𝟙_ A') ⟶ R.obj (S'.obj (Q'.obj M)) :=
  adjP.projectionMapRight M (S.obj (𝟙_ A')) ≫
    R.map (M ◁ (exchangeMap adjQ adjQ' e.inv (𝟙_ A') ≫
        S'.map (Functor.OplaxMonoidal.η P')) ≫
      adjQ'.projectionMap M (𝟙_ B') ≫ S'.map (ρ_ (Q'.obj M)).hom)

/-- The exchange map, pushed forward along `Q` and composed with the projection map of `Q`, is
the composite of the projection maps of `P` and `Q'` and the exchange map at the unit. -/
theorem exchangeMap_unit_comparison (e : Q ⋙ P' ≅ P ⋙ Q') [NatTrans.IsMonoidal e.hom] (M : B) :
    adjQ.projectionMap (R.obj M) (𝟙_ A') ≫ S.map (ρ_ (Q.obj (R.obj M))).hom ≫
        S.map (exchangeMap adjP adjP' e.hom M) =
      baseChangeAux adjP adjQ adjQ' e M ≫
        (rightAdjointsComparison adjP adjP' adjQ adjQ' e).hom.app (Q'.obj M) := by
  let w := exchangeMap adjQ adjQ' e.inv (𝟙_ A') ≫ S'.map (Functor.OplaxMonoidal.η P')
  let T : Q'.obj (P.obj (R.obj M ⊗ S.obj (𝟙_ A'))) ⟶ Q'.obj M :=
    Q'.map (δ P (R.obj M) (S.obj (𝟙_ A'))) ≫ δ Q' _ _ ≫
      (Q'.map (adjP.counit.app M) ⊗ₘ (Q'.map w ≫ adjQ'.counit.app (𝟙_ B'))) ≫
      (ρ_ (Q'.obj M)).hom
  have hT : baseChangeAux adjP adjQ adjQ' e M =
      adjP.homEquiv _ _ (adjQ'.homEquiv _ _ T) := by
    rw [baseChangeAux, projectionMapRight, ← homEquiv_naturality_right, projectionMap,
      ← homEquiv_naturality_right, ← homEquiv_naturality_left, ← homEquiv_naturality_left]
    congr 2
    simp only [T, tensorHom_def, assoc, MonoidalCategory.whiskerLeft_comp,
      Functor.map_comp]
    rw [δ_natural_left_assoc, δ_natural_right_assoc]
    simp [w]
  have hw : Q'.map w ≫ adjQ'.counit.app (𝟙_ B') =
      e.inv.app (S.obj (𝟙_ A')) ≫ P'.map (adjQ.counit.app (𝟙_ A')) ≫
        Functor.OplaxMonoidal.η P' := by
    simp [w, exchangeMap, Adjunction.homEquiv_unit]
  rw [hT, homEquiv_comp_rightAdjointsComparison, ← S.map_comp, projectionMap, exchangeMap,
    ← homEquiv_naturality_right, ← homEquiv_naturality_left, ← homEquiv_naturality_left]
  congr 2
  have he : e.hom.app (R.obj M ⊗ S.obj (𝟙_ A')) ≫ Q'.map (δ P _ _) ≫ δ Q' _ _ =
      P'.map (δ Q _ _) ≫ δ P' _ _ ≫ (e.hom.app _ ⊗ₘ e.hom.app _) := by
    have h₁ := NatTrans.IsMonoidal.tensor (τ := e.hom) (R.obj M) (S.obj (𝟙_ A'))
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj, assoc] at h₁
    rw [← cancel_epi (P'.map (μ Q (R.obj M) (S.obj (𝟙_ A')))),
      ← cancel_epi (μ P' (Q.obj (R.obj M)) (Q.obj (S.obj (𝟙_ A')))), reassoc_of% h₁]
    simp [← Functor.map_comp_assoc]
  simp only [T, Functor.comp_obj, Functor.map_comp, assoc, hw]
  rw [reassoc_of% he, Functor.Monoidal.map_rightUnitor P', assoc, assoc,
    ← δ_natural_right_assoc]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc]
  simp [tensorHom_def']

/-- Base change from the projection formula: the exchange map of a square of monoidal left
adjoints is invertible if the right adjoint of `Q` detects isomorphisms, the projection maps
are invertible, and so is the other exchange map at the unit. -/
theorem isIso_exchangeMap (e : Q ⋙ P' ≅ P ⋙ Q') [NatTrans.IsMonoidal e.hom]
    [S.ReflectsIsomorphisms] (M : B)
    [IsIso (adjQ.projectionMap (R.obj M) (𝟙_ A'))]
    [IsIso (adjP.projectionMapRight M (S.obj (𝟙_ A')))]
    [IsIso (adjQ'.projectionMap M (𝟙_ B'))]
    [IsIso (exchangeMap adjQ adjQ' e.inv (𝟙_ A'))] :
    IsIso (exchangeMap adjP adjP' e.hom M) := by
  have h := exchangeMap_unit_comparison adjP adjP' adjQ adjQ' e M
  have : IsIso (baseChangeAux adjP adjQ adjQ' e M) := by
    rw [baseChangeAux]; infer_instance
  have : IsIso (S.map (exchangeMap adjP adjP' e.hom M)) := by
    have : IsIso (adjQ.projectionMap (R.obj M) (𝟙_ A') ≫ S.map (ρ_ (Q.obj (R.obj M))).hom ≫
        S.map (exchangeMap adjP adjP' e.hom M)) := by
      rw [h]; infer_instance
    have := IsIso.of_isIso_comp_left (adjQ.projectionMap (R.obj M) (𝟙_ A'))
      (S.map (ρ_ (Q.obj (R.obj M))).hom ≫ S.map (exchangeMap adjP adjP' e.hom M))
    exact IsIso.of_isIso_comp_left (S.map (ρ_ (Q.obj (R.obj M))).hom) _
  exact isIso_of_reflects_iso _ S

end CategoryTheory.Adjunction
