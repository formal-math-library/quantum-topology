import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.FunctionField
import Canon.Lemmas.AlgebraicSet.MatrixGroup
import Canon.Lemmas.ClassicalLanglands.CurveBridge.FunctionFieldMaps

/-!
# Lifts of ideal points on the smooth projective models

Let `C` be a curve of characters and `D` a curve of representations that the character map sends
into `C`, not to one point.  The character map extends to exactly one morphism of the smooth
projective models of the two curves, and the ideal points of `D` that it sends to an ideal point `x`
of `C` are the lifts of `x`.

## Main results

* `CharacterVariety.closure_image_characterMapSL_eq_iff`: the curves over `C`.
* `CharacterVariety.existsUnique_isModelMap`: the morphism of the models.
* `CharacterVariety.isLift_iff_exists_isModelMap`: the lifts are its preimages.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet Topology
  ClassicalLanglands.CurveBridge

noncomputable section

namespace CharacterVariety

variable {G : Type*} [Group G] {n : ℕ}

/-- Characters are closed points: the trace functions tell them apart. -/
theorem isClosed_singleton_characterSetSL (χ : characterSetSL n G) :
    IsClosed[zariskiTopology (characterCoordinateRingSL n G)] {χ} := by
  let t (γ : G) : characterCoordinateRingSL n G :=
    ⟨traceFunctionSL γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩
  refine (isClosed_iff _ _).2 ⟨Set.range fun γ => t γ - algebraMap ℂ _ (χ.1 γ), ?_⟩
  ext η
  constructor
  · rintro rfl _ ⟨γ, rfl⟩
    exact sub_self _
  · exact fun h => Subtype.ext (funext fun γ => sub_eq_zero.1 (h _ ⟨γ, rfl⟩))

/-- The character map is continuous. -/
theorem continuous_characterMapSL :
    @Continuous _ _ (zariskiTopology (coordinateRingSL n G))
      (zariskiTopology (characterCoordinateRingSL n G)) characterMapSL :=
  continuous_zariskiTopology_of_comp_mem _ _ _ fun _ => comp_characterMapSL_mem

variable (D : Curve (coordinateRingSL n G)) (C : Curve (characterCoordinateRingSL n G))

/-- **The curves over a curve of characters**: the image of a curve of representations is dense in a
curve of characters exactly when it lies in it and is not a point. -/
theorem closure_image_characterMapSL_eq_iff :
    @closure _ (zariskiTopology (characterCoordinateRingSL n G)) (characterMapSL '' D.carrier) =
        C.carrier ↔
      characterMapSL '' D.carrier ⊆ C.carrier ∧ ¬ (characterMapSL '' D.carrier).Subsingleton := by
  let _ := zariskiTopology (coordinateRingSL n G)
  let _ := zariskiTopology (characterCoordinateRingSL n G)
  have hirr : IsIrreducible (characterMapSL '' D.carrier) :=
    D.isIrreducible.image _ continuous_characterMapSL.continuousOn
  constructor
  · refine fun h => ⟨h ▸ subset_closure, fun hs => ?_⟩
    obtain ⟨χ, hχ⟩ := hirr.nonempty
    have h1 : characterMapSL '' D.carrier = {χ} := hs.eq_singleton_of_mem hχ
    rw [h1, (isClosed_singleton_characterSetSL χ).closure_eq] at h
    have h2 := C.dim_eq_one
    rw [← h, dim_singleton] at h2
    exact zero_ne_one h2
  · rintro ⟨h, hs⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.not_subsingleton_iff.1 hs
    exact C.eq_carrier_of_isIrreducible_of_ne isClosed_singleton_characterSetSL hirr.closure
      isClosed_closure (closure_minimal h C.isClosed) (subset_closure hp) (subset_closure hq) hpq

variable {D C}

/-- The embedding of the rational functions on `C` pulls back regular functions. -/
theorem functionFieldMap_comp_restrict (hcl : @closure _ (zariskiTopology
    (characterCoordinateRingSL n G)) (characterMapSL '' D.carrier) = C.carrier)
    (h : characterCoordinateRingSL n G) :
    functionFieldMap D C hcl (C.restrict h) = D.restrict (characterComap n G h) :=
  Ideal.ResidueField.map_algebraMap ..

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (f : X ⟶ Spec (.of ℂ)) (g : Y ⟶ Spec (.of ℂ))
  (a : X.functionField ≃+* C.functionField) (b : Y.functionField ≃+* D.functionField)

/-- For smooth projective models `X` and `Y` of the curves `C` and `D`, with the rational functions
of these curves: `φ` is the morphism of the models that the character map gives.  It pulls back a
regular function on `C` to the composite of the function with the character map. -/
def IsModelMap (φ : Y ⟶ X) : Prop :=
  φ ≫ f = g ∧ ∃ ψ : X.functionField ⟶ Y.functionField,
    Y.fromSpecStalk (genericPoint Y) ≫ φ = Spec.map ψ ≫ X.fromSpecStalk (genericPoint X) ∧
      ∀ h : characterCoordinateRingSL n G,
        b (ψ (a.symm (C.restrict h))) = D.restrict (characterComap n G h)

/-- The pull-back of rational functions along the morphism of the models. -/
theorem apply_eq_functionFieldMap (hcl : @closure _ (zariskiTopology
    (characterCoordinateRingSL n G)) (characterMapSL '' D.carrier) = C.carrier)
    {ψ : X.functionField ⟶ Y.functionField} (hψ : ∀ h : characterCoordinateRingSL n G,
      b (ψ (a.symm (C.restrict h))) = D.restrict (characterComap n G h)) (z : C.functionField) :
    b (ψ (a.symm z)) = functionFieldMap D C hcl z := by
  let σ : C.functionField →+* D.functionField :=
    { toFun z := b (ψ (a.symm z))
      map_one' := by simp
      map_mul' := by simp
      map_zero' := by simp
      map_add' := by simp }
  have h : σ = functionFieldMap D C hcl := Ideal.ResidueField.ringHom_ext <| RingHom.ext fun h =>
    (hψ h).trans (functionFieldMap_comp_restrict hcl h).symm
  exact congr($h z)

variable [IsSmoothProjectiveCurve f] [IsSmoothProjectiveCurve g]
  (ha : letI := functionFieldAlgebra f
    ∀ c : ℂ, a (algebraMap ℂ X.functionField c) = algebraMap ℂ C.functionField c)
  (hb : letI := functionFieldAlgebra g
    ∀ c : ℂ, b (algebraMap ℂ Y.functionField c) = algebraMap ℂ D.functionField c)

include ha hb in
/-- **The morphism of the models**: the character map extends to exactly one morphism of the smooth
projective models. -/
theorem existsUnique_isModelMap (h : characterMapSL '' D.carrier ⊆ C.carrier)
    (h' : ¬ (characterMapSL '' D.carrier).Subsingleton) : ∃! φ : Y ⟶ X, IsModelMap f g a b φ := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  have hcl := (closure_image_characterMapSL_eq_iff D C).2 ⟨h, h'⟩
  let σ : X.functionField →+* Y.functionField :=
    { toFun z := b.symm (functionFieldMap D C hcl (a z))
      map_one' := by simp
      map_mul' := by simp
      map_zero' := by simp
      map_add' := by simp }
  let ψ : X.functionField ⟶ Y.functionField := CommRingCat.ofHom σ
  have hψ (z : X.functionField) : ψ z = b.symm (functionFieldMap D C hcl (a z)) := rfl
  obtain ⟨φ, ⟨h1, h2⟩, hu⟩ := existsUnique_hom_of_functionField f g ψ fun c => by
    rw [hψ, ha, b.symm_apply_eq, hb]
    exact (functionFieldMap_comp_restrict hcl (algebraMap ℂ _ c)).trans
      (congrArg D.restrict ((characterComap n G).commutes c))
  refine ⟨φ, ⟨h1, ψ, h2, fun r => ?_⟩, fun φ' ⟨h1', ψ', h2', hψ'⟩ => hu φ' ⟨h1', ?_⟩⟩
  · rw [hψ, b.apply_symm_apply, a.apply_symm_apply, functionFieldMap_comp_restrict]
  · rw [h2']
    congr 2
    ext z
    obtain ⟨z, rfl⟩ := a.symm.surjective z
    rw [hψ, a.apply_symm_apply, ← apply_eq_functionFieldMap a b hcl hψ', b.symm_apply_apply]

include ha hb in
/-- **Lifts on the smooth projective models**: an ideal point `y` of a curve `D` of representations
is a lift of an ideal point `x` of a curve `C` of characters exactly when `D` lies in the inverse
image of `C`, the character map is not constant on `D`, and the morphism of the smooth projective
models that it gives sends `y` to `x`.  Here `x'` and `y'` are the points of the models whose local
rings are `x` and `y`. -/
theorem isLift_iff_exists_isModelMap {x : Place ℂ C.functionField} {y : Place ℂ D.functionField}
    {x' : closedPoints X} {y' : closedPoints Y}
    (hx : ∀ z, z ∈ (algebraMap (X.presheaf.stalk x'.1) X.functionField).range ↔ a z ∈ x.ring)
    (hy : ∀ z, z ∈ (algebraMap (Y.presheaf.stalk y'.1) Y.functionField).range ↔ b z ∈ y.ring) :
    IsLift D y C x ↔ C.IsIdealPoint x ∧ D.IsIdealPoint y ∧
      characterMapSL '' D.carrier ⊆ C.carrier ∧ ¬ (characterMapSL '' D.carrier).Subsingleton ∧
        ∃ φ : Y ⟶ X, IsModelMap f g a b φ ∧ φ y'.1 = x'.1 := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  have hx (z : X.functionField) : z ∈ (toPlace f x').ring ↔ a z ∈ x.ring := hx z
  have hy (z : Y.functionField) : z ∈ (toPlace g y').ring ↔ b z ∈ y.ring := hy z
  -- the point `y` goes to `x` exactly when the rational functions regular at `x` are those whose
  -- pull-back is regular at `y`
  have key (hcl : @closure _ (zariskiTopology (characterCoordinateRingSL n G))
      (characterMapSL '' D.carrier) = C.carrier) {φ : Y ⟶ X} (hφ : IsModelMap f g a b φ) :
      φ y'.1 = x'.1 ↔ x.ring = y.ring.comap (functionFieldMap D C hcl) := by
    obtain ⟨h1, ψ, h2, hψ⟩ := hφ
    obtain ⟨hc, h⟩ := exists_isClosed_apply f g h1 h2 y'
    have h3 (z : X.functionField) : z ∈ (toPlace f ⟨φ y'.1, hc⟩).ring ↔
        a z ∈ y.ring.comap (functionFieldMap D C hcl) := by
      rw [h, hy, ValuationSubring.mem_comap, ← apply_eq_functionFieldMap a b hcl hψ,
        a.symm_apply_apply]
    constructor
    · intro he
      have he' : (⟨φ y'.1, hc⟩ : closedPoints X) = x' := Subtype.ext he
      ext z
      obtain ⟨z, rfl⟩ := a.surjective z
      rw [← hx, ← h3, he']
    · intro he
      refine congrArg Subtype.val (toPlace_injective f (a₁ := ⟨φ y'.1, hc⟩) (a₂ := x')
        (place_ext ?_))
      ext z
      rw [h3, hx, he]
  rw [IsLift]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hcl, he⟩
    obtain ⟨h, h'⟩ := (closure_image_characterMapSL_eq_iff D C).1 hcl
    obtain ⟨φ, hφ, -⟩ := existsUnique_isModelMap f g a b ha hb h h'
    exact ⟨h, h', φ, hφ, (key hcl hφ).2 he⟩
  · rintro ⟨h, h', φ, hφ, he⟩
    have hcl := (closure_image_characterMapSL_eq_iff D C).2 ⟨h, h'⟩
    exact ⟨hcl, (key hcl hφ).1 he⟩

end CharacterVariety

end
