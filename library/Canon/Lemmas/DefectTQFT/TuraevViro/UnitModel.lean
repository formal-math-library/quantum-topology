import Canon.Bordism.EulerTheory
import Canon.DefectTQFT.RelativeStateSum
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.StateSum.Examples
import Canon.Lemmas.DefectTQFT.RelativeStateSum

/-!
# The state sum of the unit object alone

For the family that consists of the unit object alone there is one colouring, every tetrahedron
weighs one, and so does every entry of the state sum relative to two ends.
-/

noncomputable section

universe u v₁ u₁

namespace DefectTQFT.UnitModel

open CategoryTheory MonoidalCategory TensorCat StateSum PreAbstractSimplicialComplex

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

variable (C) in
/-- The unit object as a simple object. -/
def unitObject : {Y : C // IsSimpleObject k Y} := ⟨𝟙_ C, StateSum.isSimpleObject_unit k⟩

variable {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- With the unit object alone every tetrahedron weighs one, in every basis. -/
theorem tetrahedronWeight_unit (P : Set (Fin 4 → V))
    (s : ∀ _t : K.OrdTriangle, Fin (Module.finrank k ((categoryModel k C).H (unitObject k C)
      (unitObject k C) (unitObject k C)))) (σ : K.OrdTetrahedron) :
    (categoryModel k C).tetrahedronWeight
      (fun a b d => Module.finBasis k ((categoryModel k C).H a b d)) P
      (fun _ => unitObject k C) s σ = 1 := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  have hpair := isDualPair_unitor k (C := C) hunit
  rw [← sphericalTrace_eq_scalarTraceForm] at hpair
  obtain ⟨D, hD, hD'⟩ := hpair.exists_dual_of_basis
    (Module.finBasis k (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C))
  set β := Module.finBasis k (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) with hβ
  have hr : ∀ x : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C, ∃ r : k, x = r • (λ_ (𝟙_ C)).inv := fun x =>
    ⟨TensorCat.endScalar k (x ≫ (λ_ (𝟙_ C)).hom), by
      rw [← Category.id_comp (λ_ (𝟙_ C)).inv, ← Linear.smul_comp,
        TensorCat.endScalar_smul_id_eq hunit, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  have ht : ∀ y : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C, ∃ r : k, y = r • (λ_ (𝟙_ C)).hom := fun y =>
    ⟨TensorCat.endScalar k ((λ_ (𝟙_ C)).inv ≫ y), by
      rw [← Category.comp_id (λ_ (𝟙_ C)).hom, ← Linear.comp_smul,
        TensorCat.endScalar_smul_id_eq hunit, Iso.hom_inv_id_assoc]⟩
  have h1 : sphericalTrace k (𝟙_ C) (𝟙 (𝟙_ C)) = 1 := by
    rw [sphericalTrace_eq_scalarTraceForm, scalarTraceForm_unit_apply k hunit]
    exact TensorCat.endScalar_id k (TensorCat.id_ne_zero_of_bijective_algebraMap hunit)
  have hone : ∀ i j, (∃ r t : k, β i = r • (λ_ (𝟙_ C)).inv ∧ D j = t • (λ_ (𝟙_ C)).hom ∧
      r * t = 1) := fun i j => by
    obtain ⟨r, hr'⟩ := hr (β i)
    obtain ⟨t, ht'⟩ := ht (D j)
    refine ⟨r, t, hr', ht', ?_⟩
    have hij : i = j := by
      have hle : Module.finrank k (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) ≤ 1 :=
        finrank_le_one (λ_ (𝟙_ C)).inv fun x => (hr x).imp fun _ h => h.symm
      exact Fin.ext (by omega)
    subst hij
    have := hD' (β i) i
    rw [β.repr_self, Finsupp.single_eq_same, hr', ht'] at this
    simpa [tracePairing_apply, h1, mul_comm] using this
  have hsub : ∀ i j : Fin (Module.finrank k (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C)), i = j := fun i j => by
    have hle : Module.finrank k (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) ≤ 1 :=
      finrank_le_one (λ_ (𝟙_ C)).inv fun x => (hr x).imp fun _ h => h.symm
    exact Fin.ext (by omega)
  unfold Model.tetrahedronWeight
  split_ifs
  · refine (repr_inverseOrZero_tracePairing₂ (sphericalTrace k) _ _ _ _
      hD hD hD' hD' _ _ _).trans ?_
    refine (posForm_tmul (sphericalTrace k) _ _ _ _ _ _ _ _ _ _).trans ?_
    obtain ⟨r, t, hr', ht', hrt⟩ := hone (s σ.face1) (s σ.face1)
    erw [hsub (s σ.face0) (s σ.face1), hsub (s σ.face2) (s σ.face1), hsub (s σ.face3) (s σ.face1),
      hr', ht']
    have hc : (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
        (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = 𝟙 _ := by monoidal
    simp only [posWeight, unitObject, Linear.smul_comp, Linear.comp_smul,
      MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, hc, smul_smul]
    refine ((sphericalTrace k (𝟙_ C)).map_smul _ _).trans ?_
    rw [smul_eq_mul]
    erw [h1, mul_one]
    linear_combination (r * t + 1) * hrt
  · refine (repr_inverseOrZero_tracePairing₂ (sphericalTrace k) _ _ _ _
      hD hD hD' hD' _ _ _).trans ?_
    refine (negForm_tmul (sphericalTrace k) _ _ _ _ _ _ _ _ _ _).trans ?_
    obtain ⟨r, t, hr', ht', hrt⟩ := hone (s σ.face1) (s σ.face1)
    erw [hsub (s σ.face0) (s σ.face1), hsub (s σ.face2) (s σ.face1), hsub (s σ.face3) (s σ.face1),
      hr', ht']
    have hc : (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
        𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = 𝟙 _ := by monoidal
    simp only [negWeight, unitObject, Linear.smul_comp, Linear.comp_smul,
      MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, hc, smul_smul]
    refine ((sphericalTrace k (𝟙_ C)).map_smul _ _).trans ?_
    rw [smul_eq_mul]
    erw [h1, mul_one]
    linear_combination (r * t + 1) * hrt

/-- The family of the unit object alone. -/
abbrev unitFamily : Fin 1 → {Y : C // IsSimpleObject k Y} := fun _ => unitObject k C

/-- The space of a triangle with three unit objects is a line. -/
theorem finrank_unitSpace :
    Module.finrank k ((categoryModel k C).H (unitObject k C) (unitObject k C) (unitObject k C)) =
      1 := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  change Module.finrank k (𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) = 1
  refine finrank_eq_one (λ_ (𝟙_ C)).inv (fun h => ?_) fun x =>
    ⟨TensorCat.endScalar k (x ≫ (λ_ (𝟙_ C)).hom), ?_⟩
  · refine TensorCat.id_ne_zero_of_bijective_algebraMap hunit ?_
    rw [← Iso.inv_hom_id (λ_ (𝟙_ C))]
    erw [h, Limits.zero_comp]
  · change TensorCat.endScalar k _ • (λ_ (𝟙_ C)).inv = x
    rw [← Category.id_comp (λ_ (𝟙_ C)).inv, ← Linear.smul_comp,
      TensorCat.endScalar_smul_id_eq hunit, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- There is one colouring by the unit object alone. -/
theorem nonempty_unique_colouring {m : ℕ} (K : PreAbstractSimplicialComplex (Fin m)) :
    Nonempty (Unique (DefectTQFT.Colouring k (unitFamily k (C := C)) K
      fun _ => (Finset.univ : Finset (Fin 1)))) := by
  refine ⟨⟨⟨⟨fun _ => ⟨0, Finset.mem_univ _⟩, fun _ => ⟨0, ?_⟩⟩⟩, fun c => ?_⟩⟩
  · rw [finrank_unitSpace]; exact one_pos
  · obtain ⟨a, b⟩ := c
    obtain rfl : a = fun _ => ⟨0, Finset.mem_univ _⟩ :=
      funext fun _ => Subtype.ext (Subsingleton.elim _ _)
    refine Sigma.ext rfl (heq_of_eq (funext fun t => Fin.ext ?_))
    exact Nat.lt_one_iff.1 (lt_of_lt_of_eq (b t).isLt (finrank_unitSpace k (C := C)))

/-- With the unit object alone every entry of the relative state sum is one. -/
theorem relativeStateSum_unit {m m₀ m₁ : ℕ} (K : PreAbstractSimplicialComplex (Fin m))
    (P : Set (Fin 4 → Fin m)) (K₀ : PreAbstractSimplicialComplex (Fin m₀)) (ι₀ : Fin m₀ → Fin m)
    (K₁ : PreAbstractSimplicialComplex (Fin m₁)) (ι₁ : Fin m₁ → Fin m)
    (c₁ : DefectTQFT.Colouring k (unitFamily k (C := C)) K₁ fun _ => Finset.univ)
    (c₀ : DefectTQFT.Colouring k (unitFamily k (C := C)) K₀ fun _ => Finset.univ) :
    relativeStateSum k (unitFamily k (C := C)) Finset.univ K
      (fun _ => Finset.univ) P K₀ (fun _ => Finset.univ) ι₀ K₁ (fun _ => Finset.univ) ι₁ c₁ c₀ =
        1 := by
  classical
  obtain ⟨h⟩ := nonempty_unique_colouring k (C := C) K
  have hdim : PivotalCategoryB.categoryDim k (fun i => (unitFamily k (C := C) i : C)) = 1 := by
    rw [PivotalCategoryB.categoryDim, finsum_unique]
    change PivotalCategoryB.scalarDim k (𝟙_ C) ^ 2 = 1
    rw [PivotalCategoryB.scalarDim_unit k IsAdditiveSpherical.algebraMap_bijective, one_pow]
  have htr : StateSum.sphericalTrace k (𝟙_ C) (𝟙 _) = 1 := by
    rw [StateSum.sphericalTrace_id,
      PivotalCategoryB.scalarDim_unit k IsAdditiveSpherical.algebraMap_bijective]
  unfold relativeStateSum
  rw [colourDim_univ, hdim, inv_one, one_pow, one_mul, Fintype.sum_eq_single default (fun b hb =>
    absurd (h.uniq b) hb), if_pos]
  · rw [finprod_eq_one_of_forall_eq_one fun σ => ?_, one_mul,
      finprod_eq_one_of_forall_eq_one fun e => ?_]
    · split_ifs
      · rfl
      · exact htr
    · exact tetrahedronWeight_unit k _ _ σ
  · have hr : ∀ {n : ℕ} {K₀ : PreAbstractSimplicialComplex (Fin n)} (f : Fin n → _)
        (c : DefectTQFT.Colouring k (unitFamily k (C := C))
          K fun _ => Finset.univ)
        (d : DefectTQFT.Colouring k (unitFamily k (C := C)) K₀ fun _ => Finset.univ),
        Restricts f c d := fun f c d => ⟨fun _ _ _ => Subsingleton.elim _ _, fun a b _ =>
          (Nat.lt_one_iff.1 (lt_of_lt_of_eq (c.2 b).isLt (finrank_unitSpace k (C := C)))).trans
            (Nat.lt_one_iff.1 (lt_of_lt_of_eq (d.2 a).isLt (finrank_unitSpace k (C := C)))).symm⟩
    exact ⟨hr _ _ _, hr _ _ _⟩

/-- Every map of the Euler theory with parameters zero is the identity. -/
theorem eulerMap_zero {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} (f : X ⟶ Y) :
    BordismB.eulerMap 0 0 f = 𝟙 _ := by
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
  rw [BordismB.eulerMap_mk]
  simp [BordismB.eulerWeight]
  rfl

end DefectTQFT.UnitModel

end
