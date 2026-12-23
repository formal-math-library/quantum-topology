import Canon.Lemmas.ComplementaryLemmas.BrauerCategory.Model

/-!
# Two symmetries of the category of perfect matchings

A nonzero morphism `[n] ⟶ [m]` of the category of perfect matchings exists only if `n + m` is even.
So for every scalar `ε` with `ε² = 1` the crossings of `[n]` and `[m]`, times `ε ^ (n * m)`, make it
a symmetric monoidal category.
-/

universe u

namespace ComplementaryLemmas.MatchingCategory

open CategoryTheory MonoidalCategory DeligneCategory

variable {k : Type u} [CommRing k] {t ε : k}

theorem pow_mul_eq_of_even_add (hε : ε * ε = 1) {n m : ℕ} (h : Even (n + m)) (a : ℕ) :
    ε ^ (a * n) = ε ^ (a * m) := by
  have key (b : ℕ) : ε ^ b = if Even b then 1 else ε := by
    rcases Nat.even_or_odd' b with ⟨c, rfl | rfl⟩
    · rw [if_pos (even_two_mul c), pow_mul, pow_two, hε, one_pow]
    · rw [if_neg (by simp), pow_succ, pow_mul, pow_two, hε, one_pow, one_mul]
  rw [key, key]
  congr 1
  rw [Nat.even_add] at h
  simp only [Nat.even_mul, h]

/-- The sign of the symmetry does not see whether it is taken at the source or at the target of a
morphism. -/
theorem pow_smul_eq_pow_smul (hε : ε * ε = 1) {X Y : MatchingCategory k t} (f : X ⟶ Y) (a : ℕ) :
    ε ^ (a * X.obj.n) • f.hom = ε ^ (a * Y.obj.n) • f.hom := by
  refine matchingMorphisms_induction
    (motive := fun f => ε ^ (a * X.obj.n) • f = ε ^ (a * Y.obj.n) • f) ?_ (fun f g hf hg => ?_)
    (fun p b hp => ?_) f.property
  · rw [smul_zero, smul_zero]
  · rw [smul_add, smul_add, hf, hg]
  · rw [pow_mul_eq_of_even_add hε hp.even_add]

/-- The crossings of strands are perfect matchings. -/
theorem matchingMorphisms_braiding (X Y : Pre k t) : matchingMorphisms k t (β_ X Y).hom :=
  matchingMorphisms_single (isMatching_braid X.n Y.n) 1

/-- The crossing of `[n]` and `[m]`, times `ε ^ (n * m)`. -/
noncomputable def signedBraiding (hε : ε * ε = 1) (X Y : MatchingCategory k t) : X ⊗ Y ≅ Y ⊗ X where
  hom := ⟨ε ^ (X.obj.n * Y.obj.n) • (β_ X.obj Y.obj).hom,
    matchingMorphisms_smul _ (matchingMorphisms_braiding _ _)⟩
  inv := ⟨ε ^ (X.obj.n * Y.obj.n) • (β_ Y.obj X.obj).hom,
    matchingMorphisms_smul _ (matchingMorphisms_braiding _ _)⟩
  hom_inv_id := WideSubcategory.hom_ext _ <| by
    change (ε ^ (X.obj.n * Y.obj.n) • (β_ X.obj Y.obj).hom) ≫
      (ε ^ (X.obj.n * Y.obj.n) • (β_ Y.obj X.obj).hom) = 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, SymmetricCategory.symmetry, smul_smul, ← mul_pow, hε,
      one_pow, one_smul]
  inv_hom_id := WideSubcategory.hom_ext _ <| by
    change (ε ^ (X.obj.n * Y.obj.n) • (β_ Y.obj X.obj).hom) ≫
      (ε ^ (X.obj.n * Y.obj.n) • (β_ X.obj Y.obj).hom) = 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, SymmetricCategory.symmetry, smul_smul, ← mul_pow, hε,
      one_pow, one_smul]

theorem signedBraiding_hom_hom (hε : ε * ε = 1) (X Y : MatchingCategory k t) :
    (signedBraiding hε X Y).hom.hom = ε ^ (X.obj.n * Y.obj.n) • (β_ X.obj Y.obj).hom :=
  rfl

/-- The category of perfect matchings as a symmetric monoidal category, the symmetry of `[n]` and
`[m]` being `ε ^ (n * m)` times the crossing. -/
@[instance_reducible]
noncomputable def symmetricCategory (hε : ε * ε = 1) : SymmetricCategory (MatchingCategory k t) where
  braiding := signedBraiding hε
  braiding_naturality_right X Y Z f := WideSubcategory.hom_ext _ <| by
    change X.obj ◁ f.hom ≫ (ε ^ (X.obj.n * Z.obj.n) • (β_ X.obj Z.obj).hom) =
      (ε ^ (X.obj.n * Y.obj.n) • (β_ X.obj Y.obj).hom) ≫ f.hom ▷ X.obj
    rw [Linear.comp_smul, BraidedCategory.braiding_naturality_right, Linear.smul_comp,
      ← Linear.comp_smul, ← Linear.comp_smul, ← MonoidalLinear.smul_whiskerRight,
      ← MonoidalLinear.smul_whiskerRight, pow_smul_eq_pow_smul hε f]
  braiding_naturality_left {X Y} f Z := WideSubcategory.hom_ext _ <| by
    change f.hom ▷ Z.obj ≫ (ε ^ (Y.obj.n * Z.obj.n) • (β_ Y.obj Z.obj).hom) =
      (ε ^ (X.obj.n * Z.obj.n) • (β_ X.obj Z.obj).hom) ≫ Z.obj ◁ f.hom
    rw [Linear.comp_smul, BraidedCategory.braiding_naturality_left, Linear.smul_comp,
      ← Linear.comp_smul, ← Linear.comp_smul, ← MonoidalLinear.whiskerLeft_smul,
      ← MonoidalLinear.whiskerLeft_smul, mul_comm, mul_comm X.obj.n, pow_smul_eq_pow_smul hε f]
  hexagon_forward X Y Z := WideSubcategory.hom_ext _ <| by
    change (α_ X.obj Y.obj Z.obj).hom ≫
        (ε ^ (X.obj.n * (Y.obj.n + Z.obj.n)) • (β_ X.obj (Y.obj ⊗ Z.obj)).hom) ≫
          (α_ Y.obj Z.obj X.obj).hom =
      (ε ^ (X.obj.n * Y.obj.n) • (β_ X.obj Y.obj).hom) ▷ Z.obj ≫ (α_ Y.obj X.obj Z.obj).hom ≫
        Y.obj ◁ (ε ^ (X.obj.n * Z.obj.n) • (β_ X.obj Z.obj).hom)
    rw [Linear.smul_comp, Linear.comp_smul, BraidedCategory.hexagon_forward,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, smul_smul, mul_add, pow_add]
  hexagon_reverse X Y Z := WideSubcategory.hom_ext _ <| by
    change (α_ X.obj Y.obj Z.obj).inv ≫
        (ε ^ ((X.obj.n + Y.obj.n) * Z.obj.n) • (β_ (X.obj ⊗ Y.obj) Z.obj).hom) ≫
          (α_ Z.obj X.obj Y.obj).inv =
      X.obj ◁ (ε ^ (Y.obj.n * Z.obj.n) • (β_ Y.obj Z.obj).hom) ≫ (α_ X.obj Z.obj Y.obj).inv ≫
        (ε ^ (X.obj.n * Z.obj.n) • (β_ X.obj Z.obj).hom) ▷ Y.obj
    rw [Linear.smul_comp, Linear.comp_smul, BraidedCategory.hexagon_reverse,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, smul_smul, add_mul, add_comm, pow_add]
  symmetry X Y := WideSubcategory.hom_ext _ <| by
    change (ε ^ (X.obj.n * Y.obj.n) • (β_ X.obj Y.obj).hom) ≫
      (ε ^ (Y.obj.n * X.obj.n) • (β_ Y.obj X.obj).hom) = 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, SymmetricCategory.symmetry, smul_smul,
      mul_comm Y.obj.n, ← mul_pow, hε, one_pow, one_smul]

/-- The generating object is its own dual: the cup and the cap are the diagrams with one arc. -/
noncomputable instance exactPairing : ExactPairing (V k t) (V k t) where
  coevaluation' := ⟨η_ (Pre.V k t) (Pre.V k t),
    matchingMorphisms_single (X := 𝟙_ _) (Y := Pre.V k t ⊗ Pre.V k t)
      (isMatching_top_of_card (X := Fin 0 ⊕ Fin 2) rfl) 1⟩
  evaluation' := ⟨ε_ (Pre.V k t) (Pre.V k t),
    matchingMorphisms_single (X := Pre.V k t ⊗ Pre.V k t) (Y := 𝟙_ _)
      (isMatching_top_of_card (X := Fin 2 ⊕ Fin 0) rfl) 1⟩
  coevaluation_evaluation' := WideSubcategory.hom_ext _
    (ExactPairing.coevaluation_evaluation (Pre.V k t) (Pre.V k t))
  evaluation_coevaluation' := WideSubcategory.hom_ext _
    (ExactPairing.evaluation_coevaluation (Pre.V k t) (Pre.V k t))

/-- The coevaluation of the generating object is the cup. -/
theorem coevaluation_ofMatchings :
    (η_ (V k t) (V k t) ≫ V k t ◁ (ρ_ (V k t)).inv : tensorPow (V k t) 0 ⟶ tensorPow (V k t) 2) =
      ofMatchings ((Finsupp.single ⊤ 1).subtypeDomain _) := by
  refine eq_ofMatchings_subtypeDomain (n := 0) (m := 2) _ ?_
  rw [mapTensorPow_eq_eqToHom]
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  refine Eq.trans ?_ ((Pre.coevaluation_basis k t).trans
    ((ofFinsupp_single (⊤ : PartitionDiagram 0 2) (1 : k)).trans (one_smul k _)).symm)
  rfl

/-- The evaluation of the generating object is the cap. -/
theorem evaluation_ofMatchings :
    (V k t ◁ (ρ_ (V k t)).hom ≫ ε_ (V k t) (V k t) : tensorPow (V k t) 2 ⟶ tensorPow (V k t) 0) =
      ofMatchings ((Finsupp.single ⊤ 1).subtypeDomain _) := by
  refine eq_ofMatchings_subtypeDomain (n := 2) (m := 0) _ ?_
  rw [mapTensorPow_eq_eqToHom]
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  refine Eq.trans ?_ ((Pre.evaluation_basis k t).trans
    ((ofFinsupp_single (⊤ : PartitionDiagram 2 0) (1 : k)).trans (one_smul k _)).symm)
  rfl

/-- The symmetry of two copies of the generating object is `ε` times the crossing. -/
theorem braiding_ofMatchings (hε : ε * ε = 1) :
    letI := symmetricCategory (t := t) hε
    (V k t ◁ (ρ_ (V k t)).hom ≫ (β_ (V k t) (V k t)).hom ≫ V k t ◁ (ρ_ (V k t)).inv :
        tensorPow (V k t) 2 ⟶ tensorPow (V k t) 2) =
      ε • ofMatchings ((Finsupp.single PartitionDiagram.swap 1).subtypeDomain _) := by
  refine Eq.trans (eq_ofMatchings_subtypeDomain (n := 2) (m := 2)
    (f := Finsupp.single PartitionDiagram.swap ε) _ ?_) ?_
  · rw [mapTensorPow_eq_eqToHom]
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    refine Eq.trans ?_ ((congrArg (ε • ·) (Pre.braiding_basis k t)).trans
      (ofFinsupp_single PartitionDiagram.swap ε).symm)
    change Pre.V k t ◁ (ρ_ (Pre.V k t)).hom ≫ (ε ^ (1 * 1) • (β_ (Pre.V k t) (Pre.V k t)).hom) ≫
      Pre.V k t ◁ (ρ_ (Pre.V k t)).inv = _
    rw [Linear.smul_comp, Linear.comp_smul, one_mul, pow_one]
    rfl
  · refine Eq.trans (congrArg ofMatchings (Finsupp.ext fun p => ?_))
      (map_smul (homEquivTensorPow k t 2 2) ε _)
    rw [Finsupp.smul_apply, Finsupp.subtypeDomain_apply, Finsupp.subtypeDomain_apply,
      ← Finsupp.smul_apply, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Every object is a tensor power of the generating object. -/
theorem exists_iso_tensorPow (X : MatchingCategory k t) :
    ∃ n : ℕ, Nonempty (X ≅ tensorPow (V k t) n) := by
  have h : X = tensorPow (V k t) X.obj.n :=
    WideSubcategory.ext (((Pre.tensorPow_V k t X.obj.n).symm).trans (tensorPow_obj (V k t) X.obj.n))
  exact ⟨X.obj.n, ⟨eqToIso h⟩⟩

end ComplementaryLemmas.MatchingCategory
