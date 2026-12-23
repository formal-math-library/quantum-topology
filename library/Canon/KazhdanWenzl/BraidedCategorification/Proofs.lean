/-
The proof of the classification of Tuba and Wenzl of braided tensor categories of orthogonal and
symplectic type.
-/
import Canon.KazhdanWenzl.BraidedCategorification.Statements
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalExist
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalUnique
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedRules
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionMonoidal
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelFamilies
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.MonoidalClassical
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.PermissibleEven
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericClassified
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.PowerCategory
import Canon.Lemmas.StatementNotions.TubaWenzl.Relabelling
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionClassified

/-!
# The classification of braided categories of orthogonal and symplectic type

`TubaWenzl.classification_proved`, assembled from the lemmas in
`Canon/Lemmas/KazhdanWenzl/BCD`: the parameters of a labelled category, the model categories,
the reconstruction of a category from its tower and the automorphisms of the classical rings.
-/

open CategoryTheory MonoidalCategory TensorCat TubaWenzl

universe v u

-- The statement reads the morphisms of a category off `CategoryStruct`.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **Classification of braided categories of orthogonal and symplectic type** (Tuba and Wenzl).

Route: Tuba–Wenzl, Sections 6 to 9. Lemmas 6.1 and 6.3 are `TubaWenzl.exists_parameters`;
Proposition 6.5, the relations of `γc`, is `TubaWenzl.exists_powerTower_of_eigenvalues`, which makes
the endomorphisms of the tensor powers a tower, with the traces of Lemma 5.4 and Corollary 5.3; in
place of Lemma 5.1, the nonzero dimensions of simple objects, it shows that the trace of this tower
kills no nonzero right ideal. The structure and the traces of Hecke and Birman–Murakami–Wenzl
algebras (Theorems 7.1, 7.3 and 7.4) and their semisimple quotients (Section 7.7) are replaced by
`TubaWenzl.Tower.exists_cornerRule`: a generated tower with nondegenerate traces has corners along a
walk rule, and the label sets are walk rules by `TubaWenzl.isRegular_permissibleOrthogonal`,
`TubaWenzl.isRegular_permissibleSymplectic`, `TubaWenzl.isRegular_labelSet_false_false`,
`TubaWenzl.isRegular_labelSet_true_false` and, with the added label as a leaf,
`TubaWenzl.hasCompletedRules`. Lemmas 8.3 and 8.4 are `TubaWenzl.exists_hasFamilyData_orthogonal`,
`TubaWenzl.exists_hasFamilyData_symplectic` and `TubaWenzl.exists_isFusionTriple`, proved by the
generating functions of the Jucys–Murphy elements along the first column and the first row in place
of the idempotents of Section 7.9. Theorem 8.5, with Theorems 3.5 and 4.8 and Corollary 4.9, is
`TubaWenzl.Tower.exists_equivalence_of_reference`: both towers are compared with that of a reference
category, and the scalar `γ` of the towers tells the two extensions of one diagonal apart.
Proposition 8.6 is `TubaWenzl.WalkFamily.Realisation.mult_eq`, used through
`TubaWenzl.WalkFamily.exists_marked_of_models`, for the classical rings, by continuity from the
polynomial representations at `q = 1` (`TubaWenzl.exists_marked_classical_family`), and
`TubaWenzl.fusion_realised` for the fusion rings, by Galois automorphisms. Propositions 9.1 and 9.2
are `KazhdanWenzl.BraidDatum.exists_model`, `TubaWenzl.exists_hasModel_orthogonal`,
`TubaWenzl.exists_hasModel_symplectic` and `TubaWenzl.exists_hasModel_fusion`: departing from the
tangle category, the models are completions of quotients of categories of matrices of the quantum
groups by negligible morphisms. Theorem 9.3 is `TubaWenzl.orbit_of_isTensorEquivalent`, from the
invariants of the tensor square and the automorphisms of the classical rings
(`TubaWenzl.map_marks_orthogonal`, `TubaWenzl.map_marks_symplectic`), and
`TubaWenzl.isTensorEquivalent_of_orbit`, from the symmetries of Section 7.8. For the fusion rings it
is `TubaWenzl.fusion_monoidal`: instead of the automorphisms of the ring,
`TubaWenzl.exists_sign_of_labellings` compares any two labellings of one category. Theorem 9.4 and
Corollary 9.5 are `TubaWenzl.classical_classification` and `TubaWenzl.fusion_classification`.
Departures: the printed orthogonal fusion label set lacks the label of `[M] ⊗ det`, and the added
diagram `κ` can be any one joined to the others like it, so labellings are carried over to
`TubaWenzl.completedLabels` by `StatementNotions.exists_isBoxRuleLabelling_completedLabels` and back
by `StatementNotions.exists_isBoxRuleLabelling_union`; this set has the classification by
`TubaWenzl.completed_classified` and the realisation by `TubaWenzl.completed_realised`, and an
ortho-symplectic triple forces odd `N` (`TubaWenzl.odd_of_isFusionTriple_orthoSymplecticLabels`).
For `O(∞)` Lemma 6.3 is `StatementNotions.exists_isGeneric`; Propositions 9.1 and 9.2 are
`StatementNotions.IsGeneric.hasPowerCategory`, by interpolation between the categories of the groups
`O(N)` or `Sp(2N)`; Proposition 8.6 is `StatementNotions.exists_marked_generic`, by continuity on the
connected space of all generic parameters; Theorem 8.5 is
`StatementNotions.exists_equivalence_of_eigenvalues`, and Theorem 9.3 is
`StatementNotions.isTensorEquivalent_iff`, as `StatementNotions.nonempty_iso_oneBox` leaves the
transposition, which exchanges the first two eigenvalues, as the one symmetry of the labels. -/
theorem TubaWenzl.classification_proved :
    let eig : ∀ {A : Type 1} [Ring A] {B : Set A} {𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B},
        𝒞.C → 𝒞.C → 𝒞.C → ℂ → ℂ → ℂ → Prop :=
      fun {A} _ B 𝒞 X X₂ X₁₁ a b c =>
        (Nontrivial (X₂ ⟶ X ⊗ X) ∧ rSymbol ℂ X X X₂ = a • LinearMap.id) ∧
        (Nontrivial (X₁₁ ⟶ X ⊗ X) ∧ rSymbol ℂ X X X₁₁ = b • LinearMap.id) ∧
          Nontrivial (𝟙_ 𝒞.C ⟶ X ⊗ X) ∧ rSymbol ℂ X X (𝟙_ 𝒞.C) = c • LinearMap.id
    let marks : ∀ {A : Type 1} [Ring A] {B : Set A}
        (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B), A × A × A → 𝒞.C → 𝒞.C → 𝒞.C → Prop :=
      fun 𝒞 x X X₂ X₁₁ => 𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧
        𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧ 𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁
    let classified : ∀ {A : Type 1} [Ring A], Set A → A × A × A → (ℂ → ℂ → ℂ → Prop) →
        (ℂ → ℂ → ℂ → Prop → Prop) → Prop :=
      fun {A} _ B x ok exc =>
        (∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
          marks 𝒞 x X X₂ X₁₁ →
          ∃ q r γ : ℂ, ok q r γ ∧ eig X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
        (∀ q r γ : ℂ, ok q r γ →
          ∃ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
            marks 𝒞 x X X₂ X₁₁ ∧ eig X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
        ∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
          (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
          marks 𝒞 x X X₂ X₁₁ → marks 𝒞' x X' X₂' X₁₁' →
          eig X X₂ X₁₁ a b c → eig X' X₂' X₁₁' a b c →
          exc a b c (∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d) →
          ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
            IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X')
    let orbit : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → Prop := fun a b c a' b' c' =>
      a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
        a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹
    let monoidal : ∀ {A : Type 1} [Ring A], Set A → A × A × A →
        (ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → Prop) → Prop :=
      fun {A} _ B x related =>
        ∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
          (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C)
          (a b c a' b' c' : ℂ), marks 𝒞 x X X₂ X₁₁ → marks 𝒞' x X' X₂' X₁₁' →
          eig X X₂ X₁₁ a b c → eig X' X₂' X₁₁' a' b' c' →
          a ≠ b → a ≠ c → b ≠ c → (IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔ related a b c a' b' c')
    let allow : (ℂ → ℂ → Prop) → ℂ → ℂ → ℂ → Prop := fun R q r γ =>
      q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ (q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder q) ∧ R q r
    let coincide : ℂ → ℂ → ℂ → Prop → Prop := fun a b c h => a = b ∨ a = c ∨ b = c → h
    let d₁ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    let d₂ : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
    let d₁₁ : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
    let labelled : Set YoungDiagram → (∀ {A : Type 1} [Ring A], Set A → A × A × A → Prop) →
        Prop :=
      fun S claim =>
        ∀ (A : Type 1) [Ring A] (B : Set A) (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B)
          (X : YoungDiagram → 𝒞.C) (x : A × A × A), IsBoxRuleLabelling S X →
          marks 𝒞 x (X d₁) (X d₂) (X d₁₁) → claim B x
    let realised : Set YoungDiagram → (ℂ → ℂ → ℂ → Prop) → Prop := fun S ok =>
      ∀ q r γ : ℂ, ok q r γ →
        ∃ (A : Type 1) (_ : Ring A) (B : Set A) (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B)
          (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling S X ∧
            eig (X d₁) (X d₂) (X d₁₁) (γ * q) (-γ * q⁻¹) (γ * r⁻¹)
    let fusion : Set YoungDiagram → ℂ → ℂ → ℂ → Prop := fun S q r γ =>
      (γ = 1 ∨ γ = Complex.I) ∧ IsOfFinOrder q ∧ q ≠ 1 ∧ q ≠ -1 ∧
        (∃ n : ℤ, r = q ^ n ∨ r = -q ^ n) ∧
          (IsFusionParameter S q r ∨ IsFusionParameter S (-q) (-r))
    let formal : ℂ → ℂ → ℂ → Prop := allow fun q r =>
      IsOfFinOrder q ∧ (r = 1 ∨ r = -1) ∨ ¬IsOfFinOrder q ∧ ∀ n : ℤ, r ≠ q ^ n ∧ r ≠ -q ^ n
    let relabelled : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → Prop := fun a b c a' b' c' =>
      orbit a b c a' b' c' ∨ orbit b a c a' b' c'
    let differ : ℂ → ℂ → ℂ → Prop → Prop := fun a b _ _ => a ≠ b
    let threeBoxes : Set YoungDiagram → Prop := fun P =>
      ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ P
    let fused : Set YoungDiagram → Set YoungDiagram → Prop := fun P S =>
      {t : ℂ × ℂ × ℂ | fusion P t.1 t.2.1 t.2.2}.Finite ∧
        labelled S (fun B x => classified B x (fusion P) differ ∧ monoidal B x relabelled) ∧
        realised S (fusion P)
    (∀ N : ℕ, 3 ≤ N →
      let ι := (Matrix.orthogonalGroup (Fin N) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      let E : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
      let B := GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory
      let x := (GrothendieckRing.mk V,
        GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1,
        GrothendieckRing.mk E)
      classified B x (allow fun q r => r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)) coincide ∧
        monoidal B x orbit) ∧
    (∀ N : ℕ, 2 ≤ N →
      let ι := (Matrix.symplecticGroup (Fin N) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      let E : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
      let B := GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory
      let x := (GrothendieckRing.mk V,
        GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E,
        GrothendieckRing.mk E - 1)
      classified B x (allow fun q r => r = -q ^ (2 * N + 1)) coincide ∧ monoidal B x orbit) ∧
    (∀ N M : ℕ,
      (let P := orthogonalLabels N M
       let K : Set YoungDiagram := {κ | κ ∉ P ∧ ∀ μ ∈ P, μ ⋖ κ ∨ κ ⋖ μ ↔
         μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 1 ∧ μ.colLen 0 = N - 1}
       threeBoxes P → K.Nonempty ∧ ∀ κ ∈ K, fused P (P ∪ {κ})) ∧
      (let P := orthoSymplecticLabels N M
       threeBoxes P → fused P P) ∧
      (let P := symplecticLabels N M
       threeBoxes P → fused P P)) ∧
    labelled Set.univ (fun B x => classified B x formal coincide ∧ monoidal B x relabelled) ∧
    realised Set.univ formal := by
  intro eig marks classified orbit monoidal allow coincide d₁ d₂ d₁₁ labelled realised fusion
    formal relabelled differ threeBoxes fused
  have hC := fun (P : Param ℂ) (hP : StatementNotions.IsGeneric P) => hP.hasPowerCategory
  refine ⟨fun N hN => ?_, fun N hN => ?_,
    fun N M => ⟨fun h3 => ⟨?_, fun κ ⟨hκ, hadj⟩ => ?_⟩, fun h3 => ?_, fun h3 => ?_⟩,
    fun A _ B 𝒞₀ X₀ x h₀ hx₀ => ⟨⟨StatementNotions.generic_parameters h₀ hx₀,
      StatementNotions.generic_existence hC h₀ hx₀, StatementNotions.generic_uniqueness hC h₀ hx₀⟩,
      StatementNotions.generic_monoidal hC h₀ hx₀⟩,
    StatementNotions.generic_realised hC⟩
  · intro ι V E B x
    have h2 := two_mem_permissibleOrthogonal (N := N) (by omega)
    obtain ⟨c1, c2, c3⟩ := classical_classification (x := x) (n := N - 1) (ε := (1 : ℂ))
      one_ne_zero mem_permissibleOrthogonal_of_le h2.1 h2.2 (exists_marked_orthogonal.{v, u} hN
        fun t => isRegular_permissibleOrthogonal (by omega) _ (ParamFamily.goodParameter_cases t))
      (exists_hasFamilyData_permissibleOrthogonal hN)
      (fun 𝒞 𝒞' X X' h h' q γ hq hγ he he' => classical_equivalence.{1}
        mem_permissibleOrthogonal_of_le h2.1 h2.2 (exists_reference_orthogonal.{1} hN)
        𝒞 𝒞' X X' h h' q γ hq hγ he he')
    obtain ⟨𝒞₀, X₀, h₀, hx₀, -⟩ := exists_marked_orthogonal.{v, u} hN
      (fun t => isRegular_permissibleOrthogonal (by omega) _ (ParamFamily.goodParameter_cases t)) 1
      (Or.inl Units.val_one)
    refine ⟨⟨fun 𝒞 X X₂ X₁₁ hm => ?_, fun q r γ ⟨h0, h0', hγ, hq, hr⟩ => ?_,
      fun 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c hm hm' he he' _ =>
        c3 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c hm hm' he he'⟩,
      orthogonal_monoidal N hN ⟨𝒞₀, X₀, h₀, hx₀⟩ c1 c3⟩
    · obtain ⟨q, r, γ, ⟨h0, h1, h2, h3, h4⟩, he⟩ := c1 𝒞 X X₂ X₁₁ hm
      exact ⟨q, r, γ, ⟨h0, h1, h2, h3, h4.imp (fun h => by rw [h, one_mul]) fun ⟨hev, h⟩ =>
        ⟨by obtain ⟨j, hj⟩ := hev; exact ⟨j, by omega⟩, by rw [h, one_mul]⟩⟩, he⟩
    · exact c2 q r γ ⟨h0, h0', hγ, hq, hr.imp (fun h => by rw [one_mul]; exact h)
        (fun ⟨ho, h⟩ => ⟨Nat.Odd.sub_odd ho odd_one, by rw [one_mul]; exact h⟩)⟩
  · intro ι V E B x
    have h2 := two_mem_permissibleSymplectic hN
    obtain ⟨c1, c2, c3⟩ := classical_classification (x := x) (n := 2 * N + 1) (ε := (-1 : ℂ))
      (neg_ne_zero.2 one_ne_zero) mem_permissibleSymplectic_of_le h2.1 h2.2
      (exists_marked_symplectic.{v, u} hN)
      (exists_hasFamilyData_permissibleSymplectic hN)
      (fun 𝒞 𝒞' X X' h h' q γ hq hγ he he' => classical_equivalence.{1}
        mem_permissibleSymplectic_of_le h2.1 h2.2 (exists_reference_symplectic.{1} hN)
        𝒞 𝒞' X X' h h' q γ hq hγ he he')
    have hodd : ¬Even (2 * N + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one N)
    obtain ⟨𝒞₀, X₀, h₀, hx₀, -⟩ := exists_marked_symplectic.{v, u} hN 1 (Or.inl Units.val_one)
    refine ⟨⟨fun 𝒞 X X₂ X₁₁ hm => ?_, fun q r γ ⟨h0, h0', hγ, hq, hr⟩ => ?_,
      fun 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c hm hm' he he' _ =>
        c3 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c hm hm' he he'⟩,
      symplectic_monoidal N hN ⟨𝒞₀, X₀, h₀, hx₀⟩ c1 c3⟩
    · obtain ⟨q, r, γ, ⟨h0, h1, h2, h3, h4⟩, he⟩ := c1 𝒞 X X₂ X₁₁ hm
      exact ⟨q, r, γ, ⟨h0, h1, h2, h3, by
        rw [h4.resolve_right fun h => hodd h.1, neg_one_mul]⟩, he⟩
    · exact c2 q r γ ⟨h0, h0', hγ, hq, Or.inl (by rw [neg_one_mul]; exact hr)⟩
  · rw [← labelSet_true_true] at h3
    obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
    exact ⟨extraLabel N M, extraLabel_notMem hN, fun μ hμ =>
      StatementNotions.adjacent_iff_covBy.symm.trans
        (StatementNotions.adjacent_extraLabel_iff_lengths hN hM hμ)⟩
  · rw [← labelSet_true_true] at h3
    obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
    have hmem := fun (μ : YoungDiagram) (hμ : μ.card ≤ 3) =>
      StatementNotions.mem_orthogonalLabels_of_card_le_three hN hM hμ
    refine ⟨labelSet_true_true N M ▸ finite_isFusionTriple h3,
      fun A _ B 𝒞₀ X₀ x hX₀ hx₀ => ?_, fun q r γ hok => ?_⟩
    · obtain ⟨Y, hY, hYX⟩ :=
        StatementNotions.exists_isBoxRuleLabelling_completedLabels hN hM hκ hadj hX₀
      have hy : marks 𝒞₀ x (Y d₁) (Y d₂) (Y d₁₁) := by
        rwa [hYX _ (hmem _ (by decide)), hYX _ (hmem _ (by decide)), hYX _ (hmem _ (by decide))]
      exact ⟨completed_classified h3 (exists_isFusionTriple_of_completedLabels h3)
          (hasCompletedRules h3) 𝒞₀ hY hy,
        fun 𝒞 _ _ _ 𝒞' _ _ _ _ _ _ _ _ _ hm hm' he he' _ _ _ =>
          fusion_monoidal.{1} h3 (isConnectedBelow_completedLabels hN hM)
            (labelSet_true_true N M ▸ orthogonalLabels_subset_completedLabels N M)
            (fun _ h => h ▸ transpose_preimage_completedLabels N)
            (exists_isFusionTriple_of_completedLabels h3)
            (exists_reference_completed (hasCompletedRules h3) h3) 𝒞₀ hY hy 𝒞 𝒞' hm hm' he he'⟩
    · obtain ⟨A, _, B, 𝒞, Y, hY, he⟩ := completed_realised.{1} (hasCompletedRules h3) h3 hok
      obtain ⟨X, hX, hXY⟩ :=
        StatementNotions.exists_isBoxRuleLabelling_union hN hM hκ hadj hY
      refine ⟨A, _, B, 𝒞, X, hX, ?_⟩
      rw [hXY _ (hmem _ (by decide)), hXY _ (hmem _ (by decide)), hXY _ (hmem _ (by decide))]
      exact he
  · rw [← labelSet_true_false] at h3 ⊢
    refine ⟨finite_isFusionTriple h3, fun A _ B 𝒞₀ X₀ x hX₀ hx₀ => ⟨fusion_classified.{1} h3
        (.of_le mem_labelSet_of_le) subset_rfl (exists_isFusionTriple_of_labelling h3)
        (exists_reference_fusion h3) 𝒞₀ hX₀ hx₀,
      fun 𝒞 _ _ _ 𝒞' _ _ _ _ _ _ _ _ _ hm hm' he he' _ _ _ => fusion_monoidal.{1} h3
        (.of_le mem_labelSet_of_le) subset_rfl transpose_preimage_labelSet
        (exists_isFusionTriple_of_labelling h3) (exists_reference_fusion h3) 𝒞₀ hX₀ hx₀ 𝒞 𝒞'
        hm hm' he he'⟩, fun q r γ hok => ?_⟩
    have hodd := odd_of_isFusionTriple_orthoSymplecticLabels (labelSet_true_false N M ▸ h3)
      q r γ (labelSet_true_false N M ▸ hok)
    obtain ⟨A, _, B, 𝒞, X, q₀, r₀, γ₀, hX, hok₀, he₀⟩ := exists_fusion_model.{1, v, u} h3
      fun _ => hodd
    exact fusion_realised h3 (.of_le mem_labelSet_of_le) 𝒞 hX hok₀ he₀ hok
  · rw [← labelSet_false_false] at h3 ⊢
    refine ⟨finite_isFusionTriple h3, fun A _ B 𝒞₀ X₀ x hX₀ hx₀ => ⟨fusion_classified.{1} h3
        (.of_le mem_labelSet_of_le) subset_rfl (exists_isFusionTriple_of_labelling h3)
        (exists_reference_fusion h3) 𝒞₀ hX₀ hx₀,
      fun 𝒞 _ _ _ 𝒞' _ _ _ _ _ _ _ _ _ hm hm' he he' _ _ _ => fusion_monoidal.{1} h3
        (.of_le mem_labelSet_of_le) subset_rfl transpose_preimage_labelSet
        (exists_isFusionTriple_of_labelling h3) (exists_reference_fusion h3) 𝒞₀ hX₀ hx₀ 𝒞 𝒞'
        hm hm' he he'⟩, fun q r γ hok => ?_⟩
    obtain ⟨A, _, B, 𝒞, X, q₀, r₀, γ₀, hX, hok₀, he₀⟩ := exists_fusion_model.{1, v, u} h3
      nofun
    exact fusion_realised h3 (.of_le mem_labelSet_of_le) 𝒞 hX hok₀ he₀ hok
