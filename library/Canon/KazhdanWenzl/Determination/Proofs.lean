/-
The proof that the braiding eigenvalues determine an orthogonal or symplectic braided category.
-/
import Canon.KazhdanWenzl.Determination.Statements
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.DeterminationClassical
import Canon.Lemmas.KazhdanWenzl.VectorFusion.HookObject
import Canon.Lemmas.FurtherNotions.TubaWenzl.FormalDetermination

/-!
# The eigenvalues determine the braided category

`TubaWenzl.braiding_eigenvalues_determine_proved`, from the classification of categories labelled by
Young diagrams in `Canon/Lemmas/KazhdanWenzl/BCD` and by weights in
`Canon/Lemmas/KazhdanWenzl/VectorFusion`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TubaWenzl

universe v u

/-- **The braiding eigenvalues determine an orthogonal or symplectic braided category** (Tuba
and Wenzl).

Route: Tuba–Wenzl, Theorem 9.4 (a), by the second half of the proof of Theorem 9.3. Crossings and
cups over caps generate the endomorphisms of the tensor powers (Theorem 8.5;
`TubaWenzl.Tower.genHom_surjective_of_finrank_le`, beside a reference category with the same
dimensions), and two categories in which they satisfy the same relations are equivalent (Theorem 4.8
with Corollary 4.9, and Theorem 3.5; `TubaWenzl.Tower.exists_braided_equivalence_of_surjective`).
The scalar of `X` is that of an exact pairing, morphisms between `𝟙` and `X ⊗ X` forming lines
(`TubaWenzl.HasThreeSummandSquare.exists_loop_of_zigzag`). For the two groups a labelling of one
category by Young diagrams is moved to the other along the rings, the marked summands are the labels
of two boxes (`TubaWenzl.BraidedCategorification.determines_of_labelling`), and the equivalence is
the uniqueness clause of `TubaWenzl.classical_classification`. The fusion rings are
`TubaWenzl.isEigenvalueDetermined_of_isHookObject`. Diagrams label those of `O(N)` and of type `C`,
and `TubaWenzl.isDetermined_fusion` gives the equivalence. For these rings the side condition for
`b ^ 2 = c ^ 2` is not needed, as the eigenvalues fix the loop value. For `O(∞)` it is: the result
is `StatementNotions.generic_uniqueness` for the marked summands (`FurtherNotions.determines_of_univ`).
Departure: the source's proof is for `O(N)` and `Sp(N)` alone. Categories of types `B` and `D` are
labelled by weights. For type `B` the objects get a sign, which brings back the diagrams
(`TubaWenzl.exists_equivalence_loopsB`). For type `D` an isomorphism of the determinant with the
unit object generates both categories over the image of one of `O(2n)`
(`TubaWenzl.exists_equivalence_weightsD`). -/
theorem TubaWenzl.braiding_eigenvalues_determine_proved :
    let acts : ∀ {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [BraidedCategory C], C → C → ℂ → Prop :=
      fun {C} _ _ _ _ _ X W a => rSymbol ℂ X X W = a • LinearMap.id
    let splits : ∀ {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C],
        C → C → C → Prop :=
      fun {C} _ _ _ X Y Z => Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧ IsEmpty (Y ≅ 𝟙_ C) ∧
        IsEmpty (Z ≅ 𝟙_ C) ∧ Nonempty (X ⊗ X ≅ 𝟙_ C ⊞ (Y ⊞ Z))
    let determined : ∀ {A : Type 1} [Ring A] {B : Set A}
        (𝒞 𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B), 𝒞.C → 𝒞'.C → Prop :=
      fun 𝒞 𝒞' X X' => ∀ (Y Z : 𝒞.C) (Y' Z' : 𝒞'.C) (a b c : ℂ),
        splits X Y Z → splits X' Y' Z' →
        𝒞.iso.1.symm (GrothendieckRing.mk Y) = 𝒞'.iso.1.symm (GrothendieckRing.mk Y') →
        𝒞.iso.1.symm (GrothendieckRing.mk Z) = 𝒞'.iso.1.symm (GrothendieckRing.mk Z') →
        acts X (𝟙_ 𝒞.C) a → acts X Y b → acts X Z c →
        acts X' (𝟙_ 𝒞'.C) a → acts X' Y' b → acts X' Z' c →
        (∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ ∀ (ι : 𝟙_ 𝒞.C ⟶ X ⊗ X) (π : X ⊗ X ⟶ 𝟙_ 𝒞.C),
          (λ_ X).inv ≫ ι ▷ X ≫ (α_ X X X).hom ≫ X ◁ π ≫ (ρ_ X).hom = 𝟙 X →
            ι ≫ π = d • 𝟙 (𝟙_ 𝒞.C)) ∧
        ((b ^ 2 = c ^ 2 → ∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d) →
          ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
            IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X'))
    let ofRing : ∀ {A : Type 1} [Ring A], Set A → A → Prop :=
      fun {A} _ B x => ∀ (𝒞 𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X : 𝒞.C) (X' : 𝒞'.C),
        𝒞.iso.1 x = GrothendieckRing.mk X → 𝒞'.iso.1 x = GrothendieckRing.mk X' →
        Simple X → Simple X' → determined 𝒞 𝒞' X X'
    (∀ N : ℕ, 3 ≤ N →
      let ι := (Matrix.orthogonalGroup (Fin N) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      ofRing (GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory)
        (GrothendieckRing.mk V)) ∧
    (∀ m : ℕ, 2 ≤ m →
      let ι := (Matrix.symplecticGroup (Fin m) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      ofRing (GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory)
        (GrothendieckRing.mk V)) ∧
    (∀ (D : Type 1) [Category.{0} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
      [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [IsSemisimple D]
      [IsTensor ℂ D] (N : ℕ) (q : ℂ) (V : D),
      (IsAssociatedFusionCategory false N q V ∨ ∃ S, IsVectorFusionCategory S N q V) →
      (∃ W : D, IsHookObject V W) →
      ofRing (GrothendieckRing.simpleClasses D) (GrothendieckRing.mk V)) ∧
    ∀ (A : Type 1) [Ring A] (B : Set A) (x : A) (𝒟 : BraidedCategorification.{0, 1, v, u} ℂ B)
      (L : YoungDiagram → 𝒟.C), IsBoxRuleLabelling Set.univ L →
      𝒟.iso.1 x = GrothendieckRing.mk (L (YoungDiagram.ofRowLens [1] (by decide))) →
      ofRing B x := by
  intro acts splits determined ofRing
  refine ⟨fun N hN => ?_, fun N hN => ?_, fun D _ _ _ _ _ _ _ _ _ N q V h hV => ?_,
    fun A _ B x 𝒟 L hL hx => ?_⟩
  · intro ι V 𝒞 𝒞' X X' hX hX' sX sX' Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc'
    have h2 := two_mem_permissibleOrthogonal (N := N) (show 2 ≤ N by omega)
    obtain ⟨L, hL, ⟨e⟩, hS⟩ := exists_determined_labelling_orthogonal.{v, u} hN 𝒞 𝒞' X hX
    have hXX' : 𝒞.iso.1.symm (GrothendieckRing.mk X) =
        𝒞'.iso.1.symm (GrothendieckRing.mk X') :=
      ((𝒞.iso.1.symm_apply_eq).2 hX.symm).trans ((𝒞'.iso.1.symm_apply_eq).2 hX'.symm).symm
    exact (BraidedCategorification.determines_of_labelling h2.1 h2.2 𝒞 𝒞' hL hS e hXX'
      Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc').imp id fun hF _ => hF
  · intro ι V 𝒞 𝒞' X X' hX hX' sX sX' Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc'
    have h2 := two_mem_permissibleSymplectic hN
    obtain ⟨L, hL, ⟨e⟩, hS⟩ := exists_determined_labelling_symplectic.{v, u} hN 𝒞 𝒞' X hX
    have hXX' : 𝒞.iso.1.symm (GrothendieckRing.mk X) =
        𝒞'.iso.1.symm (GrothendieckRing.mk X') :=
      ((𝒞.iso.1.symm_apply_eq).2 hX.symm).trans ((𝒞'.iso.1.symm_apply_eq).2 hX'.symm).symm
    exact (BraidedCategorification.determines_of_labelling h2.1 h2.2 𝒞 𝒞' hL hS e hXX'
      Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc').imp id fun hF _ => hF
  · intro 𝒞 𝒞' X X' hX hX' sX sX' Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc'
    exact (isEigenvalueDetermined_of_isHookObject h hV 𝒞 𝒞' X X' hX hX' sX sX' Y Z Y' Z' a b c hs
      hs' hY hZ ha hb hc ha' hb' hc').imp id fun hF _ => hF
  · intro 𝒞 𝒞' X X' hX hX' _ sX' Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc'
    obtain ⟨M, hM, hval⟩ := 𝒟.exists_labelling 𝒞 hL
    obtain ⟨e⟩ : Nonempty (M oneBox ≅ X) := GrothendieckRing.nonempty_iso_of_mk_eq ℂ (by
      rw [← hval oneBox hL.2.1, ← hX, ← 𝒟.iso.1.symm_apply_eq.2 hx.symm])
    exact FurtherNotions.determines_of_univ 𝒞 𝒞' hM e
      (((𝒞.iso.1.symm_apply_eq).2 hX.symm).trans ((𝒞'.iso.1.symm_apply_eq).2 hX'.symm).symm)
      Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc'
