import Canon.KLR.BraidFunctor
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.LeftGreedy
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.KLR.BraidingBimoduleUnit

/-!
# Tests for the braiding functor of a braid

The target labels are those at the source permuted by the braid. The trivial braid has the
identity; a generator has the braiding functor of its transposition, so it does not fix two
different labels, and it takes a bounded above complex of projective modules to its tensor product
with the bimodule of the transposition, term by term; `σ 0 * σ 0 * σ 1` on three strands has the
composite of two braiding functors, that of `σ 0` first; on two strands the generator has the
braiding functor of the transposition, which moves the line without black strands by `-⟨λ, λ'⟩`, and
its inverse has a quasi-inverse, which undoes it. A braid determines its functor up to isomorphism:
its normal form is unique, and so is a quasi-inverse.
-/

namespace KLR.BraidFunctorSanity

open CategoryTheory Braid Braid.BraidGroup RightGradedModuleCat

universe u v w

attribute [local instance] HasDerivedCategory.standard

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {D : QuantumGroup.CartanDatum I}
  {E : Type w} [AddCommGroup E] [Module ℂ E] {Rz : QuantumGroup.Realization D E}
  (B : Rz.InvariantForm) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (KLRAlgebra.IsHomogeneous D.pairing Q)] {l : ℕ}

/-- The permutation that a factor applies to the labels. -/
def relabelling (x : Bool × Equiv.Perm (Fin l)) : Equiv.Perm (Fin l) :=
  if x.1 then x.2⁻¹ else x.2

/-- The labels at the end of a composite along a list of factors. -/
theorem labels_of_word : ∀ (ws : List (Bool × Equiv.Perm (Fin l))) (lam : Fin l → I → ℕ)
    (Λ : RedWeights Rz lam) (mu : Fin l → I → ℕ)
    (F : TangleFunctor.Cat D Q lam ⥤ TangleFunctor.Cat D Q mu),
    IsBraidingWordFunctor B Q ws lam Λ mu F →
      mu = lam ∘ ⇑((ws.map relabelling).prod)
  | [], _, _, _, _, ⟨h, _⟩ => by simp [h]
  | (true, w) :: ws, lam, Λ, mu, _, ⟨G, h, _⟩ => by
    rw [labels_of_word ws _ _ mu G h]
    ext1 i
    simp [relabelling]
  | (false, w) :: ws, _, _, mu, _, ⟨κ, h, E, G, _, _, hG, _⟩ => by
    subst h
    rw [labels_of_word ws _ _ mu G hG]
    ext1 i
    simp [relabelling]

/-- The labels at the end are those at the start permuted by the braid. -/
theorem labels_eq (σ : Braid.BraidGroup l) (lam : Fin l → I → ℕ) (Λ : RedWeights Rz lam)
    (mu : Fin l → I → ℕ)
    (F : TangleFunctor.Cat D Q lam ⥤ TangleFunctor.Cat D Q mu)
    (hF : IsBraidFunctor B Q σ lam Λ mu F) : mu = lam ∘ ⇑(toPerm l σ) := by
  rcases hF with ⟨hl, h⟩ | ⟨p, ξ, hξ, h⟩
  · have : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.2 hl
    rw [labels_of_word B Q _ _ _ _ _ h, Subsingleton.elim (toPerm l σ) 1]
    simp
  · rw [labels_of_word B Q _ _ _ _ _ h, hξ.1, map_mul, map_zpow, toPerm_garside,
      map_list_prod, List.map_append, List.prod_append, List.map_map, List.map_replicate,
      List.prod_replicate]
    congr 3
    · rcases le_or_gt 0 p with hp | hp
      · lift p to ℕ using hp
        have hr : (Fin.revPerm : Equiv.Perm (Fin l))⁻¹ = Fin.revPerm := Equiv.ext fun i => by simp
        simp [relabelling, hr]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = -(m : ℤ) := ⟨p.natAbs, by omega⟩
        have hr : (Fin.revPerm : Equiv.Perm (Fin l))⁻¹ = Fin.revPerm := Equiv.ext fun i => by simp
        rw [decide_eq_false (by omega), zpow_neg, zpow_natCast, ← inv_pow, hr]
        simp [relabelling]

/-- A list of factors determines the functor up to isomorphism. -/
theorem word_unique : ∀ (ws : List (Bool × Equiv.Perm (Fin l))) (lam : Fin l → I → ℕ)
    (Λ : RedWeights Rz lam) (mu : Fin l → I → ℕ)
    (F F' : TangleFunctor.Cat D Q lam ⥤ TangleFunctor.Cat D Q mu),
    IsBraidingWordFunctor B Q ws lam Λ mu F →
      IsBraidingWordFunctor B Q ws lam Λ mu F' → Nonempty (F ≅ F')
  | [], _, _, _, _, _, ⟨_, ⟨e⟩⟩, ⟨_, ⟨e'⟩⟩ => ⟨e ≪≫ e'.symm⟩
  | (true, _) :: ws, _, _, _, _, _, ⟨G, hG, ⟨e⟩⟩, ⟨G', hG', ⟨e'⟩⟩ => by
    obtain ⟨g⟩ := word_unique ws _ _ _ G G' hG hG'
    exact ⟨e ≪≫ Functor.isoWhiskerLeft _ g ≪≫ e'.symm⟩
  | (false, w) :: ws, _, Λ, _, _, _, ⟨κ, h, E, G, ⟨a⟩, ⟨_⟩, hG, ⟨e⟩⟩,
      ⟨κ', h', E', G', ⟨_⟩, ⟨b'⟩, hG', ⟨e'⟩⟩ => by
    obtain rfl : κ = κ' := (w⁻¹).surjective.injective_comp_right (h.trans h'.symm)
    subst h
    obtain ⟨g⟩ := word_unique ws _ _ _ G G' hG hG'
    let B := braidingFunctorBlocks B Q κ (Λ.unperm w rfl) w
    have x : E' ≅ E :=
      E'.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft E' a.symm ≪≫
        (Functor.associator E' B E).symm ≪≫ Functor.isoWhiskerRight b' E ≪≫ E.leftUnitor
    exact ⟨e ≪≫ Functor.isoWhiskerRight x.symm G ≪≫ Functor.isoWhiskerLeft E' g ≪≫ e'.symm⟩

/-- A braid determines its functor up to isomorphism. -/
theorem unique (σ : Braid.BraidGroup l) (lam : Fin l → I → ℕ) (Λ : RedWeights Rz lam)
    (mu : Fin l → I → ℕ)
    (F F' : TangleFunctor.Cat D Q lam ⥤ TangleFunctor.Cat D Q mu)
    (hF : IsBraidFunctor B Q σ lam Λ mu F) (hF' : IsBraidFunctor B Q σ lam Λ mu F') :
    Nonempty (F ≅ F') := by
  rcases hF with ⟨hl, h⟩ | ⟨p, ξ, hξ, h⟩ <;> rcases hF' with ⟨hl', h'⟩ | ⟨p', ξ', hξ', h'⟩
  · exact word_unique B Q _ _ _ _ _ _ h h'
  · exact absurd hξ' (IsLeftGreedyNormalForm.not_of_le_one hl)
  · exact absurd hξ (IsLeftGreedyNormalForm.not_of_le_one hl')
  · obtain ⟨rfl, rfl⟩ := hξ.unique hξ'
    exact word_unique B Q _ _ _ _ _ _ h h'

/-- The trivial braid has the identity functor. -/
theorem one (lam : Fin l → I → ℕ) (Λ : RedWeights Rz lam) : IsBraidFunctor B Q 1 lam Λ lam (𝟭 _) := by
  rcases le_or_gt l 1 with hl | hl
  · exact Or.inl ⟨hl, rfl, ⟨Iso.refl _⟩⟩
  · refine Or.inr ⟨0, [], ?_, rfl, ⟨Iso.refl _⟩⟩
    exact isLeftGreedyNormalForm_of_isLeftCanonicalForm hl
      (by simpa using isLeftCanonicalForm_garside_zpow l 0)

/-- A generator has the braiding functor of its transposition. -/
theorem generator (hl : 3 ≤ l) (i : Fin (l - 1)) (lam : Fin l → I → ℕ) (Λ : RedWeights Rz lam) :
    IsBraidFunctor B Q (σ i) lam Λ (lam ∘ ⇑((toPerm l (σ i))⁻¹)⁻¹)
      (braidingFunctorBlocks B Q lam Λ (toPerm l (σ i))⁻¹ ⋙ 𝟭 _) :=
  Or.inr ⟨0, [σ i], isLeftGreedyNormalForm_of_isLeftCanonicalForm (by omega)
    (isLeftCanonicalForm_σ hl i), 𝟭 _, ⟨rfl, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩

/-- Value. A generator acts by the left derived tensor product with the bimodule of its
transposition: a bounded above complex of projective modules goes to its tensor product taken
termwise. -/
theorem generator_projective (hl : 3 ≤ l) (i : Fin (l - 1)) (lam : Fin l → I → ℕ)
    (Λ : RedWeights Rz lam)
    (F : TangleFunctor.Cat D Q lam ⥤ TangleFunctor.Cat D Q (lam ∘ ⇑((toPerm l (σ i))⁻¹)⁻¹))
    (hF : IsBraidFunctor B Q (σ i) lam Λ _ F) (X : TangleFunctor.Cat D Q lam) (ν : Multiset I)
    (K : CochainComplex (ComplexGradedModules D Q lam ν) ℤ) (n : ℤ) [K.IsStrictlyLE n]
    [∀ j, Projective (K.X j)] (e : DerivedCategory.Q.obj K ≅ (X ν).obj) :
    Nonempty ((F.obj X ν).obj ≅ DerivedCategory.Q.obj
      (((BraidingBimodule.gradedBimodule B Q lam Λ (toPerm l (σ i))⁻¹
        ν).tensor.mapHomologicalComplex _).obj K)) := by
  obtain ⟨φ⟩ := unique B Q _ _ _ _ _ _ hF (generator B Q hl i lam Λ)
  have := CochainComplex.isKProjective_of_projective K n
  exact ⟨(ObjectProperty.ι _).mapIso ((Pi.eval _ ν).mapIso (φ.app X)) ≪≫
    Functor.leftDerivedMinusIso _ (X ν) K e⟩

/-- A generator is not realised by a functor that keeps two different labels in place. -/
theorem generator_not_fixed (i : Fin (l - 1)) (lam : Fin l → I → ℕ)
    (h : lam ⟨i.val, by omega⟩ ≠ lam ⟨i.val + 1, by omega⟩)
    (Λ : RedWeights Rz lam) (F : TangleFunctor.Cat D Q lam ⥤ TangleFunctor.Cat D Q lam) :
    ¬ IsBraidFunctor B Q (σ i) lam Λ lam F := fun hF => by
  have e := congrFun (labels_eq B Q _ _ _ _ F hF) ⟨i.val, by omega⟩
  rw [Function.comp_apply, toPerm_σ_apply_left] at e
  exact h e

/-- On three strands `σ 0 * σ 0 * σ 1` has the functor of `σ 0` followed by that of `σ 0 * σ 1`. -/
theorem three_braid (lam : Fin 3 → I → ℕ) (Λ : RedWeights Rz lam) :
    let w₁ : Equiv.Perm (Fin 3) := (toPerm 3 (σ 0))⁻¹
    let w₂ : Equiv.Perm (Fin 3) := (toPerm 3 (σ 0 * σ 1))⁻¹
    IsBraidFunctor B Q (σ 0 * σ 0 * σ 1) lam Λ ((lam ∘ ⇑w₁⁻¹) ∘ ⇑w₂⁻¹)
      (braidingFunctorBlocks B Q lam Λ w₁ ⋙
        braidingFunctorBlocks B Q (lam ∘ ⇑w₁⁻¹) (Λ.perm w₁) w₂ ⋙ 𝟭 _) :=
  Or.inr ⟨0, _, three_isLeftGreedyNormalForm_σ_σ_σ, _, ⟨𝟭 _, ⟨rfl, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩,
    ⟨Iso.refl _⟩⟩

/-- On two strands the generator is the half twist and has the braiding functor of the
transposition itself, not a quasi-inverse. -/
theorem two_generator (lam : Fin 2 → I → ℕ) (Λ : RedWeights Rz lam) :
    IsBraidFunctor B Q (σ (0 : Fin (2 - 1))) lam Λ (lam ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin 2))⁻¹)
      (braidingFunctorBlocks B Q lam Λ Fin.revPerm ⋙ 𝟭 _) := by
  refine Or.inr ⟨1, [], isLeftGreedyNormalForm_of_isLeftCanonicalForm le_rfl ?_,
    𝟭 _, ⟨rfl, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩
  have e : σ (0 : Fin (2 - 1)) = garside 2 ^ (1 : ℤ) := (zpow_one _).symm
  rw [e]
  exact isLeftCanonicalForm_garside_zpow 2 1

/-- Value. On two strands labelled `λ` and `λ'` the generator moves the line without black strands
by `-⟨λ, λ'⟩`. -/
theorem two_generator_line (lam : Fin 2 → I → ℕ) (Λ : RedWeights Rz lam)
    (F : TangleFunctor.Cat D Q lam ⥤
      TangleFunctor.Cat D Q (lam ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin 2))⁻¹))
    (hF : IsBraidFunctor B Q (σ (0 : Fin (2 - 1))) lam Λ _ F) (X : TangleFunctor.Cat D Q lam) (z : ℂ)
    (e : (X 0).obj ≅ (DerivedCategory.singleFunctor _ 0).obj (free (X := PUnit) fun _ => z)) :
    Nonempty ((F.obj X 0).obj ≅ (DerivedCategory.singleFunctor _ 0).obj
      (free (X := PUnit) fun _ => z - B.form (Λ.1 0) (Λ.1 1))) := by
  obtain ⟨φ⟩ := unique B Q _ _ _ _ _ _ hF (two_generator B Q lam Λ)
  let M : ComplexGradedModules D Q lam 0 := free (X := PUnit) fun _ => z
  let K := (CochainComplex.singleFunctor (ComplexGradedModules D Q lam 0) 0).obj M
  have hM : Projective M := inferInstanceAs (Projective (free (X := PUnit) fun _ => z))
  have hK : ∀ i, Projective (K.X i) := fun i => by
    by_cases h : i = 0
    · subst h
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).symm hM
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i h).projective
  have := CochainComplex.isKProjective_of_projective K 0
  obtain ⟨g⟩ := BraidingBimodule.nonempty_tensor_free_iso Q lam B Λ z
  let T := (BraidingBimodule.gradedBimodule B Q lam Λ Fin.revPerm 0).tensor
  exact ⟨(ObjectProperty.ι _).mapIso ((Pi.eval _ (0 : Multiset I)).mapIso (φ.app X)) ≪≫
    Functor.leftDerivedMinusIso T (X 0) K
      (((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm ≪≫ e.symm) ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex T
      (ComplexShape.up ℤ) 0).app M ≪≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso g) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm⟩

/-- Its square has the braiding functor applied twice. -/
theorem two_square (lam : Fin 2 → I → ℕ) (Λ : RedWeights Rz lam) :
    IsBraidFunctor B Q (garside 2 ^ (2 : ℤ)) lam Λ
      ((lam ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin 2))⁻¹) ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin 2))⁻¹)
      (braidingFunctorBlocks B Q lam Λ Fin.revPerm ⋙
        braidingFunctorBlocks B Q (lam ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin 2))⁻¹)
          (Λ.perm Fin.revPerm) Fin.revPerm ⋙
          𝟭 _) :=
  Or.inr ⟨2, [], isLeftGreedyNormalForm_of_isLeftCanonicalForm le_rfl
      (isLeftCanonicalForm_garside_zpow 2 2),
    _, ⟨𝟭 _, ⟨rfl, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩

/-- On two strands the inverse of the generator has a quasi-inverse of the braiding functor of
the transposition. -/
theorem two_inverse (lam : Fin 2 → I → ℕ) (Λ : RedWeights Rz lam)
    (F : TangleFunctor.Cat D Q (lam ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin 2))⁻¹) ⥤
      TangleFunctor.Cat D Q lam)
    (h₁ : Nonempty (braidingFunctorBlocks B Q lam Λ Fin.revPerm ⋙ F ≅ 𝟭 _))
    (h₂ : Nonempty (F ⋙ braidingFunctorBlocks B Q lam Λ Fin.revPerm ≅ 𝟭 _)) :
    IsBraidFunctor B Q (σ (0 : Fin (2 - 1)))⁻¹ _ (Λ.perm Fin.revPerm) lam F := by
  refine Or.inr ⟨-1, [], isLeftGreedyNormalForm_of_isLeftCanonicalForm le_rfl ?_,
    ?_⟩
  swap
  · rw [show decide ((0 : ℤ) ≤ -1) = false from rfl]
    refine ⟨lam, rfl, F, 𝟭 _, ?_, ?_, ⟨rfl, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩
    · rw [show (Λ.perm Fin.revPerm).unperm Fin.revPerm rfl = Λ from
        Subtype.ext (funext fun a => by simp [RedWeights.perm, RedWeights.unperm])]
      exact h₁
    · rw [show (Λ.perm Fin.revPerm).unperm Fin.revPerm rfl = Λ from
        Subtype.ext (funext fun a => by simp [RedWeights.perm, RedWeights.unperm])]
      exact h₂
  have e : (σ (0 : Fin (2 - 1)))⁻¹ = garside 2 ^ (-1 : ℤ) := by
    rw [zpow_neg_one]
    rfl
  rw [e]
  exact isLeftCanonicalForm_garside_zpow 2 (-1)

/-- On two strands the inverse of the generator is the half twist to the power `-1`. -/
theorem isLeftGreedyNormalForm_two_inverse :
    IsLeftGreedyNormalForm (σ (0 : Fin (2 - 1)))⁻¹ (-1) [] := by
  have e : (σ (0 : Fin (2 - 1)))⁻¹ = garside 2 ^ (-1 : ℤ) := by
    rw [zpow_neg_one]
    rfl
  rw [e]
  exact isLeftGreedyNormalForm_of_isLeftCanonicalForm le_rfl (isLeftCanonicalForm_garside_zpow 2 (-1))

/-- Property. On two strands the functor of the inverse of the generator undoes that of the
generator. -/
theorem two_inverse_comp (lam : Fin 2 → I → ℕ) (Λ : RedWeights Rz lam)
    (F : TangleFunctor.Cat D Q (lam ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin 2))⁻¹) ⥤
      TangleFunctor.Cat D Q lam)
    (hF : IsBraidFunctor B Q (σ (0 : Fin (2 - 1)))⁻¹ _ (Λ.perm Fin.revPerm) lam F) :
    Nonempty (braidingFunctorBlocks B Q lam Λ Fin.revPerm ⋙ F ≅ 𝟭 _) := by
  rcases hF with ⟨hl, -⟩ | ⟨p, ξ, hξ, h⟩
  · exact absurd hl (by norm_num)
  obtain ⟨rfl, rfl⟩ := hξ.unique isLeftGreedyNormalForm_two_inverse
  rw [show decide ((0 : ℤ) ≤ -1) = false from rfl] at h
  obtain ⟨κ, hκ, R, G, ⟨a⟩, -, ⟨hG, ⟨g⟩⟩, ⟨f⟩⟩ := h
  subst hG
  rw [show (Λ.perm Fin.revPerm).unperm Fin.revPerm hκ = Λ from
    Subtype.ext (funext fun a => by simp [RedWeights.perm, RedWeights.unperm])] at a
  exact ⟨Functor.isoWhiskerLeft _ (f ≪≫ Functor.isoWhiskerLeft R g ≪≫ R.rightUnitor) ≪≫ a⟩

end KLR.BraidFunctorSanity
