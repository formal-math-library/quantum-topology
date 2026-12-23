import Canon.Lemmas.ComplementaryLemmas.QuotientMonodromy
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Monodromy
import Canon.StatementNotions.LyubashenkoRepresentation
import Canon.Topology.MappingClassGroup.QuantumRepresentation

/-!
# The operators of the cycles on the tensor powers of the coend

`CategoryTheory.MappingClassRep` writes the tensor power `f^⊗g` as the product of a list, and
`StatementNotions.IsCycleOperators` as `BraidRep.tensorPow`.  For the coend of a perfect modular
category the operators of both are the same.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat MappingClassRep StatementNotions

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor power as the product of a list is the official one. -/
theorem listTensorPow_eq (f : C) : ∀ g : ℕ, listTensorPow f g = BraidRep.tensorPow f g
  | 0 => rfl
  | g + 1 => congrArg (f ⊗ ·) (listTensorPow_eq f g)

/-- The operator on the last `m` factors, when there are no others. -/
theorem replicateTail_of_le {f E : C} {m g : ℕ} (h : g + 1 ≤ m)
    (φ : ∀ n, listTensorCap (List.replicate n f) E ⟶ listTensorCap (List.replicate n f) E) :
    replicateTail f E m φ (g + 1) = φ (g + 1) :=
  if_pos h

/-- The operator on the last `m` factors does nothing to a factor in front of them. -/
theorem replicateTail_of_lt {f E : C} {m g : ℕ} (h : m < g + 1)
    (φ : ∀ n, listTensorCap (List.replicate n f) E ⟶ listTensorCap (List.replicate n f) E) :
    replicateTail f E m φ (g + 1) = f ◁ replicateTail f E m φ g :=
  if_neg (not_le.2 h)

/-- The identification of the powers is compatible with a further factor in front. -/
theorem eqToHom_listTensorPow_eq_succ (f : C) (g : ℕ) :
    eqToHom (listTensorPow_eq f (g + 1)) = f ◁ eqToHom (listTensorPow_eq f g) :=
  (whiskerLeft_eqToHom f (listTensorPow_eq f g)).symm

/-- A family of endomorphisms of the objects `f ⊗ Y` respects equalities of the objects `Y`. -/
theorem family_comp_eqToHom {f : C} (c : ∀ Y : C, f ⊗ Y ⟶ f ⊗ Y) {Y Z : C} (h : Y = Z) :
    c Y ≫ f ◁ eqToHom h = f ◁ eqToHom h ≫ c Z := by
  subst h
  simp

/-- A family of endomorphisms of the objects `f ⊗ (f ⊗ Y)` respects equalities of the objects
`Y`. -/
theorem family_comp_eqToHom₂ {f : C} (c : ∀ Y : C, f ⊗ (f ⊗ Y) ⟶ f ⊗ (f ⊗ Y)) {Y Z : C}
    (h : Y = Z) : c Y ≫ f ◁ f ◁ eqToHom h = f ◁ f ◁ eqToHom h ≫ c Z := by
  subst h
  simp

/-- An operator on the last factors of the tensor power is the official `atTail`, when both are
given by the same automorphisms of the powers `f ⊗ f^⊗m`. -/
theorem replicateTail_comp_eqToHom {f : C}
    {φ : ∀ n, listTensorPow f n ⟶ listTensorPow f n}
    {A : ∀ m, f ⊗ BraidRep.tensorPow f m ≅ f ⊗ BraidRep.tensorPow f m}
    (h : ∀ m, φ (m + 1) ≫ eqToHom (listTensorPow_eq f (m + 1)) =
      eqToHom (listTensorPow_eq f (m + 1)) ≫ (A m).hom) :
    ∀ {n : ℕ} (k : Fin n), replicateTail f (𝟙_ C) (k + 1) φ n ≫ eqToHom (listTensorPow_eq f n) =
      eqToHom (listTensorPow_eq f n) ≫ (atTail A n k.rev).hom
  | 0, k => k.elim0
  | n + 1, k => by
    induction k using Fin.lastCases with
    | last =>
      rw [replicateTail_of_le (by simp), Fin.rev_last]
      exact h n
    | cast k =>
      rw [replicateTail_of_lt (by simp), Fin.rev_castSucc]
      rw [eqToHom_listTensorPow_eq_succ]
      refine (MonoidalCategory.whiskerLeft_comp ..).symm.trans
        ((congrArg (f ◁ ·) (replicateTail_comp_eqToHom h k)).trans ?_)
      exact MonoidalCategory.whiskerLeft_comp ..

/-- The automorphism in one factor is the official `atTail` of the automorphisms of the first
factor. -/
theorem atFactor_eq_atTail {f : C} {M : f ≅ f}
    {A : ∀ m, f ⊗ BraidRep.tensorPow f m ≅ f ⊗ BraidRep.tensorPow f m}
    (h : ∀ m, A m = whiskerRightIso M (BraidRep.tensorPow f m)) :
    ∀ {n : ℕ} (j : Fin n), BraidRep.atFactor M n j = atTail A n j
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero => exact (h n).symm
    | succ j => exact congrArg (whiskerLeftIso f) (atFactor_eq_atTail h j)

/-- The automorphism in two neighbouring factors is the official `atTail` of the automorphisms of
the first two factors. -/
theorem atPair_eq_atTail {f : C} {J : f ⊗ f ≅ f ⊗ f}
    {A : ∀ m, f ⊗ BraidRep.tensorPow f m ≅ f ⊗ BraidRep.tensorPow f m}
    (h : ∀ m, A (m + 1) = (α_ f f _).symm ≪≫ whiskerRightIso J (BraidRep.tensorPow f m) ≪≫
      α_ f f _) :
    ∀ {n : ℕ} (j : Fin n), BraidRep.atPair J n j = atTail A (n + 1) j.castSucc
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero => exact (h n).symm
    | succ j => exact congrArg (whiskerLeftIso f) (atPair_eq_atTail h j)

/-- The operator on the last factor alone depends on nothing else. -/
theorem atTail_last {f : C}
    {A A' : ∀ m, f ⊗ BraidRep.tensorPow f m ≅ f ⊗ BraidRep.tensorPow f m} (h : A 0 = A' 0) :
    ∀ n : ℕ, atTail A (n + 1) (Fin.last n) = atTail A' (n + 1) (Fin.last n)
  | 0 => h
  | n + 1 => congrArg (whiskerLeftIso f) (atTail_last h n)

variable [BraidedCategory C] [RigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- **The official operators.**  For the coend of a perfect modular category the operators `zA`,
`zB`, `zD` and `zE` are those of `StatementNotions.IsCycleOperators`. -/
theorem exists_eq_of_isCycleOperators [BalancedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X : C, θ.hom.app X = (BalancedCategory.twist X).hom) {hF : IsDualCoend (𝟭 C) F i}
    {Λ : 𝟙_ C ⟶ F} {n : ℕ}
    {A B D E : Fin (n + 1) → (BraidRep.tensorPow F (n + 1) ≅ BraidRep.tensorPow F (n + 1))}
    (h : IsCycleOperators θ hF Λ A B D E) :
    ∃ (T S : F ≅ F) (Ω : F ⊗ F ≅ F ⊗ F) (hΩ : IsQuotientMonodromy (𝟭 C) i (𝟙 F) Ω)
      (R : ∀ X : C, F ⊗ X ≅ F ⊗ X) (hR : ∀ X, IsQuotientRightMonodromy (𝟭 C) i (𝟙 F) X (R X)),
      ∀ k : Fin (n + 1),
        zA hΩ T.hom k ≫ eqToHom (listTensorPow_eq F (n + 1)) =
          eqToHom (listTensorPow_eq F (n + 1)) ≫ (A k).hom ∧
        zB S T.hom k ≫ eqToHom (listTensorPow_eq F (n + 1)) =
          eqToHom (listTensorPow_eq F (n + 1)) ≫ (B k).hom ∧
        zD T.hom k ≫ eqToHom (listTensorPow_eq F (n + 1)) =
          eqToHom (listTensorPow_eq F (n + 1)) ≫ (D k).hom ∧
        zE hR (𝟙_ C) T.hom k ≫ eqToHom (listTensorPow_eq F (n + 1)) =
          eqToHom (listTensorPow_eq F (n + 1)) ≫ (E k).hom := by
  obtain ⟨-, m, ε, hε, Ω, hΩ, R', T, S, -, -, hR', -, -, hA0, hA, h⟩ := h
  choose R hR using exists_rightMonodromyIso hF
  refine ⟨T, S.symm, Ω, isQuotientMonodromy_id.2 hΩ, R,
    fun X => isQuotientRightMonodromy_id.2 (hR X), fun k => ?_⟩
  have key : ∀ c : ∀ Y : C, F ⊗ Y ≅ F ⊗ Y, ∀ φ : ∀ n, listTensorPow F n ⟶ listTensorPow F n,
      (∀ m, φ (m + 1) = (c (listTensorPow F m)).hom) →
      replicateTail F (𝟙_ C) (k + 1) φ (n + 1) ≫ eqToHom (listTensorPow_eq F (n + 1)) =
        eqToHom (listTensorPow_eq F (n + 1)) ≫
          (atTail (fun m => c (BraidRep.tensorPow F m)) (n + 1) k.rev).hom := fun c φ hφ =>
    replicateTail_comp_eqToHom (fun m => by
      rw [hφ, eqToHom_listTensorPow_eq_succ]
      exact family_comp_eqToHom (fun Y => (c Y).hom) (listTensorPow_eq F m)) k
  obtain ⟨hB, hD, hE⟩ := h k
  refine ⟨?_, ?_, ?_, ?_⟩
  · let a : ∀ m, F ⊗ BraidRep.tensorPow F m ≅ F ⊗ BraidRep.tensorPow F m
      | 0 => whiskerRightIso T _
      | m + 1 => (α_ F F (BraidRep.tensorPow F m)).symm ≪≫
          whiskerRightIso (Ω ≪≫ (T ⊗ᵢ T)) _ ≪≫ α_ F F _
    have hAk : A k = atTail a (n + 1) k.rev := by
      induction k using Fin.cases with
      | zero =>
        rw [hA0, (h 0).2.1, Fin.rev_zero,
          atFactor_eq_atTail (A := fun m => whiskerRightIso T (BraidRep.tensorPow F m))
            fun _ => rfl]
        exact atTail_last (A := fun m => whiskerRightIso T (BraidRep.tensorPow F m)) (A' := a) rfl n
      | succ k => rw [hA, Fin.rev_succ, atPair_eq_atTail (A := a) fun _ => rfl]
    rw [hAk]
    refine replicateTail_comp_eqToHom (fun m => ?_) k
    rw [eqToHom_listTensorPow_eq_succ]
    cases m with
    | zero => exact family_comp_eqToHom (fun Y => T.hom ▷ Y) rfl
    | succ m =>
      rw [eqToHom_listTensorPow_eq_succ]
      exact family_comp_eqToHom₂ (fun Y => (α_ F F Y).inv ≫ (Ω.hom ≫ (T.hom ⊗ₘ T.hom)) ▷ Y ≫
        (α_ F F Y).hom) (listTensorPow_eq F m)
  · rw [hB, atFactor_eq_atTail fun _ => rfl]
    exact key (fun Y => whiskerRightIso (S ≪≫ T ≪≫ S.symm) Y) _ fun _ => rfl
  · rw [hD, atFactor_eq_atTail fun _ => rfl]
    exact key (fun Y => whiskerRightIso T Y) _ fun _ => rfl
  · have e : (fun m => (T ⊗ᵢ θ.app (BraidRep.tensorPow F m)) ≪≫ R' m) = fun m =>
        (T ⊗ᵢ BalancedCategory.twist (BraidRep.tensorPow F m)) ≪≫ R (BraidRep.tensorPow F m) :=
      funext fun m => by
        have h1 : θ.app (BraidRep.tensorPow F m) =
            BalancedCategory.twist (BraidRep.tensorPow F m) := Iso.ext (hθ _)
        have h2 : R' m = R (BraidRep.tensorPow F m) :=
          (isQuotientRightMonodromy_id.2 (hR' m)).unique (isQuotientRightMonodromy_id.2 (hR _))
        rw [h1, h2]
    rw [hE, e]
    exact key (fun Y => (T ⊗ᵢ BalancedCategory.twist Y) ≪≫ R Y) _ fun _ => rfl

end ComplementaryLemmas
