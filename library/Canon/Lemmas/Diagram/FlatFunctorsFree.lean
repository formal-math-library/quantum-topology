/-
Freeness from natural isomorphisms of elementary moves.
-/
import Canon.Lemmas.Diagram.FlatFunctors

/-!
# Freeness from natural isomorphisms of moves

For dots on a sequence of categories with the local relations, natural isomorphisms of the two
steps of an exchange of heights or of a zigzag that respect the shifts already intertwine the
operators outside the moved piece, by naturality of the dots.  So one vector generates the module
of every flat word without ends and every operator squares to zero, once the bubbles have their
sequences.

## Main results

* `Diagram.FlatWord.FlatFunctors.exists_cyclic_vector`
-/

open CategoryTheory

namespace Diagram.FlatWord.FlatFunctors

universe w v v' u

variable {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  (F : FlatFunctors.{w, v, v'} K C)

/-- The functor of two steps. -/
abbrev twoSteps (s₁ s₂ : Bool × ℕ) (n : ℕ) : C n ⥤ C (afterStep s₂ (afterStep s₁ n)) :=
  F.step s₁ n ⋙ F.step s₂ _

/-- Two steps keep the shift. -/
def twoStepsShift (s₁ s₂ : Bool × ℕ) (n : ℕ) (X : C n) :
    (F.twoSteps s₁ s₂ n).obj ((F.shift n).obj X) ⟶ (F.shift _).obj ((F.twoSteps s₁ s₂ n).obj X) :=
  (F.step s₂ _).map ((F.stepShift s₁ n).hom.app X) ≫
    (F.stepShift s₂ _).hom.app ((F.step s₁ n).obj X)

/-- The shift of the functor of a word that begins with two steps. -/
theorem alongShift_cons_cons_app (s₁ s₂ : Bool × ℕ) (B : List (Bool × ℕ)) (n : ℕ) (X : C n) :
    (F.alongShift (s₁ :: s₂ :: B) n).hom.app X =
      (F.along B _).map (F.twoStepsShift s₁ s₂ n X) ≫
        (F.alongShift B _).hom.app ((F.twoSteps s₁ s₂ n).obj X) := by
  rw [StepFunctors.alongShift_cons_app, StepFunctors.alongShift_cons_app, twoStepsShift, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- Above two steps the dots are those of the rest of the word. -/
theorem dotAt_cons_cons (s₁ s₂ : Bool × ℕ) (B : List (Bool × ℕ)) (n : ℕ) {t : ℕ} (a : ℕ)
    (ht : t ≤ B.length) (X : C n) : (F.dotAt (s₁ :: s₂ :: B) n (t, a)).app X =
      (F.dotAt B _ (t, a)).app ((F.twoSteps s₁ s₂ n).obj X) := by
  rw [F.dotAt_above s₁ (s₂ :: B) n a (by simp; omega), F.dotAt_above s₂ B _ a ht]
  rfl

variable {F} {O : C 0}

/-- **A natural isomorphism of the middles that respects the shifts intertwines the operators
outside them.** The middles `M`, `M'` act by `G`, `G'`. -/
theorem intertwines_of_natIso {A B M M' : List (Bool × ℕ)} {k m : ℕ} (hA : IsPath 0 A k)
    {G G' : C k ⥤ C m} (γ : ∀ X, G.obj ((F.shift k).obj X) ⟶ (F.shift m).obj (G.obj X))
    (γ' : ∀ X, G'.obj ((F.shift k).obj X) ⟶ (F.shift m).obj (G'.obj X))
    (φ : F.along (M ++ B) k ≅ G ⋙ F.along B m) (φ' : F.along (M' ++ B) k ≅ G' ⋙ F.along B m)
    (hσ : ∀ X, (F.alongShift (M ++ B) k).hom.app X ≫ φ.hom.app X =
      φ.hom.app _ ≫ (F.along B m).map (γ X) ≫ (F.alongShift B m).hom.app (G.obj X))
    (hσ' : ∀ X, (F.alongShift (M' ++ B) k).hom.app X ≫ φ'.hom.app X =
      φ'.hom.app _ ≫ (F.along B m).map (γ' X) ≫ (F.alongShift B m).hom.app (G'.obj X))
    (hd : ∀ t a, t ≤ B.length → ∀ X, (F.dotAt (M ++ B) k (t, a)).app X ≫ φ.hom.app X =
      φ.hom.app X ≫ (F.dotAt B m (t, a)).app (G.obj X))
    (hd' : ∀ t a, t ≤ B.length → ∀ X, (F.dotAt (M' ++ B) k (t, a)).app X ≫ φ'.hom.app X =
      φ'.hom.app X ≫ (F.dotAt B m (t, a)).app (G'.obj X))
    (e : G ≅ G') (he : ∀ X, e.hom.app ((F.shift k).obj X) ≫ γ' X =
      γ X ≫ (F.shift m).map (e.hom.app X)) :
    ∃ f : F.space O (A ++ (M ++ B)) →ₗ[K] F.space O (A ++ (M' ++ B)),
      Function.Surjective f ∧ Intertwines (F.operator O) A M M' B f := by
  let Φ := φ ≪≫ Functor.isoWhiskerRight e (F.along B m) ≪≫ φ'.symm
  have hΦ : ∀ X, Φ.hom.app X ≫ φ'.hom.app X =
      φ.hom.app X ≫ (F.along B m).map (e.hom.app X) := fun X => by
    simp [Φ, Category.assoc]
  refine ⟨_, ?_, intertwines_liftNat hA Φ.hom (fun X => ?_) fun t a ht X => ?_⟩
  · suffices h : ∀ (A : List (Bool × ℕ)) (n : ℕ) (hA : IsPath n A k) X,
        IsIso ((F.liftNat Φ.hom A n hA.lastRow_eq).app X) from fun v => by
      have := h A 0 hA O
      exact (asIso ((F.liftNat Φ.hom A 0 hA.lastRow_eq).app O)).toLinearEquiv.surjective v
    intro A
    induction A with
    | nil =>
      intro n hA X
      obtain rfl : n = k := hA
      exact (inferInstance : IsIso (Φ.hom.app X))
    | cons r A ih => exact fun n hA X => ih _ (isPath_cons hA) _
  · refine (cancel_mono (φ'.hom.app X)).1 ?_
    rw [Category.assoc, hσ', reassoc_of% (hΦ ((F.shift k).obj X)), Category.assoc, hΦ,
      reassoc_of% (hσ X)]
    refine congrArg (_ ≫ ·) ?_
    rw [← Functor.map_comp_assoc, he, Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) ((F.alongShift B m).hom.naturality (e.hom.app X))
  · refine (cancel_mono (φ'.hom.app X)).1 ?_
    rw [Category.assoc, hd' t a ht, reassoc_of% (hΦ X), Category.assoc, hΦ,
      reassoc_of% (hd t a ht X)]
    exact congrArg (_ ≫ ·) ((F.dotAt B m (t, a)).naturality _)

/-- An exchange of two steps with two others intertwines, once their isomorphism respects the
shifts. -/
theorem intertwines_exchange {A B : List (Bool × ℕ)} {m i j p q : ℕ} (hA : IsPath 0 A (m + 2))
    (e : F.twoSteps (true, i) (false, j) (m + 2) ≅ F.twoSteps (false, p) (true, q) (m + 2))
    (he : ∀ X, e.hom.app ((F.shift _).obj X) ≫ F.twoStepsShift (false, p) (true, q) _ X =
      F.twoStepsShift (true, i) (false, j) _ X ≫ (F.shift _).map (e.hom.app X)) :
    ∃ f : F.space O (A ++ ([(true, i), (false, j)] ++ B)) →ₗ[K]
        F.space O (A ++ ([(false, p), (true, q)] ++ B)), Function.Surjective f ∧
      Intertwines (F.operator O) A [(true, i), (false, j)] [(false, p), (true, q)] B f :=
  intertwines_of_natIso hA (m := m + 2) (fun X => F.twoStepsShift (true, i) (false, j) _ X)
    (fun X => F.twoStepsShift (false, p) (true, q) _ X) (Iso.refl _) (Iso.refl _)
    (fun X => (Category.comp_id _).trans
      ((F.alongShift_cons_cons_app _ _ B _ X).trans (Category.id_comp _).symm))
    (fun X => (Category.comp_id _).trans
      ((F.alongShift_cons_cons_app _ _ B _ X).trans (Category.id_comp _).symm))
    (fun _ a ht X => (Category.comp_id _).trans
      ((F.dotAt_cons_cons _ _ B _ a ht X).trans (Category.id_comp _).symm))
    (fun _ a ht X => (Category.comp_id _).trans
      ((F.dotAt_cons_cons _ _ B _ a ht X).trans (Category.id_comp _).symm))
    e he

/-- A zigzag intertwines, once its isomorphism respects the shifts. -/
theorem intertwines_zigzag {A B : List (Bool × ℕ)} {k p q : ℕ} (hA : IsPath 0 A k)
    (e : 𝟭 (C k) ≅ F.twoSteps (false, p) (true, q) k)
    (he : ∀ X, e.hom.app ((F.shift k).obj X) ≫ F.twoStepsShift (false, p) (true, q) k X =
      (F.shift k).map (e.hom.app X)) :
    ∃ f : F.space O (A ++ B) →ₗ[K] F.space O (A ++ ([(false, p), (true, q)] ++ B)),
      Function.Surjective f ∧ Intertwines (F.operator O) A [] [(false, p), (true, q)] B f :=
  intertwines_of_natIso hA (M := []) (M' := [(false, p), (true, q)]) (m := k) (G := 𝟭 (C k)) (G' := F.twoSteps (false, p) (true, q) k)
    (fun X => 𝟙 ((F.shift k).obj X)) (fun X => F.twoStepsShift (false, p) (true, q) k X)
    (Functor.leftUnitor (F.along B k)).symm (Iso.refl _) (fun X => by simp)
    (fun X => (Category.comp_id _).trans
      ((F.alongShift_cons_cons_app _ _ B _ X).trans (Category.id_comp _).symm))
    (fun _ _ _ X => by simp)
    (fun _ a ht X => (Category.comp_id _).trans
      ((F.dotAt_cons_cons _ _ B _ a ht X).trans (Category.id_comp _).symm))
    e (fun X => (he X).trans (Category.id_comp _).symm)

/-- **One vector generates the module of each flat word under its operators, and these square to
zero**, given natural isomorphisms of exchanges and zigzags that respect the shifts and the
sequences of bubbles. -/
theorem exists_cyclic_vector (hF : F.IsLocal)
    (nil : ∃ g : F.space O [], Submodule.span K {g} = ⊤)
    (exchange : ∀ m i j, i ≤ m → j ≤ m →
      (j ≤ i → ∃ e : F.twoSteps (true, i) (false, j) (m + 2) ≅
          F.twoSteps (false, j) (true, i + 2) (m + 2),
        ∀ X, e.hom.app ((F.shift _).obj X) ≫ F.twoStepsShift (false, j) (true, i + 2) _ X =
          F.twoStepsShift (true, i) (false, j) _ X ≫ (F.shift _).map (e.hom.app X)) ∧
      (i ≤ j → ∃ e : F.twoSteps (true, i) (false, j) (m + 2) ≅
          F.twoSteps (false, j + 2) (true, i) (m + 2),
        ∀ X, e.hom.app ((F.shift _).obj X) ≫ F.twoStepsShift (false, j + 2) (true, i) _ X =
          F.twoStepsShift (true, i) (false, j) _ X ≫ (F.shift _).map (e.hom.app X)))
    (zigzag : ∀ k j, j + 1 ≤ k →
      (∃ e : 𝟭 (C k) ≅ F.twoSteps (false, j) (true, j + 1) k,
        ∀ X, e.hom.app ((F.shift k).obj X) ≫ F.twoStepsShift (false, j) (true, j + 1) k X =
          (F.shift k).map (e.hom.app X)) ∧
      ∃ e : 𝟭 (C k) ≅ F.twoSteps (false, j + 1) (true, j) k,
        ∀ X, e.hom.app ((F.shift k).obj X) ≫ F.twoStepsShift (false, j + 1) (true, j) k X =
          (F.shift k).map (e.hom.app X))
    (circle : ∀ (A B : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ B) 0 →
      IsPath 0 (A ++ ([(false, j), (true, j)] ++ B)) 0 →
        ∃ (ι : F.space O (A ++ B) →ₗ[K] F.space O (A ++ ([(false, j), (true, j)] ++ B)))
          (π : F.space O (A ++ ([(false, j), (true, j)] ++ B)) →ₗ[K] F.space O (A ++ B)),
          Function.Exact ι π ∧
          Intertwines (F.operator O) A [] [(false, j), (true, j)] B ι ∧
          (Function.Surjective fun v => π (F.operator O _ (B.length + 1, j) (ι v))) ∧
          (IsPath 0 B 0 → F.operator O (A ++ ([(false, j), (true, j)] ++ B)) (B.length + 1, j) *
            F.operator O _ (B.length + 1, j) = 0))
    {w : List (Bool × ℕ)} (hw : IsPath 0 w 0) :
    (∃ g : F.space O w, IsCyclicVector (dots (F.operator O) w) g) ∧
      ∀ y ∈ dots (F.operator O) w, y * y = 0 := by
  refine (isDotSystem hF).exists_cyclic_vector nil (fun A B i j h => ?_)
    (fun A B j h => ⟨fun h' => ?_, fun h' => ?_⟩) circle hw
  · obtain ⟨k, hA, hik, hj, -⟩ := isPath_append.1 h
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    refine ⟨fun hji => ?_, fun hij => ?_⟩
    · obtain ⟨e, he⟩ := (exchange m i j (by omega) (by omega)).1 hji
      exact intertwines_exchange hA e he
    · obtain ⟨e, he⟩ := (exchange m i j (by omega) (by omega)).2 hij
      exact intertwines_exchange hA e he
  · obtain ⟨k, hA, -, hj, -⟩ := isPath_append.1 h'
    obtain ⟨e, he⟩ := (zigzag k j (by omega)).1
    exact intertwines_zigzag hA e he
  · obtain ⟨k, hA, hj, -, -⟩ := isPath_append.1 h'
    obtain ⟨e, he⟩ := (zigzag k j hj).2
    exact intertwines_zigzag hA e he

end Diagram.FlatWord.FlatFunctors
