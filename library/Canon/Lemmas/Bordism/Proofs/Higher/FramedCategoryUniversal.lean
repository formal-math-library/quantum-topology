import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FramedCategory
import Canon.Lemmas.HigherCat.Proofs.CompletionUniversal

/-!
# The category of framed bordisms by its universal property

Calaque and Scheimbauer define `Bord^fr_n` as the completion of the `n`-fold Segal space of
`n`-framed bordisms, and by their Definition 2.14 the map to a completion is, in the homotopy
category, universal among the maps to complete `n`-fold Segal spaces.  The maps out of the framed
bordisms with this property are those of `HigherBord.IsFramedBordismCategory`.

## Main results

* `HigherBord.isFramedBordismCategory_iff_universal`
-/

universe w

open CategoryTheory HigherCat HigherCat.Bridge

namespace HigherBord

/-- **The category of framed bordisms is the universal completion.**  Let `L` be any localisation of
the `n`-uple simplicial spaces at the levelwise weak homotopy equivalences.  A map `k` from the
`Γ`-object of `n`-framed bordisms exhibits `B` as the symmetric monoidal `(∞, n)`-category of framed
bordisms if and only if every `B⟨m⟩` is a complete `n`-fold Segal space and every map from the
bordisms at `⟨m⟩` to a complete `n`-fold Segal space factors, after `L`, in exactly one way through
`k⟨m⟩`. -/
theorem isFramedBordismCategory_iff_universal {n : ℕ} {H : Type*} [Category* H]
    (L : NUpleSimplicialSpace.{w} n ⥤ H)
    [L.IsLocalization fun _ _ f => ∀ K, IsWeakEquivalence (f.app K)]
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0} ⟶ B) :
    IsFramedBordismCategory k ↔ ∀ m, IsCompleteNFoldSegal (B.obj m) ∧
      ∀ Z : NUpleSimplicialSpace.{w} n, IsCompleteNFoldSegal Z →
        Function.Bijective fun f : L.obj (B.obj m) ⟶ L.obj Z => L.map (k.app m) ≫ f := by
  refine CobordismLurie.isCompletionOfGamma_iff_universal L k fun Q q hq hQ m => ?_
  obtain ⟨P, B', j, i, hj, hi⟩ := exists_isCompletion_pBordFrGamma_ulift.{w} n
  obtain _ | n := n
  · exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  · -- `P.obj m` and `Q.obj m` are levelwise Kan replacements of the same object, and `P.obj m` is
    -- `n`-fold Segal.  Homotopy pullbacks are invariant under levelwise weak equivalences of
    -- squares, so the Segal squares of `P.obj m` give those of `Q.obj m`.
    obtain ⟨hSegal, hConst⟩ := (hi m).1
    refine ⟨fun a K => ⟨fun r => hQ m _, fun r s => ?_⟩, fun a K K' => ?_⟩
    · have hP := (hSegal a K).2 r s
      -- The Segal squares of a simplicial space commute.
      have comm : ∀ (F : SimplexCategoryᵒᵖ ⥤ SSet.{w}) (N : ℕ) (h₁ : 0 + r ≤ N) (h₂ : r + s ≤ N),
          F.map (SimplexCategory.subinterval 0 r h₁).op ≫
              F.map ((SimplexCategory.mk 0).const (SimplexCategory.mk r) (Fin.last r)).op =
            F.map (SimplexCategory.subinterval r s h₂).op ≫
              F.map ((SimplexCategory.mk 0).const (SimplexCategory.mk s) 0).op := by
        intro F N h₁ h₂
        have e : (SimplexCategory.mk 0).const (SimplexCategory.mk r) (Fin.last r) ≫
              SimplexCategory.subinterval 0 r h₁ =
            (SimplexCategory.mk 0).const (SimplexCategory.mk s) 0 ≫
              SimplexCategory.subinterval r s h₂ := by
          rw [SimplexCategory.const_subinterval_eq, SimplexCategory.const_subinterval_eq]
          exact congrArg ((SimplexCategory.mk 0).const (SimplexCategory.mk N))
            (Fin.ext (by first | exact Nat.zero_add r | simp))
        rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, e]
      -- A levelwise weak equivalence preserves and reflects the Segal condition.
      have key : ∀ {F G : SimplexCategoryᵒᵖ ⥤ SSet.{w}} (ν : F ⟶ G),
          (∀ p, IsWeakEquivalence (ν.app p)) →
          ∀ (N : ℕ) (h₁ : 0 + r ≤ N) (h₂ : r + s ≤ N),
          (IsHomotopyPullback (F.map (SimplexCategory.subinterval 0 r h₁).op)
              (F.map (SimplexCategory.subinterval r s h₂).op)
              (F.map ((SimplexCategory.mk 0).const (SimplexCategory.mk r) (Fin.last r)).op)
              (F.map ((SimplexCategory.mk 0).const (SimplexCategory.mk s) 0).op) ↔
            IsHomotopyPullback (G.map (SimplexCategory.subinterval 0 r h₁).op)
              (G.map (SimplexCategory.subinterval r s h₂).op)
              (G.map ((SimplexCategory.mk 0).const (SimplexCategory.mk r) (Fin.last r)).op)
              (G.map ((SimplexCategory.mk 0).const (SimplexCategory.mk s) 0).op)) :=
        fun {F G} ν hν N h₁ h₂ =>
          isHomotopyPullback_iff_of_isWeakEquivalence (hν _) (hν _) (hν _) (hν _)
            (ν.naturality _) (ν.naturality _) (ν.naturality _) (ν.naturality _)
            (comm F N h₁ h₂) (comm G N h₁ h₂)
      have onSlice : ∀ {X Y : NUpleSimplicialSpace.{w} (n + 1)} (t : X ⟶ Y),
          (∀ K', IsWeakEquivalence (t.app K')) →
          ∃ ν : X.slice a K ⟶ Y.slice a K, ∀ p, IsWeakEquivalence (ν.app p) := by
        intro X Y t ht
        first
          | exact ⟨Functor.whiskerLeft _ t, fun _ => ht _⟩
          | exact ⟨{ app := fun _ => t.app _, naturality := fun _ _ _ => t.naturality _ },
              fun _ => ht _⟩
      obtain ⟨ν, hν⟩ := onSlice (j.app m) (hj m)
      obtain ⟨μ, hμ⟩ := onSlice (q.app m) (hq m)
      exact (key μ hμ _ _ _).1 ((key ν hν _ _ _).2 hP)
    · -- Weak equivalences have the two-out-of-three property, used on the naturality squares.
      have comp : ∀ {A B C : SSet.{w}} (f : A ⟶ B) (g : B ⟶ C) (W : SSet.{w}) [W.KanComplex],
          HomotopyClass.precomp (f ≫ g) W =
            HomotopyClass.precomp f W ∘ HomotopyClass.precomp g W := by
        intro A B C f g W _
        funext x
        obtain ⟨x⟩ := x
        first
          | rfl
          | exact congrArg (Quot.mk _) (Category.assoc f g x)
      have sq : ∀ {A B C D : SSet.{w}} {x : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {y : C ⟶ D},
          x ≫ b = c ≫ y → IsWeakEquivalence c → IsWeakEquivalence b →
            (IsWeakEquivalence x ↔ IsWeakEquivalence y) := by
        intro A B C D x b c y h hc hb
        have key : ∀ (W : SSet.{w}) [W.KanComplex],
            HomotopyClass.precomp x W ∘ HomotopyClass.precomp b W =
              HomotopyClass.precomp c W ∘ HomotopyClass.precomp y W := fun W _ =>
          (comp x b W).symm.trans
            ((congrArg (fun t => HomotopyClass.precomp t W) h).trans (comp c y W))
        constructor
        · intro hx W _
          have hxb := (hx W).comp (hb W)
          rw [key W] at hxb
          exact (Function.Bijective.of_comp_iff' (hc W) _).1 hxb
        · intro hy W _
          have hcy := (hc W).comp (hy W)
          rw [← key W] at hcy
          exact (Function.Bijective.of_comp_iff _ (hb W)).1 hcy
      have hjn := (j.app m).naturality ((freezeFunctor a K).op.map (toZero K').op)
      have hqn := (q.app m).naturality ((freezeFunctor a K).op.map (toZero K').op)
      exact (sq hqn (hq m _) (hq m _)).1 ((sq hjn (hj m _) (hj m _)).2 (hConst a K K'))

end HigherBord
