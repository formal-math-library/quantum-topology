import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Canon.HigherCat.MoritaGamma
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement

/-!
# Injectively fibrant replacements of `Γ`-objects

A complete n-fold Segal space of this library is one of the other, and a `Γ`-object with Kan
levels receives a levelwise weak equivalence onto one whose diagram on `Γ × (Δ^op)^n` is
injectively fibrant: the injective replacement of its diagram.

## Main results

* `HigherCat.Bridge.canon_isCompleteNFoldSegalSpace`
* `HigherCat.Bridge.exists_isInjectivelyFibrant`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {n : ℕ}

/-- A complete Segal space of this library is one of the other. -/
theorem canon_isCompleteSegalSpace {X : SimplicialObject SSet.{u}} (h : IsCompleteSegalSpace X) :
    Canon.SimplicialSpace.IsCompleteSegalSpace X := by
  refine ⟨canon_isSegalSpace h.1, (isWeakEquivalence_iff _).2 ?_⟩
  have key : ∀ (A B : (X _⦋1⦌).Subcomplex) (hA : SSet.Subcomplex.range (X.σ 0) ≤ A)
      (hB : SSet.Subcomplex.range (X.σ 0) ≤ B), A = B →
      IsWeakEquivalence (SSet.Subcomplex.lift (X.σ 0) hA) →
      IsWeakEquivalence (SSet.Subcomplex.lift (X.σ 0) hB) := by
    rintro A _ hA hB rfl hw
    exact hw
  exact key _ _ _ _ (invertibleEdges_eq fun m => h.1.1 m).symm h.2

/-- A complete n-fold Segal space of this library is one of the other. -/
theorem canon_isCompleteNFoldSegalSpace {X : NUpleSimplicialSpace.{u} n}
    (h : IsCompleteNFoldSegal X) :
    Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace X := by
  refine ⟨canon_isNFoldSegalSpace h.1 fun K => h.2.1 K.unop, fun i k hk => ?_⟩
  have e : zeroAfter i k = k := funext fun j => by
    simp only [zeroAfter]
    split_ifs with hj
    · exact (hk j hj).symm
    · rfl
  have := canon_isCompleteSegalSpace (h.2.2 i k)
  rw [e] at this
  exact this

/-- An injectively fibrant diagram stays one along an isomorphism. -/
theorem isInjectivelyFibrant_of_iso {J : Type} [SmallCategory J] {Y Y' : J ⥤ SSet.{u}}
    (e : Y ≅ Y') (h : Canon.IsInjectivelyFibrant Y) : Canon.IsInjectivelyFibrant Y' := by
  intro A B i hi hw f
  obtain ⟨v, hv⟩ := h i hi hw (f ≫ e.inv)
  exact ⟨v ≫ e.hom, by rw [reassoc_of% hv, Iso.inv_hom_id, Category.comp_id]⟩

/-- The diagram of the functor of a diagram is that diagram. -/
noncomputable def toGammaSpaceOfGammaSpace (Z : Canon.GammaSpace.{u} n) :
    toGammaSpace (ofGammaSpace Z) ≅ Z :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    have e : toCanonGamma.map (fromCanonGamma.map f.1) = f.1 :=
      toCanonGamma_map_fromCanonGamma f.1
    show Z.map (X := (p.1, p.2)) (Y := (q.1, p.2))
        (toCanonGamma.map (fromCanonGamma.map f.1), 𝟙 p.2) ≫
      Z.map (X := (q.1, p.2)) (Y := (q.1, q.2)) (𝟙 q.1, f.2) = Z.map f
    erw [e, ← Z.map_comp]
    exact congrArg Z.map (Prod.ext (Category.comp_id _) (Category.id_comp _))

/-- Every functor with Kan levels receives a levelwise weak equivalence onto one whose diagram is
injectively fibrant. -/
theorem exists_isInjectivelyFibrant (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) :
    ∃ (A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (r : A ⟶ A'),
      (∀ m K, IsWeakEquivalence ((r.app m).app K)) ∧
        Canon.IsInjectivelyFibrant (toGammaSpace A') ∧
        ∀ m K, SSet.KanComplex ((A'.obj m).obj K) := by
  obtain ⟨Z, η, -, hZ, hη⟩ := Canon.InjectiveReplacement.exists_replacement
    (Y := toGammaSpace A) fun p => kA _ p.2
  have w : ∀ {m k : SegalGamma} (f : m ⟶ k) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (toGammaSpace A).map (X := (toCanonGamma.obj m, K)) (Y := (toCanonGamma.obj k, K))
        (toCanonGamma.map f, 𝟙 K) = (A.map f).app K := fun {m k} f K => by
    show (A.map (fromCanonGamma.map (toCanonGamma.map f))).app K ≫ (A.obj k).map (𝟙 K) = _
    rw [fromCanonGamma_map_toCanonGamma, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  let r : A ⟶ ofGammaSpace Z :=
    { app := fun m =>
        { app := fun K => η.app (toCanonGamma.obj m, K)
          naturality := fun K L g => by
            have := η.naturality (X := (toCanonGamma.obj m, K)) (Y := (toCanonGamma.obj m, L))
              (𝟙 _, g)
            refine Eq.trans ?_ this
            congr 1
            show _ = (A.map (fromCanonGamma.map (𝟙 _))).app K ≫ (A.obj m).map g
            rw [fromCanonGamma.map_id, A.map_id]
            exact (Category.id_comp _).symm }
      naturality := fun m k f => NatTrans.ext <| funext fun K => by
        have := η.naturality (X := (toCanonGamma.obj m, K)) (Y := (toCanonGamma.obj k, K))
          (toCanonGamma.map f, 𝟙 K)
        rw [w] at this
        exact this }
  exact ⟨ofGammaSpace Z, r, fun m K => (isWeakEquivalence_iff _).1 (hη (toCanonGamma.obj m, K)),
    isInjectivelyFibrant_of_iso (toGammaSpaceOfGammaSpace Z).symm hZ,
    fun m K => hZ.kanComplex_obj _⟩

end HigherCat.Bridge
