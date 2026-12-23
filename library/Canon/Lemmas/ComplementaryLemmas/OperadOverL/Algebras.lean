import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Monad

/-!
# Uniqueness of the free-algebra monad of an operad

Let `T` be the free-algebra monad of an operad `C` over the linear isometries operad.

* `ComplementaryLemmas.OperadMonad.nonempty_iso`: the monad `T` is unique up to isomorphism.
-/

universe u v w

open CategoryTheory CoordinateFree

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {C : OperadOverL.{u, w} U}

/-- Maps `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` with the same values are equal. -/
theorem SmashFamily.ext {T : Type w} [TopologicalSpace T] {n : ℕ}
    {ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)}
    {X : Fin n → Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
    {Y : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)} {θ θ' : SmashFamily ξ X Y}
    (h : ∀ t V W hW x, θ.map t V W hW x = θ'.map t V W hW x) : θ = θ' := by
  obtain ⟨f, _, _, _⟩ := θ
  obtain ⟨f', _, _, _⟩ := θ'
  obtain rfl : f = f' := by
    funext t V W hW x
    exact h t V W hW x
  rfl

/-- Structures of a `C`-algebra with the same operations are equal. -/
theorem OperadOverL.Action.ext {X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
    {a b : C.Action X}
    (h : ∀ {n} (c : C.ops n) V W hW x,
      (a.family n).map c V W hW x = (b.family n).map c V W hW x) : a = b := by
  obtain ⟨f, _, _, _⟩ := a
  obtain ⟨f', _, _, _⟩ := b
  obtain rfl : f = f' := funext fun n => SmashFamily.ext fun c V W hW x => h c V W hW x
  rfl

namespace OperadMonad

open OperadOverL

variable (T : OperadMonad.{u, v, w} C)

/-- Maps of `C`-algebras out of `TX` are equal if they agree on `X`. -/
theorem hom_ext {X Y : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)} {b : C.Action Y}
    {φ ψ : T.toMonad.obj X ⟶ Y} (hφ : IsHom (T.action X) b φ) (hψ : IsHom (T.action X) b ψ)
    (h : T.toMonad.η.app X ≫ φ = T.toMonad.η.app X ≫ ψ) : φ = ψ :=
  (T.universal b _).unique ⟨hφ, h⟩ ⟨hψ, rfl⟩

section Unique

variable (T' : OperadMonad.{u, v, w} C)

/-- The map of `C`-algebras `TX → T'X` under `X`. -/
def comparison (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    T.toMonad.obj X ⟶ T'.toMonad.obj X :=
  (T.universal (T'.action X) (T'.toMonad.η.app X)).choose

theorem isHom_comparison (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    IsHom (T.action X) (T'.action X) (T.comparison T' X) :=
  (T.universal (T'.action X) (T'.toMonad.η.app X)).choose_spec.1.1

theorem eta_comparison (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    T.toMonad.η.app X ≫ T.comparison T' X = T'.toMonad.η.app X :=
  (T.universal (T'.action X) (T'.toMonad.η.app X)).choose_spec.1.2

theorem comparison_comp (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    T.comparison T' X ≫ T'.comparison T X = 𝟙 _ :=
  T.hom_ext (IsHom.comp (T.isHom_comparison T' X) (T'.isHom_comparison T X)) (isHom_id _) (by
    rw [← Category.assoc, eta_comparison, eta_comparison, Category.comp_id])

/-- The free-algebra monad of an operad is unique up to isomorphism. -/
theorem nonempty_iso : Nonempty (T.toMonad ≅ T'.toMonad) := by
  refine ⟨MonadIso.mk (NatIso.ofComponents (fun X => ⟨T.comparison T' X, T'.comparison T X,
    T.comparison_comp T' X, T'.comparison_comp T X⟩) fun {X Y} f => ?_)
    (fun X => T.eta_comparison T' X) fun X => ?_⟩
  · refine T.hom_ext (b := T'.action Y) (IsHom.comp (T.isHom_map f) (T.isHom_comparison T' Y))
      (IsHom.comp (T.isHom_comparison T' X) (T'.isHom_map f)) ?_
    have h₁ := T.toMonad.η.naturality f
    have h₂ := T'.toMonad.η.naturality f
    dsimp only at h₁ h₂ ⊢
    rw [← Category.assoc, ← h₁, Category.assoc, eta_comparison, h₂, ← Category.assoc,
      eta_comparison]
  · refine T.hom_ext (b := T'.action X) (IsHom.comp (T.isHom_mu X) (T.isHom_comparison T' X))
      (IsHom.comp (IsHom.comp (T.isHom_map _) (T.isHom_comparison T' _)) (T'.isHom_mu X)) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.comparison T' X)
      (T.toMonad.left_unit X)).trans ((Category.id_comp _).trans ?_))
    refine (Category.comp_id _).symm.trans ((congrArg (T.comparison T' X ≫ ·)
      (((congrArg (· ≫ T'.toMonad.μ.app X) (T.eta_comparison T' _)).trans
        (T'.toMonad.left_unit X)).symm.trans (Category.assoc _ _ _))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.comparison T' _ ≫
      T'.toMonad.μ.app X) (T.toMonad.η.naturality (T.comparison T' X))).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (T.toMonad.η.app (T.toMonad.obj X) ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm

end Unique

end OperadMonad

end ComplementaryLemmas
