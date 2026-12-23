import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad.Postnikov

universe w v u

open CategoryTheory MonoidalCategory Limits HomotopicalAlgebra

namespace CategoryTheory.MonoidalOperad.MonadStructure.PostnikovSection

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {O : MonoidalOperad C} [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  {S : SymmetricSpectrum.HomotopySetting.{w} C} {T : O.MonadStructure}
  [CategoryWithCofibrations T.Algebra] [HasInitial T.Algebra] {n : ℕ}

/-- If a connective cofibrant `O`-algebra `A` already has `πₖ A = 0` for all `k > n`, then
`A → Pₙ A` is an isomorphism on `πₖ` for every `k ∈ ℤ`.
Catalogue: ht-con-postnikov-section-2. -/
theorem isIso_of_truncated (P : PostnikovSection S T n) (A : T.Algebra)
    (hA : S.IsNConnected (-1) A.A) (hc : IsCofibrant A)
    (ht : ∀ k : ℤ, (n : ℤ) < k → IsZero ((S.trueHomotopy k).obj A.A)) (k : ℤ) :
    IsIso ((S.trueHomotopy k).map (P.toSection.app A).f) := by
  rcases le_or_gt k n with hk | hk
  · exact P.isIso_trueHomotopy_map A hA hc k hk
  · exact isIso_of_source_target_iso_zero _ (ht k hk).isoZero
      (P.isZero_trueHomotopy A hA hc k hk).isoZero

/-- The `n`-th Postnikov section `Pₙ A` of a connective cofibrant `O`-algebra is connective.
Catalogue: ht-con-postnikov-section-2. -/
theorem isNConnected_functor_obj (P : PostnikovSection S T n) (A : T.Algebra)
    (hA : S.IsNConnected (-1) A.A) (hc : IsCofibrant A) :
    S.IsNConnected (-1) (P.functor.obj A).A := fun k hk =>
  have := P.isIso_trueHomotopy_map A hA hc k (by omega)
  (hA k hk).of_iso (asIso ((S.trueHomotopy k).map (P.toSection.app A).f)).symm

/-- For a connective cofibrant `O`-algebra `A` with `π_{n+1} A ≠ 0`, the morphism `A → Pₙ A` is
not an isomorphism of `O`-algebras: `Pₙ` really kills `π_{n+1}`.
Catalogue: ht-con-postnikov-section-2. -/
theorem not_isIso_toSection_app (P : PostnikovSection S T n) (A : T.Algebra)
    (hA : S.IsNConnected (-1) A.A) (hc : IsCofibrant A)
    (hne : ¬ IsZero ((S.trueHomotopy (n + 1)).obj A.A)) :
    ¬ IsIso (P.toSection.app A) := fun _ =>
  hne ((P.isZero_trueHomotopy A hA hc (n + 1) (by omega)).of_iso
    ((S.trueHomotopy (n + 1)).mapIso ((Monad.forget T.toMonad).mapIso (asIso (P.toSection.app A)))))

/-- If every connective cofibrant `O`-algebra already has `πₖ = 0` for `k > n`, the identity
functor with the identity transformation is an `n`-th Postnikov section.
Catalogue: ht-con-postnikov-section-2. -/
theorem nonempty_of_truncated
    (h : ∀ A : T.Algebra, S.IsNConnected (-1) A.A → IsCofibrant A →
      ∀ k : ℤ, (n : ℤ) < k → IsZero ((S.trueHomotopy k).obj A.A)) :
    Nonempty (PostnikovSection S T n) :=
  ⟨{ functor := 𝟭 _
     toSection := 𝟙 _
     isZero_trueHomotopy := h
     isIso_trueHomotopy_map := fun _ _ _ _ _ => by
       simp only [Functor.id_obj, NatTrans.id_app, Monad.Algebra.id_f, Functor.map_id]
       infer_instance }⟩

/-- Test (Schwede Prop. 7.7 applied to `A → ∗`): a functorial factorization
`A →g F A →h ∗` of the map to the terminal `O`-algebra, with `πₖ(∗) = 0` for all `k` and, for
every connective cofibrant `A`, `g` an isomorphism on `πₖ` for `k < n + 1`, `h` a monomorphism
on `π_{n+1}` and `h` an isomorphism on `πₖ` for `k > n + 1`, is an `n`-th Postnikov section with
functor `F` and natural map `g` (`Pₙ A = A⟨n+1⟩`).
See more: Schwede, Symmetric spectra, Proposition 7.7 and Theorem 7.8(ii).
Catalogue: ht-con-postnikov-section-2. -/
theorem exists_of_factorization [HasTerminal T.Algebra] (F : T.Algebra ⥤ T.Algebra)
    (g : 𝟭 _ ⟶ F) (h : F ⟶ (Functor.const _).obj (⊤_ T.Algebra))
    (hterm : ∀ k : ℤ, IsZero ((S.trueHomotopy k).obj (⊤_ T.Algebra).A))
    (hg : ∀ A : T.Algebra, S.IsNConnected (-1) A.A → IsCofibrant A →
      ∀ k : ℤ, k < (n : ℤ) + 1 → IsIso ((S.trueHomotopy k).map (g.app A).f))
    (hmono : ∀ A : T.Algebra, S.IsNConnected (-1) A.A → IsCofibrant A →
      Mono ((S.trueHomotopy ((n : ℤ) + 1)).map (h.app A).f))
    (hh : ∀ A : T.Algebra, S.IsNConnected (-1) A.A → IsCofibrant A →
      ∀ k : ℤ, (n : ℤ) + 1 < k → IsIso ((S.trueHomotopy k).map (h.app A).f)) :
    ∃ P : PostnikovSection S T n, P.functor = F ∧ HEq P.toSection g :=
  ⟨{ functor := F
     toSection := g
     isZero_trueHomotopy := fun A hA hc k hk => by
       rcases eq_or_lt_of_le (show (n : ℤ) + 1 ≤ k by omega) with rfl | hk'
       · have := hmono A hA hc
         exact IsZero.of_mono ((S.trueHomotopy _).map (h.app A).f) (hterm _)
       · have := hh A hA hc k hk'
         exact (hterm k).of_iso (asIso ((S.trueHomotopy k).map (h.app A).f))
     isIso_trueHomotopy_map := fun A hA hc k hk => hg A hA hc k (by omega) },
   rfl, HEq.rfl⟩

end CategoryTheory.MonoidalOperad.MonadStructure.PostnikovSection

