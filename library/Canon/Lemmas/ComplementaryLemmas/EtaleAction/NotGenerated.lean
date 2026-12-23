import Canon.Lemmas.ComplementaryLemmas.EtaleAction.CountableVarieties
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.Functoriality
import Canon.Lemmas.ComplementaryLemmas.GaloisRepresentation.CountableClosure
import Canon.Lemmas.ComplementaryLemmas.GaloisRepresentation.TannakianSubcategory
import Canon.NumberTheory.GaloisRepresentation.Basic

/-!
# A representation that does not come from the cohomology of varieties

Over a finite field `K` there are countably many projective varieties, so countably many
representations `Hᵐ(X_{K̄}, ℚ_ℓ)`. Hence some continuous character of `Gal(K̄/K)` does not lie in
the Tannakian category that they generate.

## Main results

* `ComplementaryLemmas.EtaleAction.exists_isTannakianSubcategory_notMem`: the character and the category.
-/

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas.EtaleAction

/-- Isomorphic representations are isomorphic objects. -/
def isoOfEquiv {k G : Type*} [Field k] [Group G] {A B : FDRep k G}
    (e : Representation.Equiv A.ρ B.ρ) : A ≅ B :=
  Action.mkIso e.toLinearEquiv.toFGModuleCatIso fun g ↦ by
    ext x
    exact e.toIntertwiningMap.isIntertwining _ _ g x

/-- The `ℓ`-adic representation of a character. -/
def characterRep {G : Type*} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : G →* ℤ_[ℓ]ˣ) (hχ : Continuous χ) : LAdicRep ℓ G where
  obj := FDRep.of ((Algebra.lmul ℚ_[ℓ] ℚ_[ℓ]).toMonoidHom.comp
    ((algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom.comp ((Units.coeHom ℤ_[ℓ]).comp χ)))
  property := by
    have hc : Continuous fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ]) := continuous_subtype_val
    have h : Continuous fun p : G × ℚ_[ℓ] ↦ ((χ p.1 : ℤ_[ℓ]) : ℚ_[ℓ]) * p.2 :=
      (hc.comp (Units.continuous_val.comp (hχ.comp continuous_fst))).mul continuous_snd
    change @Continuous (G × ℚ_[ℓ]) ℚ_[ℓ] (@instTopologicalSpaceProd _ _ _
      (moduleTopology ℚ_[ℓ] ℚ_[ℓ])) (moduleTopology ℚ_[ℓ] ℚ_[ℓ]) _
    rwa [← eq_moduleTopology ℚ_[ℓ] ℚ_[ℓ]]

variable (K : Type) [Field K] [Fintype K] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Some `ℓ`-adic representation lies outside a Tannakian subcategory that contains all
`Hᵐ(X_{K̄}, ℚ_ℓ)` for projective varieties `X`. -/
theorem exists_isTannakianSubcategory_notMem :
    ∃ (V : LAdicRep ℓ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
      (P : ObjectProperty (FDRep ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))),
      P.IsTannakianSubcategory ∧
      (∀ {X : Scheme.{0}} (f : X ⟶ Spec (.of K)), f.IsProjectiveVariety →
        ∀ (m : ℕ) (A : FDRep ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
          Nonempty (Representation.Equiv A.ρ (galoisRep f ℓ m)) → P A) ∧ ¬ P V.obj := by
  classical
  obtain ⟨X, f, hX⟩ := CountableVarieties.exists_countable_projectiveVarieties K
  let G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
  let D (n m : ℕ) : Prop :=
    ∃ A : FDRep ℚ_[ℓ] G, Nonempty (Representation.Equiv A.ρ (galoisRep (f n) ℓ m))
  let S (k : ℕ × ℕ) : FDRep ℚ_[ℓ] G := if h : D k.1 k.2 then h.choose else 𝟙_ _
  obtain ⟨T, P, hT, hS, h1, h2, h3, h4, h5, h6, h7⟩ := CountableClosure.exists_closure G
    (fun k ↦ S k.unpair)
    (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K))
  obtain ⟨χ, hχ, hχT⟩ := CountableClosure.exists_character_notMem K (AlgebraicClosure K) hT
  refine ⟨characterRep χ hχ, P, TannakianSubcategory.isTannakianSubcategory_of_closed h1 h2 h3 h4
    h5 h6, fun {Y} g hg m A hA ↦ ?_, fun hV ↦ hχT (h7 _
      (show (characterRep χ hχ).obj from (1 : ℚ_[ℓ])) _ hV (one_ne_zero (α := ℚ_[ℓ])) rfl)⟩
  obtain ⟨e⟩ := hA
  obtain ⟨n, φ, hφ⟩ := hX Y g hg
  have hD : D n m := ⟨A, ⟨e.trans (galoisRepCongr ℓ m φ.hom hφ).symm⟩⟩
  have hk : S (Nat.pair n m).unpair = hD.choose :=
    (congrArg S (Nat.unpair_pair n m)).trans (dif_pos hD)
  obtain ⟨e'⟩ := hD.choose_spec
  exact h5 (isoOfEquiv (e.trans ((galoisRepCongr ℓ m φ.hom hφ).symm.trans e'.symm))).hom
    inferInstance (hk ▸ hS _)

end ComplementaryLemmas.EtaleAction
