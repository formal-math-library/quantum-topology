/-
Tests for the modular functors with symmetric glueing.
-/
import Canon.Bordism.ModularFunctor.Isomorphism.Sanity
import Canon.Bordism.ModularFunctor.Sanity
import Canon.TopologicalTheories.ConformalBlocks.Labels.Sanity
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.VacuaClass
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.FundamentalSign
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Isomorphism

/-!
# Tests: symmetric glueing

* The vacua of `sl(N)` at level `K` form a modular functor with symmetric glueing, unique up to
  isomorphism.
* When some label is not its own dual, other glueing isomorphisms on the same vacua are not
  symmetric.
* When every label is its own dual, as for `sl(2)`, all vacua modular functors are symmetric; there
  the two glueings give components of opposite signs for the label of weight one.
* Multiplying the glueing isomorphisms by a scalar for each label keeps the symmetry exactly when
  the scalars of dual labels are equal.
* The modular functor of rank one has symmetric glueing.
* Isomorphic modular functors both have symmetric glueing or neither has.
* Every glueing at `(p, q)` has exactly one at `(q, p)` with which it is compared.
-/

noncomputable section

open BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped Manifold

namespace FurtherNotions.SymmetricGlueingTest

variable {N K : ℕ} {hN : 2 ≤ N} {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- **The example of the source**: the vacua of `sl(N)` at level `K` form a modular functor with
symmetric glueing. -/
theorem exists_vacua (hN : 2 ≤ N) (K : ℕ) : ∃ W : BordismB.ModularFunctor (LevelLabel hN K),
    IsVacuaModularFunctor W ∧ HasSymmetricGlueing W := by
  obtain ⟨W, hW : IsVacuaModularFunctor W⟩ := exists_isVacuaIdentification_level hN K
  obtain ⟨r, -, hr', hr⟩ := exists_hasExchangeScalars hW
  obtain ⟨a, ha⟩ := hr.exists_hasSymmetricGlueing_rescale hr'
  exact ⟨_, hW.rescale a, ha⟩

/-- **Two vacua modular functors with symmetric glueing are isomorphic.** -/
theorem nonempty_isomorphism_vacua {V W : BordismB.ModularFunctor (LevelLabel hN K)}
    (hV : IsVacuaModularFunctor V) (hW : IsVacuaModularFunctor W) (hV' : HasSymmetricGlueing V)
    (hW' : HasSymmetricGlueing W) : Nonempty (BordismB.ModularFunctor.Isomorphism V W) := by
  obtain ⟨a, ⟨e⟩⟩ := hW.exists_isomorphism_rescale hV
  obtain ⟨e'⟩ := BordismB.ModularFunctor.IsomorphismSanity.nonempty_symm e
  exact nonempty_isomorphism_of_rescale hV' hW' e'

/-- **Rescaled glueing isomorphisms** are symmetric exactly when dual labels have the same
scalar. -/
theorem hasSymmetricGlueing_rescale_iff {V : BordismB.ModularFunctor Λ} (h : HasSymmetricGlueing V)
    (a : Λ → ℂˣ) : HasSymmetricGlueing (rescale a V) ↔ ∀ μ, a (LabelSet.dual μ) = a μ := by
  refine ⟨fun h' => eq_dual_of_hasSymmetricGlueing_rescale h h', fun ha => ?_⟩
  obtain ⟨r, hr, hr'⟩ := hasSymmetricGlueing_iff.1 h
  refine hasSymmetricGlueing_iff.2 ⟨r, ?_, hr'⟩
  convert hr.rescale a using 2 with μ
  rw [ha, mul_right_comm, Units.mul_inv, one_mul]

/-- **Symmetric glueing is kept by isomorphisms.** -/
theorem iff_of_isomorphism {V W : BordismB.ModularFunctor Λ}
    (e : BordismB.ModularFunctor.Isomorphism V W) :
    HasSymmetricGlueing V ↔ HasSymmetricGlueing W := by
  obtain ⟨e'⟩ := BordismB.ModularFunctor.IsomorphismSanity.nonempty_symm e
  exact ⟨fun h => h.of_isomorphism e', fun h => h.of_isomorphism e⟩

/-- **What fails it**: with a label which is not its own dual there are vacua modular functors
without symmetric glueing. -/
theorem exists_vacua_not {μ : LevelLabel hN K} (hμ : LabelSet.dual μ ≠ μ) :
    ∃ W : BordismB.ModularFunctor (LevelLabel hN K),
      IsVacuaModularFunctor W ∧ ¬ HasSymmetricGlueing W := by
  classical
  obtain ⟨W, hW, h⟩ := exists_vacua hN K
  refine ⟨_, hW.rescale fun ν => if ν = μ then -1 else 1, fun h' => ?_⟩
  have := (hasSymmetricGlueing_rescale_iff h _).1 h' μ
  rw [if_neg hμ, if_pos rfl] at this
  exact absurd (congrArg Units.val this) (by norm_num)

/-- For `sl(3)` at level one some vacua modular functors have no symmetric glueing. -/
theorem exists_vacua_three_not :
    ∃ W : BordismB.ModularFunctor (LevelLabel (le_of_lt (Nat.lt_succ_self 2)) 1),
      IsVacuaModularFunctor W ∧ ¬ HasSymmetricGlueing W :=
  exists_vacua_not LevelLabel.Test.dual_fundamental.2

/-- Symmetric glueing does not force every label to be its own dual: the vacua of `sl(3)` at level
one. -/
theorem exists_dual_ne : ∃ (Λ : Type) (_ : LabelSet Λ) (_ : Finite Λ)
    (V : BordismB.ModularFunctor Λ) (μ : Λ), LabelSet.dual μ ≠ μ ∧ HasSymmetricGlueing V := by
  obtain ⟨W, -, h⟩ := exists_vacua (le_of_lt (Nat.lt_succ_self 2)) 1
  exact ⟨_, _, _, W, _, LevelLabel.Test.dual_fundamental.2, h⟩

/-- **When every label is its own dual** the glueing of the vacua is always symmetric. -/
theorem of_dual_eq {W : BordismB.ModularFunctor (LevelLabel hN K)} (hW : IsVacuaModularFunctor W)
    (h : ∀ μ : LevelLabel hN K, LabelSet.dual μ = μ) : HasSymmetricGlueing W := by
  obtain ⟨r, -, hr', hr⟩ := exists_hasExchangeScalars hW
  exact hasSymmetricGlueing_iff.2 ⟨r, hr, fun μ => ⟨hr' μ, fun hμ => absurd (h μ) hμ⟩⟩

/-- For `sl(2)` every vacua modular functor has symmetric glueing. -/
theorem of_two {W : BordismB.ModularFunctor (LevelLabel (le_refl 2) K)}
    (hW : IsVacuaModularFunctor W) : HasSymmetricGlueing W :=
  of_dual_eq hW LevelLabel.Test.dual_two

/-- **The sign cannot be avoided**: for `sl(2)` the components with the label of weight one have
opposite signs for the two orders of the points, in every vacua modular functor. -/
theorem glueIso_eq_neg {W : BordismB.ModularFunctor (LevelLabel (le_refl 2) K)}
    (hW : IsVacuaModularFunctor W) {μ : LevelLabel (le_refl 2) K} (hμ : μ.weight.1 0 = 1) :
    HasSymmetricGlueing W ∧ ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}
      (G : S.Glueing p q c S') (G' : S.Glueing q p c' S'), IsExchangedGlueing G G' →
      ∀ (l : S'.points → LevelLabel (le_refl 2) K)
        (ι : Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G'.label l (LabelSet.dual μ))),
        ι.toMorphism = Morphism.id S → ∀ x : W.obj (Labeled.mk S' l),
          W.map ι (W.glueIso G l x μ) = -W.glueIso G' l x (LabelSet.dual μ) := by
  refine ⟨of_two hW, fun G G' hG l ι hι x => ?_⟩
  obtain ⟨r, -, -, hr⟩ := exists_hasExchangeScalars hW
  rw [hr G G' hG l μ ι hι x, exchangeScalar_eq_neg_one hW hr hμ, neg_one_smul]

/-- **Exchanging the two points**: a surface glued at `(p, q)` is glued at `(q, p)` in exactly one
way by the inverse glueing map with the same seam and the same collapse off it. -/
theorem existsUnique_isExchangedGlueing {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} (G : S.Glueing p q c S') :
    ∃! G' : Σ c', S.Glueing q p c' S', IsExchangedGlueing G G'.2 := by
  obtain ⟨c', G', h⟩ := exists_isExchangedGlueing G
  obtain ⟨_, -, -, hc⟩ := exists_inverse_isGlueingMap G.isGlueingMap
  refine ⟨⟨c', G'⟩, h, ?_⟩
  rintro ⟨d, F⟩ hF
  obtain rfl : d = c' := funext fun r => by
    obtain ⟨u, rfl⟩ := hc.surjective r
    exact (hF.1 u).trans (h.1 u).symm
  have h₁ : F.seam = G'.seam := funext fun r => by
    obtain ⟨u, rfl⟩ := hc.surjective r
    exact (hF.2.1 u).trans (h.2.1 u).symm
  have h₂ : F.collapse = G'.collapse := funext fun y => by
    by_cases hy : y ∈ Set.range G.seam
    · obtain ⟨u, rfl⟩ := hy
      exact (congrArg F.collapse (hF.2.1 u).symm).trans ((F.collapse_seam _).trans
        ((G'.collapse_seam _).symm.trans (congrArg G'.collapse (h.2.1 u))))
    · exact (hF.2.2 y hy).trans (h.2.2 y hy).symm
  obtain ⟨⟩ := F
  obtain ⟨⟩ := G'
  obtain rfl := h₁
  obtain rfl := h₂
  rfl

/-- **Both orders of the points occur**: every surface glued at `(p, q)` is glued at `(q, p)` so
that the space of `μ` at `p` and `μ̂` at `q` is reached by the same isomorphism, when `μ` is not its
own dual. -/
theorem exists_glueIso_eq {V : BordismB.ModularFunctor Λ} (h : HasSymmetricGlueing V)
    {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} (G : S.Glueing p q c S')
    (l : S'.points → Λ) {μ : Λ} (hμ : LabelSet.dual μ ≠ μ) :
    ∃ (c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))) (G' : S.Glueing q p c' S'),
      IsExchangedGlueing G G' ∧
        ∃ ι : Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G'.label l (LabelSet.dual μ)),
          ι.toMorphism = Morphism.id S ∧ ∀ x : V.obj (Labeled.mk S' l),
            V.map ι (V.glueIso G l x μ) = V.glueIso G' l x (LabelSet.dual μ) := by
  obtain ⟨c', G', hG⟩ := exists_isExchangedGlueing G
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ι, hι⟩ : ∃ ι : Labeled.mk S (G.label l μ) ⟶ Labeled.mk S (G'.label l (LabelSet.dual μ)),
      ι.toMorphism = Morphism.id S := by
    rw [hG.label_eq]
    exact ⟨CategoryTheory.CategoryStruct.id _, rfl⟩
  exact ⟨c', G', hG, ι, hι, fun x => by rw [h G G' hG l μ ι hι x, hε μ hμ, one_smul]⟩

attribute [local instance] ModularFunctorSanity.unitLabelSet in
/-- The modular functor of rank one has symmetric glueing. -/
theorem rankOne : HasSymmetricGlueing ModularFunctorSanity.rankOne :=
  ⟨1, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (one_smul _ _).symm⟩

end FurtherNotions.SymmetricGlueingTest

end
