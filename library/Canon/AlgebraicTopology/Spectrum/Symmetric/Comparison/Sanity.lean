import Canon.AlgebraicTopology.Spectrum.Symmetric.Comparison
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence.Sanity
import Mathlib.CategoryTheory.Localization.Predicate

open CategoryTheory Limits OnePoint Topology

universe w v v' u u'

namespace SymmetricSpectrum

variable (X : SymmetricSpectrum.{u})

/-- `λ∞_X` is injective in every level: the initial term of a reduced mapping telescope embeds (the
points `[0, x, t]` with `t < 1` and `x` not the basepoint are glued to nothing).
Catalogue: ht-con-canonical-embedding-x-x-sh-x. -/
theorem lambdaInfty_injective (n : ℕ) : Function.Injective (X.lambdaInfty n) := by
  classical
  let g : (Σ e, GenLoop (Fin e) (X.X (e + n)) (X.base (e + n)) × unitInterval) →
      Option (GenLoop (Fin 0) (X.X (0 + n)) (X.base (0 + n))) := fun p =>
    match p with
    | ⟨0, (γ, t)⟩ => if (t : ℝ) < 1 ∧ γ ≠ GenLoop.const then Option.some γ else none
    | ⟨_ + 1, _⟩ => none
  have hb : ∀ p : (Σ e, GenLoop (Fin e) (X.X (e + n)) (X.base (e + n)) × unitInterval),
      p.2.1 = GenLoop.const → g p = none := by
    rintro ⟨_ | e, γ, t⟩ h
    · exact if_neg fun h' => h'.2 h
    · rfl
  have hg : ∀ p q : (Σ e, GenLoop (Fin e) (X.X (e + n)) (X.base (e + n)) × unitInterval),
      ((∃ e x, p = ⟨e, (x, 1)⟩ ∧ q = ⟨e + 1, (X.omegaShiftLoop n e x, 0)⟩) ∨
        (p.2.1 = GenLoop.const ∧ q.2.1 = GenLoop.const)) → g p = g q := by
    rintro p q (⟨e, x, rfl, rfl⟩ | ⟨hp, hq⟩)
    · cases e
      · exact if_neg fun h' => lt_irrefl _ h'.1
      · rfl
    · rw [hb p hp, hb q hq]
  intro x y hxy
  have h := congrArg (Quot.lift g hg) hxy
  have hz : ∀ γ : GenLoop (Fin 0) (X.X (0 + n)) (X.base (0 + n)),
      g ⟨0, (γ, 0)⟩ = if γ ≠ GenLoop.const then Option.some γ else none := fun γ => by
    simp only [g, Set.Icc.coe_zero, zero_lt_one, true_and]
  change g ⟨0, (_, 0)⟩ = g ⟨0, (_, 0)⟩ at h
  rw [hz, hz] at h
  refine (X.levelCast (Nat.zero_add n).symm).injective
    ((genLoopHomeoOfIsEmpty (Fin 0) (X.base (0 + n))).symm.injective ?_)
  split_ifs at h with h₁ h₂ h₂
  · exact Option.some.inj h
  · exact (not_not.1 h₁).trans (not_not.1 h₂).symm

/-- `λ∞_X x` is joined, along the cylinder coordinate of the telescope, to the point of the
second term given by `λ̃ : Xₙ → Ω X_{1+n}` (read as `Ω⁰ → Ω¹`): `λ∞` is the initial-term
embedding of the telescope of the maps `Ωᵉ λ̃`, not a basepoint or a later term.
Catalogue: ht-con-canonical-embedding-x-x-sh-x. -/
theorem lambdaInfty_joined (n : ℕ) (x : X.X n) :
    Joined (X.lambdaInfty n x) (Quot.mk _ ⟨1, (X.omegaShiftLoop n 0
      ((genLoopHomeoOfIsEmpty (Fin 0) (X.base (0 + n))).symm
        (X.levelCast (Nat.zero_add n).symm x)), 0)⟩ : X.OmegaShiftInfty n) :=
  ⟨{ toFun := fun t => Quot.mk _ ⟨0, ((genLoopHomeoOfIsEmpty (Fin 0) (X.base (0 + n))).symm
        (X.levelCast (Nat.zero_add n).symm x), t)⟩
     continuous_toFun := continuous_quot_mk.comp <| continuous_sigmaMk.comp <|
        continuous_const.prodMk continuous_id
     source' := rfl
     target' := Quot.sound (Or.inl ⟨0, _, rfl, rfl⟩) }⟩

end SymmetricSpectrum

namespace SymmetricRingSpectrum

/-- Every isomorphism of symmetric ring spectra is in the inverted class: `Sing` of its
underlying map is an isomorphism, hence an HSS stable equivalence.
Catalogue: ht-def-category-of-monoids-and-its-homotopy-category-for-topologica. -/
theorem stableEquivalences_of_isIso {R S : SymmetricRingSpectrum.{u}} (f : R ⟶ S) [IsIso f] :
    stableEquivalences f :=
  SSet.SymmetricSpectrum.Sanity.isStableEquivalence_of_iso
    (asIso (SymmetricSpectrum.singFunctor.map (forgetToSpectrum.map f)))

/-- A ring map whose underlying map becomes an isomorphism after `Sing` (for instance a levelwise
continuous bijection that is not a homeomorphism, so not an isomorphism of ring spectra) is
inverted in `Ho M`: the class is read through `Sing`, as in HSS Definition 6.3.2.
Catalogue: ht-def-category-of-monoids-and-its-homotopy-category-for-topologica. -/
theorem isIso_Q_map_of_isIso_sing {R S : SymmetricRingSpectrum.{u}} (f : R ⟶ S)
    [IsIso (SymmetricSpectrum.singFunctor.map (forgetToSpectrum.map f))] :
    IsIso ((stableEquivalences.Q : SymmetricRingSpectrum.{u} ⥤ HomotopyCategory.{u}).map f) :=
  MorphismProperty.Q_inverts _ f
    (SSet.SymmetricSpectrum.Sanity.isStableEquivalence_of_iso
      (asIso (SymmetricSpectrum.singFunctor.map (forgetToSpectrum.map f))))

/-- The inverted class is closed under composition: the composite of two ring maps whose
underlying maps are HSS stable equivalences is one.
Catalogue: ht-def-category-of-monoids-and-its-homotopy-category-for-topologica. -/
theorem stableEquivalences_comp {R S T : SymmetricRingSpectrum.{u}} (f : R ⟶ S) (g : S ⟶ T)
    (hf : stableEquivalences f) (hg : stableEquivalences g) : stableEquivalences (f ≫ g) := by
  change SSet.SymmetricSpectrum.IsStableEquivalence
    (SymmetricSpectrum.singFunctor.map (forgetToSpectrum.map (f ≫ g)))
  rw [Functor.map_comp, Functor.map_comp]
  exact SSet.SymmetricSpectrum.Sanity.isStableEquivalence_comp hf hg

/-- Given HSS Proposition 6.3.3(1) (a level equivalence of topological symmetric spectra is a
stable equivalence; not yet proved in the Canon), a ring map whose underlying map is a level
equivalence is inverted in `Ho M`.
Catalogue: ht-def-category-of-monoids-and-its-homotopy-category-for-topologica. -/
theorem isIso_Q_map_of_levelEquivalences
    (hlev : SymmetricSpectrum.levelEquivalences.{u} ≤ SymmetricSpectrum.stableEquivalences)
    {R S : SymmetricRingSpectrum.{u}} (f : R ⟶ S)
    (hf : SymmetricSpectrum.levelEquivalences (forgetToSpectrum.map f)) :
    IsIso ((stableEquivalences.Q : SymmetricRingSpectrum.{u} ⥤ HomotopyCategory.{u}).map f) :=
  MorphismProperty.Q_inverts _ f (hlev _ hf)

/-- `Ho M` is a localisation of the category of symmetric ring spectra at the ring maps whose
underlying maps are HSS stable equivalences.
Catalogue: ht-def-category-of-monoids-and-its-homotopy-category-for-topologica. -/
theorem homotopyCategory_isLocalization :
    ∃ L : SymmetricRingSpectrum.{u} ⥤ HomotopyCategory.{u},
      L.IsLocalization stableEquivalences.{u} :=
  ⟨MorphismProperty.Q _, inferInstance⟩

end SymmetricRingSpectrum

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)
variable {D : Type u'} [Category.{v'} D] (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

/-- The image `L Y` of a spectrum lies in `SHC^{≥n}` exactly when `Y` is `(n-1)`-connected
(`π_k Y = 0` for `k ≤ n-1`), for the true homotopy groups of the spectrum itself.
Catalogue: ht-not-full-subcategories-shc-n-and-shc-n-of-connective-and-coconne. -/
theorem obj_mem_homotopyGE_iff (n : ℤ) (Y : C) :
    S.homotopyGE L n (L.obj Y) ↔ S.IsNConnected (n - 1) Y := by
  have e : ∀ k, IsZero ((S.trueHomotopyLift L k).obj (L.obj Y)) ↔
      IsZero ((S.trueHomotopy k).obj Y) := fun k =>
    ((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy k)
      (S.trueHomotopyLift L k)).app Y).isZero_iff
  exact ⟨fun h k hk => (e k).1 (h k (by omega)), fun h k hk => (e k).2 (h k (by omega))⟩

/-- A spectrum whose homotopy is concentrated in degree `n` (an Eilenberg–MacLane object) lies in
both `SHC^{≥n}` and `SHC^{≤n}`.
Catalogue: ht-not-full-subcategories-shc-n-and-shc-n-of-connective-and-coconne. -/
theorem mem_homotopyGE_and_homotopyLE_of_concentrated (n : ℤ) (X : D)
    (h : ∀ k, k ≠ n → IsZero ((S.trueHomotopyLift L k).obj X)) :
    S.homotopyGE L n X ∧ S.homotopyLE L n X :=
  ⟨fun k hk => h k (by omega), fun k hk => h k (by omega)⟩

/-- `SHC^{≥n+1}` and `SHC^{≤n}` meet only in spectra with all homotopy groups zero.
Catalogue: ht-not-full-subcategories-shc-n-and-shc-n-of-connective-and-coconne. -/
theorem isZero_of_mem_homotopyGE_succ_of_mem_homotopyLE (n : ℤ) (X : D)
    (h₁ : S.homotopyGE L (n + 1) X) (h₂ : S.homotopyLE L n X) (k : ℤ) :
    IsZero ((S.trueHomotopyLift L k).obj X) := by
  rcases lt_or_ge k (n + 1) with hk | hk
  · exact h₁ k hk
  · exact h₂ k (by omega)

/-- `SHC^{≥n+1} ⊆ SHC^{≥n}` and `SHC^{≤n} ⊆ SHC^{≤n+1}`.
Catalogue: ht-not-full-subcategories-shc-n-and-shc-n-of-connective-and-coconne. -/
theorem homotopyGE_succ_le_and_homotopyLE_le_succ (n : ℤ) :
    S.homotopyGE L (n + 1) ≤ S.homotopyGE L n ∧ S.homotopyLE L n ≤ S.homotopyLE L (n + 1) := by
  refine ⟨?_, ?_⟩
  · intro X h k hk
    exact h k (by omega)
  · intro X h k hk
    exact h k (by omega)

end SymmetricSpectrum.HomotopySetting
