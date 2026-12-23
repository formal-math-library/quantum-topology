import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.ExactSequence
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.MorphismProperty.Composition

open CategoryTheory
universe w v u
namespace SymmetricSpectrum

/-- The input on a category `C` from which true homotopy groups are built:
naive groups `π̂_k`, stable equivalences, Ω-spectra, `η : X → QX` (Proposition 4.39), the
adjunction `S¹ ∧ − ⊣ Ω` (Proposition 4.29) with its naive maps, free spectra with the naive class
of the adjoint (onto for Ω-spectra), the sphere, homotopy
fibres and mapping cones with their naive long exact sequences, and the inputs to Proposition 6.11:
both are functorial and homotopy invariant, fibres of Ω-spectra are Ω-spectra, `F(f) ≃ Ω C(f)`.
Chapter I, Definition 6.1 (p. 106) prints the groups `π_k X = π̂_k(QX)` and no such structure:
`HomotopySetting` is the library's interface, and the facts about symmetric spectra that its
fields state are hypotheses of the structure.
No field ties the data to the source's notions. `naive k` need not be
`π̂_k X = colim_n π_{k+n} X_n`, nor `Q` the replacement of Proposition 4.39: a setting whose
free spectra, sphere, fibres and cones are one zero object, whose naive groups are all trivial
and in which every map is a stable equivalence and every object an Ω-spectrum satisfies every
field, and its `trueHomotopy k` is trivial. The tie on symmetric spectra of simplicial sets is
`HomotopySetting.IsStandard` (stable equivalences, Ω-spectra, the naive groups of a realization,
the sphere and the generator of its `π̂_0`), defined in a later module. Even there `susp`,
`loop`, `free`, `fiber` and `cone` are untied, and `Q` is fixed only up to stable equivalence.
The source assumes that `C` is the category of symmetric spectra (p. 106); here `C` is any
category and the fields are all that is asked. The source's setting is recovered by a
`HomotopySetting` on the category of symmetric spectra whose fields are the source's notions.
See more: Schwede, Symmetric spectra, Definition 6.1.
Catalogue: ht-def-true-homotopy-groups-of-a-symmetric-spectrum. -/
structure HomotopySetting (C : Type u) [Category.{v} C] where
  /-- The naive homotopy groups `π̂_k`, `k ∈ ℤ`. -/
  naive : ℤ → C ⥤ AddCommGrpCat.{w}
  /-- The stable equivalences. -/
  stableEquivalence : MorphismProperty C
  /-- The Ω-spectra. -/
  IsOmegaSpectrum : C → Prop
  /-- Stable equivalences satisfy two-out-of-three. -/
  hasTwoOutOfThreeProperty : stableEquivalence.HasTwoOutOfThreeProperty
  /-- Every `π̂_*`-isomorphism is a stable equivalence. -/
  stableEquivalence_of_isIso_naive {X Y : C} (f : X ⟶ Y) :
    (∀ k, IsIso ((naive k).map f)) → stableEquivalence f
  /-- The replacement functor `Q` (Proposition 4.39). -/
  Q : C ⥤ C
  /-- The natural map `η_X : X → QX`. -/
  η : 𝟭 C ⟶ Q
  /-- `QX` is an Ω-spectrum. -/
  isOmegaSpectrum_Q (X : C) : IsOmegaSpectrum (Q.obj X)
  /-- `η_X` is a stable equivalence. -/
  stableEquivalence_η (X : C) : stableEquivalence (η.app X)
  /-- `Q` preserves stable equivalences. -/
  stableEquivalence_Q {X Y : C} (f : X ⟶ Y) : stableEquivalence f → stableEquivalence (Q.map f)
  /-- A stable equivalence of Ω-spectra is a level equivalence, so a `π̂_*`-isomorphism. -/
  isIso_naive (k : ℤ) {X Y : C} (f : X ⟶ Y) : stableEquivalence f → IsOmegaSpectrum X →
    IsOmegaSpectrum Y → IsIso ((naive k).map f)
  /-- The suspension `S¹ ∧ −`. -/
  susp : C ⥤ C
  /-- The loop functor `Ω`. -/
  loop : C ⥤ C
  /-- The adjunction `S¹ ∧ − ⊣ Ω`. -/
  adj : susp ⊣ loop
  /-- `S¹ ∧ −` preserves stable equivalences (Proposition 4.29). -/
  stableEquivalence_susp {X Y : C} (f : X ⟶ Y) : stableEquivalence f →
    stableEquivalence (susp.map f)
  /-- `Ω` preserves stable equivalences (Proposition 4.29). -/
  stableEquivalence_loop {X Y : C} (f : X ⟶ Y) : stableEquivalence f →
    stableEquivalence (loop.map f)
  /-- The unit `X → Ω(S¹ ∧ X)` is a stable equivalence. -/
  stableEquivalence_unit (X : C) : stableEquivalence (adj.unit.app X)
  /-- `Ω` preserves Ω-spectra. -/
  isOmegaSpectrum_loop {X : C} : IsOmegaSpectrum X → IsOmegaSpectrum (loop.obj X)
  /-- The naive suspension map `S¹ ∧ − : π̂_k X → π̂_{1+k}(S¹ ∧ X)`. -/
  naiveSusp (k : ℤ) : naive k ⟶ susp ⋙ naive (1 + k)
  /-- The naive loop isomorphism `α : π̂_k(ΩX) ≅ π̂_{1+k} X`. -/
  naiveLoop (k : ℤ) : loop ⋙ naive k ≅ naive (1 + k)
  /-- The naive triangle: `S¹ ∧ −` followed by `α⁻¹` is `π̂_k` of the unit `X → Ω(S¹ ∧ X)`. -/
  naiveSusp_comp_naiveLoop_inv_app (k : ℤ) (X : C) :
    (naiveSusp k).app X ≫ (naiveLoop k).inv.app (susp.obj X) = (naive k).map (adj.unit.app X)
  /-- The free spectrum `F_m Sⁿ`. -/
  free (m n : ℕ) : C
  /-- The naive class in `π̂_{n-m} X` of the adjoint `Sⁿ → X_m` of a map `F_m Sⁿ → X`. -/
  freeClass (m n : ℕ) (X : C) : (free m n ⟶ X) → (naive ((n : ℤ) - m)).obj X
  /-- The class of the adjoint is natural in `X`. -/
  freeClass_comp (m n : ℕ) {X Y : C} (f : free m n ⟶ X) (g : X ⟶ Y) :
    freeClass m n Y (f ≫ g) = (naive _).map g (freeClass m n X f)
  /-- For an Ω-spectrum `X` every class in `π̂_{n-m} X` is the class of the adjoint of a map
  `F_m Sⁿ → X` (`F_m ⊣ ev_m` and `π̂_{n-m} X = π_n X_m` for Ω-spectra). -/
  freeClass_surjective (m n : ℕ) {X : C} : IsOmegaSpectrum X → Function.Surjective (freeClass m n X)
  /-- The sphere spectrum `𝕊`. -/
  sphere : C
  /-- The isomorphism `F_0 S⁰ ≅ 𝕊` adjoint to the identity of `S⁰`. -/
  sphereIso : free 0 0 ≅ sphere
  /-- The homotopy fibre `F(f)` (2.14), functorial on commutative squares.
  For symmetric spectra of simplicial sets, the literal (2.14) fibre meets the laws on `fiber`
  below only when `X` and `Y` are levelwise Kan (Proposition 6.11 (ii), by our reading);
  otherwise a setting on such spectra should supply as this field a fibre taken after a
  levelwise Kan replacement; no field here asks this. -/
  fiber : Arrow C ⥤ C
  /-- The inclusion `i : ΩY → F(f)`, natural in `f`. -/
  fiberIncl : Arrow.rightFunc ⋙ loop ⟶ fiber
  /-- The projection `p : F(f) → X`, natural in `f`. -/
  fiberProj : fiber ⟶ Arrow.leftFunc
  /-- The naive sequence `π̂_{1+k} F(f) → π̂_{1+k} X → π̂_{1+k} Y → π̂_k F(f) → π̂_k X` with
  `δ̂ = π̂_k(i) ∘ α⁻¹` (2.15) is exact. -/
  exact_naive_fiber (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (ComposableArrows.mk₄ ((naive (1 + k)).map (fiberProj.app (Arrow.mk f)))
      ((naive (1 + k)).map f) ((naiveLoop k).inv.app Y ≫ (naive k).map (fiberIncl.app (Arrow.mk f)))
      ((naive k).map (fiberProj.app (Arrow.mk f)))).Exact
  /-- Homotopy invariance (input to Proposition 6.11): a commutative square whose two sides are
  stable equivalences induces a stable equivalence of homotopy fibres. -/
  stableEquivalence_fiber_map {f g : Arrow C} (φ : f ⟶ g) : stableEquivalence φ.left →
    stableEquivalence φ.right → stableEquivalence (fiber.map φ)
  /-- The homotopy fibre of a map of Ω-spectra is an Ω-spectrum (input to Proposition 6.11). -/
  isOmegaSpectrum_fiber {f : Arrow C} : IsOmegaSpectrum f.left → IsOmegaSpectrum f.right →
    IsOmegaSpectrum (fiber.obj f)
  /-- The mapping cone `C(f)` (2.8), functorial on commutative squares. -/
  cone : Arrow C ⥤ C
  /-- The inclusion `i : Y → C(f)`, natural in `f`. -/
  coneIncl : Arrow.rightFunc ⟶ cone
  /-- The projection `p : C(f) → S¹ ∧ X`, natural in `f`. -/
  coneProj : cone ⟶ Arrow.leftFunc ⋙ susp
  /-- The naive sequence `π̂_k X → π̂_k Y → π̂_k C(f) → π̂_k(S¹ ∧ X) → π̂_k(S¹ ∧ Y)` is exact;
  through the naive suspension isomorphism this is the long exact sequence with `δ̂` of (2.11). -/
  exact_naive_cone (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (ComposableArrows.mk₄ ((naive k).map f) ((naive k).map (coneIncl.app (Arrow.mk f)))
      ((naive k).map (coneProj.app (Arrow.mk f))) ((naive k).map (susp.map f))).Exact
  /-- Homotopy invariance (input to Proposition 6.11): a commutative square whose two sides are
  stable equivalences induces a stable equivalence of mapping cones. -/
  stableEquivalence_cone_map {f g : Arrow C} (φ : f ⟶ g) : stableEquivalence φ.left →
    stableEquivalence φ.right → stableEquivalence (cone.map φ)
  /-- The natural comparison `F(f) → Ω C(f)` (input to Proposition 6.11 (i)). -/
  fiberToLoopCone : fiber ⟶ cone ⋙ loop
  /-- The comparison `F(f) → Ω C(f)` is a stable equivalence. -/
  stableEquivalence_fiberToLoopCone (f : Arrow C) : stableEquivalence (fiberToLoopCone.app f)
  /-- The comparison is compatible with `i` up to sign: `ΩY → F(f) → Ω C(f)` and `Ω` of
  `Y → C(f)` agree up to the sign of Proposition 2.17 (the `(−1)` on `π_{1+k} Y`), so on true
  groups `π_k = π̂_k ∘ Q` the first is minus the second. -/
  map_fiberIncl_comp_fiberToLoopCone (k : ℤ) (f : Arrow C) :
    (Q ⋙ naive k).map (fiberIncl.app f ≫ fiberToLoopCone.app f) =
      -(Q ⋙ naive k).map (loop.map (coneIncl.app f))
  /-- The comparison is compatible with `p`: `F(f) → Ω C(f) → Ω(S¹ ∧ X)` and `F(f) → X` followed
  by the unit agree up to homotopy, so on true groups `π_k = π̂_k ∘ Q`. -/
  map_fiberToLoopCone_comp_loop_map_coneProj (k : ℤ) (f : Arrow C) :
    (Q ⋙ naive k).map (fiberToLoopCone.app f ≫ loop.map (coneProj.app f)) =
      (Q ⋙ naive k).map (fiberProj.app f ≫ adj.unit.app f.left)

namespace HomotopySetting
variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

attribute [instance] hasTwoOutOfThreeProperty

/-- The true homotopy groups `π_k X := π̂_k(QX)`, for every `k ∈ ℤ`.
See more: Schwede, Symmetric spectra, Definition 6.1.
Catalogue: ht-def-true-homotopy-groups-of-a-symmetric-spectrum. -/
def trueHomotopy (k : ℤ) : C ⥤ AddCommGrpCat.{w} := S.Q ⋙ S.naive k

/-- The comparison homomorphism `c = (η_X)_* : π̂_k X → π_k X`.
See more: Schwede, Symmetric spectra, p. 107, prose between Theorem 6.2 and Proposition 6.3.
Catalogue: ht-not-comparison-map-from-naive-to-true-homotopy-groups. -/
def comparison (k : ℤ) : S.naive k ⟶ S.trueHomotopy k := Functor.whiskerRight S.η (S.naive k)

/-- The extension `τ'_X = G(η_X)⁻¹ ∘ τ_{QX}` through `c` (Proposition 6.5 (ii)) of `τ : π̂_k ⟶ G`.
See more: Schwede, Symmetric spectra, §6.1, unnumbered (prose preceding Proposition 6.7).
Catalogue: ht-con-suspension-and-loop-homomorphisms-on-true-homotopy-groups. -/
noncomputable def lift (k : ℤ) (G : C ⥤ AddCommGrpCat.{w})
    (hG : ∀ {X Y : C} (f : X ⟶ Y), S.stableEquivalence f → IsIso (G.map f))
    (τ : S.naive k ⟶ G) : S.trueHomotopy k ⟶ G where
  app X := haveI := hG _ (S.stableEquivalence_η X); τ.app (S.Q.obj X) ≫ inv (G.map (S.η.app X))
  naturality X Y f := by
    have := hG _ (S.stableEquivalence_η X); have := hG _ (S.stableEquivalence_η Y)
    dsimp only [trueHomotopy, Functor.comp_map]
    rw [reassoc_of% (τ.naturality (S.Q.map f)), Category.assoc]
    congr 1
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← G.map_comp, ← G.map_comp]
    exact congrArg G.map (S.η.naturality f).symm

/-- The suspension homomorphism `S¹ ∧ − : π_k X → π_{1+k}(S¹ ∧ X)`, the extension of `c ∘ (S¹ ∧ −)`.
See more: Schwede, Symmetric spectra, §6.1, unnumbered (prose preceding Proposition 6.7).
Catalogue: ht-con-suspension-and-loop-homomorphisms-on-true-homotopy-groups. -/
noncomputable def trueSusp (k : ℤ) : S.trueHomotopy k ⟶ S.susp ⋙ S.trueHomotopy (1 + k) :=
  S.lift k (S.susp ⋙ S.trueHomotopy (1 + k))
    (fun f hf => S.isIso_naive (1 + k) _ (S.stableEquivalence_Q _ (S.stableEquivalence_susp f hf))
      (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _))
    (S.naiveSusp k ≫ Functor.whiskerLeft S.susp (S.comparison (1 + k)))

/-- The loop homomorphism `α⁻¹ : π_{1+k} X → π_k(ΩX)`, the extension of `c ∘ α⁻¹`.
See more: Schwede, Symmetric spectra, §6.1, unnumbered (prose preceding Proposition 6.7).
Catalogue: ht-con-suspension-and-loop-homomorphisms-on-true-homotopy-groups. -/
noncomputable def trueLoop (k : ℤ) : S.trueHomotopy (1 + k) ⟶ S.loop ⋙ S.trueHomotopy k :=
  S.lift (1 + k) (S.loop ⋙ S.trueHomotopy k)
    (fun f hf => S.isIso_naive k _ (S.stableEquivalence_Q _ (S.stableEquivalence_loop f hf))
      (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _))
    ((S.naiveLoop k).inv ≫ Functor.whiskerLeft S.loop (S.comparison k))

/-- The suspension isomorphism `π_k X ≅ π_{1+k}(S¹ ∧ X)`. `S¹ ∧ −` is invertible: by the
uniqueness in Proposition 6.5 (ii), `S¹ ∧ −` followed by the invertible `α⁻¹` is `π_k` of the unit
`X → Ω(S¹ ∧ X)`, a stable equivalence.
See more: Schwede, Symmetric spectra, §6.1, unnumbered (prose preceding Proposition 6.7).
Catalogue: ht-con-suspension-and-loop-homomorphisms-on-true-homotopy-groups. -/
noncomputable def suspIso (k : ℤ) (X : C) :
    (S.trueHomotopy k).obj X ≅ (S.trueHomotopy (1 + k)).obj (S.susp.obj X) :=
  haveI : IsIso ((S.trueSusp k).app X) := by
    have hQ : ∀ (n : ℤ) {A B : C} (f : A ⟶ B), S.stableEquivalence f →
        IsIso ((S.trueHomotopy n).map f) := fun n {_ _} f hf =>
      S.isIso_naive n _ (S.stableEquivalence_Q f hf) (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _)
    have hc : ∀ {A : C}, S.IsOmegaSpectrum A → IsIso ((S.comparison k).app A) := fun hA =>
      S.isIso_naive k _ (S.stableEquivalence_η _) hA (S.isOmegaSpectrum_Q _)
    have hlift : ∀ (n : ℤ) (G : C ⥤ AddCommGrpCat.{w})
        (hG : ∀ {A B : C} (f : A ⟶ B), S.stableEquivalence f → IsIso (G.map f))
        (τ : S.naive n ⟶ G) (A : C),
          (S.comparison n).app A ≫ (S.lift n G hG τ).app A = τ.app A := by
      intro n G hG τ A
      have := hG _ (S.stableEquivalence_η A)
      show (S.naive n).map (S.η.app A) ≫ τ.app (S.Q.obj A) ≫ inv (G.map (S.η.app A)) = τ.app A
      rw [reassoc_of% (τ.naturality (S.η.app A)), IsIso.hom_inv_id, Category.comp_id]
    have hcomp : ∀ A : C, (S.comparison k).app A ≫ (S.trueSusp k).app A ≫
        (S.trueLoop k).app (S.susp.obj A) =
          (S.comparison k).app A ≫ (S.trueHomotopy k).map (S.adj.unit.app A) := by
      intro A
      have e₁ : (S.comparison k).app A ≫ (S.trueSusp k).app A =
          (S.naiveSusp k).app A ≫ (S.comparison (1 + k)).app (S.susp.obj A) :=
        hlift k (S.susp ⋙ S.trueHomotopy (1 + k))
          (fun f hf => hQ (1 + k) (S.susp.map f) (S.stableEquivalence_susp f hf)) _ A
      have e₂ : (S.comparison (1 + k)).app (S.susp.obj A) ≫ (S.trueLoop k).app (S.susp.obj A) =
          (S.naiveLoop k).inv.app (S.susp.obj A) ≫
            (S.comparison k).app (S.loop.obj (S.susp.obj A)) :=
        hlift (1 + k) (S.loop ⋙ S.trueHomotopy k)
          (fun f hf => hQ k (S.loop.map f) (S.stableEquivalence_loop f hf)) _ _
      rw [reassoc_of% e₁, e₂]
      rw [reassoc_of% (S.naiveSusp_comp_naiveLoop_inv_app k A)]
      exact (S.comparison k).naturality (S.adj.unit.app A)
    have hQX := hc (S.isOmegaSpectrum_Q X)
    have hη := hQ k (S.susp.map (S.η.app X)) (S.stableEquivalence_susp _ (S.stableEquivalence_η X))
    have hLη := hQ k (S.loop.map (S.susp.map (S.η.app X)))
      (S.stableEquivalence_loop _ (S.stableEquivalence_susp _ (S.stableEquivalence_η X)))
    have htri : (S.trueSusp k).app X ≫ (S.trueLoop k).app (S.susp.obj X) =
        (S.trueHomotopy k).map (S.adj.unit.app X) := by
      have h₀ := (cancel_epi ((S.comparison k).app (S.Q.obj X))).1 (hcomp (S.Q.obj X))
      rw [← cancel_mono ((S.trueHomotopy k).map (S.loop.map (S.susp.map (S.η.app X)))),
        Category.assoc]
      have n₁ := (S.trueLoop k).naturality (S.susp.map (S.η.app X))
      have n₂ := (S.trueSusp k).naturality (S.η.app X)
      have n₃ := S.adj.unit.naturality (S.η.app X)
      dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at n₁ n₂ n₃
      rw [← n₁, ← reassoc_of% n₂, h₀, ← Functor.map_comp, n₃, Functor.map_comp]
    have hL : IsIso ((S.trueLoop k).app (S.susp.obj X)) := by
      have h₁ : IsIso ((S.naiveLoop k).inv.app (S.Q.obj (S.susp.obj X))) :=
        ((S.naiveLoop k).app _).isIso_inv
      have h₂ := hc (S.isOmegaSpectrum_loop (S.isOmegaSpectrum_Q (S.susp.obj X)))
      have h₃ : IsIso ((S.loop ⋙ S.trueHomotopy k).map (S.η.app (S.susp.obj X))) :=
        hQ k _ (S.stableEquivalence_loop _ (S.stableEquivalence_η _))
      exact IsIso.comp_isIso' (IsIso.comp_isIso' h₁ h₂) (@IsIso.inv_isIso _ _ _ _ _ h₃)
    have hu := hQ k _ (S.stableEquivalence_unit X)
    rw [← htri] at hu
    exact IsIso.of_isIso_comp_right _ ((S.trueLoop k).app (S.susp.obj X))
  asIso ((S.trueSusp k).app X)

/-- The connecting homomorphism `δ = π_k(i) ∘ α⁻¹ : π_{1+k} Y → π_k F(f)` of a homotopy fibre.
See more: Schwede, Symmetric spectra, equation (6.10).
Catalogue: ht-con-connecting-homomorphism-fiber-sequence. -/
noncomputable def fiberConnecting (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (S.trueHomotopy (1 + k)).obj Y ⟶ (S.trueHomotopy k).obj (S.fiber.obj (Arrow.mk f)) :=
  (S.trueLoop k).app Y ≫ (S.trueHomotopy k).map (S.fiberIncl.app (Arrow.mk f))

/-- The connecting homomorphism `δ = (S¹ ∧ −)⁻¹ ∘ π_{1+k}(p) : π_{1+k} C(f) → π_k X` of a cone.
See more: Schwede, Symmetric spectra, equation (6.9).
Catalogue: ht-con-connecting-homomorphism-mapping-cone-cofiber-sequence. -/
noncomputable def coneConnecting (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (S.trueHomotopy (1 + k)).obj (S.cone.obj (Arrow.mk f)) ⟶ (S.trueHomotopy k).obj X :=
  (S.trueHomotopy (1 + k)).map (S.coneProj.app (Arrow.mk f)) ≫ (S.suspIso k X).inv

/-- The naive fundamental class `ι̂ⁿ_m ∈ π̂_{n-m}(F_m Sⁿ)`, the class of `1 ∧ − : Sⁿ → (F_m Sⁿ)_m`.
This differs from the source ((6.4), p. 108), which describes
the class through the map `1 ∧ −`: the body is the value of the field `freeClass` of
`HomotopySetting` at the identity of `F_m Sⁿ`.
The fields on `freeClass` are `freeClass_comp` and `freeClass_surjective`; no field ties
`freeClass` to the class of an adjoint, nor its value at the identity to `1 ∧ −`.
The source assumes symmetric spectra (p. 108); here `S` is any
`HomotopySetting`, on any category. The source's statement is recovered by a setting on
symmetric spectra in which `freeClass` at the identity of `F_m Sⁿ` is the class of `1 ∧ −`.
See more: Schwede, Symmetric spectra, (6.4).
Catalogue: ht-def-naive-and-true-fundamental-classes-of-a-free-symmetric-spect. -/
def naiveFundamentalClass (m n : ℕ) : (S.naive ((n : ℤ) - m)).obj (S.free m n) :=
  S.freeClass m n _ (𝟙 _)

/-- The true fundamental class `ιⁿ_m = c(ι̂ⁿ_m) ∈ π_{n-m}(F_m Sⁿ)`.
See more: Schwede, Symmetric spectra, (6.4).
Catalogue: ht-def-naive-and-true-fundamental-classes-of-a-free-symmetric-spect. -/
def fundamentalClass (m n : ℕ) : (S.trueHomotopy ((n : ℤ) - m)).obj (S.free m n) :=
  (S.comparison _).app _ (S.naiveFundamentalClass m n)

/-- The fundamental class `1 ∈ π_0 𝕊`, the image under `c` of the naive class of `id : S⁰ = 𝕊_0`.
This differs from the source (p. 115), which describes the
class through the identity of `S⁰ = 𝕊_0`: the body applies `c` to the value of the field
`freeClass` of `HomotopySetting` at `S.sphereIso.hom : F_0 S⁰ → 𝕊`. No field ties `sphereIso`
to the adjoint of the identity of `S⁰`, nor `freeClass` to the class of an adjoint.
The source assumes symmetric spectra (p. 115); here `S` is any
`HomotopySetting`, on any category. The source's definition is recovered by a setting on
symmetric spectra in which `freeClass` at `sphereIso.hom` is the class of the identity of `S⁰`.
See more: Schwede, Symmetric spectra, §6.2, unnumbered (prose before Corollary 6.14).
Catalogue: ht-def-fundamental-class-of-the-sphere-spectrum. -/
def sphereFundamentalClass : (S.trueHomotopy 0).obj S.sphere :=
  (S.comparison 0).app S.sphere (S.freeClass 0 0 S.sphere S.sphereIso.hom)
end HomotopySetting

/-- `Fᵐ` with `F^{m+1} = F ∘ Fᵐ` (for `shᵐ`).
See more: Schwede, Symmetric spectra, §5, unnumbered, prose preceding (5.58) through Proposition 5.59.
Catalogue: ht-con-comparison-map-from-the-unstabilized-telescope-to-infinity-s. -/
def iterPost {C : Type u} [Category.{v} C] (F : C ⥤ C) : ℕ → C ⥤ C
  | 0 => 𝟭 C | m + 1 => iterPost F m ⋙ F

/-- `Fᵐ` with `F^{m+1} = Fᵐ ∘ F` (for `Ωᵐ`).
See more: Schwede, Symmetric spectra, §5, unnumbered, prose preceding (5.58) through Proposition 5.59.
Catalogue: ht-con-comparison-map-from-the-unstabilized-telescope-to-infinity-s. -/
def iterPre {C : Type u} [Category.{v} C] (F : C ⥤ C) : ℕ → C ⥤ C
  | 0 => 𝟭 C | m + 1 => F ⋙ iterPre F m

/-- Input of the telescope comparison over a homotopy setting `S` (whose `Ω` it uses): mapping
telescope, shift, `λ̃ : X → Ω sh X`, and, naturally in `X`, `Σ^∞|X_m|`, the maps
`Σ^∞|X_m| → Ω Σ^∞|X_{m+1}|` and `φ_m : Σ^∞|X_m| → shᵐ X` freely generated by `σ̃_m` and
`id_{X_m}`.
The pages cited print no such structure: `TelescopeSetting` is
the library's interface. Its fields `tel`, `shift`, `lambdaTilde`, `suspLevel`, `freeStructure`
and `φ` are any functors and natural transformations of the stated types, constrained only by the
field `square`: no field ties them to a mapping telescope, to the shift, to the levels `X_m` or to
free generation. The commuting of the squares, which the source asserts on p. 104, is the field
`square`, a hypothesis of the structure.
Regime: the source works with symmetric spectra (p. 104); here
`C` is any category with a `HomotopySetting` `S`; recovered by a `TelescopeSetting` over a
setting on symmetric spectra whose fields are the source's functors and maps.
See more: Schwede, Symmetric spectra, §5, unnumbered, prose preceding (5.58) through
Proposition 5.59.
Catalogue: ht-con-comparison-map-from-the-unstabilized-telescope-to-infinity-s. -/
structure TelescopeSetting {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) where
  /-- The mapping telescope of a sequence. -/
  tel : (ℕ ⥤ C) ⥤ C
  /-- The shift `sh`. -/
  shift : C ⥤ C
  /-- The natural map `λ̃_X : X → Ω(sh X)`. -/
  lambdaTilde : 𝟭 C ⟶ shift ⋙ S.loop
  /-- The functor `X ↦ Σ^∞|X_m|`. -/
  suspLevel (m : ℕ) : C ⥤ C
  /-- The map `Σ^∞|X_m| → Ω Σ^∞|X_{m+1}|` freely generated by the adjoint structure map `σ̃_m`. -/
  freeStructure (m : ℕ) : suspLevel m ⟶ suspLevel (m + 1) ⋙ S.loop
  /-- The map `φ_m : Σ^∞|X_m| → shᵐ X` freely generated by the identity of `X_m`. -/
  φ (m : ℕ) : suspLevel m ⟶ iterPost shift m
  /-- The squares `σ̃_m ≫ Ω φ_{m+1} = φ_m ≫ λ̃_{shᵐ X}` commute. This is a
  hypothesis of the structure; the source asserts it on p. 104. -/
  square (m : ℕ) : freeStructure m ≫ Functor.whiskerRight (φ (m + 1)) S.loop =
    φ m ≫ Functor.whiskerLeft (iterPost shift m) lambdaTilde

namespace TelescopeSetting
variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} (T : TelescopeSetting S)

/-- The step `Ωᵐ Σ^∞|X_m| → Ω^{m+1} Σ^∞|X_{m+1}|` of (5.58), natural in `X`.
See more: Schwede, Symmetric spectra, §5, unnumbered, prose preceding (5.58) through Proposition 5.59.
Catalogue: ht-con-comparison-map-from-the-unstabilized-telescope-to-infinity-s. -/
def sourceStep (m : ℕ) : T.suspLevel m ⋙ iterPre S.loop m ⟶
    T.suspLevel (m + 1) ⋙ iterPre S.loop (m + 1) :=
  Functor.whiskerRight (T.freeStructure m) (iterPre S.loop m)

/-- The step `Ωᵐ shᵐ X → Ω^{m+1} sh^{m+1} X` of (4.18), `Ωᵐ λ̃_{shᵐ X}`, natural in `X`.
See more: Schwede, Symmetric spectra, §5, unnumbered, prose preceding (5.58) through Proposition 5.59.
Catalogue: ht-con-comparison-map-from-the-unstabilized-telescope-to-infinity-s. -/
def targetStep (m : ℕ) : iterPost T.shift m ⋙ iterPre S.loop m ⟶
    iterPost T.shift (m + 1) ⋙ iterPre S.loop (m + 1) :=
  Functor.whiskerRight (Functor.whiskerLeft (iterPost T.shift m) T.lambdaTilde) (iterPre S.loop m)

/-- The morphism of sequences `Ωᵐ φ_m` from (5.58) to (4.18), natural in `X`.
See more: Schwede, Symmetric spectra, §5, unnumbered, prose preceding (5.58) through Proposition 5.59.
Catalogue: ht-con-comparison-map-from-the-unstabilized-telescope-to-infinity-s. -/
def sequenceMap : Functor.ofSequence T.sourceStep ⟶ Functor.ofSequence T.targetStep :=
  NatTrans.ofSequence (fun m => Functor.whiskerRight (T.φ m) (iterPre S.loop m)) (fun m => by
    simp only [Functor.ofSequence_map_homOfLE_succ]
    refine NatTrans.ext (funext fun X => ?_)
    show (iterPre S.loop m).map _ ≫ (iterPre S.loop m).map (S.loop.map _) =
      (iterPre S.loop m).map _ ≫ (iterPre S.loop m).map _
    exact ((iterPre S.loop m).map_comp _ _).symm.trans ((congrArg (iterPre S.loop m).map
      (NatTrans.congr_app (T.square m) X)).trans ((iterPre S.loop m).map_comp _ _)))

/-- The natural comparison `Φ : tel_m Ωᵐ(Σ^∞|X_m|) → tel_m Ωᵐ shᵐ X = Ω^∞ sh^∞ X`.
See more: Schwede, Symmetric spectra, §5, unnumbered, prose preceding (5.58) through Proposition 5.59.
Catalogue: ht-con-comparison-map-from-the-unstabilized-telescope-to-infinity-s. -/
def comparison : (Functor.ofSequence T.sourceStep).flip ⋙ T.tel ⟶
    (Functor.ofSequence T.targetStep).flip ⋙ T.tel :=
  Functor.whiskerRight ((flipFunctor ℕ C C).map T.sequenceMap) T.tel

end TelescopeSetting

end SymmetricSpectrum
