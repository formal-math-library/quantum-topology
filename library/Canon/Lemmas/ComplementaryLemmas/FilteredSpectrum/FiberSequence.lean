import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Canon.Lemmas.ComplementaryLemmas.FilteredSpectrum.FiberTheory
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The long exact sequence of a homotopy fibre on true homotopy groups

For a homotopy setting `S` on a category `C` and a map `f : X ⟶ Y`, the sequence
`π_k F(f) → π_k X → π_k Y → π_{k-1} F(f) → π_{k-1} X` of true homotopy groups is exact.
-/

universe w v u

open CategoryTheory SymmetricSpectrum

namespace ComplementaryLemmas.Tower

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

/-- True homotopy groups send stable equivalences to isomorphisms. -/
theorem isIso_trueHomotopy_map (k : ℤ) {A B : C} (f : A ⟶ B) (hf : S.stableEquivalence f) :
    IsIso ((S.trueHomotopy k).map f) :=
  S.isIso_naive k _ (S.stableEquivalence_Q f hf) (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _)

/-- On an Ω-spectrum the naive homotopy groups are the true homotopy groups. -/
theorem isIso_comparison_app (k : ℤ) {A : C} (hA : S.IsOmegaSpectrum A) :
    IsIso ((S.comparison k).app A) :=
  S.isIso_naive k _ (S.stableEquivalence_η _) hA (S.isOmegaSpectrum_Q _)

/-- The loop homomorphism on true homotopy groups extends the one on naive groups. -/
theorem comparison_comp_trueLoop (k : ℤ) (A : C) :
    (S.comparison (1 + k)).app A ≫ (S.trueLoop k).app A =
      (S.naiveLoop k).inv.app A ≫ (S.comparison k).app (S.loop.obj A) := by
  have h : IsIso ((S.loop ⋙ S.trueHomotopy k).map (S.η.app A)) :=
    isIso_trueHomotopy_map S k _ (S.stableEquivalence_loop _ (S.stableEquivalence_η A))
  change (S.naive (1 + k)).map (S.η.app A) ≫
    ((S.naiveLoop k).inv.app (S.Q.obj A) ≫ (S.comparison k).app (S.loop.obj (S.Q.obj A))) ≫
      inv ((S.loop ⋙ S.trueHomotopy k).map (S.η.app A)) = _
  have h₁ := (S.naiveLoop k).inv.naturality (S.η.app A)
  have h₂ := (S.comparison k).naturality (S.loop.map (S.η.app A))
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h₁ h₂
  rw [← Category.assoc, IsIso.comp_inv_eq, reassoc_of% h₁, Category.assoc]
  exact congrArg _ h₂

/-- The connecting homomorphism of a homotopy fibre is natural in the map. -/
theorem fiberConnecting_naturality (k : ℤ) {a b : Arrow C} (φ : a ⟶ b) :
    S.fiberConnecting k a.hom ≫ (S.trueHomotopy k).map (S.fiber.map φ) =
      (S.trueHomotopy (1 + k)).map φ.right ≫ S.fiberConnecting k b.hom := by
  have h₁ := S.fiberIncl.naturality φ
  have h₂ := (S.trueLoop k).naturality φ.right
  dsimp only [Functor.comp_map] at h₁ h₂
  simp only [HomotopySetting.fiberConnecting, Category.assoc]
  rw [reassoc_of% h₂]
  congr 1
  erw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ h₁.symm

/-- The sequence `π_{1+k} F(f) → π_{1+k} X → π_{1+k} Y → π_k F(f) → π_k X` of true homotopy groups
of a homotopy fibre. -/
noncomputable abbrev fiberSequence (k : ℤ) (a : Arrow C) : ComposableArrows AddCommGrpCat.{w} 4 :=
  ComposableArrows.mk₄ ((S.trueHomotopy (1 + k)).map (S.fiberProj.app a))
    ((S.trueHomotopy (1 + k)).map a.hom) (S.fiberConnecting k a.hom)
    ((S.trueHomotopy k).map (S.fiberProj.app a))

/-- For a map of Ω-spectra the sequence of true homotopy groups of the homotopy fibre is exact,
because it is isomorphic to the sequence of naive homotopy groups. -/
theorem fiberSequence_exact_of_isOmegaSpectrum (k : ℤ) (a : Arrow C)
    (h₁ : S.IsOmegaSpectrum a.left) (h₂ : S.IsOmegaSpectrum a.right) :
    (fiberSequence S k a).Exact := by
  let c (n : ℤ) (A : C) (hA : S.IsOmegaSpectrum A) :
      (S.naive n).obj A ≅ (S.trueHomotopy n).obj A :=
    @asIso _ _ _ _ ((S.comparison n).app A) (isIso_comparison_app S n hA)
  have h₀ := S.isOmegaSpectrum_fiber h₁ h₂
  refine ComposableArrows.exact_of_iso (ComposableArrows.isoMk₄ (c (1 + k) _ h₀) (c (1 + k) _ h₁)
    (c (1 + k) _ h₂) (c k _ h₀) (c k _ h₁) ?_ ?_ ?_ ?_) (S.exact_naive_fiber k a.hom)
  · exact (S.comparison (1 + k)).naturality (S.fiberProj.app a)
  · exact (S.comparison (1 + k)).naturality a.hom
  · change ((S.naiveLoop k).inv.app a.right ≫ (S.naive k).map (S.fiberIncl.app a)) ≫
      (S.comparison k).app (S.fiber.obj a) = (S.comparison (1 + k)).app a.right ≫
        (S.trueLoop k).app a.right ≫ (S.trueHomotopy k).map (S.fiberIncl.app a)
    rw [reassoc_of% (comparison_comp_trueLoop S k a.right), Category.assoc]
    exact congrArg _ ((S.comparison k).naturality (S.fiberIncl.app a))
  · exact (S.comparison k).naturality (S.fiberProj.app a)

/-- The long exact sequence of a homotopy fibre on true homotopy groups. -/
theorem fiberSequence_exact (k : ℤ) (a : Arrow C) : (fiberSequence S k a).Exact := by
  let φ : a ⟶ S.Q.mapArrow.obj a :=
    Arrow.homMk (S.η.app a.left) (S.η.app a.right) (S.η.naturality a.hom).symm
  let c (n : ℤ) {A B : C} (g : A ⟶ B) (hg : S.stableEquivalence g) :
      (S.trueHomotopy n).obj A ≅ (S.trueHomotopy n).obj B :=
    @asIso _ _ _ _ ((S.trueHomotopy n).map g) (isIso_trueHomotopy_map S n g hg)
  have h₁ := S.stableEquivalence_η a.left
  have h₂ := S.stableEquivalence_η a.right
  have h₀ := S.stableEquivalence_fiber_map φ h₁ h₂
  have p := S.fiberProj.naturality φ
  refine ComposableArrows.exact_of_iso (ComposableArrows.isoMk₄ (c (1 + k) _ h₀) (c (1 + k) _ h₁)
    (c (1 + k) _ h₂) (c k _ h₀) (c k _ h₁) ?_ ?_ ?_ ?_).symm
      (fiberSequence_exact_of_isOmegaSpectrum S k (S.Q.mapArrow.obj a)
        (S.isOmegaSpectrum_Q a.left) (S.isOmegaSpectrum_Q a.right))
  · exact ((S.trueHomotopy (1 + k)).map_comp _ _).symm.trans
      ((congrArg _ p.symm).trans ((S.trueHomotopy (1 + k)).map_comp _ _))
  · exact ((S.trueHomotopy (1 + k)).map_comp _ _).symm.trans
      ((congrArg _ (S.η.naturality a.hom)).trans ((S.trueHomotopy (1 + k)).map_comp _ _))
  · exact fiberConnecting_naturality S k φ
  · exact ((S.trueHomotopy k).map_comp _ _).symm.trans
      ((congrArg _ p.symm).trans ((S.trueHomotopy k).map_comp _ _))

/-- The connecting homomorphism `π_k Y → π_{k'} F(f)` of the homotopy fibre of `f : X ⟶ Y`, for
`k = 1 + k'`. -/
noncomputable def fiberBoundary (k k' : ℤ) (h : 1 + k' = k) (a : Arrow C) :
    (S.trueHomotopy k).obj a.right ⟶ (S.trueHomotopy k').obj (S.fiber.obj a) :=
  eqToHom (congrArg (fun n => (S.trueHomotopy n).obj a.right) h.symm) ≫ S.fiberConnecting k' a.hom

/-- In degree `1 + k` the connecting homomorphism is the one of the homotopy setting. -/
theorem fiberBoundary_rfl (k : ℤ) (a : Arrow C) :
    fiberBoundary S (1 + k) k rfl a = S.fiberConnecting k a.hom :=
  Category.id_comp _

/-- The connecting homomorphism of a homotopy fibre is natural, in every degree. -/
theorem fiberBoundary_naturality (k k' : ℤ) (h : 1 + k' = k) {a b : Arrow C} (φ : a ⟶ b) :
    fiberBoundary S k k' h a ≫ (S.trueHomotopy k').map (S.fiber.map φ) =
      (S.trueHomotopy k).map φ.right ≫ fiberBoundary S k k' h b := by
  subst h
  rw [fiberBoundary_rfl, fiberBoundary_rfl]
  exact fiberConnecting_naturality S k' φ

/-- Exactness of `π_k F(f) → π_k X → π_k Y`. -/
theorem exact_fiberProj (k : ℤ) (a : Arrow C) :
    Function.Exact ((S.trueHomotopy k).map (S.fiberProj.app a)) ((S.trueHomotopy k).map a.hom) := by
  obtain ⟨k, rfl⟩ : ∃ k' : ℤ, k = 1 + k' := ⟨k - 1, by omega⟩
  exact (ShortComplex.ab_exact_iff_function_exact _).1 ((fiberSequence_exact S k a).exact 0)

/-- Exactness of `π_k X → π_k Y → π_{k-1} F(f)`. -/
theorem exact_fiberBoundary (k k' : ℤ) (h : 1 + k' = k) (a : Arrow C) :
    Function.Exact ((S.trueHomotopy k).map a.hom) (fiberBoundary S k k' h a) := by
  subst h
  rw [fiberBoundary_rfl]
  exact (ShortComplex.ab_exact_iff_function_exact _).1 ((fiberSequence_exact S k' a).exact 1)

/-- Exactness of `π_k Y → π_{k-1} F(f) → π_{k-1} X`. -/
theorem exact_fiberBoundary_fiberProj (k k' : ℤ) (h : 1 + k' = k) (a : Arrow C) :
    Function.Exact (fiberBoundary S k k' h a) ((S.trueHomotopy k').map (S.fiberProj.app a)) := by
  subst h
  rw [fiberBoundary_rfl]
  exact (ShortComplex.ab_exact_iff_function_exact _).1 ((fiberSequence_exact S k' a).exact 2)

/-- The true homotopy groups of a homotopy setting, with its homotopy fibres. -/
noncomputable def settingFibers : FiberTheory.{w} C where
  group := S.trueHomotopy
  fiber := S.fiber
  proj := S.fiberProj
  boundary k k' h :=
    { app := fiberBoundary S k k' h
      naturality _ _ φ := (fiberBoundary_naturality S k k' h φ).symm }
  exact_proj := exact_fiberProj S
  exact_boundary := exact_fiberBoundary S
  exact_boundary_proj := exact_fiberBoundary_fiberProj S

end ComplementaryLemmas.Tower
