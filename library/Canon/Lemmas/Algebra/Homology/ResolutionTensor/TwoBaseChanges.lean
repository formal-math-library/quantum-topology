/-
Tor of modules extended from smaller rings.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.Diagonal

/-!
# Tor of modules extended from smaller rings

A flat base change reduces the tensor product with an extended module to the smaller ring.  So if
`M` over `R` is, over `R₀`, extended from `M₀` over `P`, and `N` is extended from `N₀` over `R₀`,
the higher Tor of `M` and `N` vanish as soon as those of `N₀` and `M₀` over `P` do, as when `N₀` is
the quotient of a flat module by an element regular also after tensoring with `M₀`.

## Main results

* `CochainComplex.exactAt_tensorRight_extendScalars`
* `CochainComplex.exactAt_tensorRight_swap`
* `CochainComplex.exactAt_tensorRight_of_baseChanges`
* `CochainComplex.exactAt_tensorRight_of_regular`
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace CochainComplex

variable {R₀ R : Type u} [CommRing R₀] [CommRing R]

/-- The projection formula, natural in the first factor. -/
def tensorRightExtendScalarsIso (q : R₀ →+* R) (N : ModuleCat.{u} R₀) :
    tensorRight ((ModuleCat.extendScalars q).obj N) ⋙ ModuleCat.restrictScalars.{u} q ≅
      ModuleCat.restrictScalars.{u} q ⋙ tensorRight N :=
  NatIso.ofComponents (fun X => ModuleCat.tensorExtendScalarsIso q X N) fun {X Y} f => by
    have h := ModuleCat.tensorExtendScalarsIso_hom_natural (φ := q) f (𝟙 N)
    rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
    exact h

/-- **Flat base change.** -/
theorem exactAt_tensorRight_extendScalars {q : R₀ →+* R} (hq : q.Flat) (N : ModuleCat.{u} R₀)
    {M : ModuleCat.{u} R} {F : CochainComplex (ModuleCat.{u} R) ℤ} [F.IsStrictlyLE 0]
    (hF : ∀ p, Module.Flat R (F.X p)) (π : F ⟶ (single _ (ComplexShape.up ℤ) 0).obj M)
    [QuasiIso π] {n : ℤ}
    (h : ∀ (G : CochainComplex (ModuleCat.{u} R₀) ℤ) (_ : G.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat R₀ (G.X p)) (ρ : G ⟶ (single _ (ComplexShape.up ℤ) 0).obj
        ((ModuleCat.restrictScalars q).obj M)), QuasiIso ρ →
          (((tensorRight N).mapHomologicalComplex _).obj G).ExactAt n) :
    (((tensorRight ((ModuleCat.extendScalars q).obj N)).mapHomologicalComplex _).obj F).ExactAt
      n := by
  let r := ModuleCat.restrictScalars.{u} q
  let ρ : (r.mapHomologicalComplex _).obj F ⟶ (single _ (ComplexShape.up ℤ) 0).obj (r.obj M) :=
    (r.mapHomologicalComplex _).map π ≫ (singleMapHomologicalComplex r _ 0).hom.app M
  have : QuasiIso ((r.mapHomologicalComplex (ComplexShape.up ℤ)).map π) :=
    quasiIso_map_of_preservesHomology π r
  have : QuasiIso ρ := quasiIso_comp _ _
  have hle : CochainComplex.IsStrictlyLE ((r.mapHomologicalComplex _).obj F) 0 := by
    rw [isStrictlyLE_iff]
    exact fun i hi => r.map_isZero (F.isZero_of_isStrictlyLE 0 i hi)
  have hflat : ∀ p, Module.Flat R₀ (((r.mapHomologicalComplex _).obj F).X p) := fun p => by
    let := q.toAlgebra
    have : Module.Flat R₀ R := hq
    have := hF p
    let : Module R₀ (F.X p) := Module.compHom _ q
    have : IsScalarTower R₀ R (F.X p) := IsScalarTower.of_compHom _ _ _
    exact Module.Flat.trans R₀ R (F.X p)
  exact (ShortComplex.exact_map_iff_of_faithful _ r).1 ((h _ hle hflat ρ inferInstance).of_iso
    ((NatIso.mapHomologicalComplex (tensorRightExtendScalarsIso q N) _).app F).symm)

variable {A : Type u} [CommRing A] {M N : ModuleCat.{u} A}

/-- **Either factor may be resolved.** -/
theorem exactAt_tensorRight_swap {F : CochainComplex (ModuleCat.{u} A) ℤ} [F.IsStrictlyLE 0]
    (hF : ∀ p, Module.Flat A (F.X p)) (π : F ⟶ (single _ (ComplexShape.up ℤ) 0).obj M)
    [QuasiIso π] {n : ℤ}
    (h : ∀ (G : CochainComplex (ModuleCat.{u} A) ℤ) (_ : G.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat A (G.X p)) (ρ : G ⟶ (single _ (ComplexShape.up ℤ) 0).obj N),
        QuasiIso ρ → (((tensorRight M).mapHomologicalComplex _).obj G).ExactAt n) :
    (((tensorRight N).mapHomologicalComplex _).obj F).ExactAt n := by
  let Q := projectiveResolution N
  let ρ : Q.cochainComplex ⟶ (single _ (ComplexShape.up ℤ) 0).obj N := Q.π'
  have : QuasiIso ρ := inferInstanceAs (QuasiIso Q.π')
  obtain ⟨e⟩ := nonempty_homology_tensorRight_balance hF (flat_cochainComplex Q) π ρ n
  rw [exactAt_iff_isZero_homology]
  exact ((exactAt_iff_isZero_homology _ _).1
    (h _ inferInstance (flat_cochainComplex Q) ρ inferInstance)).of_iso e

/-- **Two base changes** reduce the Tor of two extended modules to the smallest ring. -/
theorem exactAt_tensorRight_of_baseChanges {P : Type u} [CommRing P] {q : R₀ →+* R} (hq : q.Flat)
    {i : P →+* R₀} (hi : i.Flat) {M : ModuleCat.{u} R} {N₀ : ModuleCat.{u} R₀}
    {M₀ : ModuleCat.{u} P}
    (eM : (ModuleCat.restrictScalars q).obj M ≅ (ModuleCat.extendScalars i).obj M₀)
    {F : CochainComplex (ModuleCat.{u} R) ℤ} [F.IsStrictlyLE 0] (hF : ∀ p, Module.Flat R (F.X p))
    (π : F ⟶ (single _ (ComplexShape.up ℤ) 0).obj M) [QuasiIso π] {n : ℤ}
    (h : ∀ (G : CochainComplex (ModuleCat.{u} P) ℤ) (_ : G.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat P (G.X p)) (ρ : G ⟶ (single _ (ComplexShape.up ℤ) 0).obj
        ((ModuleCat.restrictScalars i).obj N₀)), QuasiIso ρ →
          (((tensorRight M₀).mapHomologicalComplex _).obj G).ExactAt n) :
    (((tensorRight ((ModuleCat.extendScalars q).obj N₀)).mapHomologicalComplex _).obj F).ExactAt
      n := by
  refine exactAt_tensorRight_extendScalars hq N₀ hF π fun G hG₀ hG ρ hρ => ?_
  have : QuasiIso (ρ ≫ (single _ (ComplexShape.up ℤ) 0).map eM.hom) := inferInstance
  exact exactAt_tensorRight_swap hG (ρ ≫ (single _ (ComplexShape.up ℤ) 0).map eM.hom)
    fun H _ hH σ _ => exactAt_tensorRight_extendScalars hi M₀ hH σ h

/-- **The quotient of a flat module by a regular element.** -/
theorem exactAt_tensorRight_of_regular {e : A} {T : ModuleCat.{u} A} [Module.Flat A T]
    (g : T ⟶ N) (hg : Function.Surjective g) (hker : ∀ t, g t = 0 ↔ ∃ t', e • t' = t)
    (hregT : IsSMulRegular T e) (hreg : IsSMulRegular ↑((tensorRight M).obj T) e)
    {G : CochainComplex (ModuleCat.{u} A) ℤ} [G.IsStrictlyLE 0]
    (hG : ∀ p, Module.Flat A (G.X p)) (ρ : G ⟶ (single _ (ComplexShape.up ℤ) 0).obj N)
    [QuasiIso ρ] {n : ℤ} (hn : n ≠ 0) :
    (((tensorRight M).mapHomologicalComplex _).obj G).ExactAt n := by
  have hw : (e • 𝟙 T) ≫ g = 0 := by
    ext t
    exact (hker (e • t)).2 ⟨t, rfl⟩
  let S := ShortComplex.mk (e • 𝟙 T) g hw
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact _
    (fun t => (hker t).trans ⟨fun ⟨t', h⟩ => ⟨t', h⟩, fun ⟨t', h⟩ => ⟨t', h⟩⟩)
    (fun x y hxy => hregT hxy) hg
  let Q := projectiveResolution T
  let π : Q.cochainComplex ⟶ (single _ (ComplexShape.up ℤ) 0).obj S.X₁ := Q.π'
  have : QuasiIso π := inferInstanceAs (QuasiIso Q.π')
  have : Module.Flat A S.X₁ := ‹Module.Flat A T›
  have : QuasiIso (((tensorRight M).mapHomologicalComplex (ComplexShape.up ℤ)).map π) :=
    quasiIso_tensorRight_of_flat π (flat_cochainComplex Q) M
  have hq := quasiIso_tensorRight_of_regular (S := S) hS (Iso.refl T) rfl hreg
    (flat_cochainComplex Q) π hG ρ
  have := hq.quasiIsoAt n
  exact (exactAt_iff_of_quasiIsoAt
    (((tensorRight M).mapHomologicalComplex _).map ρ) n).2 (ShortComplex.exact_of_isZero_X₂ _
      ((tensorRight M).map_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 N n hn)))

end CochainComplex

end
