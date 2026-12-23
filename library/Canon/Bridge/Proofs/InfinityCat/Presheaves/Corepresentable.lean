import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Adjunction
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Restriction
import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Proofs.AdjunctionUnit

/-!
# Evaluation at a vertex has a left adjoint

For a vertex `x` of a quasicategory `X` along which the diagrams `Δ[0] ⟶ E` have colimits, the
evaluation `Fun(X, E) ⟶ E` at `x` has a left adjoint: it sends an object `e` to the pointwise left
extension of `e` from `x`, and the component of the unit is a universal arrow.  For `E` the spaces
and `e` the point this says that the representable functor at `x` corepresents evaluation, the
Yoneda lemma.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2 and Proposition 4.3.3.7.

## Main results

* `InfinityCat.exists_universalArrow_evalAt`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase)
open InfinityCat.KanExtensions (HasColimitsAlong IsExtendedAt sourceRestriction
  exists_section exists_counit exists_adjunction_of_section cylinderHom_postcomp_eq_id
  cylinderHom_whiskerRight_eq_id)

universe u

noncomputable section

namespace InfinityCat

variable {X E : SSet.{u}}

/-- The inclusion of constant maps on the point is a section of evaluation. -/
theorem curry_snd_evalAt_point :
    curry (snd (Δ[0] : SSet.{u}) E) ≫ SSet.evalAt E (SSet.stdSimplex.obj₀Equiv.symm 0) = 𝟙 E := by
  rw [SSet.evalAt, CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id,
    show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (curry (snd (Δ[0] : SSet.{u}) E)) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 E) ≫
        Δ[0] ◁ curry (snd (Δ[0] : SSet.{u}) E) by simp,
    Category.assoc, ← uncurry_eq, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- Evaluation at the point is a section of the inclusion of constant maps. -/
theorem evalAt_point_curry_snd :
    SSet.evalAt E (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ curry (snd (Δ[0] : SSet.{u}) E) = 𝟙 _ := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
    SSet.evalAt, ← Category.assoc, uncurry_id_eq_ev]
  refine (congrArg (· ≫ (ihom.ev (Δ[0] : SSet.{u})).app E) ?_).trans (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- Restriction along a vertex, read at the point, is evaluation at the vertex. -/
theorem pre_const_evalAt (x : X _⦋0⦌) :
    (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app E ≫
      SSet.evalAt E (SSet.stdSimplex.obj₀Equiv.symm 0) = SSet.evalAt E x := by
  rw [SSet.evalAt, SSet.evalAt, CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const,
    Category.comp_id]
  rw [show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      ((pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app E) =
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      Δ[0] ◁ (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app E by simp,
    Category.assoc, ← uncurry_eq, uncurry_pre, ← Category.assoc]
  congr 1

/-- The transformation of functors induced by `h`, at a functor and a vertex, is the image of the
component of `h`. -/
theorem component_precompTransformation_evalAt {W S Y Z : SSet.{u}} (h : W ⊗ S ⟶ Y)
    (v : ((ihom Y).obj Z) _⦋0⦌) (w : W _⦋0⦌) :
    lift (SSet.const v) (𝟙 S) ≫ precompTransformation Z h ≫ SSet.evalAt Z w =
      lift (SSet.const w) (𝟙 S) ≫ h ≫ SSet.homOfVertex v := by
  have hv : SSet.homOfVertex v = lift (𝟙 Y) (SSet.const v) ≫ (ihom.ev Y).app Z := by
    rw [SSet.homOfVertex, uncurry_eq, CartesianMonoidalCategory.lift_whiskerLeft_assoc,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let g : W ⊗ ((ihom Y).obj Z ⊗ S) ⟶ Z := shuffle W _ S ≫ (h ▷ _) ≫ (ihom.ev Y).app Z
  have hg : precompTransformation Z h = curry g := rfl
  have e : curry g ≫ SSet.evalAt Z w = lift (SSet.const w) (𝟙 _) ≫ g := by
    rw [SSet.evalAt, CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id,
      show lift (SSet.const w) (curry g) = lift (SSet.const w) (𝟙 _) ≫ W ◁ curry g by simp,
      Category.assoc, ← uncurry_eq, uncurry_curry]
  rw [hg, e, hv]
  simp only [g]
  simp only [← Category.assoc]
  congr 1

variable [SSet.Quasicategory X] [SSet.Quasicategory E]

/-- The pointwise left extension of `e` from the vertex `x` corepresents evaluation at `x`: its
unit is a universal arrow. -/
theorem exists_universalArrow_evalAt (x : X _⦋0⦌)
    (hcol : ∀ F : Δ[0] ⟶ E, HasColimitsAlong (SSet.const x) F) (e : E _⦋0⦌) :
    ∃ G : mapCollage (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶ E,
      inclSource _ ≫ G = SSet.const e ∧
      (∀ d, IsExtendedAt (IsSource _) G ((inclBase _).app _ d)) ∧
      ∃ η : SSet.Edge e ((SSet.evalAt E x).app _ (SSet.diagramVertex (inclBase _ ≫ G))),
        η.edge = SSet.yonedaEquiv
          (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
            inclSource _ ▷ Δ[1] ≫ toBase _ ≫ G) ∧
          IsUniversalArrow (SSet.evalAt E x) η := by
  let f : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  have : SSet.Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  have := SSet.mapCollage.quasicategory f
  let val : (ihom (Δ[0] : SSet.{u})).obj E ⟶ E := SSet.evalAt E (SSet.stdSimplex.obj₀Equiv.symm 0)
  let k : E ⟶ (ihom (Δ[0] : SSet.{u})).obj E := curry (snd _ E)
  obtain ⟨L, hL, hext⟩ := exists_section f hcol
  obtain ⟨ε, ε₀, ε₁, hερ, hLε⟩ := exists_counit f hcol hL hext
  let ρ := sourceRestriction f E ≫ val
  have hkρ : (k ≫ L) ≫ ρ = 𝟙 E := by
    simp only [ρ, Category.assoc, reassoc_of% hL]
    exact curry_snd_evalAt_point
  have hr : (pre (proj f)).app E ≫ (pre (inclBase f)).app E = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, SSet.mapCollage.inclBase_proj, pre_id]
    rfl
  have ε₀' : SSet.ι₀ ≫ ε = ρ ≫ k ≫ L := by
    rw [ε₀]
    simp only [ρ, Category.assoc]
    rw [reassoc_of% (evalAt_point_curry_snd (E := E))]
  obtain ⟨adj, hadj⟩ := exists_adjunction_of_section
    (A := ⟨E, inferInstance⟩) (B := ⟨(ihom X).obj E, inferInstance⟩) ρ (k ≫ L)
    ((pre (inclBase f)).app E) ((pre (proj f)).app E) ε (precompTransformation E (toBase f))
    hkρ hr ε₀' ε₁
    (by rw [KanExtensions.ι₀_precompTransformation, SSet.mapCollage.ι₀_toBase, pre_id]; rfl)
    (by rw [KanExtensions.ι₁_precompTransformation, SSet.mapCollage.ι₁_toBase, pre_map]; rfl)
    (by rw [reassoc_of% ε₀']; rw [show k ≫ L ≫ ρ = 𝟙 E from
      (Category.assoc _ _ _).symm.trans hkρ, Category.comp_id])
    (by rw [reassoc_of% ε₁])
    (by rw [SSet.ι₀_comp_assoc, ε₀', ← Category.assoc, hkρ, Category.id_comp])
    (by rw [SSet.ι₁_comp_assoc, ε₁, Category.comp_id])
    ((KanExtensions.cylinderHom_congr (Category.assoc _ _ _).symm).trans
      (cylinderHom_postcomp_eq_id val hερ rfl
        (by rw [Category.assoc, reassoc_of% ε₀, reassoc_of% hL])
        (by rw [Category.assoc, reassoc_of% ε₁])))
    ((KanExtensions.cylinderHom_congr (by rw [comp_whiskerRight, Category.assoc])).trans
      (cylinderHom_whiskerRight_eq_id k hLε rfl
        (by rw [SSet.ι₀_comp_assoc, SSet.ι₀_comp_assoc, ε₀, reassoc_of% hL])
        (by rw [SSet.ι₁_comp_assoc, SSet.ι₁_comp_assoc, ε₁, Category.comp_id])))
    (by rw [precompTransformation_comp, SSet.mapCollage.inclBase_toBase,
      precompTransformation_fst_comp])
    (by rw [whiskerRight_precompTransformation, SSet.mapCollage.toBase_proj,
      precompTransformation_fst_comp])
    (ObjectProperty.homMk ((k ≫ L) ≫ (pre (inclBase f)).app E))
    (ObjectProperty.homMk (SSet.evalAt E x)) rfl
    (by
      show SSet.evalAt E x = _
      show SSet.evalAt E x = (pre (proj f)).app E ≫ (pre (inclSource f)).app E ≫ val
      rw [← NatTrans.comp_app_assoc, ← pre_map, SSet.mapCollage.inclSource_proj]
      exact (pre_const_evalAt x).symm)
  obtain ⟨-, -, hu⟩ := adj.isUnitTransformation_unit
  obtain ⟨η, hη, hu⟩ := hu e
  have hk : SSet.homOfVertex (k.app _ e) = SSet.const e := by
    rw [homOfVertex_curry_app, KanExtensions.fibreIncl, CartesianMonoidalCategory.lift_snd]
  refine ⟨SSet.homOfVertex ((k ≫ L).app _ e), ?_, fun d ↦ ?_, ?_⟩
  · rw [← SSet.homOfVertex_pre_app_vertex, ← hk]
    exact congrArg SSet.homOfVertex (congrArg (fun m : E ⟶ _ ↦ m.app _ e)
      ((Category.assoc k L (sourceRestriction f E)).trans
        ((congrArg (k ≫ ·) hL).trans (Category.comp_id k))))
  · have h := hext d (k.app _ e)
    rwa [← homOfVertex_curry_app, curry_uncurry] at h
  · have hF : ((k ≫ L) ≫ (pre (inclBase f)).app E).app _ e =
        SSet.diagramVertex (inclBase f ≫ SSet.homOfVertex ((k ≫ L).app _ e)) := by
      rw [← SSet.pre_app_diagramVertex, SSet.diagramVertex_homOfVertex_eq]
      rfl
    have hedge : η.edge = SSet.yonedaEquiv
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          inclSource f ▷ Δ[1] ≫ toBase f ≫ SSet.homOfVertex ((k ≫ L).app _ e)) := by
      rw [hη, hadj, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
      simp only [ρ]
      rw [reassoc_of% precompTransformation_comp (Z := E) (inclSource f) (toBase f)]
      rw [component_precompTransformation_evalAt]
      simp only [Category.assoc]
    have key : ∀ {a b : ((ihom X).obj E) _⦋0⦌}, a = b → ∀ (φ : SSet.Edge e ((SSet.evalAt E x).app _ a))
        {t : E _⦋1⦌}, φ.edge = t → IsUniversalArrow (SSet.evalAt E x) φ →
          ∃ ψ : SSet.Edge e ((SSet.evalAt E x).app _ b),
            ψ.edge = t ∧ IsUniversalArrow (SSet.evalAt E x) ψ := by
      rintro a _ rfl φ t h₁ h₂
      exact ⟨φ, h₁, h₂⟩
    exact key hF η hedge hu

end InfinityCat
