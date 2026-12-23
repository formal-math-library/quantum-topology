import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedExactSquare
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExactLeftAdjoint
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Adjunctions of derived functors computed on acyclic resolutions

Let `F ⊣ G` be an adjunction of abelian categories and `τ : L ⟶ F` a transformation from a
functor of complexes `L` that descends to derived categories. For a complex `I` the map `τ` and
evaluation give `L (G I) ⟶ I`. If the complexes in degrees `≤ b` have a functorial resolution on
which `τ` is a quasi-isomorphism and whose image under `F` respects quasi-isomorphisms, this map
identifies the maps `K ⟶ G I` with the maps `L K ⟶ I` in the derived categories, for `I`
K-injective and `K` in degrees `≤ b`.

## Main results

* `CategoryTheory.Adjunction.bijective_map_comp_derivedEval`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits

namespace DerivedCategory

/-- Morphisms to a K-injective complex agreeing in the derived category are homotopic. -/
theorem nonempty_homotopy_of_Q_map_eq_of_isKInjective {D : Type u'} [Category.{v'} D] [Abelian D]
    [HasDerivedCategory.{w'} D] {K I : CochainComplex D ℤ} [I.IsKInjective] {φ ψ : K ⟶ I}
    (h : Q.map φ = Q.map ψ) : Nonempty (Homotopy φ ψ) := by
  rw [← sub_eq_zero, ← Functor.map_sub, Q_map_eq_zero_iff_of_isKInjective, Functor.map_sub,
    sub_eq_zero] at h
  exact ⟨HomotopyCategory.homotopyOfEq _ _ h⟩

end DerivedCategory

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)

/-- Adjuncts of morphisms of complexes are natural in the source. -/
lemma map_comp_transposeComplexHom {K K' : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (σ : K' ⟶ K) (φ : K ⟶ (G.mapHomologicalComplex _).obj L) :
    (F.mapHomologicalComplex _).map σ ≫ transposeComplexHom adj φ =
      transposeComplexHom adj (σ ≫ φ) := by
  ext n : 1
  exact (adj.homEquiv_naturality_left_symm _ _).symm

/-- Adjuncts of morphisms of complexes are natural in the target. -/
lemma transposeComplexHom_comp {K : CochainComplex C ℤ} {L L' : CochainComplex D ℤ}
    (φ : K ⟶ (G.mapHomologicalComplex _).obj L) (g : L ⟶ L') :
    transposeComplexHom adj φ ≫ g =
      transposeComplexHom adj (φ ≫ (G.mapHomologicalComplex _).map g) := by
  ext n : 1
  exact (adj.homEquiv_naturality_right_symm _ _).symm

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

variable
  {L : CochainComplex C ℤ ⥤ CochainComplex D ℤ} (τ : L ⟶ F.mapHomologicalComplex _)
  {LD : DerivedCategory C ⥤ DerivedCategory D}
  (e : DerivedCategory.Q ⋙ LD ≅ L ⋙ DerivedCategory.Q)

/-- The evaluation `L (G I) ⟶ I` in the derived category. -/
def derivedEval (I : CochainComplex D ℤ) :
    LD.obj (DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj I)) ⟶
      DerivedCategory.Q.obj I :=
  e.hom.app _ ≫ DerivedCategory.Q.map (τ.app _ ≫ transposeComplexHom adj (𝟙 _))

/-- Following a map into `G I` by the evaluation gives the adjunct. -/
lemma map_Q_map_derivedEval {P : CochainComplex C ℤ} {I : CochainComplex D ℤ}
    (φ : P ⟶ (G.mapHomologicalComplex _).obj I) :
    LD.map (DerivedCategory.Q.map φ) ≫ derivedEval adj τ e I =
      e.hom.app P ≫ DerivedCategory.Q.map (τ.app P) ≫
        DerivedCategory.Q.map (transposeComplexHom adj φ) := by
  have h := e.hom.naturality φ
  dsimp at h
  rw [derivedEval, reassoc_of% h, ← Functor.map_comp, ← Functor.map_comp, τ.naturality_assoc φ,
    map_comp_transposeComplexHom, Category.comp_id]

/-- The evaluation is natural. -/
lemma derivedEval_naturality {I J : CochainComplex D ℤ} (g : I ⟶ J) :
    LD.map (DerivedCategory.Q.map ((G.mapHomologicalComplex _).map g)) ≫ derivedEval adj τ e J =
      derivedEval adj τ e I ≫ DerivedCategory.Q.map g := by
  rw [map_Q_map_derivedEval, derivedEval, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    Category.assoc, transposeComplexHom_comp, Category.id_comp]

/-- The evaluation as a natural transformation on the homotopy category. -/
def homotopyEval : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⋙ LD ⟶
    DerivedCategory.Qh :=
  Quotient.natTransLift _
    { app := fun I => LD.map ((DerivedCategory.quotientCompQhIso C).hom.app _) ≫
        derivedEval adj τ e I ≫ (DerivedCategory.quotientCompQhIso D).inv.app I
      naturality := fun I J g => by
        have h := (DerivedCategory.quotientCompQhIso C).hom.naturality
          ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g)
        have h' := (DerivedCategory.quotientCompQhIso D).inv.naturality g
        dsimp at h h'
        change LD.map (DerivedCategory.Qh.map ((HomotopyCategory.quotient C _).map
              ((G.mapHomologicalComplex _).map g))) ≫
            LD.map ((DerivedCategory.quotientCompQhIso C).hom.app
              ((G.mapHomologicalComplex _).obj J)) ≫
            derivedEval adj τ e J ≫ (DerivedCategory.quotientCompQhIso D).inv.app J =
          (LD.map ((DerivedCategory.quotientCompQhIso C).hom.app
              ((G.mapHomologicalComplex _).obj I)) ≫
            derivedEval adj τ e I ≫ (DerivedCategory.quotientCompQhIso D).inv.app I) ≫
            DerivedCategory.Qh.map ((HomotopyCategory.quotient D _).map g)
        rw [← LD.map_comp_assoc, h, LD.map_comp_assoc,
          reassoc_of% (derivedEval_naturality adj τ e g), h', Category.assoc, Category.assoc] }

variable {P : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (ε : P ⟶ 𝟭 _) {b : ℤ}
  (hε : ∀ (K : CochainComplex C ℤ) [K.IsStrictlyLE b], QuasiIso (ε.app K))
  (hP : ∀ {K K' : CochainComplex C ℤ} (s : K ⟶ K') [QuasiIso s],
    QuasiIso ((F.mapHomologicalComplex _).map (P.map s)))
  {K : CochainComplex C ℤ} [K.IsStrictlyLE b] {I : CochainComplex D ℤ} [I.IsKInjective]
include hε hP

include adj in
/-- A map to `G I` in the derived category comes from a map out of the resolution. -/
theorem exists_resolution_hom
    (g : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj I)) :
    ∃ φ, DerivedCategory.Q.map (ε.app K) ≫ g = DerivedCategory.Q.map φ := by
  obtain ⟨K', hK', s, hs, h, rfl⟩ := DerivedCategory.right_fac_of_isStrictlyLE g b
  have hs' : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hs
  have := hP s
  have := hε K
  have := hε K'
  have hn : DerivedCategory.Q.map (P.map s) ≫ DerivedCategory.Q.map (ε.app K) =
      DerivedCategory.Q.map (ε.app K') ≫ DerivedCategory.Q.map s := by
    rw [← Functor.map_comp, ← Functor.map_comp, ε.naturality, Functor.id_map]
  have : IsIso (DerivedCategory.Q.map (P.map s)) := IsIso.of_isIso_fac_right hn
  obtain ⟨ψ, hψ⟩ := DerivedCategory.Q_map_surjective_of_isKInjective _ _
    (inv (DerivedCategory.Q.map ((F.mapHomologicalComplex _).map (P.map s))) ≫
      DerivedCategory.Q.map (transposeComplexHom adj (ε.app K' ≫ h)))
  obtain ⟨H⟩ := DerivedCategory.nonempty_homotopy_of_Q_map_eq_of_isKInjective
    (φ := (F.mapHomologicalComplex _).map (P.map s) ≫ ψ)
    (ψ := transposeComplexHom adj (ε.app K' ≫ h)) (by
      rw [Functor.map_comp]
      exact (IsIso.eq_inv_comp _).1 hψ)
  have e' := DerivedCategory.Q_map_eq_of_homotopy C (((Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun n =>
    (adj.homEquiv_naturality_left ((P.map s).f n) (ψ.f n)).symm)).trans
      ((untransposeHomotopy adj H).trans (Homotopy.ofEq (untranspose_transpose adj _)))) :
    Homotopy (P.map s ≫ untransposeComplexHom adj ψ) (ε.app K' ≫ h))
  refine ⟨untransposeComplexHom adj ψ, ?_⟩
  rw [← cancel_epi (DerivedCategory.Q.map (P.map s)), ← Functor.map_comp _ (P.map s) _, e',
    Functor.map_comp, reassoc_of% hn, IsIso.hom_inv_id_assoc]

/-- **Adjunction on acyclically resolved complexes**: for `I` K-injective and `K` in degrees
`≤ b`, composing with the evaluation identifies the maps `K ⟶ G I` with the maps `L K ⟶ I`. -/
theorem bijective_map_comp_derivedEval (hτ : QuasiIso (τ.app (P.obj K))) :
    Function.Bijective
      (fun g : DerivedCategory.Q.obj K ⟶
          DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj I) =>
        LD.map g ≫ derivedEval adj τ e I) := by
  have := hε K
  have key : ∀ φ : P.obj K ⟶ (G.mapHomologicalComplex _).obj I,
      LD.map (inv (DerivedCategory.Q.map (ε.app K)) ≫ DerivedCategory.Q.map φ) ≫
          derivedEval adj τ e I =
        (LD.map (inv (DerivedCategory.Q.map (ε.app K))) ≫ e.hom.app (P.obj K) ≫
            DerivedCategory.Q.map (τ.app (P.obj K))) ≫
          DerivedCategory.Q.map (transposeComplexHom adj φ) := fun φ => by
    rw [Functor.map_comp, Category.assoc, map_Q_map_derivedEval, Category.assoc, Category.assoc]
  constructor
  · intro g g' h
    obtain ⟨φ, hφ⟩ := exists_resolution_hom adj ε hε hP g
    obtain ⟨φ', hφ'⟩ := exists_resolution_hom adj ε hε hP g'
    rw [← IsIso.eq_inv_comp] at hφ hφ'
    subst hφ hφ'
    have h' := (key φ).symm.trans (h.trans (key φ'))
    rw [cancel_epi] at h'
    obtain ⟨H⟩ := DerivedCategory.nonempty_homotopy_of_Q_map_eq_of_isKInjective h'
    exact congrArg (inv (DerivedCategory.Q.map (ε.app K)) ≫ ·) (DerivedCategory.Q_map_eq_of_homotopy C
      ((Homotopy.ofEq (untranspose_transpose adj φ).symm).trans
        ((untransposeHomotopy adj H).trans (Homotopy.ofEq (untranspose_transpose adj φ')))))
  · intro t
    obtain ⟨ψ, hψ⟩ := DerivedCategory.Q_map_surjective_of_isKInjective _ _
      (inv (LD.map (inv (DerivedCategory.Q.map (ε.app K))) ≫ e.hom.app (P.obj K) ≫
        DerivedCategory.Q.map (τ.app (P.obj K))) ≫ t)
    refine ⟨inv (DerivedCategory.Q.map (ε.app K)) ≫
      DerivedCategory.Q.map (untransposeComplexHom adj ψ), (key _).trans ?_⟩
    rw [transpose_untranspose]
    exact (IsIso.eq_inv_comp _).1 hψ

variable [(DerivedCategory.Qh (C := D)).IsLeftAdjoint]

omit [I.IsKInjective] in
/-- The adjunction on the derived category of the target, the right adjoint being computed on
K-injective complexes. -/
theorem bijective_map_comp_homotopyEval
    (h : ∀ J : CochainComplex D ℤ, ∃ (I : CochainComplex D ℤ) (i : J ⟶ I),
      I.IsKInjective ∧ QuasiIso i)
    (hτ : QuasiIso (τ.app (P.obj K))) (N : DerivedCategory D) :
    Function.Bijective (fun g : DerivedCategory.Q.obj K ⟶ DerivedCategory.Qh.obj
        ((G.mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((DerivedCategory.Qh (C := D)).rightAdjoint.obj N)) =>
      LD.map g ≫ (homotopyEval adj τ e).app ((DerivedCategory.Qh (C := D)).rightAdjoint.obj N) ≫
        (Adjunction.ofIsLeftAdjoint (DerivedCategory.Qh (C := D))).counit.app N) := by
  let adjQ := Adjunction.ofIsLeftAdjoint (DerivedCategory.Qh (C := D))
  obtain ⟨I, hI, ⟨i⟩⟩ := DerivedCategory.exists_isKInjective_iso_rightAdjoint h N
  have := DerivedCategory.isIso_counit_rightAdjoint_Qh h
  have : IsIso (adjQ.counit.app N) := inferInstance
  let eT := DerivedCategory.Qh.mapIso ((G.mapHomotopyCategory (ComplexShape.up ℤ)).mapIso i.symm) ≪≫
    (DerivedCategory.quotientCompQhIso C).app ((G.mapHomologicalComplex _).obj I)
  let eN : DerivedCategory.Q.obj I ≅ N :=
    ((DerivedCategory.quotientCompQhIso D).app I).symm ≪≫ DerivedCategory.Qh.mapIso i ≪≫
      asIso (adjQ.counit.app N)
  have hN : (homotopyEval adj τ e).app ((DerivedCategory.Qh (C := D)).rightAdjoint.obj N) ≫
      adjQ.counit.app N = LD.map eT.hom ≫ derivedEval adj τ e I ≫ eN.hom := by
    have hnat := (homotopyEval adj τ e).naturality i.inv
    have hI' : (homotopyEval adj τ e).app ((DerivedCategory.Qh (C := D)).rightAdjoint.obj N) =
        LD.map (DerivedCategory.Qh.map ((G.mapHomotopyCategory (ComplexShape.up ℤ)).map i.inv)) ≫
          (homotopyEval adj τ e).app ((HomotopyCategory.quotient D _).obj I) ≫
            DerivedCategory.Qh.map i.hom := by
      refine Eq.trans ?_ ((congrArg (· ≫ DerivedCategory.Qh.map i.hom) hnat).symm.trans
        (Category.assoc _ _ _))
      rw [Category.assoc, ← Functor.map_comp, i.inv_hom_id]
      simp
    have hq : (homotopyEval adj τ e).app ((HomotopyCategory.quotient D _).obj I) =
        LD.map ((DerivedCategory.quotientCompQhIso C).hom.app _) ≫
          derivedEval adj τ e I ≫ (DerivedCategory.quotientCompQhIso D).inv.app I := rfl
    rw [hI', hq]
    refine Eq.trans ?_ (congrArg (· ≫ derivedEval adj τ e I ≫ eN.hom) (LD.map_comp
      (DerivedCategory.Qh.map ((G.mapHomotopyCategory (ComplexShape.up ℤ)).map i.inv))
      ((DerivedCategory.quotientCompQhIso C).hom.app
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))).symm
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc]
    rfl
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp (eN.homToEquiv.bijective.comp
    ((bijective_map_comp_derivedEval adj τ e ε hε hP hτ).comp eT.homToEquiv.bijective))
  refine Eq.trans ?_ (congrArg (LD.map g ≫ ·) hN).symm
  change (LD.map (g ≫ eT.hom) ≫ derivedEval adj τ e I) ≫ eN.hom =
    LD.map g ≫ LD.map eT.hom ≫ derivedEval adj τ e I ≫ eN.hom
  rw [LD.map_comp, Category.assoc, Category.assoc]

end CategoryTheory.Adjunction
