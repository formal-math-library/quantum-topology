import Canon.Lemmas.DerivedGeometry.Laft.ElementwiseColimits
import Canon.Lemmas.DerivedGeometry.Laft.FormsDiagram
import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.InfinityCat.Filtered.StartInvariance
import Canon.Lemmas.InfinityCat.LocalAlongHomotopy
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.SSet.FilteredNerveHomotopy

/-!
# Filtered colimits of split extensions

A Postnikov local prestack that takes filtered colimits of ordinary algebras to colimits, and
over the legs of whose split squares every point over the end extends, takes a filtered colimit
`T ⊕ N[m]` of split extensions to a colimit for every `m`: over the square of `T ⊕ N[m]` with
end `T ⊕ N[m + 1]` the points over the apex are the fibre products of those over the legs.

## Main results

* `DerivedGeometry.exists_homotopy_const_largeNerve`: cocones on finite diagrams in a filtered nerve.
* `DerivedGeometry.isWeakEquivalence_start_shifts`: the induction.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat SSet

noncomputable section

namespace DerivedGeometry

attribute [local instance] uliftCategory

/-- Finite diagrams in the nerve of a filtered category of any size have cocones. -/
theorem exists_homotopy_const_largeNerve {J : Type (u + 1)} [Category.{u} J] [IsFiltered J]
    (A : SSet.{u + 1}) [A.Finite] (s : A ⟶ nerve J) :
    ∃ (v : (nerve J) _⦋0⦌) (H : A ⊗ Δ[1] ⟶ nerve J), ι₀ ≫ H = s ∧ ι₁ ≫ H = SSet.const v := by
  let up : nerve J ⟶ nerve (ULiftHom.{u + 1} J) :=
    { app := fun d => ↾fun x => ((x : ComposableArrows J d.unop.len) ⋙ ULiftHom.up :)
      naturality := fun _ _ _ => rfl }
  let down : nerve (ULiftHom.{u + 1} J) ⟶ nerve J :=
    { app := fun d => ↾fun x =>
        ((x : ComposableArrows (ULiftHom.{u + 1} J) d.unop.len) ⋙ ULiftHom.down :)
      naturality := fun _ _ _ => rfl }
  have := IsFiltered.of_equivalence (ULiftHom.equiv (C := J) : J ≌ ULiftHom.{u + 1} J)
  obtain ⟨v, H, h₀, h₁⟩ := SSet.exists_homotopy_const_nerve_of_isFiltered A (s ≫ up)
  refine ⟨down.app _ v, H ≫ down, ?_, ?_⟩
  · rw [reassoc_of% h₀]
    rfl
  · rw [reassoc_of% h₁, SSet.const_comp]

variable {k : Type u} [CommRing k]

namespace AlgebraModule

/-- The trivial extensions in degree zero are the split extensions in degree zero. -/
def extensionsToShifts :
    extensions ⋙ degreeZeroAlgebras k ⟶ shifts ((0 : ℕ) : ℤ) where
  app X := ObjectProperty.homMk
    { toAlgHom := AlgHom.id k (TrivSqZeroExt X.algebra X.module)
      map_mem := fun {i x} hx => by
        by_cases hi : i = 0
        · subst hi
          exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
        · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi hx]
          exact zero_mem _
      map_d := fun _ => rfl }
  naturality _ _ _ := hom_ext_apply fun _ => rfl

/-- The corners of the squares to the algebras. -/
def conesToAlgebras (m : ℤ) (l : WithInitial WalkingCospan) :
    (cones m).flip.obj l ⟶ algebras ⋙ degreeZeroAlgebras k where
  app X := cornerAugment k X.algebra X.module m l
  naturality _ _ f := splitConeNat_cornerAugment f.algebraMap f.moduleMap f.moduleMap_smul m l

/-- The bases of the squares to the next split extensions. -/
def conesToShifts (m : ℤ) :
    (cones m).flip.obj (WithInitial.of WalkingCospan.one) ⟶ shifts (k := k) (m + 1) where
  app X := splitBaseMap k X.algebra X.module m
  naturality _ _ f := splitBaseNat_splitBaseMap f.algebraMap f.moduleMap f.moduleMap_smul m

/-- The corners are connective. -/
theorem cones_connective (m : ℕ) (l : WithInitial WalkingCospan) (X : AlgebraModule.{u} k) :
    ∀ i < 0, (((cones (m : ℤ)).flip.obj l).obj X).obj.deg i = ⊥ := by
  have h := squareZeroShift_connective k X.algebra X.module (Int.natCast_nonneg m)
  have quot : ∀ {A : CommDGAlgCat.{u} k} {I : TwoSidedIdeal A.obj.carrier},
      (∀ i < 0, A.obj.deg i = ⊥) → ∀ (hI : DGQuotient.IsDGIdeal A.obj I), ∀ i < 0,
        (DGQuotient.commQuotient hI).obj.deg i = ⊥ := fun hA hI i hi =>
    (Submodule.eq_bot_iff _).2 fun q hq => by
      obtain ⟨x, hx, rfl⟩ := DGQuotient.exists_commQuotientMap_eq hq
      rw [eq_zero_of_connective hA hi hx, map_zero]
  match l with
  | WithInitial.star => exact h
  | WithInitial.of WalkingCospan.left => exact SquareZeroIdeals.cover_connective _ h
  | WithInitial.of WalkingCospan.right => exact quot h _
  | WithInitial.of WalkingCospan.one => exact quot (SquareZeroIdeals.cover_connective _ h) _

end AlgebraModule

variable [Algebra ℚ k] {Y : Prestack k} {J : Type (u + 1)} [Category.{u} J] [IsFiltered J]
  {F : J ⥤ AlgebraModule.{u} k} {c : Cocone F}

/-- **Filtered colimits of split extensions.** -/
theorem isWeakEquivalence_start_shifts (hY : IsPostnikovLocal Y.obj)
    (hc : AlgebraModule.IsElementwiseColimit c)
    (hCl : ∀ {G : J ⥤ CommAlgCat.{u} k} (d : Cocone G), IsColimit d →
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
        (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone d ≫
          animatedAlgebras.ofAlgebraFunctor k)) ι₀))
    (hsl : ∀ (m : ℕ) (X : AlgebraModule.{u} k) (y : Y.points _⦋0⦌)
      (p : (leftLeg : SSet.{u + 1}) _⦋0⦌),
      p.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one) →
      Y.proj.app _ y = (nerveMap (shapeIncl.{u} WalkingCospan) ≫
        strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X)).app _ p.1 →
      ∃ τ : (leftLeg : SSet.{u + 1}) ⟶ Y.points,
        τ ≫ Y.proj = leftLeg.ι ≫ nerveMap (shapeIncl.{u} WalkingCospan) ≫
          strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X) ∧ τ.app _ p = y)
    (hsr : ∀ (m : ℕ) (X : AlgebraModule.{u} k) (y : Y.points _⦋0⦌)
      (p : (rightLeg : SSet.{u + 1}) _⦋0⦌),
      p.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one) →
      Y.proj.app _ y = (nerveMap (shapeIncl.{u} WalkingCospan) ≫
        strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X)).app _ p.1 →
      ∃ τ : (rightLeg : SSet.{u + 1}) ⟶ Y.points,
        τ ≫ Y.proj = rightLeg.ι ≫ nerveMap (shapeIncl.{u} WalkingCospan) ≫
          strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X) ∧ τ.app _ p = y)
    (m : ℕ) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone c ≫
        formsDiagram (AlgebraModule.shifts (m : ℤ)))) ι₀) := by
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations Y.obj.hom := Y.property
  have start : ∀ {g g' : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k}, g = g' →
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
        (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ g)) ι₀) →
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
        (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ g')) ι₀) := fun e h => e ▸ h
  -- maps to the diagrams of algebras
  have hdeg : ∀ (P : AlgebraModule.{u} k ⥤ CommAlgCat.{u} k), Nonempty (IsColimit (P.mapCocone c)) →
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
        (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone c ≫
          formsDiagram (P ⋙ degreeZeroAlgebras k))) ι₀) := fun P ⟨hP⟩ => by
    have h := start (by rw [← nerveCocone_comp_nerveMap, Category.assoc]) (hCl _ hP)
    refine (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := Y.obj) hW ?_ _).2 h
    rw [← nerveMap_formsDiagram]
    exact (areNaturallyEquivalent_formsDiagram_degreeZeroAlgebras k).comp_left (nerveMap P)
  have hzero : ∀ X : AlgebraModule.{u} k, ∀ i < 0,
      ((AlgebraModule.algebras ⋙ degreeZeroAlgebras k).obj X).obj.deg i = ⊥ :=
    fun X i hi => (Submodule.eq_bot_iff _).2 fun a ha =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := X.algebra) hi.ne ha
  induction m with
  | zero =>
    refine (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := Y.obj) hW ?_ _).1
      (hdeg _ hc.nonempty_isColimit_extensions)
    exact areNaturallyEquivalent_formsDiagram
      (fun X i hi => (Submodule.eq_bot_iff _).2 fun a ha =>
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k)
          (A := TrivSqZeroExt X.algebra X.module) hi.ne ha)
      (fun X => squareZeroShift_connective k X.algebra X.module le_rfl)
      AlgebraModule.extensionsToShifts fun X =>
        isHomologyBijective_of_surjective _ Function.surjective_id fun a ha _ =>
          ⟨0, map_zero _, (map_zero _).trans ha.symm⟩
  | succ n ih =>
    let C := AlgebraModule.cones (k := k) (n : ℤ)
    let D := nerveMap (shapeIncl.{u} WalkingCospan)
    let ψ := formsFamilyDiagram C
    let t : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) _⦋0⦌ :=
      ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
    have hmono : Mono D :=
      mono_coneInclusion (splitSquareZero k c.pt.algebra c.pt.module (n : ℤ)).squareCone
    have hloc : ∀ b, LeftLocalization.Restricts (diagramAt ψ D b) Y.obj := fun b => by
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective b
      have key : ∀ φ, strictDiagram (C.obj X) = φ →
          LeftLocalization.Restricts (Over.homMk D rfl : Over.mk (D ≫ φ) ⟶ Over.mk φ) Y.obj := by
        rintro _ rfl
        exact (isLocalAlong_iff_restricts _ hW).1
          ((hY.split X.algebra X.module n).of_areNaturallyEquivalent D hW
            (areNaturallyEquivalent_resolvedDiagram (C.obj X) fun l =>
              AlgebraModule.cones_connective n l X))
      exact key _ (formsFamilyDiagram_at C X).symm
    have hvertex : ∀ j : WalkingCospan,
        lift (SSet.const (D.app _ (cospanVertex j))) (𝟙 _) ≫ ψ =
          formsDiagram (C.flip.obj (WithInitial.of j)) := fun j => by
      rw [← formsFamilyDiagram_section]
      exact congrArg (fun v => lift (SSet.const v) (𝟙 _) ≫ ψ) (ComposableArrows.ext₀ rfl)
    have hcorner : ∀ j : WalkingCospan,
        (∀ X : AlgebraModule.{u} k,
          IsHomologyBijective (cornerAugment k X.algebra X.module (n : ℤ) (WithInitial.of j))) →
        HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
          (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone c ≫
            lift (SSet.const (D.app _ (cospanVertex j))) (𝟙 _) ≫ ψ)) ι₀) := fun j hj => by
      refine start (congrArg (nerveCocone c ≫ ·) (hvertex j)).symm ?_
      exact (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := Y.obj) hW
        (areNaturallyEquivalent_formsDiagram (fun X => AlgebraModule.cones_connective n _ X) hzero
          (AlgebraModule.conesToAlgebras _ _) hj) _).2
        (hdeg _ hc.nonempty_isColimit_algebras)
    have hat : ∀ (X : AlgebraModule.{u} k)
        (q : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) _⦋0⦌),
        ψ.app (op ⦋0⦌) (q, nerveEquiv.symm X) = (strictDiagram (C.obj X)).app (op ⦋0⦌) q :=
      fun X q => by
      refine Eq.trans ?_ (congrArg (fun f => f.app (op ⦋0⦌) q) (formsFamilyDiagram_at C X))
      show _ = ψ.app (op ⦋0⦌) (q, (SSet.const (nerveEquiv.symm X) :
        nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) ⟶ nerve (AlgebraModule.{u} k)).app _ q)
      exact congrArg (fun v : (nerve (AlgebraModule.{u} k)) _⦋0⦌ => ψ.app (op ⦋0⦌) (q, v))
        (InfinityCat.const_app_vertex (K := nerve (AlgebraModule.{u} k))
          (X := nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) (nerveEquiv.symm X) q).symm
    have hapex : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
        (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone c ≫
          lift (SSet.const t) (𝟙 _) ≫ ψ)) ι₀) := by
      exact start (congrArg (nerveCocone c ≫ ·) (formsFamilyDiagram_section C _)).symm ih
    have hend := Eventual.isWeakEquivalence_start_end (W := Y.obj) (ψ := ψ) (h := nerveCocone c)
      (D := D) (t := t) hW (leftAnodyne_const_asSmall WithInitial.starInitial) hloc
      (ι₁_nerveCocone c) exists_homotopy_const_largeNerve
      (fun b y p hp hy => by
        obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective b
        rw [formsFamilyDiagram_at]
        exact hsl n X y p hp (hy.trans (hat X (D.app _ p.1))))
      (fun b y p hp hy => by
        obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective b
        rw [formsFamilyDiagram_at]
        exact hsr n X y p hp (hy.trans (hat X (D.app _ p.1))))
      hapex
      (hcorner _
        fun X => (isHomologyBijective_cornerAugment k _ _ _).1)
      (hcorner _
        fun X => (isHomologyBijective_cornerAugment k _ _ _).2)
    replace hend := start (congrArg (nerveCocone c ≫ ·) (hvertex _)) hend
    refine (Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := Y.obj) hW ?_ _).1
      hend
    exact areNaturallyEquivalent_formsDiagram (fun X => AlgebraModule.cones_connective n _ X)
      (fun X => squareZeroShift_connective k X.algebra X.module (Int.natCast_nonneg _))
      (AlgebraModule.conesToShifts (n : ℤ) :
        C.flip.obj (WithInitial.of WalkingCospan.one) ⟶
          AlgebraModule.shifts (((n + 1 : ℕ)) : ℤ))
      fun X => isHomologyBijective_of_surjective _ (splitBaseMap_bijective k _ _ _).2
        fun a ha _ => ⟨0, map_zero _, by
          rw [(splitBaseMap_bijective k _ _ _).1 (ha.trans (map_zero _).symm), map_zero]; rfl⟩

end DerivedGeometry

end
