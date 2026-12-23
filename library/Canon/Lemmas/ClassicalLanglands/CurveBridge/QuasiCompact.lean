import Canon.Lemmas.ClassicalLanglands.Curve.Square.Diagonal
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.CurveField.Approximation
import Canon.Lemmas.RingTheory.KaehlerTrdeg

/-!
# Separated smooth curves are quasi-compact

A connected separated scheme that is smooth of relative dimension one over an algebraically closed
field is quasi-compact: a function has finitely many poles among the places of the function field,
so that all but finitely many closed points lie in a given affine open set.

## Main results

* `ClassicalLanglands.CurveBridge.quasiCompact_of_isSeparated`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace AlgebraicSet

namespace ClassicalLanglands.CurveBridge

section Separated

variable {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]

/-- If the functions on an affine open set `V` of an integral separated scheme `X` are regular at a
point `x`, the spectrum of the local ring of `x` maps to `X` through `V`. -/
theorem map_comp_fromSpec_eq {V : X.Opens} [Nonempty V] (hV : IsAffineOpen V) (x : X)
    (φ : Γ(X, V) ⟶ X.presheaf.stalk x)
    (hφ : φ ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) =
      X.germToFunctionField V) :
    Spec.map φ ≫ hV.fromSpec = X.fromSpecStalk x := by
  have : IsDominant (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1
        (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)).le.trans bot_le)⟩
  refine ext_of_isDominant
    (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))) ?_
  rw [← Category.assoc, ← Spec.map_comp, hφ, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact hV.fromSpecStalk_eq_fromSpecStalk _

omit [X.IsSeparated] in
/-- A homomorphism to the function field whose values are regular at a point `x` factors through the
local ring of `x`. -/
theorem exists_comp_stalkSpecializes_eq {R : CommRingCat.{u}} {x : X} (θ : R ⟶ X.functionField)
    (h : θ.hom.range ≤ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ φ : R ⟶ X.presheaf.stalk x,
      φ ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) = θ := by
  let e := RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun _ _ e => IsFractionRing.injective (X.presheaf.stalk x) X.functionField
      (congrArg Subtype.val e), RingHom.rangeRestrict_surjective _⟩
  refine ⟨CommRingCat.ofHom (e.symm.toRingHom.comp (θ.hom.codRestrict _ fun a => h ⟨a, rfl⟩)), ?_⟩
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- An affine open set of an integral separated scheme contains each point at which all functions on
it are regular. -/
theorem mem_of_range_le {V : X.Opens} [Nonempty V] (hV : IsAffineOpen V) {x : X}
    (h : (X.germToFunctionField V).hom.range ≤
      (algebraMap (X.presheaf.stalk x) X.functionField).range) : x ∈ V := by
  obtain ⟨φ, hφ⟩ := exists_comp_stalkSpecializes_eq _ h
  have hx : x ∈ Set.range hV.fromSpec := ⟨_, (congrArg
    (fun m : Spec (X.presheaf.stalk x) ⟶ X => m (IsLocalRing.closedPoint _))
    (map_comp_fromSpec_eq hV x φ hφ)).trans Scheme.fromSpecStalk_closedPoint⟩
  rwa [hV.range_fromSpec] at hx

/-- Two points of an integral separated scheme with the same local ring in the function field are
equal. -/
theorem eq_of_range_eq {x y : X} (h : (algebraMap (X.presheaf.stalk x) X.functionField).range =
    (algebraMap (X.presheaf.stalk y) X.functionField).range) : x = y := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hy, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have : Nonempty V := ⟨⟨y, hy⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_comp_stalkSpecializes_eq
    (X.presheaf.stalkSpecializes (genericPoint_specializes y)) h.ge
  obtain ⟨ψ', hψ'⟩ := exists_comp_stalkSpecializes_eq
    (X.presheaf.stalkSpecializes (genericPoint_specializes x)) h.le
  have hmono (z : X) : Mono (X.presheaf.stalkSpecializes (genericPoint_specializes z)) :=
    ConcreteCategory.mono_of_injective _
      (IsFractionRing.injective (X.presheaf.stalk z) X.functionField)
  have : IsIso ψ := ⟨ψ',
    (cancel_mono (X.presheaf.stalkSpecializes (genericPoint_specializes y))).1 (by simp [hψ, hψ']),
    (cancel_mono (X.presheaf.stalkSpecializes (genericPoint_specializes x))).1 (by simp [hψ, hψ'])⟩
  have hgerm : X.presheaf.germ V y hy ≫
      X.presheaf.stalkSpecializes (genericPoint_specializes y) = X.germToFunctionField V :=
    TopCat.Presheaf.germ_stalkSpecializes _ _ _
  have hx := map_comp_fromSpec_eq hV x (X.presheaf.germ V y hy ≫ ψ) (by
    rw [Category.assoc, hψ, hgerm])
  rw [Spec.map_comp, Category.assoc, map_comp_fromSpec_eq hV y _ hgerm] at hx
  exact Scheme.fromSpecStalk_closedPoint.symm.trans ((congrArg
    (fun m : Spec (X.presheaf.stalk x) ⟶ X => m (IsLocalRing.closedPoint _)) hx.symm).trans
      ((congrArg (X.fromSpecStalk y) Spec_closedPoint).trans Scheme.fromSpecStalk_closedPoint))

end Separated

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f]

include f

/-- The function field of an integral smooth curve is finitely generated of transcendence degree
one. -/
theorem isCurveField_of_isIntegral [IsIntegral X] :
    letI := functionFieldAlgebra f
    CurveField.IsCurveField k X.functionField := by
  let _ := functionFieldAlgebra f
  obtain ⟨V, hV, hxV, hsm⟩ := exists_standardSmooth_chart f (genericPoint X)
  let _ := (constants f V).toAlgebra
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have : IsScalarTower k Γ(X, V) X.functionField :=
    .of_algebraMap_eq fun c => (germToFunctionField_constants f V c).symm
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := Γ(X, V))
  have : Algebra.EssFiniteType k X.functionField :=
    have : Algebra.EssFiniteType Γ(X, V) X.functionField :=
      .of_isLocalization _ (nonZeroDivisors Γ(X, V))
    .comp k Γ(X, V) X.functionField
  have hrank : Module.finrank Γ(X, V) Ω[Γ(X, V)⁄k] = 1 := Module.finrank_eq_of_rank_eq
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) 1)
  refine { trdeg_eq_one := ?_ }
  simpa using Algebra.trdeg_eq_of_kaehlerBasis k
    ((Module.finBasisOfFinrankEq _ _ hrank).ofIsLocalizedModule X.functionField
      (nonZeroDivisors Γ(X, V)) (KaehlerDifferential.map k k Γ(X, V) X.functionField))

/-- A point of an integral smooth curve is the generic point or is closed. -/
theorem eq_genericPoint_or_isClosed_of_isIntegral [IsIntegral X] (x : X) :
    x = genericPoint X ∨ IsClosed ({x} : Set X) := by
  obtain ⟨V, hV, hx, -⟩ := exists_standardSmooth_chart f x
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : IsAffine V := hV
  have : SmoothOfRelativeDimension 1 (V.ι ≫ f) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (V.ι ≫ f))
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  rcases eq_genericPoint_or_isClosed (V.ι ≫ f) ⟨x, hx⟩ with h | h
  · exact Or.inl ((congrArg V.ι h).trans (genericPoint_eq_of_isOpenImmersion V.ι))
  · refine Or.inr (isClosed_singleton_of_isLocallyClosed_singleton ?_)
    have e : V.ι '' {⟨x, hx⟩} = {x} := Set.image_singleton
    exact e ▸ h.isLocallyClosed.image V.ι.isOpenEmbedding.isInducing
      V.ι.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- **A separated smooth curve is quasi-compact.** -/
theorem quasiCompact_of_isSeparated [IsSeparated f] [ConnectedSpace X] : QuasiCompact f := by
  have := isIntegral_of_connectedSpace f
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have := isCurveField_of_isIntegral f
  let _ := functionFieldAlgebra f
  obtain ⟨V, hV, hxV, hsm⟩ := exists_standardSmooth_chart f (genericPoint X)
  let _ := (constants f V).toAlgebra
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := Γ(X, V))
  -- the points outside `V` are poles of one of the generators of the functions on `V`
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k Γ(X, V)).out
  have hcl (x : X) (hx : x ∉ V) : IsDiscreteValuationRing (X.presheaf.stalk x) :=
    isDiscreteValuationRing_stalk f ((eq_genericPoint_or_isClosed_of_isIntegral f x).resolve_left
      fun h => hx (h ▸ hxV))
  let F (x : ↥(V : Set X)ᶜ) : Place k X.functionField :=
    haveI := hcl x x.2
    Place.ofStalk f x
  have hT : (⋃ g ∈ s, {P : Place k X.functionField | X.germToFunctionField V g ∉ P.ring}).Finite :=
    s.finite_toSet.biUnion fun g _ => CurveField.finite_setOf_notMem _
  have hF (x) : F x ∈ ⋃ g ∈ s, {P : Place k X.functionField |
      X.germToFunctionField V g ∉ P.ring} := by
    by_contra hx
    simp only [Set.mem_iUnion, not_exists] at hx
    refine x.2 (mem_of_range_le hV ?_)
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ Algebra.adjoin k (s : Set Γ(X, V)) := hs ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem g hg => exact not_not.1 (hx g hg)
    | algebraMap c =>
      exact Eq.mpr (congrArg (· ∈ (F x).ring) (germToFunctionField_constants f V c))
        ((F x).algebraMap_mem c)
    | add a b _ _ ha hb => exact map_add (X.germToFunctionField V).hom a b ▸ add_mem ha hb
    | mul a b _ _ ha hb => exact map_mul (X.germToFunctionField V).hom a b ▸ mul_mem ha hb
  have hinj : Function.Injective F := fun x y h => Subtype.ext (eq_of_range_eq
    (congrArg (fun P : Place k X.functionField => P.ring.toSubring) h))
  have : Finite ↥(V : Set X)ᶜ :=
    have := hT.to_subtype
    Finite.of_injective (fun x => (⟨F x, hF x⟩ : ↥(⋃ g ∈ s, {P : Place k X.functionField |
      X.germToFunctionField V g ∉ P.ring}))) fun x y h => hinj (congrArg Subtype.val h)
  have : CompactSpace X := ⟨by
    rw [← Set.union_compl_self (V : Set X)]
    exact hV.isCompact.union (Set.toFinite _).isCompact⟩
  exact quasiCompact_of_compactSpace f

end Curve

end ClassicalLanglands.CurveBridge
