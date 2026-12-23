import Canon.AlgebraicGeometry.IndScheme.FormalCompletion
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.ResidueField

universe u

open CategoryTheory Limits Opposite LaurentPolynomial

namespace AlgebraicGeometry

namespace AffineScheme

/-- The identity of a prestack is a closed embedding. -/
theorem isClosedEmbedding_id (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : IsClosedEmbedding (𝟙 X) := by
  refine And.intro (fun a g => ⟨a, 𝟙 a, g, by simpa using IsPullback.of_id_snd⟩)
    (fun a b g fst snd h => ?_)
  have : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
  have : IsIso snd := Yoneda.fullyFaithful.isIso_of_isIso_map snd
  show IsClosedImmersion (forgetToScheme.map snd)
  infer_instance

/-- Characterisation: a scheme `Z` is its own completion along any `Y → Z` reaching every point of
`Z` over reduced affines (e.g. `Z_red → Z`): the thickening `Z` of `Y` is counted. -/
theorem completionAlong_eq_top {Z Y : Scheme.{u}}
    (y : Scheme.affinePoints.obj Y ⟶ Scheme.affinePoints.obj Z)
    (hy : ∀ T : AffineScheme.{u}, IsReduced T.obj → Function.Surjective (y.app (op T))) :
    completionAlong y = ⊤ := by
  ext S z
  refine iff_of_true ?_ (by simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ])
  refine Set.mem_ofPred.mpr ⟨Z, 𝟙 _, isClosedEmbedding_id _, fun T hT => ?_, z, rfl⟩
  rw [Set.range_eq_univ.mpr (hy T hT)]
  exact Set.eq_univ_of_forall fun a => ⟨a, rfl⟩

/-- Degenerate: the completion along the empty scheme has no points over a nonempty affine `S`. -/
theorem completionAlong_of_isEmpty {Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} {Y : Scheme.{u}} [IsEmpty Y]
    (y : Scheme.affinePoints.obj Y ⟶ Z) (S : AffineScheme.{u}) (s : S.obj) :
    (completionAlong y).obj (op S) = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨Y', y', -, hred, w, -⟩
  let K := S.obj.residueField s
  let T : AffineScheme.{u} := AffineScheme.of (AlgebraicGeometry.Spec K)
  have hT : IsReduced T.obj := show IsReduced (AlgebraicGeometry.Spec K) from inferInstance
  let w₀ : S.obj ⟶ Y' := w
  let t : AlgebraicGeometry.Spec K ⟶ Y' := S.obj.fromSpecResidueField s ≫ w₀
  have hmem : y'.app (op T) t ∈ Set.range (y.app (op T)) := by
    rw [← hred T hT]
    exact Set.mem_range_self _
  obtain ⟨v, -⟩ := hmem
  let v₀ : AlgebraicGeometry.Spec K ⟶ Y := v
  exact isEmptyElim (v₀ (show AlgebraicGeometry.Spec K from IsLocalRing.closedPoint K))

/-- Agreement: a reduced scheme `W` is its own reduced part. -/
theorem reducedPart_eq_top (W : Scheme.{u}) [IsReduced W] :
    reducedPart (Scheme.affinePoints.obj W) = ⊤ := by
  ext S x
  refine iff_of_true ?_ (by simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ])
  exact Set.mem_ofPred.mpr ⟨W, inferInstance, 𝟙 _, isClosedEmbedding_id _, x, rfl⟩

/-- Non-instance: over a one-point affine scheme `S`, a point `x : S → Y` of `Y_red` kills every
nilpotent function on `Y` (so `𝟙 : Spec R → Spec R` is not in `(Spec R)_red` for `R` = `ℤ/4`). -/
theorem appTop_eq_zero_of_mem_reducedPart {Y : Scheme.{u}} {S : AffineScheme.{u}}
    [Subsingleton S.obj] (p : S.obj) (x : S.obj ⟶ Y)
    (hx : x ∈ (reducedPart (Scheme.affinePoints.obj Y)).obj (op S)) (a : Γ(Y, ⊤))
    (ha : IsNilpotent a) : x.appTop a = 0 := by
  obtain ⟨W, hW, w, -, v, rfl⟩ := hx
  let v₀ : S.obj ⟶ W := v
  obtain ⟨_, ⟨V, hV, rfl⟩, hpV, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (show v₀ p ∈ ((⊤ : W.Opens) : Set W) from trivial) (⊤ : W.Opens).2
  have H : Set.range v₀ ⊆ Set.range (Scheme.Opens.ι V) := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q p, Scheme.Opens.range_ι]
    exact hpV
  have : IsAffine V := hV
  let v' : S.obj ⟶ (V : Scheme) := IsOpenImmersion.lift (Scheme.Opens.ι V) v₀ H
  have hnat := NatTrans.naturality_apply w (AffineScheme.ofHom v').op (Scheme.Opens.ι V)
  have hv : (Scheme.affinePoints.obj W).map (AffineScheme.ofHom v').op (Scheme.Opens.ι V) = v :=
    IsOpenImmersion.lift_fac (Scheme.Opens.ι V) v₀ H
  have key := (congrArg (fun t => w.app (op S) t) hv.symm).trans hnat
  rw [key]
  let g : (V : Scheme) ⟶ Y := w.app (op (AffineScheme.of V)) (Scheme.Opens.ι V)
  have : _root_.IsReduced Γ((V : Scheme), ⊤) := inferInstance
  have h0 : g.appTop a = 0 := IsReduced.eq_zero _ (ha.map g.appTop.hom)
  change v'.appTop (g.appTop a) = 0
  rw [h0, map_zero]

/-- Agreement: a reduced scheme that is an ind-scheme is a reduced ind-scheme. -/
theorem isReducedIndScheme_of_isReduced (W : Scheme.{u}) [IsReduced W]
    (h : IsIndScheme (Scheme.affinePoints.obj W)) :
    IsReducedIndScheme (Scheme.affinePoints.obj W) :=
  ⟨h, reducedPart_eq_top W⟩

/-- Non-instance: a one-point affine scheme `Y` whose prestack is a reduced ind-scheme has reduced
global functions, so `Spec (ℤ ⧸ 4)` is not a reduced ind-scheme. -/
theorem isReduced_of_isReducedIndScheme {Y : Scheme.{u}} [IsAffine Y] [Subsingleton Y] (p : Y)
    (h : IsReducedIndScheme (Scheme.affinePoints.obj Y)) : _root_.IsReduced Γ(Y, ⊤) := by
  refine ⟨fun a ha => ?_⟩
  have hx : (𝟙 Y : (AffineScheme.of Y).obj ⟶ Y) ∈
      (reducedPart (Scheme.affinePoints.obj Y)).obj (op (AffineScheme.of Y)) := by
    rw [h.2]; trivial
  have : Subsingleton (AffineScheme.of Y).obj := inferInstanceAs (Subsingleton Y)
  exact appTop_eq_zero_of_mem_reducedPart (S := AffineScheme.of Y) p (𝟙 Y) hx a ha

end AffineScheme

namespace Scheme.IdealSheafData

/-- Degenerate: along `D = ∅` (`I = ⊤`) the ring of regular functions on `Ŝ` is zero, so
`Ŝ0 = ∅`: the only thickening of `∅` is `∅`. -/
theorem subsingleton_regularFunctions_top (S : Scheme.{u}) :
    Subsingleton (regularFunctions (⊤ : S.IdealSheafData)) := by
  refine ⟨fun x y => Concrete.limit_ext _ x y fun J => ?_⟩
  have hJ : J.unop.unop.1.support = ⊥ := J.unop.unop.2.trans support_top
  have : IsEmpty J.unop.unop.1.subscheme := ⟨fun q => by
    have hq : J.unop.unop.1.subschemeι q ∈ Set.range J.unop.unop.1.subschemeι :=
      Set.mem_range_self q
    rw [range_subschemeι, hJ] at hq
    simp at hq⟩
  exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton Γ(J.unop.unop.1.subscheme, ⊤))) _ _

/-- Characterisation: if `D_red = S_red` (`I` has full support) then `S` itself is a thickening of
`D` and `Γ(Ŝ, O) → Γ(S, O)` is an isomorphism: `Ŝ0 = Spec Γ(S)`, not `Spec Γ(D)`. -/
theorem isIso_regularFunctionsπ_bot {S : Scheme.{u}} (I : S.IdealSheafData) (hI : I.support = ⊤) :
    IsIso (I.regularFunctionsπ (op ⟨⊥, support_bot.trans hI.symm⟩)) := by
  have h0 : IsInitial (⟨⊥, support_bot.trans hI.symm⟩ : I.Thickening) :=
    IsInitial.ofUniqueHom (fun J => homOfLE (show (⊥ : S.IdealSheafData) ≤ J.1 from bot_le))
      (fun _ _ => Subsingleton.elim _ _)
  exact isIso_π_of_isInitial h0.op.op _

/-- Characterisation: if `D_red = S_red` (`I` has full support) then `S` itself is a thickening of
`D`, terminal in the diagram, and `π : Ŝ → S` is an isomorphism: `Ŝ` is not `D` itself. -/
theorem isIso_formalCompletionι_of_support_eq_top {S : Scheme.{u}} (I : S.IdealSheafData)
    (hI : I.support = ⊤) : IsIso I.formalCompletionι := by
  let j : I.Thickening := ⟨⊥, support_bot.trans hI.symm⟩
  have h0 : IsInitial j :=
    IsInitial.ofUniqueHom (fun J => homOfLE (show (⊥ : S.IdealSheafData) ≤ J.1 from bot_le))
      (fun _ _ => Subsingleton.elim _ _)
  have := isIso_ι_of_isTerminal h0.op ((thickeningDiagram I ⋙ Over.forget S) ⋙ affinePoints)
  have hfac : colimit.ι ((thickeningDiagram I ⋙ Over.forget S) ⋙ affinePoints) (op j) ≫
      I.formalCompletionι = affinePoints.map (⊥ : S.IdealSheafData).subschemeι :=
    colimit.ι_desc _ _
  have : IsIso (colimit.ι ((thickeningDiagram I ⋙ Over.forget S) ⋙ affinePoints) (op j) ≫
      I.formalCompletionι) := by rw [hfac]; exact Functor.map_isIso _ _
  exact IsIso.of_isIso_comp_left (colimit.ι _ (op j)) _

/-- Degenerate: along `D = ∅` (`I = ⊤`) the formal completion `Ŝ` has no points over a nonempty
affine scheme `T`: every thickening of `∅` is `∅`. -/
theorem isEmpty_formalCompletion_top_obj (S : Scheme.{u}) (T : AffineScheme.{u}) (t : T.obj) :
    IsEmpty ((formalCompletion (⊤ : S.IdealSheafData)).obj (op T)) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨J, y, -⟩ := Types.jointly_surjective' ((colimitObjIsoColimitCompEvaluation
    ((thickeningDiagram (⊤ : S.IdealSheafData) ⋙ Over.forget S) ⋙ affinePoints) (op T)).hom x)
  have hJ : J.unop.1.support = ⊥ := J.unop.2.trans support_top
  have : IsEmpty J.unop.1.subscheme := ⟨fun q => by
    have hq : J.unop.1.subschemeι q ∈ Set.range J.unop.1.subschemeι := Set.mem_range_self q
    rw [range_subschemeι, hJ] at hq
    simp at hq⟩
  let y₀ : T.obj ⟶ J.unop.1.subscheme := y
  exact isEmptyElim (y₀ t)

end Scheme.IdealSheafData

/-- Characterisation: every infinitesimal neighbourhood `Spec (A ⧸ I^n) → X` of `Z` factors through
`X̂_Z → X`. -/
theorem exists_fac_adicCompletionSpecι {A : Type u} [CommRing A] (I : Ideal A) (n : ℕ) :
    ∃ g : Spec (CommRingCat.of (A ⧸ I ^ n)) ⟶ adicCompletionSpec I,
      g ≫ adicCompletionSpecι I = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))) := by
  refine ⟨Spec.map (CommRingCat.ofHom (AdicCompletion.evalₐ I n).toRingHom), ?_⟩
  rw [adicCompletionSpecι, ← Spec.map_comp]
  congr 1

/-- Degenerate: along `Z = ∅` (`I = ⊤`) the formal completion `X̂_Z` is empty. -/
theorem isEmpty_adicCompletionSpec_top (A : Type u) [CommRing A] :
    IsEmpty (adicCompletionSpec (⊤ : Ideal A)) := by
  have : Subsingleton (AdicCompletion (⊤ : Ideal A) A) := ⟨fun x y =>
    AdicCompletion.ext_evalₐ fun n => by
      have : Subsingleton (A ⧸ (⊤ : Ideal A) ^ n) :=
        Ideal.Quotient.subsingleton_iff.mpr (by rw [Ideal.top_pow])
      exact Subsingleton.elim _ _⟩
  exact inferInstanceAs (IsEmpty (PrimeSpectrum (AdicCompletion (⊤ : Ideal A) A)))

/-- Degenerate: along `Z = ∅` (`I = ⊤`), `ℏ⁻¹` is a function on `N_X Z` (`N_X ∅ = X × 𝔾ₘ`). -/
theorem T_neg_one_mem_deformationToNormalConeAlgebra_top (A : Type u) [CommRing A] :
    (T (-1) : A[T;T⁻¹]) ∈ (⊤ : Ideal A).deformationToNormalConeAlgebra := by
  have h : C (1 : A) * T (-1) ∈ (⊤ : Ideal A).deformationToNormalConeAlgebra :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (by simp)))
  simpa using h

/-- Non-instance: along `Z = X` (`I = ⊥`) and `A ≠ 0`, `ℏ⁻¹` is not a function on `N_X Z`
(`N_X X = X × 𝔸¹`). -/
theorem T_neg_one_notMem_deformationToNormalConeAlgebra_bot (A : Type u) [CommRing A]
    [Nontrivial A] :
    (T (-1) : A[T;T⁻¹]) ∉ (⊥ : Ideal A).deformationToNormalConeAlgebra := by
  intro h
  have hle : (⊥ : Ideal A).deformationToNormalConeAlgebra ≤
      (Polynomial.toLaurentAlg (R := A)).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨f, hf, rfl⟩)
    · exact (AlgHom.mem_range _).mpr ⟨Polynomial.X, by simp⟩
    · rw [(Submodule.mem_bot A).mp hf]
      exact (AlgHom.mem_range _).mpr ⟨0, by simp⟩
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).mp (hle h)
  have h2 : (Polynomial.toLaurent p).coeff (-1) = 0 := by
    rw [coeff_toLaurent]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨n, hn⟩
      have : (n : ℤ) = -1 := hn
      omega)
  rw [← Polynomial.toLaurentAlg_apply, hp] at h2
  simp at h2

/-- Degenerate: along `Z = X` (`I = ⊥`) the map `N_X Z → X × 𝔸¹` is an isomorphism
(`N_X X = X × 𝔸¹` over `𝔸¹`): `A[ℏ] → A[ℏ, ⊥ℏ⁻¹]`, `ℏ ↦ ℏ`, is bijective. -/
theorem isIso_deformationToNormalConeι_bot (A : Type u) [CommRing A] :
    IsIso (deformationToNormalConeι (⊥ : Ideal A)) := by
  let φ := Polynomial.aeval (R := A) (⟨T 1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :
    (⊥ : Ideal A).deformationToNormalConeAlgebra)
  have hφ : (Subalgebra.val _).comp φ = Polynomial.toLaurentAlg :=
    Polynomial.algHom_ext (by simp [φ])
  have hv : ∀ p, (φ p : A[T;T⁻¹]) = Polynomial.toLaurent p := fun p => by
    rw [← Polynomial.toLaurentAlg_apply, ← hφ]; rfl
  have hle : (⊥ : Ideal A).deformationToNormalConeAlgebra ≤
      (Polynomial.toLaurentAlg (R := A)).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨f, hf, rfl⟩)
    · exact (AlgHom.mem_range _).mpr ⟨Polynomial.X, by simp⟩
    · rw [(Submodule.mem_bot A).mp hf]
      exact (AlgHom.mem_range _).mpr ⟨0, by simp⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun p q h => Polynomial.toLaurent_injective ?_, fun x => ?_⟩
    · rw [← hv, ← hv, h]
    · obtain ⟨p, hp⟩ := (AlgHom.mem_range _).mp (hle x.2)
      exact ⟨p, Subtype.ext ((hv p).trans ((Polynomial.toLaurentAlg_apply p).symm.trans hp))⟩
  have : IsIso (CommRingCat.ofHom φ.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  show IsIso (Spec.map (CommRingCat.ofHom φ.toRingHom))
  infer_instance

end AlgebraicGeometry
