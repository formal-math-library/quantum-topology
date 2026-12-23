/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.DModule.AffineHom
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionSchur
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleHolonomicChart
import Canon.Lemmas.ClassicalLanglands.DModule.SupportRigidity
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSupport

/-!
# Comparing two D-modules supported on an irreducible subset

Let the endomorphisms of the sections of a quasi-coherent D-module `N` be the constants on a basis
of affine opens along a preirreducible set `S`, outside which `N` vanishes on `W`: this is the
situation of the direct image of a simple connection on `S`. Then a module locally isomorphic to
`N` on `W` is isomorphic to it on `W`.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_smul_eq_of_finite_kernel`: on adapted coordinates a
  module with simple kernel finite over the functions has only constant endomorphisms.
* `ClassicalLanglands.exists_constantOperator_smul_eq_of_finite_kernel`: the same for sections.
* `SheafOfModules.nonempty_iso_over_of_constants`: the comparison for sheaves of modules.
* `ClassicalLanglands.nonempty_iso_over_of_constant_end`: the comparison for D-modules.
-/

universe u w

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace DerivedGeometry.CoordinateSystem

variable {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] {r d : ℕ} (c : CoordinateSystem k A (Fin r ⊕ Fin d)) {M : Type u}
  [AddCommGroup M] [Module (differentialOperators k A) M]

/-- On adapted coordinates a module supported on the subspace with simple kernel finite over the
functions has only constant endomorphisms. -/
theorem exists_smul_eq_of_finite_kernel (htor : c.slice.IsTorsion M)
    (hfin : letI := kernelModule c M; Module.Finite (A ⧸ c.subspaceIdeal) (c.slice.kernel M))
    [IsSimpleModule (differentialOperators k (A ⧸ c.subspaceIdeal)) (c.slice.kernel M)]
    (ψ : M →ₗ[differentialOperators k A] M) :
    ∃ t : k, ∀ m, ψ m = algebraMap k (differentialOperators k A) t • m := by
  let := kernelModule c M
  let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  let : Module ℚ M := Module.compHom M
    ((c.reindex finSumFinEquiv).differentialFrame.coeff.comp (algebraMap ℚ A))
  obtain ⟨t, ht⟩ := ClassicalLanglands.exists_smul_eq_of_isSimpleModule (k := k)
    c.quotient.differentialFrame.coeff (fun _ _ => rfl)
    (fun t Q => by
      have e : c.quotient.differentialFrame.coeff (algebraMap k (A ⧸ c.subspaceIdeal) t) =
          algebraMap k (differentialOperators k (A ⧸ c.subspaceIdeal)) t := AlgHom.commutes _ t
      rw [e]
      exact Algebra.commutes t Q) (c.slice.restrictHom ψ)
  let χ : M →ₗ[differentialOperators k A] M :=
    { toFun := fun m => algebraMap k (differentialOperators k A) t • m
      map_add' := smul_add _
      map_smul' := fun P m => by
        rw [RingHom.id_apply, ← mul_smul, ← mul_smul, Algebra.commutes] }
  refine ⟨t, fun m => ?_⟩
  have h : c.slice.restrictHom ψ = c.slice.restrictHom χ := LinearMap.ext fun v => by
    refine (ht v).trans (Subtype.ext ?_)
    have := DifferentialFrame.Slice.coe_coeff_smul (S := c.slice) (algebraMap k A t) v
    refine this.trans ?_
    exact congrArg (· • (v : M)) (AlgHom.commutes _ t)
  exact LinearMap.congr_fun ((DifferentialFrame.Slice.homEquiv htor).injective h) m

end DerivedGeometry.CoordinateSystem

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M N : SheafOfModules.{u} R}

/-- Sheaves of modules isomorphic on the members of a cover are isomorphic if the endomorphisms of
one of them over opens are the constants and a constant is determined near any point of a
preirreducible support. -/
theorem nonempty_iso_over_of_constants {k : Type*} [Field k] [Linear k (SheafOfModules.{u} R)]
    {W : Opens X} {S : Set X} (hS : IsPreirreducible (S ∩ W)) {ι : Type w} (U : ι → Opens X)
    (hU : ∀ i, U i ≤ W) (hcov : W ≤ ⨆ i, U i) (φ : ∀ i, M.over (U i) ≅ N.over (U i))
    (hzero : ∀ V ≤ W, Disjoint (V : Set X) S → Subsingleton (N.val.obj (op V)))
    (hend : ∀ V ≤ W, ∀ φ : N.over V ⟶ N.over V, ∃ t : k, ∀ (T : Opens X) (hT : T ≤ V)
      (m : N.val.obj (op T)), overApp φ hT m = (t • 𝟙 N).val.app (op T) m)
    (hfaith : ∀ V ≤ W, ((V : Set X) ∩ S).Nonempty → ∀ s t : k,
      (∀ T ≤ V, ∀ m : N.val.obj (op T), (s • 𝟙 N).val.app (op T) m = (t • 𝟙 N).val.app (op T) m) →
        s = t)
    (hconst : ∀ (t : k) (V : Opens X), ∃ r : R.obj.obj (op V),
      (∀ m : M.val.obj (op V), (t • 𝟙 M).val.app (op V) m = r • m) ∧
        ∀ m : N.val.obj (op V), (t • 𝟙 N).val.app (op V) m = r • m) :
    Nonempty (M.over W ≅ N.over W) := by
  replace hend : ∀ V ≤ W, ∀ φ : N.over V ⟶ N.over V,
      ∃ t : k, φ = (overFunctor _ V).map (t • 𝟙 N) := fun V hV φ => by
    obtain ⟨t, ht⟩ := hend V hV φ
    refine ⟨t, ?_⟩
    ext ⟨T⟩ m
    exact ht T.left (leOfHom T.hom) m
  have hone : ∀ (A : SheafOfModules.{u} R) (V : Opens X),
      ((overFunctor _ V).map ((1 : k) • 𝟙 A) : A.over V ⟶ A.over V) = 𝟙 (A.over V) :=
    fun A V => by
      rw [one_smul]
      exact CategoryTheory.Functor.map_id _ _
  have hdet : ∀ (V V' : Opens X) (h : V' ≤ V), V ≤ W → ((V' : Set X) ∩ S).Nonempty →
      ∀ f g : M.over V ⟶ N.over V, [IsIso f] → [IsIso g] →
        overRestrict f h = overRestrict g h → f = g := by
    intro V V' h hV hne f g _ _ e
    obtain ⟨t, ht⟩ := hend V hV (inv g ≫ f)
    obtain rfl : t = 1 := by
      refine hfaith V' (h.trans hV) hne t 1 fun T hT m => ?_
      have h1 : overApp (inv g ≫ f) (hT.trans h) m = (t • 𝟙 N).val.app (op T) m :=
        congrArg (fun F => overApp F (hT.trans h) m) ht
      have h2 : overApp (inv g ≫ g) (hT.trans h) m = m :=
        congrArg (fun F => overApp F (hT.trans h) m) (IsIso.inv_hom_id g)
      rw [one_smul]
      refine h1.symm.trans (Eq.trans ?_ h2)
      rw [overApp_comp, overApp_comp]
      exact congrArg (fun F => overApp F hT (overApp (inv g) (hT.trans h) m)) e
    rw [hone] at ht
    exact ((IsIso.inv_comp_eq g).1 ht).trans (Category.comp_id g)
  have hext : ∀ (V : Opens X) (h : V ≤ W), ((V : Set X) ∩ S).Nonempty →
      ∀ f g : M.over V ⟶ N.over V, [IsIso f] → [IsIso g] →
        ∃ (c : M.over W ⟶ M.over W) (_ : IsIso c), overRestrict c h ≫ f = g := by
    intro V h hne f g _ _
    obtain ⟨t, ht⟩ := hend V h (inv f ≫ g)
    have ht0 : t ≠ 0 := by
      rintro rfl
      refine one_ne_zero (hfaith V h hne (1 : k) 0 fun T hT m => ?_)
      have e : 𝟙 (N.over V) = 0 := by
        have e : (inv f ≫ g) ≫ (inv g ≫ f) = 𝟙 (N.over V) := by simp
        have e0 : ((overFunctor _ V).map ((0 : k) • 𝟙 N) : N.over V ⟶ N.over V) = 0 := by
          rw [zero_smul]
          exact Functor.map_zero _ _ _
        rw [← e, ht, e0, Limits.zero_comp]
      have e1 : m = 0 := congrArg (fun F => overApp F hT m) e
      rw [e1, map_zero, map_zero]
    have hmul : ∀ s u : k, ((overFunctor _ W).map (s • 𝟙 M) : M.over W ⟶ M.over W) ≫
        (overFunctor _ W).map (u • 𝟙 M) = (overFunctor _ W).map ((u * s) • 𝟙 M) := fun s u => by
      refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
      rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]
    refine ⟨(overFunctor _ W).map (t • 𝟙 M), ⟨(overFunctor _ W).map (t⁻¹ • 𝟙 M), ?_, ?_⟩, ?_⟩
    · rw [hmul, inv_mul_cancel₀ ht0, hone]
    · rw [hmul, mul_inv_cancel₀ ht0, hone]
    · refine Eq.trans ?_ ((IsIso.inv_comp_eq f).1 ht).symm
      ext ⟨T⟩ m
      have hT : T.left ≤ V := leOfHom T.hom
      obtain ⟨r, hM, hN⟩ := hconst t T.left
      exact (congrArg (overApp f hT) (hM m)).trans
        ((overApp_smul f hT r m).trans (hN (overApp f hT m)).symm)
  obtain ⟨f, hf⟩ := exists_isIso_over_of_rigid hS U hU hcov (fun i => (φ i).hom) hzero hdet hext
  exact ⟨asIso f⟩

end SheafOfModules

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- On an affine open with adapted coordinates on which the sections are supported on the
subspace with simple kernel finite over its functions, their endomorphisms are the constants. -/
theorem exists_constantOperator_smul_eq_of_finite_kernel [IsAlgClosed k] {U : X.left.Opens}
    (hU : IsAffineOpen U) {r d : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
    (h : letI := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) N
      letI := CoordinateSystem.kernelModule c (dSections N U)
      c.slice.IsTorsion (dSections N U) ∧
        Module.Finite (Γ(X.left, U) ⧸ c.subspaceIdeal) (c.slice.kernel (dSections N U)) ∧
        IsSimpleModule (differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal))
          (c.slice.kernel (dSections N U)))
    (ψ : sectionsModule X N U →ₗ[differentialOperatorsOn X U] sectionsModule X N U) :
    ∃ t : k, ∀ m, ψ m = constantOperator X (op U) t • m := by
  let := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) N
  let := CoordinateSystem.kernelModule c (dSections N U)
  obtain ⟨htor, hfin, _⟩ := h
  have : Algebra.FiniteType k Γ(X.left, U) := finiteType_sections hU
  let e := operatorsOnEquiv hU (c.reindex finSumFinEquiv)
  obtain ⟨t, ht⟩ := c.exists_smul_eq_of_finite_kernel htor hfin
    { toFun := ψ
      map_add' := ψ.map_add
      map_smul' := fun P m => ψ.map_smul (e P) m }
  refine ⟨t, fun m => (ht m).trans (congrArg (fun P : differentialOperatorsOn X U => P • m) ?_)⟩
  exact ((AlgEquiv.ofBijective (evalOperators X hU.isCompact)
    (evalOperators_bijective X hU (c.reindex finSumFinEquiv))).symm).commutes t

variable {W : X.left.Opens} {S : Set X.left}

omit [CharZero k] [Smooth X.hom] in
/-- An endomorphism which is a constant on the sections of an affine open is that constant on all
opens inside it. -/
theorem overApp_eq_constantOperator_smul (hN : isQuasicoherentDModule X N) {U V : X.left.Opens}
    (hU : IsAffineOpen U) (hUV : U ≤ V) (φ : N.over V ⟶ N.over V) {t : k}
    (ht : ∀ m, SheafOfModules.overApp φ hUV m = constantOperator X (op U) t • m)
    {T : X.left.Opens} (hT : T ≤ U) (m : sectionsModule X N T) :
    SheafOfModules.overApp φ (hT.trans hUV) m = constantOperator X (op T) t • m := by
  have e : SheafOfModules.overRestrict φ hUV =
      (SheafOfModules.overFunctor _ U).map (t • 𝟙 N) := hom_over_ext hU hN ht
  exact congrArg (fun f => SheafOfModules.overApp f hT m) e

omit [CharZero k] [Smooth X.hom] in
/-- Endomorphisms over an open are constants if they are so on a basis of affine opens along a
preirreducible closed set outside which there are no sections. -/
theorem exists_eq_smul_id_over_of_basis (hS : IsPreirreducible (S ∩ W)) (hSc : IsClosed S)
    (hN : isQuasicoherentDModule X N)
    (hzero : ∀ V ≤ W, Disjoint (V : Set X.left) S → Subsingleton (sectionsModule X N V))
    (hbasis : ∀ V ≤ W, ∀ x ∈ (V : Set X.left) ∩ S, ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧
      U ≤ V ∧ Nontrivial (sectionsModule X N U) ∧
        ∀ ψ : sectionsModule X N U →ₗ[differentialOperatorsOn X U] sectionsModule X N U,
          ∃ t : k, ∀ m, ψ m = constantOperator X (op U) t • m)
    {V : X.left.Opens} (hV : V ≤ W) (φ : N.over V ⟶ N.over V) :
    ∃ t : k, φ = (SheafOfModules.overFunctor _ V).map (t • 𝟙 N) := by
  -- on each affine of the basis a constant
  have hloc : ∀ U : X.left.Opens, ∀ hUV : U ≤ V,
      (∀ ψ : sectionsModule X N U →ₗ[differentialOperatorsOn X U] sectionsModule X N U,
        ∃ t : k, ∀ m, ψ m = constantOperator X (op U) t • m) →
      ∃ t : k, ∀ m, SheafOfModules.overApp φ hUV m = constantOperator X (op U) t • m :=
    fun U hUV h => h
      { toFun := SheafOfModules.overApp φ hUV
        map_add' := SheafOfModules.overApp_add φ hUV
        map_smul' := SheafOfModules.overApp_smul φ hUV }
  obtain ⟨t, key⟩ : ∃ t : k, ∀ x ∈ (V : Set X.left) ∩ S, ∃ U : X.left.Opens, ∃ hUV : U ≤ V,
      IsAffineOpen U ∧ x ∈ U ∧
        ∀ m, SheafOfModules.overApp φ hUV m = constantOperator X (op U) t • m := by
    by_cases hne : ((V : Set X.left) ∩ S).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨U₀, hU₀, hx₀U, hU₀V, -, hend₀⟩ := hbasis V hV x₀ hx₀
      obtain ⟨t, ht⟩ := hloc U₀ hU₀V hend₀
      refine ⟨t, fun x hx => ?_⟩
      obtain ⟨U, hU, hxU, hUV, -, hend⟩ := hbasis V hV x hx
      obtain ⟨s, hs⟩ := hloc U hUV hend
      obtain ⟨y, ⟨hyS, -⟩, hy⟩ := hS U U₀ U.isOpen U₀.isOpen
        ⟨x, ⟨hx.2, hV (hUV hxU)⟩, hxU⟩ ⟨x₀, ⟨hx₀.2, hV hx₀.1⟩, hx₀U⟩
      obtain ⟨U', -, -, hle, hnt, -⟩ :=
        hbasis (U ⊓ U₀) (inf_le_left.trans (hUV.trans hV)) y ⟨hy, hyS⟩
      obtain ⟨m, hm⟩ := exists_ne (0 : sectionsModule X N U')
      have e : constantOperator X (op U') s • m = constantOperator X (op U') t • m :=
        (overApp_eq_constantOperator_smul hN hU hUV φ hs (hle.trans inf_le_left) m).symm.trans
          (overApp_eq_constantOperator_smul hN hU₀ hU₀V φ ht (hle.trans inf_le_right) m)
      obtain rfl : s = t := by
        by_contra hst
        refine hm ?_
        have h0 : constantOperator X (op U') (s - t) • m = 0 := by
          rw [map_sub]
          exact (sub_smul _ _ _).trans (sub_eq_zero.2 e)
        have := congrArg (constantOperator X (op U') (s - t)⁻¹ • ·) h0
        simpa only [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hst),
          map_one, one_smul] using this
      exact ⟨U, hUV, hU, hxU, hs⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  refine ⟨t, ?_⟩
  choose U hUV hU hxU hUt using key
  ext ⟨T⟩ m
  have hT : T.left ≤ V := leOfHom T.hom
  let O : X.left.Opens := ⟨(T.left : Set X.left) ∩ Sᶜ, T.left.isOpen.inter hSc.isOpen_compl⟩
  let P : Option (↥((V : Set X.left) ∩ S)) → X.left.Opens :=
    fun i => i.elim O fun x => T.left ⊓ U x.1 x.2
  have hP : ∀ i, P i ≤ T.left := fun i => by
    cases i with
    | none => exact fun y hy => hy.1
    | some x => exact inf_le_left
  refine (SheafOfModules.abSheaf N).eq_of_locally_eq' P T.left (fun i => homOfLE (hP i))
    (fun y hy => ?_) _ _ fun i => ?_
  · by_cases hyS : y ∈ S
    · exact Opens.mem_iSup.2 ⟨some ⟨y, hT hy, hyS⟩, hy, hxU y ⟨hT hy, hyS⟩⟩
    · exact Opens.mem_iSup.2 ⟨none, hy, hyS⟩
  · cases i with
    | none =>
      exact @Subsingleton.elim _ (hzero O (fun y hy => hV (hT hy.1))
        (Set.disjoint_left.2 fun y hy => hy.2)) _ _
    | some x =>
      have hle : P (some x) ≤ U x.1 x.2 := inf_le_right
      refine (SheafOfModules.overApp_map φ hT ((hP _).trans hT) (hP (some x)) m).trans ?_
      refine (overApp_eq_constantOperator_smul hN (hU x.1 x.2) (hUV x.1 x.2) φ (hUt x.1 x.2) hle
        (N.val.map (homOfLE (hP (some x))).op m)).trans ?_
      exact (SheafOfModules.overApp_map ((SheafOfModules.overFunctor _ V).map (t • 𝟙 N)) hT
        ((hP _).trans hT) (hP (some x)) m).symm

omit [CharZero k] [Smooth X.hom] in
/-- **Rigidity of a simple connection on a closed subset.** A quasi-coherent D-module isomorphic
to `N` on the members of a cover of `W` is isomorphic to it over `W`. -/
theorem nonempty_iso_over_of_constant_end (hS : IsPreirreducible (S ∩ W)) (hSc : IsClosed S)
    (hN : isQuasicoherentDModule X N)
    (hzero : ∀ V ≤ W, Disjoint (V : Set X.left) S → Subsingleton (sectionsModule X N V))
    (hbasis : ∀ V ≤ W, ∀ x ∈ (V : Set X.left) ∩ S, ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧
      U ≤ V ∧ Nontrivial (sectionsModule X N U) ∧
        ∀ ψ : sectionsModule X N U →ₗ[differentialOperatorsOn X U] sectionsModule X N U,
          ∃ t : k, ∀ m, ψ m = constantOperator X (op U) t • m)
    {ι : Type w} (U : ι → X.left.Opens) (hU : ∀ i, U i ≤ W) (hcov : W ≤ ⨆ i, U i)
    (φ : ∀ i, M.over (U i) ≅ N.over (U i)) :
    Nonempty (M.over W ≅ N.over W) := by
  refine SheafOfModules.nonempty_iso_over_of_constants (k := k) hS U hU hcov φ hzero
    (fun V hV φ => ?_) (fun V hV ⟨x, hx⟩ s t e => ?_)
    fun t V => ⟨constantOperator X (op V) t, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨t, ht⟩ := exists_eq_smul_id_over_of_basis hS hSc hN hzero hbasis hV φ
    exact ⟨t, fun T hT m => congrArg (fun F => SheafOfModules.overApp F hT m) ht⟩
  -- the constants over an open meeting the support are faithful
  obtain ⟨U', -, -, hle, hnt, -⟩ := hbasis V hV x hx
  obtain ⟨m, hm⟩ := exists_ne (0 : sectionsModule X N U')
  have e' : constantOperator X (op U') s • m = constantOperator X (op U') t • m := e U' hle m
  by_contra hst
  refine hm ?_
  have h0 : constantOperator X (op U') (s - t) • m = 0 := by
    rw [map_sub]
    exact (sub_smul _ _ _).trans (sub_eq_zero.2 e')
  have := congrArg (constantOperator X (op U') (s - t)⁻¹ • ·) h0
  simpa only [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hst),
    map_one, one_smul] using this

end ClassicalLanglands
