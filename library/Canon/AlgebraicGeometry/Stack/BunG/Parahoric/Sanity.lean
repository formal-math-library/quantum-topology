import Canon.AlgebraicGeometry.Stack.BunG.Parahoric
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TensorProduct Opposite
open scoped Pointwise CategoryTheory.Obj

namespace ParahoricSanity

open AlgebraicGeometry HopfAlgebra

/-- The root datum of the trivial group: no roots, `X = Hom(Y, ℤ) = 0`, `Y = 0`. -/
def trivialDatum : RootDatum Empty (Module.Dual ℤ PUnit.{1}) PUnit.{1} where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm _ := Equiv.refl _
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The (empty) base of `trivialDatum`. -/
def trivialBase : trivialDatum.Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

lemma algebraMap_surjective_of_algEquiv (K : Type u) [Field K] {A : Type*} [CommRing A]
    [Algebra K A] (e : A ≃ₐ[K] K) : Function.Surjective (algebraMap K A) := fun a =>
  ⟨e a, by
    have h := e.symm.commutes (e a)
    rw [Algebra.algebraMap_self_apply, AlgEquiv.symm_apply_apply] at h
    exact h.symm⟩

/-- `Spec K` as a split reductive group of rank `0` over `K`: the trivial group. -/
def trivialSplit (K : Type u) [Field K] :
    SplitReductiveGroup K K Empty (Module.Dual ℤ PUnit.{1}) PUnit.{1} where
  rootDatum := trivialDatum
  torus := Bialgebra.unitBialgHom K _
  torus_surjective := by
    intro a
    obtain ⟨c, rfl⟩ := algebraMap_surjective_of_algEquiv K
      (AddMonoidAlgebra.uniqueAlgEquiv K (Module.Dual ℤ PUnit.{1}) (A := K)) a
    have h := AlgHomClass.commutes
      (Bialgebra.unitBialgHom K (AddMonoidAlgebra K (Module.Dual ℤ PUnit.{1}))) c
    rw [Algebra.algebraMap_self_apply] at h
    exact ⟨c, h⟩
  exists_rootHom := by
    refine ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, trivialBase, [], [],
      List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim, ?_⟩
    refine ⟨RingHom.injective _, 1, by simp only [map_one, isUnit_one], fun a => ?_⟩
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
    obtain ⟨k, rfl⟩ := algebraMap_surjective_of_algEquiv K
      (AddMonoidAlgebra.uniqueAlgEquiv K (Module.Dual ℤ PUnit.{1}) (A := K)) c
    refine ⟨k, 0, ?_⟩
    rw [pow_zero, mul_one]
    have h := AlgHomClass.commutes (bigCellMap ((Bialgebra.unitBialgHom K
      (AddMonoidAlgebra K (Module.Dual ℤ PUnit.{1}))).toAlgHom) (fun i : Empty => i.elim) [] []) k
    rw [Algebra.algebraMap_self_apply] at h
    erw [h, MvPolynomial.algebraMap_apply]

/-- An object of `Over X` whose structure map is an isomorphism is terminal. -/
def isTerminal_of_isIso {X : Scheme.{u}} (Y : Over X) [IsIso Y.hom] : IsTerminal Y :=
  Over.mkIdTerminal.ofIso (Over.isoMk (asIso Y.hom)
    (by simp only [Over.mk_left, asIso_hom, Over.mk_hom, Category.comp_id])).symm

/-- The geometric fibre of the trivial group scheme, with its rank-`0` split structure. -/
def trivialModel (C : Scheme.{u}) (x : C) :
    SplitReductiveModel (geometricFibre (𝟙_ (Over C)) x) where
  H := AlgebraicClosure (C.residueField x)
  ι := Empty
  X := Module.Dual ℤ PUnit.{1}
  Y := PUnit.{1}
  split := trivialSplit _
  iso :=
    have : IsIso (geometricFibre (𝟙_ (Over C)) x).hom :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 C) _))
    have : IsIso ((Spec (.of (AlgebraicClosure (C.residueField x)))).asOver
        (Spec (.of (AlgebraicClosure (C.residueField x))))).hom := by
      show IsIso (Spec.map (CommRingCat.ofHom (algebraMap _ _)))
      rw [Algebra.algebraMap_self]
      exact inferInstanceAs (IsIso (Spec.map (𝟙 _)))
    (isTerminal_of_isIso _).uniqueUpToIso (isTerminal_of_isIso _)
  isMonHom := by
    have : IsIso ((Spec (.of (AlgebraicClosure (C.residueField x)))).asOver
        (Spec (.of (AlgebraicClosure (C.residueField x))))).hom := by
      show IsIso (Spec.map (CommRingCat.ofHom (algebraMap _ _)))
      rw [Algebra.algebraMap_self]
      exact inferInstanceAs (IsIso (Spec.map (𝟙 _)))
    exact ⟨(isTerminal_of_isIso _).hom_ext _ _, (isTerminal_of_isIso _).hom_ext _ _⟩

lemma ramificationLocus_trivial (C : Scheme.{u}) : ramificationLocus (𝟙_ (Over C)) = ∅ := by
  have hs : ∀ χ : Module.Dual ℤ PUnit.{1}, χ = 0 := fun χ => LinearMap.ext fun p => by
    rw [Subsingleton.elim p 0, map_zero, LinearMap.zero_apply]
  exact Set.eq_empty_of_forall_notMem fun x hx => hx ⟨trivialModel C x,
    fun χ => ⟨1, one_pos, by rw [show χ = 0 from hs χ, smul_zero]; exact zero_mem _⟩⟩

/-- Degenerate case: the trivial group scheme over an irreducible `C` is Bruhat–Tits for every
parahoric predicate, even the empty one, as `Ram(1) = ∅` (the parahoric condition is only imposed
on `Ram`).
Catalogue: rt-def-bruhat-tits-group-scheme. -/
theorem isBruhatTits_trivial (C : Scheme.{u}) [IrreducibleSpace C] :
    IsBruhatTitsGroupScheme (fun _ _ _ => False) (𝟙_ (Over C)) where
  smooth := by change Smooth (𝟙 C); infer_instance
  isAffineHom := by change IsAffineHom (𝟙 C); infer_instance
  connectedSpace_geometricFibre x := by
    have : IsIso (pullback.snd (𝟙 C) (geometricPointAt C x)) := inferInstance
    exact (Scheme.homeoOfIso (asIso (pullback.snd (𝟙 C) (geometricPointAt C x)))).symm.surjective
      |>.connectedSpace (Scheme.homeoOfIso _).symm.continuous
  genericPoint_not_mem := by rw [ramificationLocus_trivial]; exact Set.notMem_empty _
  parahoric x hx := by rw [ramificationLocus_trivial] at hx; exact hx.elim

/-- Non-instance: a group scheme whose generic geometric fibre is not affine (so not
semisimple) is not Bruhat–Tits, whatever the parahoric predicate.
Catalogue: rt-def-bruhat-tits-group-scheme. -/
theorem not_isBruhatTits_of_not_isAffine {C : Scheme.{u}} [IrreducibleSpace C]
    (P : ∀ (O : Type u) [CommRing O], Grp (Over (Spec (.of O))) → Prop) (𝒢 : Over C) [GrpObj 𝒢]
    (h : ¬ IsAffine (geometricFibre 𝒢 (genericPoint C)).left) :
    ¬ IsBruhatTitsGroupScheme P 𝒢 := fun hB => hB.genericPoint_not_mem (by
  rintro ⟨M, -⟩
  have e : (geometricFibre 𝒢 (genericPoint C)).left ≅ Spec (CommRingCat.of M.H) :=
    (Over.forget _).mapIso M.iso
  exact h (IsAffine.of_isIso e.hom))

/-- Test, stated only: the
constant group `G ×_k C` of a split semisimple `G = Spec H` over `k` (roots spanning `X ⊗ ℚ`) is
Bruhat–Tits for any parahoric predicate, with `Ram = ∅`.
Catalogue: rt-def-bruhat-tits-group-scheme. -/
def BruhatTitsTest : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) [IrreducibleSpace C] (f : C ⟶ Spec (.of k))
    (IsParahoric : ∀ (O : Type u) [CommRing O], Grp (Over (Spec (.of O))) → Prop)
    (H : Type u) [CommRing H] [HopfAlgebra k H] (ι X Y : Type) [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (G : HopfAlgebra.SplitReductiveGroup k H ι X Y),
    (∀ χ : X, ∃ m : ℕ, 0 < m ∧ m • χ ∈ Submodule.span ℤ (Set.range G.rootDatum.root)) →
    IsBruhatTitsGroupScheme IsParahoric
        ((Over.pullback f).mapGrp.obj (Grp.mk ((Spec (.of H)).asOver (Spec (.of k))))).X ∧
      ramificationLocus
        ((Over.pullback f).mapGrp.obj (Grp.mk ((Spec (.of H)).asOver (Spec (.of k))))).X = ∅

/-- Non-instance: Assumption 1 fails as soon as `s` is not a section of `p`, whatever `GLm`.
Catalogue: rt-def-assumption-1. -/
theorem not_uniformizationAssumption_of_comp_ne {S C : Scheme.{u}} (p : C ⟶ S) (s : S ⟶ C)
    (GLm : C.Modules → Over C) [∀ E, GrpObj (GLm E)] (𝒢 : Over C) [GrpObj 𝒢]
    (h : s ≫ p ≠ 𝟙 S) : ¬ UniformizationAssumption p s GLm 𝒢 :=
  fun H => h H.section_comp

/-- `m ↦ m ⊗ 1` is a coaction of any bialgebra (the trivial right comodule, in the
library's `RightComodule` used by condition (2)).
Catalogue: rt-def-assumption-1. -/
theorem isCoaction_trivial {A B M : Type*} [CommRing A] [Ring B] [Bialgebra A B] [AddCommGroup M]
    [Module A M] : ∃ ρ : RightComodule A B M, ρ.coact = (TensorProduct.mk A M B).flip 1 := by
  refine ⟨⟨(TensorProduct.mk A M B).flip 1, ?_, ?_⟩, rfl⟩
  · ext m
    simp only [LinearMap.rTensor_comp_flip_mk, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.flip_apply, mk_apply, assoc_tmul, LinearMap.lTensor_tmul,
      Bialgebra.comul_one]
    rfl
  · ext m
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply,
      mk_apply, LinearMap.lTensor_tmul, Bialgebra.counit_one, rid_tmul, one_smul, LinearMap.id_coe,
      id_eq]

/-- Non-instance: the zero map is not the coaction of a right comodule structure on the non-zero
module `ℚ` (counit law).
Catalogue: rt-def-assumption-1. -/
theorem not_isCoaction_zero : ¬ ∃ ρ : RightComodule ℚ ℚ ℚ, ρ.coact = 0 := by
  rintro ⟨ρ, hρ⟩
  have := LinearMap.congr_fun ρ.coact_counit 1
  rw [hρ] at this
  simp only [LinearMap.comp_zero, LinearMap.zero_apply, LinearMap.id_coe, id_eq,
    zero_ne_one] at this

/-- Characterisation (exactness of `I ⊗ Sym E → Sym E → B → 0` at `Sym E` and `B`): under
Assumption 1 every point has an affine neighbourhood `U` over which `B = O(𝒢|_U)` is presented as
`Sym E / (ψ(I))`, by the map induced by `φ : E → B`.
Catalogue: rt-def-assumption-1. -/
theorem uniformizationAssumption_presentation {S C : Scheme.{u}} {p : C ⟶ S} {s : S ⟶ C}
    {GLm : C.Modules → Over C} [∀ E, GrpObj (GLm E)] {𝒢 : Over C} [GrpObj 𝒢]
    (h : UniformizationAssumption p s GLm 𝒢) (x : C) :
    ∃ (U : C.Opens) (_ : IsAffineOpen U), x ∈ U ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra Γ(C, U) B) (E I : Type u)
        (_ : AddCommGroup E) (_ : Module Γ(C, U) E) (_ : AddCommGroup I) (_ : Module Γ(C, U) I)
        (φ : E →ₗ[Γ(C, U)] B) (ψ : I →ₗ[Γ(C, U)] SymmetricAlgebra Γ(C, U) E)
        (e : (SymmetricAlgebra Γ(C, U) E ⧸ Ideal.span (Set.range ψ)) ≃ₐ[Γ(C, U)] B),
        ∀ a, e (Ideal.Quotient.mk _ a) = SymmetricAlgebra.lift φ a := by
  obtain ⟨U, hU, hx, B, _, _, -, E, I, _, _, _, _, -, -, φ, ψ, -, -, -, -, -, -, hsurj, hker⟩ :=
    h.comodule x
  exact ⟨U, hU, hx, B, inferInstance, inferInstance, E, I, inferInstance, inferInstance,
    inferInstance, inferInstance, φ, ψ,
    (Ideal.quotientEquivAlgOfEq Γ(C, U) hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj), fun a => rfl⟩

section FormalCoordinate

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {R : Type u} [CommRing R]
  [Algebra k R]

/-- The identity of `Aut(D)` acts trivially on `X̂(R)`.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
theorem formalCoordinate_one_smul (p : Scheme.FormalCoordinate f R) : p.smul 1 = p :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (RingHom.ext fun _ => rfl)))

/-- `σ · (τ · p) = (στ) · p`: a left action of `Aut(D)` (not the right action `α ↦ σ⁻¹ ∘ α`).
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
theorem formalCoordinate_mul_smul (σ τ : discAut R) (p : Scheme.FormalCoordinate f R) :
    (p.smul τ).smul σ = p.smul (σ * τ) :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (RingHom.ext fun _ => rfl)))

/-- `Aut⁺(D)` preserves `X̂⁺ ⊆ X̂`.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
theorem smul_mem_plus (σ : discAutPlus R) {p : Scheme.FormalCoordinate f R}
    (hp : p ∈ Scheme.FormalCoordinate.plus) :
    p.smul ⟨σ.1, (Subgroup.mem_inf.1 σ.2).1⟩ ∈ Scheme.FormalCoordinate.plus := fun a => by
  have h2 := Set.smul_mem_smul_set_iff (a := σ.1) (x := p.2.1 a) (s := LaurentSeries.orderGE R 1)
  rw [MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 σ.2).2] at h2
  exact h2.trans (hp a)

end FormalCoordinate

section Tate

variable {X : Scheme.{u}} {k : Type u} [Field k] [Invertible (2 : k)]
  {f : X ⟶ Spec (CommRingCat.of k)} (Q : Scheme.OmegaOrthogonalBundle f)

/-- `L₊` is the completed lattice: `c ⊗ m ∈ L₊` for all `c ∈ Ô_x`, `m ∈ Q_x` (not only `c ∈ O_x`).
Catalogue: rt-con-tate-lagrangian-triple-associated. -/
theorem tmul_mem_tateLattice (S : Finset X)
    (c : ∀ x : S, IsLocalRing.FormalDisc (X.presheaf.stalk x)) (m : ∀ x : S, Q.stalk x) :
    (fun x : S =>
        algebraMap _ (IsLocalRing.PuncturedFormalDisc (X.presheaf.stalk x)) (c x) ⊗ₜ m x) ∈
      Q.tateLattice S :=
  (AddSubgroup.mem_pi _).2 fun x _ => LinearMap.mem_range.2 ⟨c x ⊗ₜ m x, by
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom']⟩

/-- Global sections land in `L₊ ∩ L₋` (`H⁰(X, Q) ⊆ L₊ ∩ L₋`): the restriction of `t ∈ Γ(X, Q)` is
`1 ⊗ t_x` at each `x ∈ S`.
Catalogue: rt-con-tate-lagrangian-triple-associated. -/
theorem restrict_global_mem_tateLattice {S : Finset X} {hS : IsClosed (S : Set X)}
    {hne : S.Nonempty} (T : Q.TateTriple S hS hne) (t : Q.bundle.toCommPresheaf.obj (op ⊤)) :
    T.restrict (Q.bundle.toCommPresheaf.map (homOfLE le_top).op t) ∈ Q.tateLattice S := by
  have key : ∀ x : S, T.restrict (Q.bundle.toCommPresheaf.map (homOfLE le_top).op t) x =
      1 ⊗ₜ TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Q.bundle.toCommPresheaf.presheaf ⊤ x
        trivial t := fun x => by
    have h := T.restrict_spec x ⊤ trivial 1 t (Q.bundle.toCommPresheaf.map (homOfLE le_top).op t)
      (by dsimp only; rw [map_one]; erw [one_smul]
          exact (PresheafOfModules.map_comp_apply _ _ _ _).symm)
    rwa [map_one, one_smul] at h
  refine (AddSubgroup.mem_pi _).2 fun x _ => ?_
  rw [key x]
  refine LinearMap.mem_range.2 ⟨1 ⊗ₜ (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
    Q.bundle.toCommPresheaf.presheaf ⊤ x trivial t : Q.stalk x), ?_⟩
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]

end Tate

section DeRham

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- `d(da) = 0`: the differential squares to zero on exact `1`-forms.
Catalogue: rt-def-de-rham-complex-h-dg-coalgebra. -/
theorem deRham_d_ι_D (D : DeRhamDGCoalgebra k A) (a : A) :
    D.d (ExteriorAlgebra.ι A (KaehlerDifferential.D k A a)) = 0 := by
  have h := LinearMap.congr_fun D.d_comp_d (algebraMap A _ a)
  rwa [LinearMap.comp_apply, D.d_algebraMap, LinearMap.zero_apply] at h

/-- The counit `e^*` kills every `1`-form (`e : pt → H`, `Ω_pt = 0`).
Catalogue: rt-def-de-rham-complex-h-dg-coalgebra. -/
theorem deRham_counit_ι (D : DeRhamDGCoalgebra k A) (m : Ω[A⁄k]) :
    D.counit (ExteriorAlgebra.ι A m) = 0 := by
  have h : D.counit (ExteriorAlgebra.ι A m) ^ 2 = 0 := by
    rw [sq, ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
  exact pow_eq_zero_iff two_ne_zero |>.1 h

/-- The comultiplication `Δ` is determined by the laws: the carrier pins the object down.
Catalogue: rt-def-de-rham-complex-h-dg-coalgebra. -/
theorem deRham_comul_unique (D₁ D₂ : DeRhamDGCoalgebra k A) : D₁.comul = D₂.comul := by
  refine LinearMap.ext fun w => ?_
  induction w using CliffordAlgebra.left_induction with
  | algebraMap a => rw [D₁.comul_algebraMap, D₂.comul_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul x m hx =>
    show D₁.comul (ExteriorAlgebra.ι A m * x) = D₂.comul (ExteriorAlgebra.ι A m * x)
    have hm : m ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hm using Submodule.span_induction with
    | mem y hy => obtain ⟨a, rfl⟩ := hy; rw [D₁.comul_ι_mul, D₂.comul_ι_mul, hx]
    | zero => rw [map_zero, zero_mul, map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, add_mul, map_add, map_add, hy, hz]
    | smul a y _ hy =>
      rw [LinearMap.map_smul, Algebra.smul_def, mul_assoc, D₁.comul_algebraMap_mul,
        D₂.comul_algebraMap_mul, hy, D₁.comul_algebraMap, D₂.comul_algebraMap]

/-- Degenerate (trivial group `H = Spec k`): `d` kills functions, as `Ω_{k/k} = 0`.
Catalogue: rt-def-de-rham-complex-h-dg-coalgebra. -/
theorem deRham_d_algebraMap_trivial (D : DeRhamDGCoalgebra k k) (a : k) :
    D.d (algebraMap k _ a) = 0 := by
  rw [D.d_algebraMap, show KaehlerDifferential.D k k a = 0 from
    (KaehlerDifferential.D k k).map_algebraMap a, map_zero]

end DeRham

section Degenerate

/-- Degenerate: the trivial group scheme over `𝔸¹_ℚ = Spec ℚ[t]`, Bruhat–Tits with `Ram = ∅`.
Catalogue: rt-def-bruhat-tits-group-scheme. -/
theorem isBruhatTits_trivial_affineLine :
    IsBruhatTitsGroupScheme (fun _ _ _ => False) (𝟙_ (Over (Spec (.of (Polynomial ℚ))))) :=
  isBruhatTits_trivial _

/-- The base `𝔸¹_ℚ → Spec ℚ` of the degenerate formal coordinate. -/
abbrev affineLineProj : Spec (.of (Polynomial ℚ)) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))

/-- The unique point of `𝔸¹_ℚ` with values in the zero ring. -/
abbrev zeroRingPoint : Spec (.of PUnit.{1}) ⟶ Spec (.of (Polynomial ℚ)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) PUnit.{1}))

theorem zeroRingPoint_comp :
    zeroRingPoint ≫ affineLineProj = Spec.map (CommRingCat.ofHom (algebraMap ℚ PUnit.{1})) := by
  rw [← Spec.map_comp]
  congr 1

instance subsingleton_graphNbhdRing (n : ℕ) :
    Subsingleton
      (Scheme.graphNbhdRing affineLineProj PUnit.{1} zeroRingPoint zeroRingPoint_comp n) := by
  have : IsEmpty (Spec (.of PUnit.{1})) := inferInstanceAs (IsEmpty (PrimeSpectrum PUnit.{1}))
  have : IsEmpty (((Scheme.pointGraph affineLineProj PUnit.{1} zeroRingPoint
      zeroRingPoint_comp).ker ^ (n + 1)).subscheme) :=
    ⟨fun p => isEmptyElim ((Scheme.IdealSheafData.subschemeι _ ≫ pullback.snd _ _).base p)⟩
  unfold Scheme.graphNbhdRing
  infer_instance

instance subsingleton_graphCompletion :
    Subsingleton
      (Scheme.graphCompletion affineLineProj PUnit.{1} zeroRingPoint zeroRingPoint_comp) :=
  ⟨fun a b => Concrete.limit_ext _ a b fun j => Subsingleton.elim (α :=
    Scheme.graphNbhdRing affineLineProj PUnit.{1} zeroRingPoint zeroRingPoint_comp (unop j)) _ _⟩

instance subsingleton_laurentSeries_punit : Subsingleton (LaurentSeries PUnit.{1}) :=
  ⟨fun _ _ => HahnSeries.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- The only ring map `Ô_{Γ_x} = 0 → 0((t))` of the zero-ring point. -/
def zeroCoordinate :
    Scheme.graphCompletion affineLineProj PUnit.{1} zeroRingPoint zeroRingPoint_comp →+*
      LaurentSeries PUnit.{1} where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

/-- Degenerate: the formal coordinate of `𝔸¹_ℚ` at its unique point with values in the zero ring
`R = 0`, where `Ô_{Γ_x} = 0 = R((t))`.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
theorem isFormalCoordinate_zeroRing :
    Scheme.IsFormalCoordinate affineLineProj PUnit.{1} zeroRingPoint zeroRingPoint_comp
      zeroCoordinate where
  injective a b _ := Subsingleton.elim a b
  range_eq := Set.ext fun _ =>
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  isNilpotent_iff _ := ⟨fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  linear _ _ _ _ := Subsingleton.elim _ _

/-- `2` is invertible in `ℚ`. -/
instance invertibleTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- `2` is invertible in `ℚ`, as a commutative ring object. -/
instance invertibleTwoRatCat : Invertible (2 : CommRingCat.of ℚ) := invertibleTwoRat

/-- The free `O`-module on no generators is zero. -/
theorem isZero_free_pEmpty (X : Scheme.{0}) :
    IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{1}) :=
  (IsZero.iff_id_eq_zero _).2 ((SheafOfModules.freeHomEquiv _).injective
    (Subsingleton.elim (α := PEmpty.{1} → _) _ _))

instance subsingleton_free_pEmpty_obj (X : Scheme.{0}) (U : X.Opens) :
    Subsingleton ((SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{1}).val.obj (op U)) :=
  ModuleCat.subsingleton_of_isZero ((SheafOfModules.forget _ ⋙
    PresheafOfModules.evaluation _ (op U)).map_isZero (isZero_free_pEmpty X))

instance subsingleton_free_pEmpty_toCommPresheaf (X : Scheme.{0}) (U : X.Opens) :
    Subsingleton ((Scheme.Modules.toCommPresheaf
      (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{1})).obj (op U)) :=
  subsingleton_free_pEmpty_obj X U

/-- Degenerate: the zero `ω`-orthogonal bundle on `Spec ℚ` over `ℚ`. -/
def zeroOmegaOrthogonal : Scheme.OmegaOrthogonalBundle (𝟙 (Spec (CommRingCat.of ℚ))) where
  bundle := SheafOfModules.free PEmpty.{1}
  quasicoherent := (inferInstance : (SheafOfModules.free
    (R := (Spec (CommRingCat.of ℚ)).ringCatSheaf) PEmpty.{1}).IsQuasicoherent)
  finite _ _ := by
    unfold Scheme.Modules.toCommPresheaf
    exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩
  projective _ _ := by
    unfold Scheme.Modules.toCommPresheaf
    infer_instance
  pairing := 0
  symm _ x y := by rw [Subsingleton.elim x y]
  perfect _ _ := ⟨fun x y => by rw [Subsingleton.elim x y],
    ⟨fun x y _ => Subsingleton.elim x y,
      fun g => ⟨0, LinearMap.ext fun y => by rw [Subsingleton.elim y 0, map_zero, map_zero]⟩⟩⟩

/-- Degenerate: the triple (181) of the zero bundle on `Spec ℚ` at its point, `V = 0`.
Catalogue: rt-con-tate-lagrangian-triple-associated. -/
def tateTriple_zero : zeroOmegaOrthogonal.TateTriple Finset.univ
    (by rw [Finset.coe_univ]; exact isClosed_univ) Finset.univ_nonempty where
  restrict := 0
  restrict_spec _ U _ _ t _ _ := by
    have : Subsingleton (zeroOmegaOrthogonal.bundle.toCommPresheaf.obj (op U)) :=
      subsingleton_free_pEmpty_obj _ U
    have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    rw [AddMonoidHom.zero_apply, Pi.zero_apply, smul_zero]
    refine Eq.symm ((congrArg (TensorProduct.tmul _ 1) ?_).trans (TensorProduct.tmul_zero _ _))
    exact map_zero _

/-- `Spec ℚ`, the base of the degenerate Assumption 1. -/
abbrev specRat : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- The free module on no generators is a vector bundle (of rank `0`). -/
theorem isVectorBundle_free_pEmpty (X : Scheme.{0}) :
    Scheme.Modules.IsVectorBundle (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{1}) := by
  refine ⟨(SheafOfModules.free.generatingSections PEmpty.{1}).localGeneratorsData, inferInstance,
    ?_⟩
  constructor
  intro
  exact ⟨inferInstanceAs (Finite PEmpty.{1})⟩

/-- In `Sym(0)` every element is a scalar. -/
theorem symmetricAlgebra_punit_eq_algebraMap {R : Type} [CommRing R]
    (w : SymmetricAlgebra R PUnit.{1}) : ∃ r, algebraMap R _ r = w := by
  induction w using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | ι x => exact ⟨0, by rw [map_zero, Subsingleton.elim x 0, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r * s, map_mul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, map_add _ _ _⟩

theorem linearMap_punit_ext {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (f g : PUnit.{1} →ₗ[R] N) : f = g :=
  LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Degenerate: Assumption 1 for the trivial group over `C = S = Spec ℚ`, with `GL(E) × 𝔾_m`
replaced by the trivial group, `E = 0`, `Q = C` and the trivial Hopf algebra `B = ℚ`.
Catalogue: rt-def-assumption-1. -/
theorem uniformizationAssumption_trivial :
    UniformizationAssumption (𝟙 specRat) (𝟙 specRat) (fun _ => 𝟙_ (Over specRat))
      (𝟙_ (Over specRat)) where
  section_comp := Category.id_comp _
  faithful := by
    have hfst : IsIso (fst (𝟙_ (Over specRat)) (𝟙_ (Over specRat))) := by
      rw [← rightUnitor_hom]; infer_instance
    have hfstl : IsIso (fst (𝟙_ (Over specRat)) (𝟙_ (Over specRat))).left :=
      inferInstanceAs (IsIso ((Over.forget specRat).map
        (fst (𝟙_ (Over specRat)) (𝟙_ (Over specRat)))))
    have w : (fst (𝟙_ (Over specRat)) (𝟙_ (Over specRat))).left ≫
        Over.Hom.left (𝟙 (𝟙_ (Over specRat))) =
        Over.Hom.left (𝟙_ (Over specRat) ◁ 𝟙 (𝟙_ (Over specRat)) ≫ MonObj.mul) ≫
          Over.Hom.left (𝟙 (𝟙_ (Over specRat))) := by
      rw [← Over.comp_left, ← Over.comp_left]
      exact congrArg Over.Hom.left (toUnit_unique _ _)
    refine ⟨SheafOfModules.free PEmpty.{1}, 𝟙 _, 𝟙_ (Over specRat), 𝟙 _,
      isVectorBundle_free_pEmpty _, inferInstance, ?_, ?_, ?_, ?_,
      ⟨w, ?_⟩, fun U hU => ?_⟩
    · exact inferInstanceAs (IsClosedImmersion (𝟙 specRat))
    · exact inferInstanceAs (Flat (𝟙 specRat))
    · exact inferInstanceAs (LocallyOfFinitePresentation (𝟙 specRat))
    · exact inferInstanceAs (Surjective (𝟙 specRat))
    · have : IsIso (Over.Hom.left (𝟙 (𝟙_ (Over specRat)))) := by rw [Over.id_left]; infer_instance
      have : IsIso (pullback.lift _ _ w ≫ pullback.fst _ _) := by
        rw [pullback.lift_fst]; exact hfstl
      exact IsIso.of_isIso_comp_right _ (pullback.fst _ _)
    · have : IsAffine U := hU
      exact inferInstanceAs (Scheme.IsQuasiAffine U)
  comodule _ := by
    have hU : IsAffineOpen (⊤ : specRat.Opens) := isAffineOpen_top specRat
    have h1 : IsIso ((Over.pullback (hU.isoSpec.inv ≫ (⊤ : specRat.Opens).ι)).mapGrp.obj
        (.mk (𝟙_ (Over specRat)))).X.hom :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 specRat) (hU.isoSpec.inv ≫ (⊤ : specRat.Opens).ι)))
    have h2 : IsIso ((Spec (.of Γ(specRat, ⊤))).asOver (Spec Γ(specRat, ⊤))).hom := by
      show IsIso (Spec.map (CommRingCat.ofHom (algebraMap _ _)))
      rw [Algebra.algebraMap_self]
      exact inferInstanceAs (IsIso (Spec.map (𝟙 _)))
    have hinj : Function.Injective (SymmetricAlgebra.lift (R := Γ(specRat, ⊤))
        (0 : PUnit.{1} →ₗ[Γ(specRat, ⊤)] Γ(specRat, ⊤))) := fun a b h => by
      obtain ⟨r, rfl⟩ := symmetricAlgebra_punit_eq_algebraMap a
      obtain ⟨s, rfl⟩ := symmetricAlgebra_punit_eq_algebraMap b
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_self_apply] at h
      rw [h]
    refine ⟨⊤, hU, trivial, Γ(specRat, ⊤), inferInstance, inferInstance,
      Grp.mkIso ((isTerminal_of_isIso _).uniqueUpToIso (isTerminal_of_isIso _))
        ((isTerminal_of_isIso _).hom_ext _ _) ((isTerminal_of_isIso _).hom_ext _ _),
      PUnit.{1}, PUnit.{1}, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨0, linearMap_punit_ext _ _, linearMap_punit_ext _ _⟩,
      ⟨0, linearMap_punit_ext _ _, linearMap_punit_ext _ _⟩, 0, 0,
      ⟨⟨∅, Subsingleton.elim _ _⟩⟩, inferInstance, ⟨⟨∅, Subsingleton.elim _ _⟩⟩, inferInstance,
      linearMap_punit_ext _ _, linearMap_punit_ext _ _,
      fun b => ⟨algebraMap _ _ b, (SymmetricAlgebra.lift _).commutes b⟩, ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]
    refine (Ideal.span_eq_bot.2 ?_).symm
    rintro _ ⟨_, rfl⟩
    rfl

end Degenerate

section Mu2

/-- In a `ℚ`-algebra, `x² = 1` forces `dx = 0`: `0 = d(x²) = 2x dx`, and `x`, `2` are units. -/
theorem kaehlerD_eq_zero_of_mul_self {B : Type} [CommRing B] [Algebra ℚ B] (x : B)
    (hx : x * x = 1) : KaehlerDifferential.D ℚ B x = 0 := by
  have h : (2 : ℚ) • (x • KaehlerDifferential.D ℚ B x) = 0 := by
    have h1 := (KaehlerDifferential.D ℚ B).leibniz x x
    rw [hx, Derivation.map_one_eq_zero] at h1
    rw [two_smul, ← h1]
  have h2 : x • KaehlerDifferential.D ℚ B x = 0 := by
    rw [← one_smul ℚ (x • _), ← inv_mul_cancel₀ (two_ne_zero (α := ℚ)), mul_smul, h, smul_zero]
  rw [← one_smul B (KaehlerDifferential.D ℚ B x), ← hx, mul_smul, h2, smul_zero]

/-- `ℚ[ℤ/2]`, the coordinate Hopf algebra of `μ₂`. -/
abbrev Mu2 := AddMonoidAlgebra ℚ (ZMod 2)

/-- `[m]² = 1` in `ℚ[ℤ/2]`. -/
theorem single_mul_self (m : ZMod 2) :
    AddMonoidAlgebra.single m (1 : ℚ) * AddMonoidAlgebra.single m 1 = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, mul_one, show m + m = 0 by fin_cases m <;> rfl]
  rfl

/-- `Ω_{ℚ[ℤ/2]/ℚ} = 0`: `d` kills every element. -/
theorem kaehlerD_mu2 (a : Mu2) : KaehlerDifferential.D ℚ Mu2 a = 0 := by
  induction a using AddMonoidAlgebra.induction_on with
  | of m => exact kaehlerD_eq_zero_of_mul_self _ (single_mul_self m)
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x hx => rw [Derivation.map_smul, hx, smul_zero]

/-- `d(Δ a) = 0` in `Ω_{(ℚ[ℤ/2] ⊗ ℚ[ℤ/2])/ℚ}`: `Δ [m] = [m] ⊗ [m]` squares to `1`. -/
theorem kaehlerD_comul_mu2 (a : Mu2) :
    KaehlerDifferential.D ℚ (Mu2 ⊗[ℚ] Mu2) (Bialgebra.comulAlgHom ℚ Mu2 a) = 0 := by
  induction a using AddMonoidAlgebra.induction_on with
  | of m =>
    refine kaehlerD_eq_zero_of_mul_self _ ?_
    rw [← map_mul]
    erw [single_mul_self m]
    exact map_one _
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul r x hx => rw [map_smul, Derivation.map_smul, hx, smul_zero]

/-- The augmentation `DR_{μ₂} → O(μ₂)` of `⋀ Ω = ⋀ 0`, an isomorphism here. -/
abbrev formsToFunctions : ExteriorAlgebra Mu2 Ω[Mu2⁄ℚ] →ₐ[ℚ] Mu2 :=
  (ExteriorAlgebra.algebraMapInv (R := Mu2) (M := Ω[Mu2⁄ℚ])).restrictScalars ℚ

theorem map_dmu2_left {N : Type} [AddCommGroup N] [Module ℚ N] (g : Mu2 →ₗ[ℚ] N)
    (z : Mu2 ⊗[ℚ] Mu2) : TensorProduct.map (((ExteriorAlgebra.ι Mu2).restrictScalars ℚ) ∘ₗ
      (KaehlerDifferential.D ℚ Mu2).toLinearMap) g z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a b =>
    rw [TensorProduct.map_tmul]
    show ExteriorAlgebra.ι Mu2 (KaehlerDifferential.D ℚ Mu2 a) ⊗ₜ g b = 0
    rw [kaehlerD_mu2, map_zero, TensorProduct.zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

theorem map_dmu2_right {N : Type} [AddCommGroup N] [Module ℚ N] (g : Mu2 →ₗ[ℚ] N)
    (z : Mu2 ⊗[ℚ] Mu2) : TensorProduct.map g (((ExteriorAlgebra.ι Mu2).restrictScalars ℚ) ∘ₗ
      (KaehlerDifferential.D ℚ Mu2).toLinearMap) z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a b =>
    rw [TensorProduct.map_tmul]
    show g a ⊗ₜ ExteriorAlgebra.ι Mu2 (KaehlerDifferential.D ℚ Mu2 b) = 0
    rw [kaehlerD_mu2, map_zero, TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- Degenerate: `DR_{μ₂}` as a DG coalgebra, `H = μ₂ = Spec ℚ[ℤ/2]` (the group algebra of `ℤ/2`,
the Cartier dual of the constant group `ℤ/2`): `H` is étale over `ℚ`, so `Ω_{H/ℚ} = 0` and its
forms are its functions, `d = 0`, `Δ` is the comultiplication `Δ [m] = [m] ⊗ [m]` and `e^*` the
counit. Dimension zero: every law on forms holds because both sides vanish.
Catalogue: rt-def-de-rham-complex-h-dg-coalgebra. -/
def deRhamDGCoalgebra_mu2 : HopfAlgebra.DeRhamDGCoalgebra ℚ Mu2 :=
  { d := 0
    d_algebraMap := fun a => by rw [kaehlerD_mu2, map_zero, LinearMap.zero_apply]
    d_mul := fun p x y => by
      simp only [LinearMap.zero_apply, zero_mul, Int.reduceNeg, mul_zero, smul_zero, add_zero]
    d_comp_d := by simp only [LinearMap.comp_zero]
    comul := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ Mu2 _)
      (IsScalarTower.toAlgHom ℚ Mu2 _)).toLinearMap ∘ₗ
        (Bialgebra.comulAlgHom ℚ Mu2).toLinearMap ∘ₗ formsToFunctions.toLinearMap
    comul_algebraMap := fun a => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply]
      rw [ExteriorAlgebra.algebraMap_leftInverse]
    comul_ι := fun a => by
      rw [kaehlerD_mu2, map_zero, map_zero, map_dmu2_left, map_dmu2_right, add_zero]
    comul_algebraMap_mul := fun a x => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    comul_ι_mul := fun a x => by
      have h0 : ExteriorAlgebra.ι Mu2 (KaehlerDifferential.D ℚ Mu2 a) = 0 := by
        rw [kaehlerD_mu2, map_zero]
      rw [h0, zero_mul, map_zero]
      simp only [map_dmu2_left, map_dmu2_right, zero_mul, add_zero]
    counit := (Bialgebra.counitAlgHom ℚ Mu2).comp formsToFunctions
    counit_algebraMap := fun a => by
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
      rw [ExteriorAlgebra.algebraMap_leftInverse] }

end Mu2

section Gm

namespace Gm

open AddMonoidAlgebra

/-- `ℚ[ℤ] = ℚ[t, t⁻¹]`. -/
abbrev L := AddMonoidAlgebra ℚ ℤ

abbrev DRL := ExteriorAlgebra L Ω[L⁄ℚ]

theorem single_mul_single' (m n : ℤ) (c e : ℚ) :
    (single m c : L) * single n e = single (m + n) (c * e) := AddMonoidAlgebra.single_mul_single ..

/-- The Euler derivation `t d/dt` of `ℚ[t, t⁻¹]`, as a linear map. -/
def eulerLin : L →ₗ[ℚ] L :=
  (AddMonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap ∘ₗ
    Finsupp.lsum ℚ (fun n : ℤ => (n : ℚ) • Finsupp.lsingle (R := ℚ) (M := ℚ) n) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem eulerLin_single (n : ℤ) (c : ℚ) : eulerLin (single n c) = single n ((n : ℚ) * c) := by
  change (AddMonoidAlgebra.coeffLinearEquiv ℚ).symm (Finsupp.lsum ℚ _ (Finsupp.single n c)) = _
  rw [Finsupp.lsum_single]
  change (AddMonoidAlgebra.coeffLinearEquiv ℚ).symm ((n : ℚ) • Finsupp.single n c) = _
  rw [Finsupp.smul_single, smul_eq_mul]
  rfl

/-- The Euler derivation `t d/dt` of `ℚ[t, t⁻¹]`: `tⁿ ↦ n tⁿ`. -/
def euler : Derivation ℚ L L := Derivation.mk' eulerLin fun a b => by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul, map_zero, smul_eq_mul, mul_zero, add_zero]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, add_smul, smul_add]; abel
  | single m c =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero =>
      simp only [LaurentPolynomial.single_eq_C_mul_T, mul_zero, map_zero, smul_eq_mul, zero_mul,
        add_zero]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, smul_add, add_smul]; abel
    | single n e =>
      simp only [single_mul_single', eulerLin_single, smul_eq_mul]
      rw [add_comm n m, ← AddMonoidAlgebra.single_add]
      congr 1
      push_cast
      ring

theorem euler_single (n : ℤ) (c : ℚ) : euler (single n c) = single n ((n : ℚ) * c) :=
  eulerLin_single n c

theorem single_eq_smul (n : ℤ) (c : ℚ) : (single n c : L) = c • single n 1 := by
  rw [AddMonoidAlgebra.smul_single', mul_one]

/-- Two derivations of `ℚ[t, t⁻¹]` agreeing on `t` agree. -/
theorem derivation_ext {M : Type*} [AddCommGroup M] [Module L M] [Module ℚ M]
    [IsScalarTower ℚ L M] (δ₁ δ₂ : Derivation ℚ L M) (h : δ₁ (single 1 1) = δ₂ (single 1 1)) :
    δ₁ = δ₂ := by
  have key : ∀ δ : Derivation ℚ L M, δ (single (-1) 1) =
      -((single (-2) 1 : L) • δ (single 1 1)) := fun δ => by
    have h1 := δ.leibniz (single 1 1) (single (-1) 1)
    rw [single_mul_single', show (1 : ℤ) + -1 = 0 by norm_num, mul_one,
      show (single 0 1 : L) = 1 from rfl, Derivation.map_one_eq_zero] at h1
    have h2 := congrArg ((single (-1) 1 : L) • ·) h1
    simp only [smul_zero, smul_add, smul_smul, single_mul_single'] at h2
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, show (-1 : ℤ) + -1 = -2 by norm_num, mul_one,
      show (single 0 1 : L) = 1 from rfl, one_smul] at h2
    exact eq_neg_of_add_eq_zero_left h2.symm
  have hinv : δ₁ (single (-1) 1) = δ₂ (single (-1) 1) := by rw [key, key, h]
  have hs : ∀ n : ℤ, δ₁ (single n 1) = δ₂ (single n 1) := fun n => by
    induction n using Int.induction_on with
    | zero => exact (δ₁.map_one_eq_zero).trans δ₂.map_one_eq_zero.symm
    | succ i hi =>
      rw [← mul_one (1 : ℚ), ← single_mul_single', δ₁.leibniz, δ₂.leibniz, hi, h]
    | pred i hi =>
      rw [sub_eq_add_neg, ← mul_one (1 : ℚ), ← single_mul_single', δ₁.leibniz, δ₂.leibniz, hi,
        hinv]
  refine Derivation.ext fun a => ?_
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single n c => rw [single_eq_smul, Derivation.map_smul, Derivation.map_smul, hs]

/-- `θ = t⁻¹ dt`, the invariant `1`-form of `𝔾_m`. -/
def θ : Ω[L⁄ℚ] := (single (-1) 1 : L) • KaehlerDifferential.D ℚ L (single 1 1)

theorem kaehlerD_eq (a : L) : KaehlerDifferential.D ℚ L a = euler a • θ := by
  have := derivation_ext (KaehlerDifferential.D ℚ L)
    ((LinearMap.toSpanSingleton L _ θ).compDer euler) (by
      change _ = euler (single 1 1) • θ
      rw [euler_single, θ, smul_smul, single_mul_single']
      norm_num)
  rw [this]
  rfl

/-- The coordinate `f` of `ω = f θ`. -/
abbrev coord : Ω[L⁄ℚ] →ₗ[L] L := euler.liftKaehlerDifferential

theorem coord_smul_θ (ω : Ω[L⁄ℚ]) : coord ω • θ = ω := by
  have hx : ω ∈ Submodule.span L (Set.range (KaehlerDifferential.D ℚ L)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [Derivation.liftKaehlerDifferential_comp_D, kaehlerD_eq]
  | zero => rw [map_zero, zero_smul]
  | add y z _ _ hy hz => rw [map_add, add_smul, hy, hz]
  | smul a y _ hy => rw [map_smul, smul_eq_mul, mul_smul, hy]

theorem coord_D (a : L) : coord (KaehlerDifferential.D ℚ L a) = euler a :=
  Derivation.liftKaehlerDifferential_comp_D _ a

theorem ι_mul_ι (ω η : Ω[L⁄ℚ]) : ExteriorAlgebra.ι L ω * ExteriorAlgebra.ι L η = 0 := by
  rw [← coord_smul_θ ω, ← coord_smul_θ η]
  generalize coord ω = c
  generalize coord η = e
  rw [LinearMap.map_smul, LinearMap.map_smul, Algebra.smul_def, Algebra.smul_def, mul_assoc,
    ← mul_assoc (ExteriorAlgebra.ι L θ), ← Algebra.commutes e, mul_assoc, ExteriorAlgebra.ι_sq_zero,
    mul_zero, mul_zero]

theorem π0_ι (ω : Ω[L⁄ℚ]) : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι L ω) = 0 := by
  simp only [ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply]

theorem ιInv_algebraMap (a : L) : ExteriorAlgebra.ιInv (algebraMap L DRL a) = 0 := by
  simp only [ExteriorAlgebra.ιInv, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
    AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.sndHom_apply,
    TrivSqZeroExt.snd_inl]

theorem decompose (z : DRL) : z = algebraMap L _ (ExteriorAlgebra.algebraMapInv z) +
    ExteriorAlgebra.ι L (ExteriorAlgebra.ιInv z) := by
  have : ∃ (a : L) (ω : Ω[L⁄ℚ]), z = algebraMap L _ a + ExteriorAlgebra.ι L ω := by
    induction z using CliffordAlgebra.induction with
    | algebraMap a => exact ⟨a, 0, by rw [map_zero, add_zero]⟩
    | ι ω => exact ⟨0, ω, by rw [map_zero, zero_add]⟩
    | add x y hx hy =>
      obtain ⟨a, ω, rfl⟩ := hx
      obtain ⟨b, η, rfl⟩ := hy
      exact ⟨a + b, ω + η, by rw [map_add, map_add]; abel⟩
    | mul x y hx hy =>
      obtain ⟨a, ω, rfl⟩ := hx
      obtain ⟨b, η, rfl⟩ := hy
      refine ⟨a * b, a • η + b • ω, ?_⟩
      rw [add_mul, mul_add, mul_add, ι_mul_ι, add_zero, map_add, map_smul, map_smul, map_mul,
        Algebra.smul_def, Algebra.smul_def, ← Algebra.commutes b (ExteriorAlgebra.ι L ω)]
      abel
  obtain ⟨a, ω, rfl⟩ := this
  simp only [map_add, ExteriorAlgebra.algebraMap_leftInverse Ω[L⁄ℚ] a, π0_ι, ιInv_algebraMap,
    ExteriorAlgebra.ι_leftInverse ω, map_zero, add_zero, zero_add]

/-- Functions as forms. -/
abbrev fA : L →ₐ[ℚ] DRL := IsScalarTower.toAlgHom ℚ L DRL

/-- `a ↦ da`. -/
abbrev fD : L →ₗ[ℚ] DRL :=
  ((ExteriorAlgebra.ι L).restrictScalars ℚ) ∘ₗ (KaehlerDifferential.D ℚ L).toLinearMap

/-- `O(𝔾_m × 𝔾_m) → DR ⊗ DR`. -/
abbrev mapAA : L ⊗[ℚ] L →ₐ[ℚ] DRL ⊗[ℚ] DRL := Algebra.TensorProduct.map fA fA

abbrev θ₁ : DRL ⊗[ℚ] DRL := ExteriorAlgebra.ι L θ ⊗ₜ 1
abbrev θ₂ : DRL ⊗[ℚ] DRL := 1 ⊗ₜ ExteriorAlgebra.ι L θ

abbrev invol : DRL →ₐ[ℚ] DRL :=
  (CliffordAlgebra.involute (Q := (0 : QuadraticForm L Ω[L⁄ℚ]))).restrictScalars ℚ

theorem fD_eq (a : L) : fD a = fA (euler a) * ExteriorAlgebra.ι L θ := by
  change ExteriorAlgebra.ι L (KaehlerDifferential.D ℚ L a) = _
  rw [kaehlerD_eq, LinearMap.map_smul, Algebra.smul_def]
  rfl

theorem comul_single_one (n : ℤ) :
    Bialgebra.comulAlgHom ℚ L (single n 1) = single n 1 ⊗ₜ single n 1 := by
  rw [Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
  rfl

theorem map_fD_fA (a : L) : TensorProduct.map fD fA.toLinearMap (Bialgebra.comulAlgHom ℚ L a) =
    mapAA (Bialgebra.comulAlgHom ℚ L (euler a)) * θ₁ := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, zero_mul]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  | single n c =>
    rw [single_eq_smul, map_smul, map_smul, Derivation.map_smul, map_smul, map_smul,
      smul_mul_assoc]
    congr 1
    rw [comul_single_one, TensorProduct.map_tmul, fD_eq, euler_single, mul_one,
      single_eq_smul n (n : ℚ), map_smul, map_smul, map_smul, comul_single_one,
      Algebra.TensorProduct.map_tmul, smul_mul_assoc, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.smul_tmul']
    rfl

theorem map_fA_fD (a : L) : TensorProduct.map fA.toLinearMap fD (Bialgebra.comulAlgHom ℚ L a) =
    mapAA (Bialgebra.comulAlgHom ℚ L (euler a)) * θ₂ := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, zero_mul]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  | single n c =>
    rw [single_eq_smul, map_smul, map_smul, Derivation.map_smul, map_smul, map_smul,
      smul_mul_assoc]
    congr 1
    rw [comul_single_one, TensorProduct.map_tmul, fD_eq, euler_single, mul_one,
      single_eq_smul n (n : ℚ), map_smul, map_smul, map_smul, comul_single_one,
      Algebra.TensorProduct.map_tmul, smul_mul_assoc, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact TensorProduct.tmul_smul _ _ _

theorem θ₁_comm (z : L ⊗[ℚ] L) : θ₁ * mapAA z = mapAA z * θ₁ := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    congr 1
    exact (Algebra.commutes a _).symm
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]

theorem θ₂_comm (z : L ⊗[ℚ] L) : θ₂ * mapAA z = mapAA z * θ₂ := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    congr 1
    exact (Algebra.commutes b _).symm
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]

theorem invol_mapAA (z : L ⊗[ℚ] L) :
    Algebra.TensorProduct.map invol (AlgHom.id ℚ DRL) (mapAA z) = mapAA z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    congr 1
    exact CliffordAlgebra.involute.commutes a
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The ring identity behind the Koszul law of the model. -/
theorem koszul_aux {R : Type*} [Ring R] (P B C t₁ t₂ : R) (c₁ : t₁ * B = B * t₁)
    (c₂ : t₂ * B = B * t₂) (c₃ : t₁ * C = C * t₁) (c₄ : t₂ * C = C * t₂) (s₁ : t₁ * t₁ = 0)
    (s₂ : t₂ * t₂ = 0) (s₃ : t₁ * t₂ = t₂ * t₁) (pb : P * B = B * P) :
    B * P * (t₁ + t₂) = P * t₁ * (B + C * (t₁ + t₂)) + P * t₂ * (B + C * (-t₁ + t₂)) := by
  calc B * P * (t₁ + t₂) = P * B * t₁ + P * B * t₂ := by rw [← pb]; noncomm_ring
    _ = P * (t₁ * B) + P * (t₁ * C) * t₁ + P * (t₁ * C) * t₂ + P * (t₂ * B) -
        P * (t₂ * C) * t₁ + P * (t₂ * C) * t₂ := by
      rw [c₁, c₂, c₃, c₄]
      have e₁ : P * (C * t₁) * t₁ = P * C * (t₁ * t₁) := by noncomm_ring
      have e₂ : P * (C * t₂) * t₂ = P * C * (t₂ * t₂) := by noncomm_ring
      have e₃ : P * (C * t₁) * t₂ = P * C * (t₁ * t₂) := by noncomm_ring
      have e₄ : P * (C * t₂) * t₁ = P * C * (t₂ * t₁) := by noncomm_ring
      rw [e₁, e₂, e₃, e₄, s₁, s₂, s₃]
      noncomm_ring
    _ = _ := by noncomm_ring

/-- The model's comultiplication `f + g θ ↦ Δf + Δg (θ ⊗ 1 + 1 ⊗ θ)`. -/
def comulGm : DRL →ₗ[ℚ] DRL ⊗[ℚ] DRL :=
  mapAA.toLinearMap ∘ₗ (Bialgebra.comulAlgHom ℚ L).toLinearMap ∘ₗ
      (ExteriorAlgebra.algebraMapInv.toLinearMap.restrictScalars ℚ) +
    LinearMap.mulRight ℚ (θ₁ + θ₂) ∘ₗ mapAA.toLinearMap ∘ₗ
      (Bialgebra.comulAlgHom ℚ L).toLinearMap ∘ₗ (coord.restrictScalars ℚ) ∘ₗ
        (ExteriorAlgebra.ιInv.restrictScalars ℚ)

theorem comulGm_apply (z : DRL) : comulGm z =
    mapAA (Bialgebra.comulAlgHom ℚ L (ExteriorAlgebra.algebraMapInv z)) +
      mapAA (Bialgebra.comulAlgHom ℚ L (coord (ExteriorAlgebra.ιInv z))) * (θ₁ + θ₂) := rfl

theorem comulGm_decomp (a : L) (ω : Ω[L⁄ℚ]) :
    comulGm (algebraMap L _ a + ExteriorAlgebra.ι L ω) =
      mapAA (Bialgebra.comulAlgHom ℚ L a) +
        mapAA (Bialgebra.comulAlgHom ℚ L (coord ω)) * (θ₁ + θ₂) := by
  rw [comulGm_apply]
  simp only [map_add, ExteriorAlgebra.algebraMap_leftInverse Ω[L⁄ℚ] a, π0_ι, ιInv_algebraMap,
    ExteriorAlgebra.ι_leftInverse ω, map_zero, add_zero, zero_add]

theorem π0_of_mem {p : ℕ} (hp : p ≠ 0) (x : ⋀[L]^p Ω[L⁄ℚ]) :
    ExteriorAlgebra.algebraMapInv (x : DRL) = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have hx : (x : DRL) ∈ LinearMap.range (ExteriorAlgebra.ι L (M := Ω[L⁄ℚ])) *
      LinearMap.range (ExteriorAlgebra.ι L (M := Ω[L⁄ℚ])) ^ q := by
    rw [← pow_succ']; exact x.2
  refine Submodule.mul_induction_on hx ?_ ?_
  · rintro _ ⟨ω, rfl⟩ y _; rw [map_mul, π0_ι, zero_mul]
  · intro y z hy hz; rw [map_add, hy, hz, add_zero]

theorem ι_mul (m : Ω[L⁄ℚ]) (z : DRL) : ExteriorAlgebra.ι L m * z =
    algebraMap L _ (ExteriorAlgebra.algebraMapInv z) * ExteriorAlgebra.ι L m := by
  conv_lhs => rw [decompose z]
  rw [mul_add, ι_mul_ι, add_zero]
  exact (Algebra.commutes _ _).symm

theorem mul_ι (z : DRL) (m : Ω[L⁄ℚ]) : z * ExteriorAlgebra.ι L m =
    algebraMap L _ (ExteriorAlgebra.algebraMapInv z) * ExteriorAlgebra.ι L m := by
  conv_lhs => rw [decompose z]
  rw [add_mul, ι_mul_ι, add_zero]

theorem comulGm_ι (ω : Ω[L⁄ℚ]) :
    comulGm (ExteriorAlgebra.ι L ω) = mapAA (Bialgebra.comulAlgHom ℚ L (coord ω)) * (θ₁ + θ₂) := by
  have := comulGm_decomp 0 ω
  simp only [map_zero, zero_add] at this
  exact this

theorem comulGm_algebraMap (a : L) :
    comulGm (algebraMap L _ a) = mapAA (Bialgebra.comulAlgHom ℚ L a) := by
  have := comulGm_decomp a 0
  simp only [map_zero, zero_mul, add_zero] at this
  exact this

theorem invol_Θ : Algebra.TensorProduct.map invol (AlgHom.id ℚ DRL) (θ₁ + θ₂) = -θ₁ + θ₂ := by
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    AlgHom.restrictScalars_apply, CliffordAlgebra.involute_ι, map_one, map_one,
    TensorProduct.neg_tmul]
  rfl

theorem θ₁_sq : θ₁ * θ₁ = 0 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_sq_zero, TensorProduct.zero_tmul]

theorem θ₂_sq : θ₂ * θ₂ = 0 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero]

theorem θ₁_θ₂ : θ₁ * θ₂ = θ₂ * θ₁ := by
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem mapAA_comm (z w : L ⊗[ℚ] L) : mapAA z * mapAA w = mapAA w * mapAA z := by
  rw [← map_mul, mul_comm, map_mul]

/-- Model: `DR_{𝔾_m}`, `𝔾_m = Spec ℚ[t, t⁻¹]`. -/
def modelGm : HopfAlgebra.DeRhamDGCoalgebra ℚ L where
  d := fD ∘ₗ (ExteriorAlgebra.algebraMapInv.toLinearMap.restrictScalars ℚ)
  d_algebraMap a := by
    change ExteriorAlgebra.ι L (KaehlerDifferential.D ℚ L
      (ExteriorAlgebra.algebraMapInv (algebraMap L DRL a))) = _
    rw [ExteriorAlgebra.algebraMap_leftInverse]
  d_mul p x y := by
    change ExteriorAlgebra.ι L (KaehlerDifferential.D ℚ L
        (ExteriorAlgebra.algebraMapInv ((x : DRL) * y))) =
      ExteriorAlgebra.ι L (KaehlerDifferential.D ℚ L (ExteriorAlgebra.algebraMapInv (x : DRL))) *
          y + (-1 : ℤ) ^ p • ((x : DRL) * ExteriorAlgebra.ι L (KaehlerDifferential.D ℚ L
            (ExteriorAlgebra.algebraMapInv y)))
    rw [ι_mul, mul_ι (x : DRL), map_mul, Derivation.leibniz, map_add, LinearMap.map_smul,
      LinearMap.map_smul, Algebra.smul_def, Algebra.smul_def]
    rcases eq_or_ne p 0 with rfl | hp
    · rw [pow_zero, one_smul]
      try exact add_comm _ _
    · rw [π0_of_mem hp x]
      simp only [map_zero, zero_mul, mul_zero, add_zero, Int.reduceNeg, smul_zero]
  d_comp_d := LinearMap.ext fun x => by
    change fD (ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι L _)) = 0
    rw [π0_ι, map_zero]
  comul := comulGm
  comul_algebraMap a := comulGm_algebraMap a
  comul_ι a := by rw [comulGm_ι, coord_D, map_fD_fA, map_fA_fD, mul_add]
  comul_algebraMap_mul a x := by
    conv_lhs => rw [decompose x]
    conv_rhs => rw [decompose x]
    rw [mul_add, ← map_mul, ← Algebra.smul_def, ← LinearMap.map_smul, comulGm_decomp,
      comulGm_decomp, comulGm_algebraMap, map_smul, smul_eq_mul, map_mul, map_mul, map_mul,
      map_mul]
    simp only [mul_add, mul_assoc]
  comul_ι_mul a x := by
    have h1 : ExteriorAlgebra.ι L (KaehlerDifferential.D ℚ L a) * x =
        ExteriorAlgebra.ι L (ExteriorAlgebra.algebraMapInv x • KaehlerDifferential.D ℚ L a) := by
      rw [ι_mul, LinearMap.map_smul, Algebra.smul_def]
    rw [h1, comulGm_ι, coord.map_smul, coord_D, smul_eq_mul, map_fD_fA, map_fA_fD,
      comulGm_apply x, map_add (Algebra.TensorProduct.map invol (AlgHom.id ℚ DRL)),
      map_mul (Algebra.TensorProduct.map invol (AlgHom.id ℚ DRL)), invol_mapAA, invol_mapAA,
      invol_Θ, map_mul, map_mul]
    exact koszul_aux _ _ _ θ₁ θ₂ (θ₁_comm _) (θ₂_comm _) (θ₁_comm _) (θ₂_comm _) θ₁_sq θ₂_sq
      θ₁_θ₂ (mapAA_comm _ _)
  counit := (Bialgebra.counitAlgHom ℚ L).comp (ExteriorAlgebra.algebraMapInv.restrictScalars ℚ)
  counit_algebraMap a := by
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
    rw [ExteriorAlgebra.algebraMap_leftInverse]

end Gm

/-- `DR_{𝔾_m}` as a DG coalgebra, `𝔾_m = Spec ℚ[t, t⁻¹]` (`AddMonoidAlgebra ℚ ℤ`, Mathlib's
Hopf algebra): forms `f + g θ`, `θ = t⁻¹dt`, `d(f + g θ) = df = (t ∂_t f) θ`,
`Δ(f + g θ) = Δf + Δg (θ ⊗ 1 + 1 ⊗ θ)`, `e^*(f + g θ) = ε f`.
Catalogue: rt-def-de-rham-complex-h-dg-coalgebra. -/
def inhabitant_DeRhamDGCoalgebra : HopfAlgebra.DeRhamDGCoalgebra ℚ Gm.L := Gm.modelGm

/-- On `𝔾_m`, `d t = dt ≠ 0` for every de Rham DG coalgebra: the coordinate is not closed.
Catalogue: rt-def-de-rham-complex-h-dg-coalgebra. -/
theorem deRham_d_coordinate_ne_zero_gm (D : HopfAlgebra.DeRhamDGCoalgebra ℚ Gm.L) :
    D.d (algebraMap Gm.L _ (AddMonoidAlgebra.single 1 1)) ≠ 0 := by
  rw [D.d_algebraMap, Ne, ExteriorAlgebra.ι_eq_zero_iff]
  intro h
  have h' := congrArg Gm.coord h
  rw [Gm.coord_D, Gm.euler_single, map_zero, AddMonoidAlgebra.single_eq_zero] at h'
  norm_num at h'

/-- On `𝔾_m`, `Δ(dt) = dt ⊗ t + t ⊗ dt` (`t` is grouplike).
Catalogue: rt-def-de-rham-complex-h-dg-coalgebra. -/
theorem deRham_comul_dt_gm (D : HopfAlgebra.DeRhamDGCoalgebra ℚ Gm.L) :
    D.comul (ExteriorAlgebra.ι Gm.L (KaehlerDifferential.D ℚ Gm.L (AddMonoidAlgebra.single 1 1))) =
      ExteriorAlgebra.ι Gm.L (KaehlerDifferential.D ℚ Gm.L (AddMonoidAlgebra.single 1 1)) ⊗ₜ
          algebraMap Gm.L _ (AddMonoidAlgebra.single 1 1) +
        algebraMap Gm.L _ (AddMonoidAlgebra.single 1 1) ⊗ₜ
          ExteriorAlgebra.ι Gm.L (KaehlerDifferential.D ℚ Gm.L (AddMonoidAlgebra.single 1 1)) := by
  rw [D.comul_ι, Gm.comul_single_one, TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

end Gm

end ParahoricSanity
