import Canon.AlgebraicGeometry.FarguesFontaine.PhiModule.Lattice
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Canon.Models.LaurentFrobenius

universe u v

open CategoryTheory Limits

namespace FarguesFontaine

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] (ϖ : O)

namespace LatticeData

variable {C : Type u} [Category.{v} C] (D : LatticeData C)

/-- The zero submodule is not in `Latt(E_η)(S')` when `H⁰(Y_(0,r](S'), E_η) ≠ 0`.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem bot_not_mem_lattices (S : Cᵒᵖ) [Nontrivial (D.sections.obj S)] :
    (⊥ : Submodule (D.ring.obj S) (D.sections.obj S)) ∉ D.lattices S := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : D.sections.obj S)
  obtain ⟨t, rfl⟩ := h.equiv.surjective x
  refine hx ?_
  clear hx
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero, map_zero]
  | add y z hy hz => rw [map_add, hy, hz, add_zero]

/-- Lattices are `Φ`-stable: `span Φ(N) = N` gives `Φ(N) ⊆ N`.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem frob_mem_of_mem_lattices {S : Cᵒᵖ} {N : Submodule (D.ring.obj S) (D.sections.obj S)}
    (hN : N ∈ D.lattices S) {x : D.sections.obj S} (hx : x ∈ N) : (D.frob.app S).hom x ∈ N :=
  hN.2.2.1 ▸ Submodule.subset_span ⟨x, hx, rfl⟩

/-- `Latt(E_η)` sends the identity to the identity.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem pullback_id (S : Cᵒᵖ) (N : Submodule (D.ring.obj S) (D.sections.obj S)) :
    D.pullback (𝟙 S) N = N := by
  simp only [LatticeData.pullback, CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id,
    AddMonoidHom.id_apply, Set.image_id', Submodule.span_coe_eq_restrictScalars,
    Submodule.restrictScalars_self]

/-- When restriction `O(Y_[0,r](S')) → O(Y_(0,r](S'))` is bijective and `H⁰(Y_(0,r](S'), E_η)` is
finite projective, the whole module is a lattice: `Latt(E_η)(S')` is nonempty.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem top_mem_lattices (S : Cᵒᵖ) (hres : Function.Bijective (D.res.app S).hom)
    [Module.Finite (D.ringη.obj S) (D.sections.obj S)]
    [Module.Projective (D.ringη.obj S) (D.sections.obj S)] :
    (⊤ : Submodule (D.ring.obj S) (D.sections.obj S)) ∈ D.lattices S := by
  let e := RingEquiv.ofBijective (D.res.app S).hom hres
  have he : ∀ a : D.ringη.obj S, (D.res.app S).hom (e.symm a) = a := e.apply_symm_apply
  have := RingHomInvPair.of_ringEquiv_symm e
  have := RingHomInvPair.of_ringEquiv e
  let id' : D.sections.obj S →ₛₗ[(e.symm : D.ringη.obj S →+* D.ring.obj S)] D.sections.obj S :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        show a • x = (D.res.app S).hom (e.symm a) • x
        rw [he] }
  let idE : D.sections.obj S ≃ₛₗ[(e.symm : D.ringη.obj S →+* D.ring.obj S)] D.sections.obj S :=
    { id' with
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin : Module.Finite (D.ring.obj S) (D.sections.obj S) :=
    Module.Finite.of_surjective id' Function.surjective_id
  have hproj : Module.Projective (D.ring.obj S) (D.sections.obj S) :=
    Module.Projective.of_equiv idE
  refine ⟨inferInstance, Module.Projective.of_equiv' Submodule.topEquiv.symm, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := D.frob_linearization S
    have hspan : Submodule.span (D.ringη.obj S) (Set.range (D.frob.app S).hom) = ⊤ := by
      set P := Submodule.span (D.ringη.obj S) (Set.range (D.frob.app S).hom)
      have h0 : φ.hom ≫ ModuleCat.ofHom P.mkQ = 0 := ModuleCat.ExtendScalars.hom_ext fun m => by
        show P.mkQ (φ.hom.hom (TensorProduct.tmul (D.ringη.obj S) (M := (ModuleCat.restrictScalars
          (D.frobInvη.app S).hom).obj (ModuleCat.of _ (D.ringη.obj S))) (1 : D.ringη.obj S) m)) = 0
        rw [hφ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨m, rfl⟩
      refine eq_top_iff.2 fun y _ => ?_
      have h1 : P.mkQ (φ.hom.hom (φ.inv.hom y)) = 0 :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0) (φ.inv.hom y)
      rwa [show φ.hom.hom (φ.inv.hom y) = y from φ.toLinearEquiv.apply_symm_apply y,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    rw [Submodule.top_coe, Set.image_univ, ← Submodule.restrictScalars_span _ _ hres.2, hspan,
      Submodule.restrictScalars_top]
  · refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g => ?_
    let g' : D.sections.obj S →ₗ[D.ringη.obj S] Q :=
      { toFun := fun x => g ⟨x, trivial⟩
        map_add' := fun x y => map_add g ⟨x, trivial⟩ ⟨y, trivial⟩
        map_smul' := fun a x => by
          have : (⟨a • x, trivial⟩ : (⊤ : Submodule (D.ring.obj S) (D.sections.obj S))) =
              e.symm a • ⟨x, trivial⟩ := Subtype.ext (by
                show a • x = (D.res.app S).hom (e.symm a) • x
                rw [he])
          rw [RingHom.id_apply, this]
          refine (g.map_smul _ _).trans ?_
          rw [← algebraMap_smul (D.ringη.obj S)]
          show (D.res.app S).hom (e.symm a) • _ = _
          rw [he] }
    refine ⟨g', LinearMap.ext fun _ => rfl, fun g'' hg'' => LinearMap.ext fun x => ?_⟩
    exact LinearMap.congr_fun hg'' ⟨x, trivial⟩

/-- The rank-one `φ⁻¹`-module on the punctured disc: a toy analogue, not the source's
`Y_(0,r](S)`: the unit `φ⁻¹`-module, `E_η = O` with `Φ = φ⁻¹`. Degenerate: the module fields hold
for any ring maps. Here `φ⁻¹` moves the coordinate `X` of the puncture. The source gives no such
example; the definition imitates the setting of Scholze–Weinstein, *Berkeley lectures on p-adic
geometry*, Lecture 22, Corollary 22.3.3 (p. 209), on lattices in a `φ⁻¹`-module `E_η`.
Over the sequence `ℕᵒᵖ`, whose transition maps are the Frobenius lift: `O(Y_[0,r])` is `ℚ[X]`,
`O(Y_(0,r])` is `ℚ[X, X⁻¹]` (the affine line punctured at `X = 0`), restriction is the inclusion,
which is injective and not onto, `φ⁻¹` is `X ↦ X²`, and `E_η` is `ℚ[X, X⁻¹]`, free of rank one,
with `Φ = φ⁻¹`. -/
noncomputable def laurentPhi : LatticeData.{0, 0} ℕ where
  ring := LaurentFrobenius.ring
  ringη := LaurentFrobenius.ringη
  res := LaurentFrobenius.res
  res_injective := LaurentFrobenius.res_injective
  frobInv := LaurentFrobenius.frobInv
  frobInvη := LaurentFrobenius.frobInvη
  res_frobInvη := LaurentFrobenius.res_frobInvη
  sections := LaurentFrobenius.sections
  module := LaurentFrobenius.module
  sections_finite := LaurentFrobenius.sections_finite
  sections_projective := LaurentFrobenius.sections_projective
  map_smul := LaurentFrobenius.map_smul
  frob := LaurentFrobenius.frob
  frob_smul := LaurentFrobenius.frob_smul
  frob_linearization := LaurentFrobenius.frob_linearization
  sections_cartesian := LaurentFrobenius.sections_cartesian

/-- Identification: restriction sends the coordinate `X` of `ℚ[X]` to `T 1` in `ℚ[X, X⁻¹]`. -/
theorem laurentPhi_res_X (S : ℕᵒᵖ) :
    (laurentPhi.res.app S).hom Polynomial.X = LaurentPolynomial.T 1 :=
  Polynomial.toLaurent_X

/-- Identification: `Φ` sends the generator `T 1` to `T 2`. -/
theorem laurentPhi_frob_T (S : ℕᵒᵖ) :
    (laurentPhi.frob.app S).hom (LaurentPolynomial.T 1) = LaurentPolynomial.T 2 :=
  LaurentFrobenius.frobLaurent_T 1

/-- Separation from the bijective regime of `top_mem_lattices`: restriction to the punctured
disc is not surjective, `X⁻¹` is not a polynomial. -/
theorem laurentPhi_res_not_surjective (S : ℕᵒᵖ) :
    ¬ Function.Surjective (laurentPhi.res.app S).hom := fun h =>
  (h (LaurentPolynomial.T (-1))).elim LaurentFrobenius.T_neg_one_not_mem_range

/-- Separation: `Φ` is not the identity. -/
theorem laurentPhi_frob_ne_id : laurentPhi.frob ≠ 𝟙 _ := fun h =>
  LaurentFrobenius.frobLaurent_T_one_ne (by
    have := congrArg (fun g => (g.app (Opposite.op 0)).hom (LaurentPolynomial.T 1)) h
    exact this)

/-- The inclusion `ℚ[X] → ℚ[X, X⁻¹]` as a map of `ℚ[X]`-modules into the sections. -/
noncomputable def laurentPhiLatticeMap (S : ℕᵒᵖ) :
    laurentPhi.ring.obj S →ₗ[laurentPhi.ring.obj S] laurentPhi.sections.obj S :=
  Algebra.linearMap (laurentPhi.ring.obj S) (laurentPhi.ringη.obj S)

/-- One point of `Latt(E_η)` at the term. This is not the source's assertion, which is a
parametrization of lattices (Corollary 22.3.3); here `X ℚ[X]`, the analogue of `pL`, is not a
lattice.
Here `ℚ[X] ⊆ ℚ[X, X⁻¹]`, the sections of the extension `E' = O_{Y_[0,r]}` of `E_η`,
is a lattice: one point of `Latt(E_η)` at every stage; the proof uses only that `E_η` is the unit
module. -/
theorem laurentPhi_range_mem_lattices (S : ℕᵒᵖ) :
    LinearMap.range (laurentPhiLatticeMap S) ∈ laurentPhi.lattices S := by
  have hinj : Function.Injective (laurentPhiLatticeMap S) := LaurentFrobenius.res_injective S
  let e := LinearEquiv.ofInjective _ hinj
  refine ⟨Module.Finite.equiv e, Module.Projective.of_equiv e, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, ⟨a, rfl⟩, rfl⟩
      exact ⟨LaurentFrobenius.frobPoly a, (RingHom.congr_fun LaurentFrobenius.toLaurent_frob a)⟩
    · rintro _ ⟨a, rfl⟩
      have h1 : laurentPhiLatticeMap S a = a • laurentPhiLatticeMap S 1 := by
        rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
      rw [h1]
      refine Submodule.smul_mem _ a (Submodule.subset_span ⟨_, ⟨1, rfl⟩, ?_⟩)
      show LaurentFrobenius.frobLaurent (Polynomial.toLaurent 1) = Polynomial.toLaurent 1
      rw [map_one, map_one]
  · have hf : IsBaseChange (laurentPhi.ringη.obj S) (laurentPhiLatticeMap S) :=
      IsBaseChange.linearMap (laurentPhi.ring.obj S) (laurentPhi.ringη.obj S)
    have h : (LinearMap.range (laurentPhiLatticeMap S)).subtype =
        (laurentPhiLatticeMap S).comp e.symm.toLinearMap :=
      LinearMap.ext fun x => (LinearEquiv.ofInjective_symm_apply (f := laurentPhiLatticeMap S)
        (h := hinj) x).symm
    rw [h]
    exact IsBaseChange.comp_equiv e.symm _ hf

/-- The sections element `T 1`, that is `X`, of `ℚ[X, X⁻¹]`. -/
noncomputable def laurentPhiX (S : ℕᵒᵖ) : laurentPhi.sections.obj S :=
  (LaurentPolynomial.T 1 : LaurentPolynomial ℚ)

/-- A non-example peculiar to this model (in the source `pL` is a lattice): the submodule
`X ℚ[X]` is not a lattice, because `Φ(X ℚ[X])` spans only `X² ℚ[X]`: the clause `span Φ(N) = N`
of `lattices` bites here, because `φ⁻¹` moves `X`; this is no analogue of the source, where `p L`
is again a lattice in `L_η`. -/
theorem laurentPhi_span_X_not_mem_lattices (S : ℕᵒᵖ) :
    Submodule.span (laurentPhi.ring.obj S) {laurentPhiX S} ∉ laurentPhi.lattices S := by
  rintro ⟨-, -, hspan, -⟩
  have hle : Submodule.span (laurentPhi.ring.obj S) ((laurentPhi.frob.app S).hom ''
      Submodule.span (laurentPhi.ring.obj S) {laurentPhiX S}) ≤
        Submodule.span (laurentPhi.ring.obj S)
          {(show laurentPhi.sections.obj S from LaurentPolynomial.T 2)} := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    refine Submodule.mem_span_singleton.2 ⟨LaurentFrobenius.frobPoly a, ?_⟩
    exact (LaurentFrobenius.frobLaurent_toLaurent_mul_T a).symm
  have hX : laurentPhiX S ∈ Submodule.span (laurentPhi.ring.obj S)
      ((laurentPhi.frob.app S).hom '' Submodule.span (laurentPhi.ring.obj S) {laurentPhiX S}) := by
    rw [hspan]
    exact Submodule.mem_span_singleton_self _
  have h1 := hle hX
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  exact LaurentFrobenius.toLaurent_mul_T_two_ne a ha

/-- The zero submodule is not a lattice, since `ℚ[X, X⁻¹] ≠ 0`. -/
theorem laurentPhi_bot_not_mem_lattices (S : ℕᵒᵖ) :
    (⊥ : Submodule (laurentPhi.ring.obj S) (laurentPhi.sections.obj S)) ∉
      laurentPhi.lattices S :=
  haveI : Nontrivial (laurentPhi.sections.obj S) :=
    inferInstanceAs (Nontrivial (LaurentPolynomial ℚ))
  laurentPhi.bot_not_mem_lattices S

/-- `Latt(E_η)` on maps at the term: pulling back the lattice `ℚ[X]` along a transition map gives
the lattice `ℚ[X]` again, so the point is compatible with pullback. The proof uses only
naturality of `res` and `map_one`, so it holds at every unit datum. -/
theorem laurentPhi_pullback_range {S S' : ℕᵒᵖ} (f : S ⟶ S') :
    laurentPhi.pullback f (LinearMap.range (laurentPhiLatticeMap S)) =
      LinearMap.range (laurentPhiLatticeMap S') := by
  apply le_antisymm
  · rw [LatticeData.pullback, Submodule.span_le]
    rintro _ ⟨x, ⟨a, rfl⟩, rfl⟩
    exact ⟨(laurentPhi.ring.map f).hom a,
      congrArg (fun g => CommRingCat.Hom.hom g a) (laurentPhi.res.naturality f)⟩
  · rintro _ ⟨a, rfl⟩
    have h1 : laurentPhiLatticeMap S' a = a • laurentPhiLatticeMap S' 1 := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [h1]
    refine Submodule.smul_mem _ a (Submodule.subset_span ⟨_, ⟨1, rfl⟩, ?_⟩)
    show (laurentPhi.ringη.map f).hom ((laurentPhi.res.app S).hom 1) =
      (laurentPhi.res.app S').hom 1
    rw [map_one, map_one, map_one]

section ShearPhi

open Polynomial LaurentPolynomial

/-- The rank-two `φ⁻¹`-module `(ℚ[X][t, t⁻¹]², Φ = b ∘ φ⁻¹)`, `b = [[1, 1], [0, 1]]`: a toy
analogue, not the source's `Y_(0,r](S)`. Here `φ⁻¹` fixes the coordinate `t`
of the puncture and is `X ↦ X²` on the coefficients, and the linearization of `Φ` is an
isomorphism through `b⁻¹`. `sections_cartesian` is the canonical `B ⊗_A A² ≅ B²`, true of any
ring map. Not formalized: that `E_η` is not the unit module squared, nor that `φ⁻¹ ≠ 𝟙`. Over the
sequence `ℕᵒᵖ`, whose transition maps are the Frobenius lift: `O(Y_[0,r])` is `ℚ[X][t]`,
`O(Y_(0,r])` is `ℚ[X][t, t⁻¹]`, restriction is the inclusion, and `E_η` is free of rank two. -/
noncomputable def shearPhi : LatticeData.{0, 0} ℕ where
  ring := LaurentFrobenius.ringT
  ringη := LaurentFrobenius.ringTη
  res := LaurentFrobenius.resT
  res_injective := LaurentFrobenius.resT_injective
  frobInv := LaurentFrobenius.frobInvT
  frobInvη := LaurentFrobenius.frobInvTη
  res_frobInvη := LaurentFrobenius.resT_frobInvTη
  sections := LaurentFrobenius.sectionsT
  module := LaurentFrobenius.moduleT
  sections_finite := LaurentFrobenius.sectionsT_finite
  sections_projective := LaurentFrobenius.sectionsT_projective
  map_smul := LaurentFrobenius.map_smulT
  frob := LaurentFrobenius.frobT
  frob_smul := LaurentFrobenius.frobT_smul
  frob_linearization := LaurentFrobenius.frobT_linearization
  sections_cartesian := LaurentFrobenius.sectionsT_cartesian

/-- Identification: restriction sends the coordinate `t` of `ℚ[X][t]` to `T 1`, and `φ⁻¹`
fixes it. -/
theorem shearPhi_res_t (S : ℕᵒᵖ) :
    (shearPhi.res.app S).hom Polynomial.X = T 1 ∧ (shearPhi.frobInvη.app S).hom (T 1) = T 1 :=
  ⟨Polynomial.toLaurent_X, LaurentFrobenius.frobLaurentT_T 1⟩

/-- Identification: `Φ` sends the basis vector `(0, 1)` to `(1, 1)`, so `Φ` is not `φ⁻¹` on
the coordinates. -/
theorem shearPhi_frob_e1 (S : ℕᵒᵖ) :
    (shearPhi.frob.app S).hom (show shearPhi.sections.obj S from ![0, 1]) =
      (show shearPhi.sections.obj S from ![1, 1]) :=
  funext (Fin.forall_fin_two.2 ⟨by
    show LaurentFrobenius.frobLaurentT 0 + LaurentFrobenius.frobLaurentT 1 = 1
    rw [map_zero, map_one, zero_add], map_one LaurentFrobenius.frobLaurentT⟩)

/-- `tⁿ ℚ[X][t]² ⊆ ℚ[X][t, t⁻¹]²`, as a map of `ℚ[X][t]`-modules into the sections. -/
noncomputable def shearPhiLatticeMap (S : ℕᵒᵖ) (n : ℤ) :
    (Fin 2 → shearPhi.ring.obj S) →ₗ[shearPhi.ring.obj S] shearPhi.sections.obj S where
  toFun a i := (show shearPhi.ringη.obj S from T n) * (shearPhi.res.app S).hom (a i)
  map_add' a b := funext fun i => by
    show (show shearPhi.ringη.obj S from T n) * (shearPhi.res.app S).hom (a i + b i) =
      (show shearPhi.ringη.obj S from T n) * (shearPhi.res.app S).hom (a i) +
        (show shearPhi.ringη.obj S from T n) * (shearPhi.res.app S).hom (b i)
    rw [map_add, mul_add]
  map_smul' c a := funext fun i => by
    show (show shearPhi.ringη.obj S from T n) * (shearPhi.res.app S).hom (c * a i) =
      (shearPhi.res.app S).hom c *
        ((show shearPhi.ringη.obj S from T n) * (shearPhi.res.app S).hom (a i))
    rw [map_mul, mul_left_comm]

/-- `Φ` on the lattice `tⁿ ℚ[X][t]²`: `Φ(tⁿ (a, b)) = tⁿ (φ⁻¹ a + φ⁻¹ b, φ⁻¹ b)`. -/
theorem shearPhi_frob_latticeMap (S : ℕᵒᵖ) (n : ℤ) (a : Fin 2 → shearPhi.ring.obj S) :
    (shearPhi.frob.app S).hom (shearPhiLatticeMap S n a) =
      shearPhiLatticeMap S n ![(shearPhi.frobInv.app S).hom (a 0) +
        (shearPhi.frobInv.app S).hom (a 1), (shearPhi.frobInv.app S).hom (a 1)] :=
  LaurentFrobenius.frobPair_T_mul n a

/-- First theorem at the term: for every `n : ℤ`, `tⁿ ℚ[X][t]²` is a lattice: `Latt(E_η)` has a
point `tⁿ N` at every stage for every `n`, where `N = ℚ[X][t]²`. -/
theorem shearPhi_lattice_mem_lattices (S : ℕᵒᵖ) (n : ℤ) :
    LinearMap.range (shearPhiLatticeMap S n) ∈ shearPhi.lattices S := by
  have hinj : Function.Injective (shearPhiLatticeMap S n) := fun a b h => funext fun i =>
    shearPhi.res_injective S ((isUnit_T n).mul_left_cancel (congrFun h i))
  let e := LinearEquiv.ofInjective _ hinj
  refine ⟨Module.Finite.equiv e, Module.Projective.of_equiv e, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, ⟨a, rfl⟩, rfl⟩
      exact ⟨_, (shearPhi_frob_latticeMap S n a).symm⟩
    · rintro _ ⟨a, rfl⟩
      have h0 : shearPhiLatticeMap S n ![1, 0] =
          (shearPhi.frob.app S).hom (shearPhiLatticeMap S n ![1, 0]) := by
        rw [shearPhi_frob_latticeMap]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, add_zero]
      have h1 : shearPhiLatticeMap S n ![1, 1] =
          (shearPhi.frob.app S).hom (shearPhiLatticeMap S n ![0, 1]) := by
        rw [shearPhi_frob_latticeMap]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, zero_add]
      have ha : a = (a 0 - a 1) • ![1, 0] + a 1 • ![1, 1] := funext (Fin.forall_fin_two.2 ⟨by
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one]
        ring, by
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          smul_eq_mul, mul_zero, mul_one, zero_add]⟩)
      rw [ha, map_add, LinearMap.map_smul, LinearMap.map_smul, h0, h1]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
  · have hf : IsBaseChange (shearPhi.ringη.obj S) (shearPhiLatticeMap S n) := by
      refine IsBaseChange.of_equiv ((TensorProduct.piScalarRight (shearPhi.ring.obj S)
        (shearPhi.ringη.obj S) (shearPhi.ringη.obj S) (Fin 2)).trans
          (LinearEquiv.smulOfUnit (show IsUnit (show shearPhi.ringη.obj S from T n) from
            isUnit_T n).unit)) fun x => ?_
      refine (LinearEquiv.trans_apply _).trans ?_
      refine (congrArg (LinearEquiv.smulOfUnit _)
        (TensorProduct.piScalarRightHom_tmul (R := shearPhi.ring.obj S)
          (S := shearPhi.ringη.obj S) (N := shearPhi.ringη.obj S) (ι := Fin 2)
          (1 : shearPhi.ringη.obj S) x)).trans ?_
      funext i
      show (show shearPhi.ringη.obj S from T n) * (x i • (1 : shearPhi.ringη.obj S)) =
        (show shearPhi.ringη.obj S from T n) * (shearPhi.res.app S).hom (x i)
      rw [Algebra.smul_def, mul_one]
      rfl
    have h : (LinearMap.range (shearPhiLatticeMap S n)).subtype =
        (shearPhiLatticeMap S n).comp e.symm.toLinearMap :=
      LinearMap.ext fun x => (LinearEquiv.ofInjective_symm_apply (f := shearPhiLatticeMap S n)
        (h := hinj) x).symm
    rw [h]
    exact IsBaseChange.comp_equiv e.symm _ hf

/-- Two distinct points of `Latt(E_η)`: the lattices `N = ℚ[X][t]²` and `t N` differ, since
`(1, 0) ∈ N` and `t⁻¹` is not a polynomial. -/
theorem shearPhi_lattice_ne (S : ℕᵒᵖ) :
    LinearMap.range (shearPhiLatticeMap S 0) ≠ LinearMap.range (shearPhiLatticeMap S 1) := by
  intro h
  have hmem : shearPhiLatticeMap S 0 ![1, 0] ∈ LinearMap.range (shearPhiLatticeMap S 1) :=
    h ▸ ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := hmem
  have h0 : (T 1 : LaurentPolynomial ℚ[X]) * toLaurent (a 0) = T 0 * toLaurent 1 :=
    congrFun ha 0
  rw [T_zero, map_one, one_mul] at h0
  apply LaurentFrobenius.toLaurent_ne_T_neg_one (a 0)
  calc toLaurent (a 0) = T (-1) * (T 1 * toLaurent (a 0)) := by
        rw [← mul_assoc, ← T_add, show (-1 : ℤ) + 1 = 0 by norm_num, T_zero, one_mul]
    _ = T (-1) := by rw [h0, mul_one]

/-- Separation from `laurentPhi`: the standard lattice multiplied by the coordinate of the
puncture is a lattice of `shearPhi` (`t ℚ[X][t]²`), and is not one of `laurentPhi`
(`X ℚ[X]`). -/
theorem shearPhi_separation (S : ℕᵒᵖ) :
    LinearMap.range (shearPhiLatticeMap S 1) ∈ shearPhi.lattices S ∧
      Submodule.span (laurentPhi.ring.obj S) {laurentPhiX S} ∉ laurentPhi.lattices S :=
  ⟨shearPhi_lattice_mem_lattices S 1, laurentPhi_span_X_not_mem_lattices S⟩

/-- The rank-one `φ⁻¹`-module `(ℚ[X][t, t⁻¹], Φ = t · φ⁻¹)` on the frame of `shearPhi`, a toy
analogue. It has no lattice (`twistPhi_lattices_eq_empty`): `Φ` raises the order in `t` by
one. -/
noncomputable def twistPhi : LatticeData.{0, 0} ℕ where
  ring := LaurentFrobenius.ringT
  ringη := LaurentFrobenius.ringTη
  res := LaurentFrobenius.resT
  res_injective := LaurentFrobenius.resT_injective
  frobInv := LaurentFrobenius.frobInvT
  frobInvη := LaurentFrobenius.frobInvTη
  res_frobInvη := LaurentFrobenius.resT_frobInvTη
  sections := LaurentFrobenius.sectionsU
  module := LaurentFrobenius.moduleU
  sections_finite := LaurentFrobenius.sectionsU_finite
  sections_projective := LaurentFrobenius.sectionsU_projective
  map_smul := LaurentFrobenius.map_smulU
  frob := LaurentFrobenius.frobU
  frob_smul := LaurentFrobenius.frobU_smul
  frob_linearization := LaurentFrobenius.frobU_linearization
  sections_cartesian := LaurentFrobenius.sectionsU_cartesian

/-- `tᵏ ℚ[X][t] ⊆ ℚ[X][t, t⁻¹]`: the sections of order at least `k` in `t`. -/
noncomputable def twistPhiOrder (S : ℕᵒᵖ) (k : ℤ) :
    Submodule (twistPhi.ring.obj S) (twistPhi.sections.obj S) where
  carrier := {y | ∃ p : Polynomial ℚ[X],
    (show LaurentPolynomial ℚ[X] from y) = T k * toLaurent p}
  add_mem' := by
    rintro _ _ ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, by rw [map_add, mul_add, ← hp, ← hq]; rfl⟩
  zero_mem' := ⟨0, by rw [map_zero, mul_zero]; rfl⟩
  smul_mem' := by
    rintro c _ ⟨p, hp⟩
    refine ⟨(show Polynomial ℚ[X] from c) * p, ?_⟩
    rw [map_mul, mul_left_comm, ← hp]
    rfl

/-- Separation from `laurentPhi` and `shearPhi`, which have lattices: the twist `Φ = t · φ⁻¹`
has no lattice at any stage, since `Φ` raises the order in `t` by one. -/
theorem twistPhi_lattices_eq_empty (S : ℕᵒᵖ) : twistPhi.lattices S = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun N hN => ?_
  have : Nontrivial (twistPhi.sections.obj S) :=
    inferInstanceAs (Nontrivial (LaurentPolynomial ℚ[X]))
  have hN' := hN
  obtain ⟨hfin, -, hspan, -⟩ := hN'
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 hfin
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℤ, N ≤ twistPhiOrder S k0 := by
    refine ⟨-((s.sup fun y => (LaurentFrobenius.exists_T_mul_toLaurent y).choose : ℕ) : ℤ), ?_⟩
    rw [← hs, Submodule.span_le]
    intro y hy
    obtain ⟨p, hp⟩ := (LaurentFrobenius.exists_T_mul_toLaurent y).choose_spec
    obtain ⟨q, hq⟩ := LaurentFrobenius.T_mul_toLaurent_of_le (neg_le_neg (Nat.cast_le.2
      (Finset.le_sup (f := fun y => (LaurentFrobenius.exists_T_mul_toLaurent y).choose) hy))) p
    exact ⟨q, hp.trans hq⟩
  have hstep : ∀ k, N ≤ twistPhiOrder S k → N ≤ twistPhiOrder S (k + 1) := by
    intro k hNk
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p, hp⟩ := hNk hy
    refine ⟨LaurentFrobenius.frobPolyT p, ?_⟩
    refine Eq.trans ?_ (LaurentFrobenius.T_one_mul_frob_T_mul k p)
    rw [← hp]
    rfl
  have hall : ∀ j : ℕ, N ≤ twistPhiOrder S (k0 + j) := fun j => by
    induction j with
    | zero => rw [Nat.cast_zero, add_zero]; exact hk0
    | succ j ih => rw [Nat.cast_succ, ← add_assoc]; exact hstep _ ih
  have hbot : N = ⊥ := eq_bot_iff.2 fun y hy => (Submodule.mem_bot _).2
    (LaurentFrobenius.eq_zero_of_forall_T_mul y fun k => by
      obtain ⟨q, hq⟩ := hall (k - k0).toNat hy
      obtain ⟨q', hq'⟩ := LaurentFrobenius.T_mul_toLaurent_of_le
        (show k ≤ k0 + ((k - k0).toNat : ℤ) by omega) q
      exact ⟨q', hq.trans hq'⟩)
  exact twistPhi.bot_not_mem_lattices S (hbot ▸ hN)

end ShearPhi

/-- `E_η` is locally free: `H⁰(Y_(0,r](S'), E_η)` is never free of rank `ℕ` over a nontrivial
`ringη` (shown for the one-object `C`, universe 0, only). There is no `LatticeData` over one object
whose sections are `ℕ →₀ O(Y_(0,r](S'))` over a nonzero ring.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem not_exists_sections_infinite_free :
    ¬ ∃ (D : LatticeData (Discrete PUnit.{1})) (S : (Discrete PUnit.{1})ᵒᵖ),
      Nontrivial (D.ringη.obj S) ∧
        Nonempty ((ℕ →₀ D.ringη.obj S) ≃ₗ[D.ringη.obj S] D.sections.obj S) := by
  rintro ⟨D, S, hR, ⟨e⟩⟩
  have := D.sections_finite S
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne.map e)
  exact not_finite ℕ

/-- `E_η` is locally free: over a domain `O(Y_(0,r](S'))`, `H⁰(Y_(0,r](S'), E_η)` has no torsion.
There is no `LatticeData` over one object with a nonzero scalar killing a nonzero section.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem not_exists_sections_torsion :
    ¬ ∃ (D : LatticeData (Discrete PUnit.{1})) (S : (Discrete PUnit.{1})ᵒᵖ)
      (a : D.ringη.obj S) (x : D.sections.obj S),
        IsDomain (D.ringη.obj S) ∧ a ≠ 0 ∧ x ≠ 0 ∧ a • x = 0 := by
  rintro ⟨D, S, a, x, hR, ha, hx, hax⟩
  obtain ⟨s, hs⟩ := Module.projective_def.mp (D.sections_projective S)
  have h1 : a • s x = 0 := by rw [← s.map_smul, hax, map_zero]
  have h2 : s x = 0 := (smul_eq_zero.mp h1).resolve_left ha
  exact hx ((hs x).symm.trans (by rw [h2, map_zero]))

/-- Pullback of sections is semilinear over `O(Y_[0,r](S')) → O(Y_[0,r](S''))`.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem sections_map_smul_ring {S S' : Cᵒᵖ} (f : S ⟶ S') (r : D.ring.obj S)
    (x : D.sections.obj S) :
    (D.sections.map f).hom (r • x) = (D.ring.map f).hom r • (D.sections.map f).hom x := by
  have h : (D.res.app S').hom ((D.ring.map f).hom r) =
      (D.ringη.map f).hom ((D.res.app S).hom r) :=
    congrArg (fun g => CommRingCat.Hom.hom g r) (D.res.naturality f)
  show (D.sections.map f).hom ((D.res.app S).hom r • x) =
    (D.res.app S').hom ((D.ring.map f).hom r) • (D.sections.map f).hom x
  rw [D.map_smul, h]

/-- `Latt(E_η)` respects composition: pulling back along `f` and then along `g` is pulling back
along `f ≫ g`.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem pullback_comp {S S' S'' : Cᵒᵖ} (f : S ⟶ S') (g : S' ⟶ S'')
    (N : Submodule (D.ring.obj S) (D.sections.obj S)) :
    D.pullback (f ≫ g) N = D.pullback g (D.pullback f N) := by
  apply le_antisymm
  · rw [LatticeData.pullback, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.subset_span ⟨(D.sections.map f).hom x, Submodule.subset_span ⟨x, hx, rfl⟩, ?_⟩
    rw [Functor.map_comp]
    rfl
  · rw [LatticeData.pullback, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      refine Submodule.subset_span ⟨x, hx, ?_⟩
      rw [Functor.map_comp]
      rfl
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul a y _ hy => rw [sections_map_smul_ring]; exact Submodule.smul_mem _ _ hy

/-- `Latt(E_η)` carries lattices to lattices: no datum over one object has a lattice whose
pullback is not a lattice.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem not_exists_pullback_not_mem_lattices :
    ¬ ∃ (D : LatticeData (Discrete PUnit.{1})) (S S' : (Discrete PUnit.{1})ᵒᵖ) (f : S ⟶ S')
      (N : Submodule (D.ring.obj S) (D.sections.obj S)),
        N ∈ D.lattices S ∧ D.pullback f N ∉ D.lattices S' := by
  rintro ⟨D, S, S', f, N, hN, hP⟩
  exact hP (D.pullback_mem_lattices f hN)

/-- At the non-degenerate datum `shearPhi`, pulling back the lattice `tⁿ ℚ[X][t]²` along a
transition map gives a lattice.
Catalogue: nt-con-the-lattices-functor-latt-e. -/
theorem shearPhi_pullback_mem_lattices {S S' : ℕᵒᵖ} (f : S ⟶ S') (n : ℤ) :
    shearPhi.pullback f (LinearMap.range (shearPhiLatticeMap S n)) ∈ shearPhi.lattices S' :=
  shearPhi.pullback_mem_lattices f (shearPhi_lattice_mem_lattices S n)

end LatticeData

end FarguesFontaine
