/-
Tests of boundary conditions of open-closed theories.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.Maximal
import Canon.Frobenius.OpenClosed.BoundaryTheory
import Canon.Lemmas.Frobenius.OpenClosed.BoundaryKaroubi
import Canon.Lemmas.OpenClosedTFT.SemisimpleClassification
import Canon.Lemmas.OpenClosedTFT.SpectrumPoints
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace

/-!
# Boundary conditions: tests

Finite-dimensional vector spaces form a theory over the one-point space-time with dilaton `s²`,
which is maximal, while its subcategory of zero spaces is not; the Cardy condition gives the
dimension of every space of open states.  The dual numbers have one point.  A theory is an open
and closed algebra in the sense of `Canon.AlgebraicTopology.TQFT.OpenClosed.Maximal`, and is
without proper enlargement if that algebra is maximal.
-/

noncomputable section Tests

namespace OpenClosed.BoundaryTheorySanity

open CategoryTheory Limits Module

universe u v u₁ w

section General

variable {k : Type u₁} [Field k] {C : CommFrobeniusAlgebra.{u₁, w} k} {B : Type u}
  [Category.{v} B] [Preadditive B] [Linear k B] (T : BoundaryTheory C B)

theorem form_nondegenerate (c : C) (h : ∀ c', C.form (c * c') = 0) : c = 0 :=
  BoundaryTheory.form_nondegenerate c h

theorem adjoint_unique (a : B) (f : (a ⟶ a) →ₗ[k] C)
    (hf : ∀ ψ c, C.form (f ψ * c) = T.boundaryTrace a (ψ ≫ T.toEnd a c)) : f = T.adjoint a :=
  LinearMap.ext fun ψ => sub_eq_zero.1 <| form_nondegenerate _ fun c => by
    rw [sub_mul, map_sub, hf, T.adjoint_spec, sub_self]

theorem exists_dual_bases (a b : B) : ∃ (n : ℕ) (e : Basis (Fin n) k (a ⟶ b))
    (e' : Basis (Fin n) k (b ⟶ a)),
    ∀ μ ν, T.boundaryTrace b (e' ν ≫ e μ) = if μ = ν then 1 else 0 :=
  T.exists_dual_bases a b

/-- A restriction respects the adjoint maps. -/
theorem adjoint_map_of_isRestriction {B' : Type u} [Category.{v} B'] [Preadditive B']
    [Linear k B'] (T' : BoundaryTheory C B') (F : B ⥤ B') (h : T.IsRestriction T' F) (a : B)
    (ψ : a ⟶ a) : T'.adjoint (F.obj a) (F.map ψ) = T.adjoint a ψ :=
  sub_eq_zero.1 <| form_nondegenerate _ fun c => by
    rw [sub_mul, map_sub, sub_eq_zero, T'.adjoint_spec, T.adjoint_spec, h.2, ← F.map_comp, h.1]

/-- A category of boundary conditions without proper enlargement has split idempotents. -/
theorem isIdempotentComplete_of_isMaximal (h : T.IsMaximal) : IsIdempotentComplete B :=
  T.isIdempotentComplete_of_extension h.essSurj_of_isRestriction

/-- The Cardy condition gives the dimension of each space of open states. -/
theorem finrank_hom (a b : B) :
    (finrank k (a ⟶ b) : k) = C.form (T.adjoint b (𝟙 b) * T.adjoint a (𝟙 a)) := by
  have := T.finite a b
  have h := T.boundaryHyp.trace_comp_comp a b (𝟙 a) (𝟙 b)
  rw [← h, ← LinearMap.trace_id]
  congr 1
  ext; simp

/-- A fully faithful linear functor on morphisms. -/
def mapEquiv {B' : Type u} [Category.{v} B'] [Preadditive B'] [Linear k B']
    (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful] (a b : B) :
    (a ⟶ b) ≃ₗ[k] (F.obj a ⟶ F.obj b) :=
  { F.mapLinearMap k with
    invFun := F.preimage
    left_inv := fun _ => F.preimage_map _
    right_inv := fun _ => F.map_preimage _ }

@[local simp]
theorem mapEquiv_apply {B' : Type u} [Category.{v} B'] [Preadditive B'] [Linear k B']
    (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful] {a b : B} (f : a ⟶ b) :
    mapEquiv (k := k) F a b f = F.map f := rfl

@[local simp]
theorem map_mapEquiv_symm {B' : Type u} [Category.{v} B'] [Preadditive B'] [Linear k B']
    (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful] {a b : B}
    (f : F.obj a ⟶ F.obj b) : F.map ((mapEquiv (k := k) F a b).symm f) = f :=
  F.map_preimage f

/-- Pulling a theory back along a fully faithful linear functor. -/
def pullback {B' : Type u} [Category.{v} B'] [Preadditive B'] [Linear k B']
    (T' : BoundaryTheory C B') (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful] :
    BoundaryTheory C B :=
  let L := mapEquiv (k := k) F
  { finite := fun a b => by
      have := T'.finite (F.obj a) (F.obj b)
      exact Module.Finite.equiv (L a b).symm
    boundaryTrace := fun a => T'.boundaryTrace (F.obj a) ∘ₗ F.mapLinearMap k
    boundaryTrace_comm := fun a b ψ φ => by simp [T'.boundaryTrace_comm]
    nondegenerate := fun a b ψ h => F.map_injective <| by
      rw [F.map_zero]
      refine T'.nondegenerate _ _ _ fun φ => ?_
      obtain ⟨φ, rfl⟩ := F.map_surjective φ
      simpa using h φ
    toEnd := fun a => AlgHom.ofLinearMap
      ((L a a).symm.toLinearMap ∘ₗ (T'.toEnd (F.obj a)).toLinearMap)
      (F.map_injective <| by simp [L, End.one_def])
      (fun c d => F.map_injective <| by simp [L, End.mul_def])
    central := fun a b c ψ => F.map_injective <| by
      simpa [L] using T'.central _ _ c (F.map ψ)
    adjoint := fun a => T'.adjoint (F.obj a) ∘ₗ F.mapLinearMap k
    adjoint_spec := fun a ψ c => by simp [T'.adjoint_spec, L]
    cardy := fun a b n e e' h ψ => F.map_injective <| by
      have := T'.cardy _ _ n (e.map (L a b)) (e'.map (L b a))
        (fun μ ν => by simpa [L, Basis.map_apply] using h μ ν) (F.map ψ)
      simpa [L, F.map_sum, Basis.map_apply] using this }

theorem isRestriction_pullback {B' : Type u} [Category.{v} B'] [Preadditive B'] [Linear k B']
    (T' : BoundaryTheory C B') (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful] :
    (pullback T' F).IsRestriction T' F :=
  ⟨fun _ _ => rfl, fun _ _ => (F.map_preimage _).symm⟩

/-- A complete category with an object whose boundary state is invertible is maximal. -/
theorem isMaximal_of_isUnit [HasZeroObject B] [HasFiniteBiproducts B] [IsIdempotentComplete B]
    (a : B) (hu : IsUnit (T.adjoint a (𝟙 a))) : T.IsMaximal := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun B' _ _ _ T' F _ _ _ _ hres => ⟨fun b => ?_⟩⟩
  have hadj : T'.adjoint (F.obj a) (𝟙 _) = T.adjoint a (𝟙 a) :=
    sub_eq_zero.1 <| form_nondegenerate _ fun c => by
      simp [sub_mul, T'.adjoint_spec, T.adjoint_spec, hres.2, hres.1]
  obtain ⟨n, e, e', h⟩ := exists_dual_bases T' (F.obj a) b
  have hsum := T'.cardy _ _ n e e' h (𝟙 _)
  simp only [Category.id_comp, hadj] at hsum
  obtain ⟨U, hU⟩ := hu
  let X := ⨁ fun _ : Fin n => a
  let P : b ⟶ F.obj X := ∑ μ, e' μ ≫ F.map (biproduct.ι (fun _ : Fin n => a) μ)
  let Q : F.obj X ⟶ b :=
    (∑ ν, F.map (biproduct.π (fun _ : Fin n => a) ν) ≫ e ν) ≫ T'.toEnd b (↑U⁻¹ : C)
  have horth : ∀ μ, F.map (biproduct.ι (fun _ : Fin n => a) μ) ≫
      (∑ ν, F.map (biproduct.π (fun _ : Fin n => a) ν) ≫ e ν) = e μ := fun μ => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single μ]
    · rw [← Category.assoc, ← F.map_comp, biproduct.ι_π_self, F.map_id, Category.id_comp]
    · intro ν _ hν
      rw [← Category.assoc, ← F.map_comp, biproduct.ι_π_ne _ hν.symm, F.map_zero, zero_comp]
    · simp
  have hPQ : P ≫ Q = 𝟙 b := by
    have h1 : P ≫ (∑ ν, F.map (biproduct.π (fun _ : Fin n => a) ν) ≫ e ν) = ∑ μ, e' μ ≫ e μ := by
      simp only [P, Preadditive.sum_comp, Category.assoc, horth]
    simp only [Q]
    rw [← Category.assoc, h1, hsum, ← hU]
    have := congrArg (T'.toEnd b) U.inv_mul
    rwa [map_mul, map_one] at this
  obtain ⟨p, hp⟩ := F.map_surjective (Q ≫ P)
  obtain ⟨Y, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split X p
    (F.map_injective (by simp [hp, reassoc_of% hPQ]))
  refine ⟨Y, ⟨⟨F.map i ≫ Q, P ≫ F.map q, ?_, ?_⟩⟩⟩
  · calc (F.map i ≫ Q) ≫ P ≫ F.map q = F.map (i ≫ p ≫ q) := by simp [hp]
      _ = 𝟙 _ := by rw [← hqi]; simp [hiq]
  · calc (P ≫ F.map q) ≫ F.map i ≫ Q = P ≫ F.map (q ≫ i) ≫ Q := by simp
      _ = 𝟙 _ := by simp [hqi, hp, hPQ]

/-- Where `C` is the functions on a finite set `X`, the points are the unit vectors, one for each
character, and they sum to `1`. -/
theorem points_equiv_spec {X : Type*} [Fintype X] [DecidableEq X] (φ : C ≃ₐ[k] (X → k)) :
    ∃ p : X ≃ C.Points,
      (∀ i j, ((Pi.evalAlgHom k (fun _ : X => k) i).comp φ.toAlgHom) (p j : C) =
        if i = j then 1 else 0) ∧
      ∑ i, (p i : C) = 1 := by
  obtain ⟨p, hp⟩ := OpenClosedTFT.exists_pointsEquiv φ
  refine ⟨p, fun i j => ?_, φ.injective ?_⟩
  · change φ (p j : C) i = _
    rw [hp, φ.apply_symm_apply, Pi.single_apply]
  · rw [map_sum, map_one]
    funext i
    simp [hp, Finset.sum_apply, Pi.single_apply]

/-- Different points are orthogonal. -/
theorem points_mul_eq_zero (e f : C.Points) (h : e ≠ f) : (e : C) * (f : C) = 0 :=
  CommFrobeniusAlgebra.Points.mul_eq_zero h

/-- There are no more points than dimensions. -/
theorem card_points_le_finrank : Nat.card C.Points ≤ finrank k C := by
  have := C.isFrobeniusForm.finite
  have : Fintype C.Points := Fintype.ofFinite _
  classical
  have hli : LinearIndependent k fun e : C.Points => (e : C) := by
    rw [linearIndependent_iff']
    intro t g hg e he
    have h := congrArg (· * (e : C)) hg
    simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at h
    rw [Finset.sum_eq_single e
      (fun f _ hfe => by rw [CommFrobeniusAlgebra.Points.mul_eq_zero hfe, smul_zero])
      (fun hn => absurd he hn), e.2.isIdempotentElem.eq] at h
    exact (smul_eq_zero.mp h).resolve_right e.2.ne_zero
  rw [Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

theorem finrank_homFamilyFunctor_obj (a : C.Points → B) (b : B) (x : C.Points) :
    finrank k ((T.homFamilyFunctor a).obj b x) = finrank k (a x ⟶ b) := rfl

/-- The family of a boundary condition supported at a point vanishes at the other points. -/
theorem homFamily_orthogonal (a : C.Points → B) (hs : ∀ x, T.toEnd (a x) (x : C) = 1)
    (x y : C.Points) (h : x ≠ y) :
    finrank k ((T.homFamilyFunctor a).obj (a y) x) = 0 := by
  have h0 : T.toEnd (a y) (x : C) = 0 := by
    rw [← mul_one (T.toEnd (a y) (x : C)), ← hs y, ← map_mul,
      CommFrobeniusAlgebra.Points.mul_eq_zero h, map_zero]
  have : Subsingleton (a x ⟶ a y) := subsingleton_of_forall_eq 0 fun f => by
    have hc := T.central (a x) (a y) (x : C) f
    rw [hs x, h0] at hc
    change 𝟙 (a x) ≫ f = f ≫ (0 : a y ⟶ a y) at hc
    rwa [Category.id_comp, comp_zero] at hc
  exact (Module.finrank_zero_of_subsingleton (R := k) (M := (a x ⟶ a y)))

theorem homFamilyFunctor_obj (a : C.Points → B) (b : B) (x : C.Points) :
    ((T.homFamilyFunctor a).obj b x : Type v) = (a x ⟶ b) := rfl

theorem homFamilyFunctor_map (a : C.Points → B) {b b' : B} (f : b ⟶ b') (x : C.Points)
    (φ : a x ⟶ b) : ((T.homFamilyFunctor a).map f x).hom.hom φ = φ ≫ f := rfl

end General

section VectorSpaces

/-- The closed algebra of one point with dilaton `s²`. -/
abbrev point (s : ℂ) (hs : s ≠ 0) : CommFrobeniusAlgebra.{0, 0} ℂ where
  carrier := ℂ
  form := (s * s) • LinearMap.id
  isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
    simpa [hs] using hI x hx⟩

variable (s : ℂ) (hs : s ≠ 0)

/-- The linear map underlying a morphism of vector spaces. -/
abbrev lin {V W : FGModuleCat.{0} ℂ} (f : V ⟶ W) : V →ₗ[ℂ] W := f.hom.hom

/-- Morphisms of vector spaces are linear maps. -/
def homEquiv (V W : FGModuleCat.{0} ℂ) : (V ⟶ W) ≃ₗ[ℂ] (V →ₗ[ℂ] W) where
  toFun f := lin f
  invFun f := ObjectProperty.homMk (ModuleCat.ofHom f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[local simp]
theorem homEquiv_apply (V W : FGModuleCat.{0} ℂ) (f : V ⟶ W) : homEquiv V W f = lin f := rfl

@[local simp]
theorem lin_symm {V W : FGModuleCat.{0} ℂ} (f : V →ₗ[ℂ] W) :
    lin ((homEquiv V W).symm f) = f := rfl

@[local simp]
theorem lin_comp {U V W : FGModuleCat.{0} ℂ} (f : U ⟶ V) (g : V ⟶ W) :
    lin (f ≫ g) = lin g ∘ₗ lin f := rfl

@[local simp]
theorem lin_id (V : FGModuleCat.{0} ℂ) : lin (𝟙 V) = LinearMap.id := rfl

@[local simp]
theorem lin_smul {V W : FGModuleCat.{0} ℂ} (c : ℂ) (f : V ⟶ W) : lin (c • f) = c • lin f := rfl

@[local simp]
theorem lin_sum {V W : FGModuleCat.{0} ℂ} {ι : Type} (t : Finset ι) (f : ι → (V ⟶ W)) :
    lin (∑ i ∈ t, f i) = ∑ i ∈ t, lin (f i) := map_sum (homEquiv V W).toLinearMap f t

theorem trace_sandwich (V W : FGModuleCat.{0} ℂ) (ψ : V ⟶ V) (χ : W ⟶ W) :
    LinearMap.trace ℂ (V ⟶ W) (Linear.leftComp ℂ W ψ ∘ₗ Linear.rightComp ℂ V χ) =
      LinearMap.trace ℂ V (lin ψ) * LinearMap.trace ℂ W (lin χ) := by
  let e := dualTensorHomEquiv ℂ V W ≪≫ₗ (homEquiv V W).symm
  rw [← LinearMap.trace_transpose' (lin ψ), ← LinearMap.trace_tensorProduct',
    ← LinearMap.trace_conj' _ e]
  congr 1
  apply (LinearEquiv.congrLeft (V ⟶ W) ℂ e.symm).injective
  apply TensorProduct.ext'
  intro f w
  apply (homEquiv V W).injective
  apply LinearMap.ext
  intro v
  simp [e, LinearEquiv.congrLeft, LinearEquiv.conj_apply, lin]
  rfl

/-- Vector spaces as boundary conditions at one point: the trace at the boundary is `s` times the
trace of the matrix. -/
def vect : BoundaryTheory (point s hs) (FGModuleCat.{0} ℂ) where
  finite V W := Module.Finite.equiv (homEquiv V W).symm
  boundaryTrace V := s • (LinearMap.trace ℂ V ∘ₗ (homEquiv V V).toLinearMap)
  boundaryTrace_comm V W ψ φ := by
    change s * LinearMap.trace ℂ V (lin φ ∘ₗ lin ψ) = s * LinearMap.trace ℂ W (lin ψ ∘ₗ lin φ)
    rw [LinearMap.trace_comp_comm']
  nondegenerate V W ψ h := by
    apply (homEquiv V W).injective
    apply LinearMap.ext
    intro v
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_
    have := h ((homEquiv W V).symm (f.smulRight v))
    change s * LinearMap.trace ℂ V (f.smulRight v ∘ₗ lin ψ) = 0 at this
    rw [mul_eq_zero, or_iff_right hs,
      show f.smulRight v ∘ₗ lin ψ = (f ∘ₗ lin ψ).smulRight v from rfl,
      LinearMap.trace_smulRight] at this
    exact this
  toEnd V := Algebra.ofId ℂ (End V)
  central V W c ψ := by
    change (c • 𝟙 V) ≫ ψ = ψ ≫ (c • 𝟙 W)
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  adjoint V := s⁻¹ • (LinearMap.trace ℂ V ∘ₗ (homEquiv V V).toLinearMap)
  adjoint_spec V ψ c := by
    change (s * s) * ((s⁻¹ * LinearMap.trace ℂ V (lin ψ)) * c) =
      s * LinearMap.trace ℂ V (lin (ψ ≫ ((show ℂ from c) • 𝟙 V)))
    simp only [lin_comp, lin_smul, lin_id, LinearMap.smul_comp, LinearMap.id_comp, map_smul,
      smul_eq_mul]
    field_simp
  cardy V W n e e' h ψ := by
    have hrepr : ∀ η μ, e.repr η μ = s * LinearMap.trace ℂ W (lin η ∘ₗ lin (e' μ)) := by
      intro η μ
      conv_rhs => rw [← e.sum_repr η, lin_sum]
      have h' : ∀ ν, s * LinearMap.trace ℂ W (lin (e ν) ∘ₗ lin (e' μ)) =
          if ν = μ then 1 else 0 := fun ν => h ν μ
      simp only [← LinearMap.lcomp_apply' (S := ℂ) (e' μ).hom.hom, map_sum]
      simp only [LinearMap.lcomp_apply', lin_smul, map_smul, smul_eq_mul,
        Finset.mul_sum, mul_left_comm s, h', mul_ite, mul_one, mul_zero]
      simp
    have key : ∀ χ : W ⟶ W,
        s * LinearMap.trace ℂ W (lin ((∑ μ, e' μ ≫ ψ ≫ e μ) ≫ χ)) =
          LinearMap.trace ℂ V (lin ψ) * LinearMap.trace ℂ W (lin χ) := fun χ => by
      rw [← trace_sandwich, LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace,
        Preadditive.sum_comp]
      simp [LinearMap.toMatrix_apply, hrepr, Finset.mul_sum, LinearMap.comp_assoc]
    apply (homEquiv W W).injective
    apply LinearMap.ext
    intro w
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_)
    have := key ((homEquiv W W).symm (f.smulRight w))
    change s * LinearMap.trace ℂ W ((f.smulRight w) ∘ₗ lin (∑ μ, e' μ ≫ ψ ≫ e μ)) =
      LinearMap.trace ℂ V (lin ψ) * LinearMap.trace ℂ W (f.smulRight w) at this
    rw [LinearMap.trace_smulRight, show f.smulRight w ∘ₗ lin (∑ μ, e' μ ≫ ψ ≫ e μ) =
      (f ∘ₗ lin (∑ μ, e' μ ≫ ψ ≫ e μ)).smulRight w from rfl, LinearMap.trace_smulRight] at this
    rw [map_sub, sub_eq_zero]
    apply mul_left_cancel₀ hs
    refine this.trans ?_
    simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, End.one_def]
    field_simp

theorem trace_line : LinearMap.trace ℂ ℂ
    ((homEquiv (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ)) (𝟙 (FGModuleCat.of ℂ ℂ))) = 1 := by
  change LinearMap.trace ℂ ℂ LinearMap.id = 1
  rw [LinearMap.trace_id, finrank_self, Nat.cast_one]

local instance : HasFiniteBiproducts (FGModuleCat.{0} ℂ) := HasFiniteBiproducts.of_hasFiniteProducts

theorem vect_isMaximal : (vect s hs).IsMaximal := by
  refine isMaximal_of_isUnit (vect s hs) (FGModuleCat.of ℂ ℂ) (isUnit_iff_ne_zero.2 ?_)
  simp [vect, hs]
  erw [trace_line]
  exact one_ne_zero

theorem vect_finrank (V W : FGModuleCat.{0} ℂ) :
    finrank ℂ (V ⟶ W) = finrank ℂ V * finrank ℂ W :=
  (homEquiv V W).finrank_eq.trans (finrank_linearMap ℂ ℂ V W)

/-- The traces of vector spaces do not fit a point of dilaton `2`. -/
theorem no_theory_wrong_dilaton (T : BoundaryTheory (point (2 : ℂ) two_ne_zero) (FGModuleCat.{0} ℂ)) :
    ¬ T.boundaryTrace (FGModuleCat.of ℂ ℂ) =
      LinearMap.trace ℂ ℂ ∘ₗ (homEquiv (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ)).toLinearMap := by
  intro htr
  set a := FGModuleCat.of ℂ ℂ
  have h := finrank_hom T a a
  have hadj := T.adjoint_spec a (𝟙 a) (1 : ℂ)
  rw [map_one] at hadj
  simp [htr, End.one_def, a] at hadj
  erw [trace_line] at hadj
  rw [vect_finrank, finrank_self] at h
  simp [a] at h
  have h4 : (2 * 2 : ℂ) ≠ 0 := by norm_num
  rw [eq_comm, ← sub_eq_zero] at hadj
  have hu : T.adjoint a (𝟙 a) = (1 / 4 : ℂ) := by
    linear_combination (-1 / 4 : ℂ) * hadj
  rw [hu] at h
  norm_num at h

theorem points_point (x : (point s hs).Points) : (x : ℂ) = 1 :=
  (IsIdempotentElem.iff_eq_zero_or_one.1 x.2.isIdempotentElem).resolve_left x.2.ne_zero

theorem isPrimitiveIdempotentElem_one : IsPrimitiveIdempotentElem (1 : (point s hs : Type)) where
  isIdempotentElem := IsIdempotentElem.one
  ne_zero := one_ne_zero (α := ℂ)
  eq_zero_or_eq_zero f g _ _ hfg _ _ := mul_eq_zero.1 (show (f : ℂ) * g = 0 from hfg)

local instance : Unique (point s hs).Points where
  default := ⟨(1 : ℂ), isPrimitiveIdempotentElem_one s hs⟩
  uniq x := Subtype.ext (points_point s hs x)

theorem vect_simple_at_point (x : (point s hs).Points) :
    (vect s hs).toEnd (FGModuleCat.of ℂ ℂ) (x : ℂ) = 1 := by
  rw [points_point]; exact map_one _

/-- At the point, the family of a space `W` has the dimension of `W`. -/
theorem finrank_homFamilyFunctor (W : FGModuleCat.{0} ℂ) (x : (point s hs).Points) :
    finrank ℂ (((vect s hs).homFamilyFunctor fun _ => FGModuleCat.of ℂ ℂ).obj W x) =
      finrank ℂ W := by
  refine ((homEquiv (FGModuleCat.of ℂ ℂ) W).trans
    (LinearMap.ringLmapEquivSelf ℂ ℂ W)).finrank_eq

/-- At one point the family functor is an equivalence of vector spaces with themselves. -/
theorem vect_homFamily_isEquivalence :
    ((vect s hs).homFamilyFunctor fun _ => FGModuleCat.of ℂ ℂ).IsEquivalence := by
  let L := FGModuleCat.of ℂ ℂ
  let ev : ∀ V : FGModuleCat.{0} ℂ, (L ⟶ V) ≃ₗ[ℂ] V := fun V =>
    (homEquiv L V).trans (LinearMap.ringLmapEquivSelf ℂ ℂ V)
  have hev : ∀ {V V' : FGModuleCat.{0} ℂ} (f : V ⟶ V') (φ : L ⟶ V),
      ev V' (φ ≫ f) = lin f (ev V φ) := fun f φ => rfl
  let G := (vect s hs).homFamilyFunctor fun _ => L
  have : G.Faithful := ⟨fun {V V'} f g h => (homEquiv V V').injective <| LinearMap.ext fun v => by
    obtain ⟨φ, rfl⟩ := (ev V).surjective v
    have hφ : φ ≫ f = φ ≫ g := congrArg (fun t : G.obj V ⟶ G.obj V' => (t default).hom.hom φ) h
    change lin f (ev V φ) = lin g (ev V φ)
    rw [← hev, ← hev, hφ]⟩
  have : G.Full := ⟨fun {V V'} g => by
    let t : (L ⟶ V) →ₗ[ℂ] (L ⟶ V') := (g default).hom.hom
    refine ⟨(homEquiv V V').symm ((ev V').toLinearMap ∘ₗ t ∘ₗ (ev V).symm.toLinearMap),
      funext fun x => ?_⟩
    obtain rfl := Subsingleton.elim x (default : (point s hs).Points)
    refine FGModuleCat.hom_ext (LinearMap.ext fun φ : L ⟶ V => (ev V').injective ?_)
    refine (hev _ _).trans ?_
    change ev V' (t ((ev V).symm (ev V φ))) = ev V' (t φ)
    rw [LinearEquiv.symm_apply_apply]⟩
  have : G.EssSurj := ⟨fun W => ⟨W default, ⟨CategoryTheory.Pi.isoMk fun x => by
    obtain rfl := Subsingleton.elim x (default : (point s hs).Points)
    haveI : FiniteDimensional ℂ (L ⟶ W default) := (vect s hs).finite _ _
    exact LinearEquiv.toFGModuleCatIso (ev (W default))⟩⟩⟩
  exact { }

/-- The zero spaces form a theory which has a proper enlargement. -/
theorem zero_not_isMaximal : ¬ (pullback (C := point s hs) (vect s hs)
    (ObjectProperty.ι fun V : FGModuleCat.{0} ℂ => Subsingleton V)).IsMaximal := by
  intro h
  have := h.essSurj_of_isRestriction (FGModuleCat.{0} ℂ) (vect s hs) _
    (isRestriction_pullback (vect s hs) _)
  obtain ⟨⟨V, hV⟩, ⟨i⟩⟩ := this.mem_essImage (FGModuleCat.of ℂ ℂ)
  have : Subsingleton ((ObjectProperty.ι fun V : FGModuleCat.{0} ℂ => Subsingleton V).obj ⟨V, hV⟩) := hV
  have : Subsingleton ℂ := (FGModuleCat.isoToLinearEquiv i).symm.toEquiv.subsingleton
  exact zero_ne_one (α := ℂ) (Subsingleton.elim _ _)

/-- Moving a theory along an isomorphism of closed algebras. -/
def comap {C C' : CommFrobeniusAlgebra.{0, 0} ℂ} (i : C ≃ₐ[ℂ] C')
    (hi : ∀ c, C'.form (i c) = C.form c) {B : Type 1} [Category.{0} B] [Preadditive B]
    [Linear ℂ B] (T : BoundaryTheory C' B) : BoundaryTheory C B where
  finite := T.finite
  boundaryTrace := T.boundaryTrace
  boundaryTrace_comm := T.boundaryTrace_comm
  nondegenerate := T.nondegenerate
  toEnd a := (T.toEnd a).comp i.toAlgHom
  central a b c := T.central a b (i c)
  adjoint a := i.symm.toLinearMap ∘ₗ T.adjoint a
  adjoint_spec a ψ c := by
    rw [← hi, map_mul i]
    refine Eq.trans ?_ (T.adjoint_spec a ψ (i c))
    rw [show i ((i.symm.toLinearMap ∘ₗ T.adjoint a) ψ) = T.adjoint a ψ from i.apply_symm_apply _]
  cardy a b n e e' h ψ :=
    (T.cardy a b n e e' h ψ).trans (congrArg (T.toEnd b) (i.apply_symm_apply _).symm)

/-- Over one point a category with only zero morphisms is not maximal: it lacks the line. -/
theorem not_isMaximal_of_subsingleton {C : CommFrobeniusAlgebra.{0, 0} ℂ} (i : C ≃ₐ[ℂ] ℂ)
    (hi : ∀ c, C.form c = i c) {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [∀ a b : B, Subsingleton (a ⟶ b)] (T : BoundaryTheory C B) : ¬ T.IsMaximal := by
  intro h
  let T' := comap (C' := point 1 one_ne_zero) i
    (fun c => by rw [hi]; change ((1 : ℂ) * 1) * i c = i c; rw [one_mul, one_mul])
    (vect 1 one_ne_zero)
  let Z := FGModuleCat.of ℂ (Fin 0 → ℂ)
  have : Subsingleton (Z ⟶ Z) := ⟨fun f g => (homEquiv Z Z).injective <|
    LinearMap.ext fun _ => @Subsingleton.elim (Fin 0 → ℂ) _ _ _⟩
  let F : B ⥤ FGModuleCat.{0} ℂ := (Functor.const B).obj Z
  have : F.Full := ⟨fun f => ⟨0, @Subsingleton.elim (Z ⟶ Z) _ _ _⟩⟩
  have : F.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have : F.Additive := ⟨fun {_ _ _ _} => @Subsingleton.elim (Z ⟶ Z) _ _ _⟩
  have : F.Linear ℂ := ⟨fun _ _ => @Subsingleton.elim (Z ⟶ Z) _ _ _⟩
  have := h.essSurj_of_isRestriction (FGModuleCat.{0} ℂ) T' F
    ⟨fun a ψ => by
      rw [Subsingleton.elim ψ 0, map_zero, show F.map (0 : a ⟶ a) = 0 from
        @Subsingleton.elim (Z ⟶ Z) _ _ _, map_zero],
    fun _ _ => @Subsingleton.elim (Z ⟶ Z) _ _ _⟩
  obtain ⟨b, ⟨j⟩⟩ := this.mem_essImage (FGModuleCat.of ℂ ℂ)
  have : Subsingleton ℂ := @Equiv.subsingleton _ _
    (FGModuleCat.isoToLinearEquiv j).symm.toEquiv
    (inferInstanceAs (Subsingleton (Fin 0 → ℂ)))
  exact zero_ne_one (α := ℂ) (Subsingleton.elim _ _)

end VectorSpaces

section TwoPoints

open scoped Classical

/-- The closed algebra of two points. -/
abbrev two : CommFrobeniusAlgebra.{0, 0} ℂ :=
  CommFrobeniusAlgebra.pi fun _ : Fin 2 => point 1 one_ne_zero

/-- The unit vector at a point. -/
abbrev unitVec (i : Fin 2) : two := Pi.single i (1 : ℂ)

theorem isPrimitiveIdempotentElem_unitVec (i : Fin 2) : IsPrimitiveIdempotentElem (unitVec i) := by
  obtain ⟨h1, h2, h3⟩ := (OpenClosedTFT.primitive_pi_iff (k := ℂ) (f := Pi.single i (1 : ℂ))).2
    ⟨i, rfl⟩
  refine ⟨h1, h2, fun f g hf hg hfg _ hsum => ?_⟩
  have hff : f * unitVec i = f := by rw [← hsum, mul_add, hfg, add_zero, hf.eq]
  rcases h3 f hf hff with h | h
  · exact Or.inl h
  · exact Or.inr (add_left_cancel (a := f) (by rw [add_zero, hsum]; exact h.symm))

theorem one_not_isPrimitiveIdempotentElem : ¬ IsPrimitiveIdempotentElem (1 : two) := by
  intro h
  have key : ∀ i j : Fin 2, i ≠ j → unitVec i * unitVec j = 0 := fun i j hij => by
    show (Pi.single i (1 : ℂ) : Fin 2 → ℂ) * Pi.single j (1 : ℂ) = 0
    funext l; by_cases hl : l = i
    · subst hl; simp [hij]
    · simp [hl]
  rcases h.eq_zero_or_eq_zero (unitVec 0) (unitVec 1)
    (isPrimitiveIdempotentElem_unitVec 0).isIdempotentElem
    (isPrimitiveIdempotentElem_unitVec 1).isIdempotentElem (key 0 1 (by decide))
    (key 1 0 (by decide))
    (by
      show (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) + Pi.single 1 (1 : ℂ) = 1
      funext l; fin_cases l <;> simp) with h0 | h0
  · exact (isPrimitiveIdempotentElem_unitVec 0).ne_zero h0
  · exact (isPrimitiveIdempotentElem_unitVec 1).ne_zero h0

theorem points_ne_one (x : two.Points) : (x : two) ≠ 1 := fun h =>
  one_not_isPrimitiveIdempotentElem (h ▸ x.2)

theorem two_le_card_points : 2 ≤ Nat.card two.Points := by
  have hinj : Function.Injective
      fun i => (⟨unitVec i, isPrimitiveIdempotentElem_unitVec i⟩ : two.Points) := fun i j h => by
    by_contra hne
    have := congrArg (fun x : two.Points => (x : two) i) h
    simp [hne] at this
  simpa using Nat.card_le_card_of_injective _ hinj

theorem card_points_two : Nat.card two.Points = 2 := by
  obtain ⟨p, -⟩ := points_equiv_spec (C := two) (X := Fin 2) AlgEquiv.refl
  rw [← Nat.card_congr p, Nat.card_fin]

theorem single_mul_sum (i : Fin 2) (x : ℂ) (c : Fin 2 → ℂ) :
    ((Pi.single i x : Fin 2 → ℂ) * c) 0 + ((Pi.single i x : Fin 2 → ℂ) * c) 1 = x * c i := by
  fin_cases i <;> simp

/-- Vector spaces supported at one of two points. -/
def vectAt (i : Fin 2) : BoundaryTheory two (FGModuleCat.{0} ℂ) :=
  let V := vect 1 one_ne_zero
  { finite := V.finite
    boundaryTrace := V.boundaryTrace
    boundaryTrace_comm := V.boundaryTrace_comm
    nondegenerate := V.nondegenerate
    toEnd := fun W => (V.toEnd W).comp (Pi.evalAlgHom ℂ (fun _ : Fin 2 => ℂ) i)
    central := fun a b c ψ => V.central a b (c i) ψ
    adjoint := fun W => LinearMap.single ℂ (fun _ : Fin 2 => ℂ) i ∘ₗ V.adjoint W
    adjoint_spec := fun W ψ c => by
      change _ = V.boundaryTrace W (ψ ≫ V.toEnd W (c i))
      rw [← V.adjoint_spec W ψ (c i)]
      change ((LinearMap.lsum ℂ (fun _ : Fin 2 => ℂ) ℂ) fun _ => ((1 : ℂ) * 1) • LinearMap.id)
        ((Pi.single i (V.adjoint W ψ : ℂ) : Fin 2 → ℂ) * (show Fin 2 → ℂ from c)) =
          ((1 : ℂ) * 1) * ((V.adjoint W ψ : ℂ) * c i)
      simp only [LinearMap.lsum]
      simp
      exact single_mul_sum i _ c
    cardy := fun a b n e e' h ψ => by
      refine (V.cardy a b n e e' h ψ).trans (congrArg (V.toEnd b) ?_)
      change (V.adjoint a ψ : ℂ) = (Pi.single i (V.adjoint a ψ : ℂ) : Fin 2 → ℂ) i
      rw [Pi.single_eq_same] }

theorem toEnd_vectAt_self (i : Fin 2) :
    (vectAt i).toEnd (FGModuleCat.of ℂ ℂ) (unitVec i) = 1 := by
  refine Eq.trans (congrArg ((vect 1 one_ne_zero).toEnd (FGModuleCat.of ℂ ℂ))
    (show unitVec i i = (1 : ℂ) by simp)) (map_one _)

/-- Theories at different points have equal traces, yet neither restricts to the other. -/
theorem not_isRestriction_vectAt :
    ¬ (vectAt 0).IsRestriction (vectAt 1) (𝟭 (FGModuleCat.{0} ℂ)) := by
  intro h
  have := h.2 (FGModuleCat.of ℂ ℂ) (unitVec 0)
  have h0 : (vectAt 1).toEnd (FGModuleCat.of ℂ ℂ) (unitVec 0) = 0 := by
    refine Eq.trans (congrArg ((vect 1 one_ne_zero).toEnd (FGModuleCat.of ℂ ℂ))
      (show unitVec 0 1 = (0 : ℂ) by simp)) (map_zero _)
  rw [Functor.id_map, toEnd_vectAt_self 0] at this
  change (vectAt 1).toEnd (FGModuleCat.of ℂ ℂ) (unitVec 0) = 1 at this
  rw [h0] at this
  have h1 := congrArg (fun f => lin f (1 : ℂ)) this
  exact zero_ne_one (α := ℂ) h1

/-- A theory from the axioms in the form of the lemmas. -/
def ofHyp {C : CommFrobeniusAlgebra.{0, 0} ℂ} {B : Type 1} [Category.{0} B] [Preadditive B]
    [Linear ℂ B] {θ : ∀ a : B, (a ⟶ a) →ₗ[ℂ] ℂ} {ι : ∀ a : B, C →ₗ[ℂ] (a ⟶ a)}
    {adj : ∀ a : B, (a ⟶ a) →ₗ[ℂ] C}
    (H : OpenClosedTFT.BoundaryHyp ℂ C B C.form θ ι adj) : BoundaryTheory C B where
  finite := H.finite
  boundaryTrace := θ
  boundaryTrace_comm := H.cyclic
  nondegenerate := H.nondegenerate
  toEnd a := AlgHom.ofLinearMap (ι a : C →ₗ[ℂ] End a) (H.map_one a) fun c d => by
    rw [End.mul_def, mul_comm c d]
    exact H.map_mul a d c
  central := H.central
  adjoint := adj
  adjoint_spec := H.adjoint
  cardy a b n e e' h ψ := H.cardy a b n e e' (fun ν μ => h μ ν) ψ

/-- Vector spaces at one of two points can be enlarged by a line at the other. -/
theorem vectAt_not_isMaximal : ¬ (vectAt 0).IsMaximal := by
  intro hT
  let φ : (two : Type) ≃ₐ[ℂ] (Fin 2 → ℂ) := AlgEquiv.refl
  have hi : ∀ b, ((vectAt 0).toEnd b).toLinearMap (φ.symm (Pi.single 1 1)) = 0 := fun b => by
    refine Eq.trans (congrArg ((vect 1 one_ne_zero).toEnd b)
      (show unitVec 1 0 = (0 : ℂ) by simp)) (map_zero _)
  obtain ⟨t, e, H'⟩ := (vectAt 0).boundaryHyp.exists_extension φ hi
  have := hT.essSurj_of_isRestriction (OpenClosedTFT.AdjoinPoint ℂ (FGModuleCat.{0} ℂ)) (ofHyp H')
    (OpenClosedTFT.AdjoinPoint.inclusion ℂ (FGModuleCat.{0} ℂ)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨b, ⟨i⟩⟩ := this.mem_essImage (⟨none⟩ : OpenClosedTFT.AdjoinPoint ℂ (FGModuleCat.{0} ℂ))
  exact (OpenClosedTFT.AdjoinPoint.isEmpty_iso (k := ℂ) b).false i.symm

end TwoPoints

section DualNumbers

/-- The dual numbers with the coefficient of `ε` as form. -/
abbrev dual : CommFrobeniusAlgebra.{0, 0} ℂ where
  carrier := DualNumber ℂ
  form := TrivSqZeroExt.sndHom ℂ ℂ
  isFrobeniusForm := ⟨inferInstanceAs (Module.Finite ℂ (ℂ × ℂ)), fun I hI =>
    (Submodule.eq_bot_iff I).2 fun x hx => TrivSqZeroExt.ext
      (by simpa [DualNumber.snd_mul] using hI _ (I.mul_mem_left DualNumber.eps hx)) (hI x hx)⟩

/-- The only idempotents of the dual numbers are `0` and `1`. -/
theorem eq_zero_or_one {x : DualNumber ℂ} (h : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  have h1 : x.fst * x.fst = x.fst := by simpa using congrArg TrivSqZeroExt.fst h.eq
  have h2 : x.fst * x.snd + x.snd * x.fst = x.snd := by
    simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd h.eq
  rcases mul_eq_zero.1 (show x.fst * (x.fst - 1) = 0 by linear_combination h1) with e | e
  · left; exact TrivSqZeroExt.ext e (by rw [e] at h2; simpa using h2.symm)
  · right
    have e' : x.fst = 1 := sub_eq_zero.1 e
    exact TrivSqZeroExt.ext e' (by rw [e'] at h2; simp at h2; simpa using h2)

/-- A nilpotent makes no further point: the dual numbers have one. -/
theorem card_points_dual : Nat.card dual.Points = 1 := by
  have h : IsPrimitiveIdempotentElem (1 : dual) :=
    { isIdempotentElem := IsIdempotentElem.one
      ne_zero := one_ne_zero
      eq_zero_or_eq_zero := fun f g hf hg hfg _ hs => (eq_zero_or_one hf).imp_right fun h1 => by
        rw [h1, one_mul] at hfg; exact hfg }
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨1, h⟩⟩⟩
  exact ((eq_zero_or_one a.2.isIdempotentElem).resolve_left a.2.ne_zero).trans
    ((eq_zero_or_one b.2.isIdempotentElem).resolve_left b.2.ne_zero).symm

end DualNumbers

section OpenClosedAlgebra

variable {k : Type u₁} [Field k] {C : CommFrobeniusAlgebra.{u₁, v} k} {B : Type u}
  [Category.{v} B] [Preadditive B] [Linear k B] (T : BoundaryTheory C B)

/-- The open sector of a boundary theory: composition is the product. -/
@[reducible] def openSector : OpenSectorAlgebra.{v} k B :=
  OpenSectorAlgebra.mk (fun a b => a ⟶ b) (fun a b c => Linear.comp (S := k) a b c) 𝟙
    (fun _ _ _ _ x y z => Category.assoc x y z) (fun _ _ x => Category.id_comp x)
    (fun _ _ x => Category.comp_id x) T.boundaryTrace (fun a => T.finite a a)
    fun a => ⟨fun x hx => T.nondegenerate a a x hx,
      fun y hy => T.nondegenerate a a y fun x => (T.boundaryTrace_comm a a y x).trans (hy x)⟩

theorem isPerfPair_pairing (a b : B) : ((openSector T).pairing a b).IsPerfPair := by
  have := T.finite a b
  have := T.finite b a
  show ((Linear.comp (S := k) a b a).compr₂ (T.boundaryTrace a)).IsPerfPair
  refine LinearMap.IsPerfPair.of_injective
    (fun x y h => sub_eq_zero.1 <| T.nondegenerate a b _ fun φ => ?_)
    (fun x y h => sub_eq_zero.1 <| T.nondegenerate b a _ fun φ => ?_)
  · have := LinearMap.congr_fun h φ
    simpa [Preadditive.sub_comp, map_sub, sub_eq_zero] using this
  · have := LinearMap.congr_fun h φ
    rw [T.boundaryTrace_comm b a]
    simpa [Preadditive.comp_sub, map_sub, sub_eq_zero] using this

/-- A boundary theory is an open and closed algebra in the sense of
`Canon.AlgebraicTopology.TQFT.OpenClosed.Maximal`, with the same states, products, traces and
transition maps. -/
def toOpenClosedAlgebra : OpenClosedAlgebra k C B where
  A := openSector T
  perfect := ⟨isPerfPair_pairing T, fun a b x y => T.boundaryTrace_comm a b x y⟩
  T :=
    { closedToOpen := fun a => (T.toEnd a).toLinearMap
      openToClosed := T.adjoint
      map_mul := fun a φ ψ => (congrArg (T.toEnd a) (mul_comm φ ψ)).trans (map_mul (T.toEnd a) ψ φ)
      map_one := fun a => map_one (T.toEnd a)
      central := T.central
      adjoint := T.adjoint_spec }
  cardy a b (ψ : a ⟶ a) (χ : b ⟶ b) := by
    show LinearMap.trace k (b ⟶ a)
        ((Linear.comp (S := k) b a a).flip ψ ∘ₗ Linear.comp b b a χ) =
      T.boundaryTrace b (T.toEnd b (T.adjoint a ψ) ≫ χ)
    rw [T.boundaryTrace_comm, ← T.adjoint_spec, mul_comm,
      ← T.boundaryHyp.trace_comp_comp b a χ ψ]
    congr 1
    ext x
    simp [Linear.comp, Linear.leftComp, Linear.rightComp]

/-- Maximality in the two senses: the open and closed algebra of `T` has no proper enlargement
only if `T` has none. -/
theorem essSurj_of_toOpenClosedAlgebra_isMaximal (h : (toOpenClosedAlgebra T).IsMaximal)
    (B' : Type u) [Category.{v} B'] [Preadditive B'] [Linear k B'] (T' : BoundaryTheory C B')
    (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful] (hF : T.IsRestriction T' F) :
    F.EssSurj := by
  let G : (openSector T).BoundaryCondition ⥤ (openSector T').BoundaryCondition :=
    { obj := fun a => F.obj a
      map := fun {b a} f => F.map f
      map_id := fun a => F.map_id a
      map_comp := fun {c b a} f g => F.map_comp g f }
  have hfull : G.Full := ⟨fun f => F.map_surjective f⟩
  have hfaith : G.Faithful := ⟨fun h => F.map_injective h⟩
  have := h
    { B₀' := B'
      𝒯' := toOpenClosedAlgebra T'
      F := G
      full := hfull
      faithful := hfaith
      trace_map := hF.1
      closedToOpen_map := fun a φ => (hF.2 a φ).symm
      openToClosed_map := fun a f => adjoint_map_of_isRestriction T T' F hF a f }
  refine ⟨fun b => ?_⟩
  obtain ⟨a, ⟨i⟩⟩ := this.mem_essImage b
  exact ⟨a, ⟨⟨i.inv, i.hom, i.hom_inv_id, i.inv_hom_id⟩⟩⟩

end OpenClosedAlgebra

end OpenClosed.BoundaryTheorySanity

end Tests
