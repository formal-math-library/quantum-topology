import Canon.Lemmas.AlgebraicGeometry.SpecDerivation
import Canon.Lemmas.RingTheory.Jacobian.PointDimension
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Basic

/-!
# Affine four-space with its standard Poisson bracket

On the spectrum of `k[x₁, y₁, x₂, y₂]` the bracket `∑ ∂f/∂xᵢ ∂g/∂yᵢ - ∂f/∂yᵢ ∂g/∂xᵢ` is defined
on the sections over every open set and is non-degenerate on every affine open set.  The plane
`y₁ = y₂ = 0` is closed under it and the plane `x₂ = y₂ = 0` is not.
-/

noncomputable section

universe u

namespace AlgebraicGeometry.SymplecticSpace

open CategoryTheory TopologicalSpace MvPolynomial

variable (k : Type u) [CommRing k]

/-- The coordinate ring `k[x₁, y₁, x₂, y₂]`, the variables numbered in this order. -/
abbrev Coord : Type u := MvPolynomial (Fin 4) k

/-- Affine four-space over `k`. -/
abbrev space : Scheme.{u} := Spec (.of (Coord k))

/-- The projection of affine four-space to the spectrum of the base. -/
abbrev proj : space k ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k (Coord k)))

variable {k}

/-- The partial derivative on the sections over an open set. -/
def d (i : Fin 4) (U : (space k).Opens) : Γ(space k, U) →+ Γ(space k, U) :=
  specDeriv (pderiv i : Derivation k (Coord k) (Coord k)) U

theorem pderiv_comm (i j : Fin 4) (f : Coord k) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    classical
    simp only [Derivation.leibniz, map_add, smul_eq_mul, pderiv_X, h]
    rcases eq_or_ne n i with rfl | hi <;> rcases eq_or_ne n j with rfl | hj <;>
      simp [*, add_comm]

theorem d_comm (i j : Fin 4) {U : (space k).Opens} (s : Γ(space k, U)) :
    d i U (d j U s) = d j U (d i U s) :=
  specDeriv_comm _ _ (pderiv_comm i j) s

theorem d_mul (i : Fin 4) {U : (space k).Opens} (s t : Γ(space k, U)) :
    d i U (s * t) = s * d i U t + d i U s * t :=
  specDeriv_mul _ s t

/-- The coordinate functions on an open set. -/
def coord (U : (space k).Opens) (i : Fin 4) : Γ(space k, U) := specConst U (X i)

theorem d_specConst (i : Fin 4) (U : (space k).Opens) (a : Coord k) :
    d i U (specConst U a) = specConst U (pderiv i a) :=
  specDeriv_specConst _ U a

theorem d_coord (i j : Fin 4) (U : (space k).Opens) :
    d i U (coord U j) = if i = j then 1 else 0 := by
  classical
  rw [coord, d_specConst]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

/-- The bracket on the sections over an open set. -/
def brack (U : (space k).Opens) (f g : Γ(space k, U)) : Γ(space k, U) :=
  d 0 U f * d 1 U g - d 1 U f * d 0 U g + (d 2 U f * d 3 U g - d 3 U f * d 2 U g)

theorem brack_self {U : (space k).Opens} (f : Γ(space k, U)) : brack U f f = 0 := by
  simp only [brack]; ring

theorem brack_jacobi {U : (space k).Opens} (f g h : Γ(space k, U)) :
    brack U f (brack U g h) = brack U (brack U f g) h + brack U g (brack U f h) := by
  simp only [brack, map_add, map_sub, d_mul, d_comm 1 0, d_comm 2 0, d_comm 3 0, d_comm 2 1,
    d_comm 3 1, d_comm 3 2]
  ring

theorem brack_mul {U : (space k).Opens} (f g h : Γ(space k, U)) :
    brack U f (g * h) = brack U f g * h + g * brack U f h := by
  simp only [brack, d_mul]; ring

/-- The Poisson algebra of the sections over an open set, for an algebra structure in which the
scalars are the constant functions. -/
def poisson (U : (space k).Opens) [Algebra k Γ(space k, U)]
    (hU : ∀ c, algebraMap k Γ(space k, U) c = specConst U (C c)) :
    PoissonAlgebra k Γ(space k, U) :=
  have hd : ∀ i (c : k) (s : Γ(space k, U)), d i U (c • s) = c • d i U s := fun i c s => by
    rw [Algebra.smul_def, Algebra.smul_def, d_mul, hU, d_specConst, pderiv_C, map_zero, zero_mul,
      add_zero]
  { bracket := LinearMap.mk₂ k (brack U)
      (fun a b c => by simp only [brack, map_add]; ring)
      (fun r a b => by simp only [brack, hd]; simp only [Algebra.smul_def]; ring)
      (fun a b c => by simp only [brack, map_add]; ring)
      (fun r a b => by simp only [brack, hd]; simp only [Algebra.smul_def]; ring)
    bracket_self := brack_self
    jacobi := brack_jacobi
    leibniz := brack_mul }

theorem proj_algebraMap (U : (space k).Opens) (c : k) :
    (((Scheme.ΓSpecIso (.of k)).inv ≫ (proj k).appLE ⊤ U (by simp)).hom) c =
      specConst U (C c) := by
  show (((Scheme.ΓSpecIso (.of k)).inv ≫ (proj k).appTop ≫
    (space k).presheaf.map (homOfLE le_top).op).hom) c = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

theorem map_brack {U V : (space k).Opens} (h : V ≤ U) (f g : Γ(space k, U)) :
    ((space k).presheaf.map (homOfLE h).op).hom (brack U f g) =
      brack V (((space k).presheaf.map (homOfLE h).op).hom f)
        (((space k).presheaf.map (homOfLE h).op).hom g) := by
  simp only [brack, d, map_add, map_sub, map_mul, specDeriv_map]

theorem span_coord {V : (space k).Opens} (hV : IsAffineOpen V) [Algebra k Γ(space k, V)]
    (hk : ∀ c, algebraMap k Γ(space k, V) c = specConst V (C c)) :
    Submodule.span Γ(space k, V)
      (Set.range fun i => KaehlerDifferential.D k Γ(space k, V) (coord V i)) = ⊤ := by
  algebraize [specConst V]
  have : IsScalarTower k (Coord k) Γ(space k, V) := .of_algebraMap_eq fun c => hk c
  have : Algebra.FormallyUnramified (Coord k) Γ(space k, V) := by
    have h1 := Scheme.Hom.formallyUnramified_appLE (𝟙 (space k)) (isAffineOpen_top _) hV
      (by simp)
    have e : specConst V = ((𝟙 (space k) : space k ⟶ space k).appLE ⊤ V (by simp)).hom.comp
        (Scheme.ΓSpecIso (.of (Coord k))).inv.hom := by
      rw [← CommRingCat.hom_comp]; rfl
    have h2 : (specConst V).FormallyUnramified := by
      rw [e]
      exact (RingHom.FormallyUnramified.of_surjective (f :=
          (Scheme.ΓSpecIso (.of (Coord k))).inv.hom)
        (Scheme.ΓSpecIso (.of (Coord k))).commRingCatIsoToRingEquiv.symm.surjective).comp h1
    exact h2
  rw [eq_top_iff]
  rintro ω -
  obtain ⟨t, rfl⟩ : ω ∈ LinearMap.range
      (KaehlerDifferential.mapBaseChange k (Coord k) Γ(space k, V)) := by
    rw [KaehlerDifferential.range_mapBaseChange, LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul b w =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    refine Submodule.smul_mem _ b ?_
    have hw : w ∈ Submodule.span (Coord k) (Set.range fun i =>
        KaehlerDifferential.D k (Coord k) (X i)) := by
      have hb : (fun i => KaehlerDifferential.D k (Coord k) (X i)) =
          ⇑(KaehlerDifferential.mvPolynomialBasis k (Fin 4)) := funext fun i => by
        apply (KaehlerDifferential.mvPolynomialBasis k (Fin 4)).repr.injective
        simp
      rw [hb, Module.Basis.span_eq]
      trivial
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a y _ hy =>
      rw [map_smul, ← IsScalarTower.algebraMap_smul Γ(space k, V) a]
      exact Submodule.smul_mem _ _ hy

/-- The index of the coordinate conjugate to a given one. -/
def partner : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- The bracket of a coordinate with its conjugate. -/
def pairSign {R : Type*} [One R] [Neg R] : Fin 4 → R := ![1, -1, 1, -1]

theorem brack_coord {U : (space k).Opens} (i : Fin 4) (g : Γ(space k, U)) :
    brack U (coord U i) g = pairSign i * d (partner i) U g := by
  fin_cases i <;> simp [brack, d_coord, pairSign, partner]

theorem bijective_lift_of_coord {V : (space k).Opens} (hV : IsAffineOpen V)
    [Algebra k Γ(space k, V)] (hk : ∀ c, algebraMap k Γ(space k, V) c = specConst V (C c))
    (H : Derivation k Γ(space k, V) (Derivation k Γ(space k, V) Γ(space k, V)))
    (w : Fin 4 → Γ(space k, V)) (hw : ∀ i, IsUnit (w i))
    (hH : ∀ i g, H (coord V i) g = w i * d (partner i) V g) :
    Function.Bijective H.liftKaehlerDifferential := by
  choose v hs using fun i => (hw i).exists_right_inv
  have hpp : ∀ i, partner (partner i) = i := fun i => by fin_cases i <;> rfl
  have span := span_coord hV hk
  have hsum : ∀ (F : Fin 4 → Derivation k Γ(space k, V) Γ(space k, V)) (x : Γ(space k, V)),
      (∑ i, F i) x = ∑ i, F i x := fun F x => by simp [Fin.sum_univ_four]
  have hlift : ∀ i g, H.liftKaehlerDifferential
      (KaehlerDifferential.D k Γ(space k, V) (coord V i)) g = w i * d (partner i) V g :=
    fun i g => by rw [Derivation.liftKaehlerDifferential_comp_D, hH]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro ω hω
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Γ(space k, V)).1
      (span ▸ Submodule.mem_top : ω ∈ _)
    refine Finset.sum_eq_zero fun i _ => ?_
    suffices c i = 0 by rw [this, zero_smul]
    have h := congrArg (fun E : Derivation k Γ(space k, V) Γ(space k, V) =>
      E (coord V (partner i))) hω
    simp only [map_sum, map_smul, hsum, Derivation.smul_apply, smul_eq_mul,
      hlift, Derivation.zero_apply, d_coord] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [if_neg fun e => hj (by rw [← hpp j, e, hpp i]), mul_zero, mul_zero])
      (fun hi => absurd (Finset.mem_univ i) hi), if_pos rfl, mul_one] at h
    linear_combination v i * h - c i * hs i
  · intro E
    refine ⟨∑ i, (E (coord V (partner i)) * v i) •
      KaehlerDifferential.D k Γ(space k, V) (coord V i), ?_⟩
    have ext_coord : ∀ D D' : Derivation k Γ(space k, V) Γ(space k, V),
        (∀ i, D (coord V i) = D' (coord V i)) → D = D' := by
      intro D D' h
      have : D.liftKaehlerDifferential = D'.liftKaehlerDifferential :=
        LinearMap.ext_on_range span fun i => by
          rw [D.liftKaehlerDifferential_comp_D, D'.liftKaehlerDifferential_comp_D]; exact h i
      rw [← D.liftKaehlerDifferential_comp, this, D'.liftKaehlerDifferential_comp]
    refine ext_coord _ _ fun j => ?_
    simp only [map_sum, map_smul, hsum, Derivation.smul_apply, smul_eq_mul,
      hlift, d_coord]
    rw [Finset.sum_eq_single (partner j) (fun i _ hi => by
      rw [if_neg fun e => hi (by rw [← hpp i, e]), mul_zero, mul_zero])
      (fun hi => absurd (Finset.mem_univ _) hi), hpp, if_pos rfl, mul_one]
    linear_combination E (coord V j) * hs (partner j)

theorem bijective_lift {V : (space k).Opens} (hV : IsAffineOpen V) [Algebra k Γ(space k, V)]
    (hk : ∀ c, algebraMap k Γ(space k, V) c = specConst V (C c))
    (H : Derivation k Γ(space k, V) (Derivation k Γ(space k, V) Γ(space k, V)))
    (hH : ∀ f g, H f g = brack V f g) : Function.Bijective H.liftKaehlerDifferential :=
  bijective_lift_of_coord hV hk H pairSign (fun i => by fin_cases i <;> simp [pairSign])
    fun i g => by rw [hH, brack_coord]

theorem smooth_proj : Smooth (proj k) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2
    ({ formallySmooth := inferInstance, finitePresentation := inferInstance } :
      Algebra.Smooth k (Coord k))

/-- The restriction to the plane `y₁ = y₂ = 0`. -/
def lagrangianMap : Coord k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![X 0, 0, X 1, 0]

/-- The restriction to the plane `x₂ = y₂ = 0`. -/
def symplecticMap : Coord k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![X 0, X 1, 0, 0]

/-- The morphism from the plane given by a map of coordinate rings. -/
abbrev planeIn (φ : Coord k →ₐ[k] MvPolynomial (Fin 2) k) :
    Spec (.of (MvPolynomial (Fin 2) k)) ⟶ space k :=
  Spec.map (CommRingCat.ofHom φ.toRingHom)

theorem surjective_of_X {φ : Coord k →ₐ[k] MvPolynomial (Fin 2) k}
    (h : ∀ j, ∃ i, φ (X i) = X j) : Function.Surjective φ := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  obtain ⟨i, hi⟩ := h j
  exact ⟨X i, hi⟩

theorem surjective_lagrangianMap : Function.Surjective (lagrangianMap (k := k)) :=
  surjective_of_X fun j => ⟨![0, 2] j, by fin_cases j <;> simp [lagrangianMap]⟩

theorem surjective_symplecticMap : Function.Surjective (symplecticMap (k := k)) :=
  surjective_of_X fun j => ⟨![0, 1] j, by fin_cases j <;> simp [symplecticMap]⟩

theorem isClosedImmersion_planeIn {φ : Coord k →ₐ[k] MvPolynomial (Fin 2) k}
    (h : Function.Surjective φ) : IsClosedImmersion (planeIn φ) :=
  IsClosedImmersion.spec_of_surjective _ h

theorem lagrangianMap_pderiv (f : Coord k) :
    lagrangianMap (pderiv 0 f) = pderiv 0 (lagrangianMap f) ∧
      lagrangianMap (pderiv 2 f) = pderiv 1 (lagrangianMap f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [lagrangianMap]
  | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2]
  | mul_X p n h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h.1, h.2]
    fin_cases n <;> simp [lagrangianMap]

theorem specValue_app (φ : Coord k →ₐ[k] MvPolynomial (Fin 2) k) {V : (space k).Opens}
    (x : (planeIn φ) ⁻¹ᵁ V) (t : Γ(space k, V)) :
    specValue x (((planeIn φ).app V).hom t) =
      Localization.localRingHom (PrimeSpectrum.comap φ.toRingHom (specPoint x)).asIdeal
        (specPoint x).asIdeal φ.toRingHom rfl
        (specValue (⟨PrimeSpectrum.comap φ.toRingHom (specPoint x), x.2⟩ : V) t) :=
  StructureSheaf.comapₗ_eq_localRingHom _ V _ (fun _ h => h) t x

theorem app_d_eq_zero (φ : Coord k →ₐ[k] MvPolynomial (Fin 2) k) (i : Fin 4) (j : Fin 2)
    (hij : ∀ a, φ (pderiv i a) = pderiv j (φ a)) {V : (space k).Opens} (s : Γ(space k, V))
    (hs : ((planeIn φ).app V).hom s = 0) : ((planeIn φ).app V).hom (d i V s) = 0 := by
  refine specValue_injective fun x => ?_
  let ψ := Localization.localRingHom (PrimeSpectrum.comap φ.toRingHom (specPoint x)).asIdeal
    (specPoint x).asIdeal φ.toRingHom rfl
  let y : V := ⟨PrimeSpectrum.comap φ.toRingHom (specPoint x), x.2⟩
  have key : ∀ b, ψ ((pderiv i : Derivation k (Coord k) (Coord k)).localize
        (specPoint y).asIdeal.primeCompl b) =
      (pderiv j : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)).localize
        (specPoint x).asIdeal.primeCompl (ψ b) := by
    intro b
    obtain ⟨⟨a, t⟩, hb⟩ := IsLocalization.surj (specPoint y).asIdeal.primeCompl b
    have htl : ∀ a : Coord k, ψ (algebraMap _ _ a) = algebraMap _ _ (φ a) :=
      fun a => Localization.localRingHom_to_map _ _ _ _ a
    have h1 := (Derivation.localize_mul (specPoint y).asIdeal.primeCompl
      (pderiv i : Derivation k (Coord k) (Coord k)) b (algebraMap _ _ (t : Coord k))).symm.trans
      (congrArg _ hb)
    rw [Derivation.localize_algebraMap, Derivation.localize_algebraMap] at h1
    have h2 := congrArg ψ hb
    rw [map_mul, htl, htl] at h2
    have h3 := (Derivation.localize_mul (specPoint x).asIdeal.primeCompl
      (pderiv j : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) (ψ b)
      (algebraMap _ _ (φ t))).symm.trans (congrArg _ h2)
    rw [Derivation.localize_algebraMap, Derivation.localize_algebraMap] at h3
    have h4 := congrArg ψ h1
    rw [map_add, map_mul, map_mul, htl, htl, htl, hij, hij] at h4
    have hu : IsUnit (ψ (algebraMap _ _ (t : Coord k))) :=
      (IsLocalization.map_units _ t).map ψ
    rw [htl] at hu
    refine hu.mul_right_cancel ?_
    linear_combination h4 - h3
  rw [specValue_app, d, specValue_specDeriv, key, ← specValue_app, hs, map_zero, map_zero]

theorem app_brack_eq_zero {V : (space k).Opens} (f g : Γ(space k, V))
    (hf : ((planeIn lagrangianMap).app V).hom f = 0)
    (hg : ((planeIn lagrangianMap).app V).hom g = 0) :
    ((planeIn lagrangianMap).app V).hom (brack V f g) = 0 := by
  have h0 := app_d_eq_zero (V := V) _ 0 0 fun a => (lagrangianMap_pderiv (k := k) a).1
  have h2 := app_d_eq_zero (V := V) _ 2 1 fun a => (lagrangianMap_pderiv (k := k) a).2
  simp only [brack, map_add, map_sub, map_mul, h0 f hf, h0 g hg, h2 f hf, h2 g hg]
  ring

theorem brack_coord_two_three (U : (space k).Opens) :
    brack U (coord U 2) (coord U 3) = 1 := by
  simp [brack, d_coord]

theorem app_coord (φ : Coord k →ₐ[k] MvPolynomial (Fin 2) k) (i : Fin 4) :
    ((planeIn φ).app ⊤).hom (coord ⊤ i) = specConst _ (φ (X i)) := by
  have h := congrArg (fun f => f.hom (X i))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom))
  exact h.symm

theorem app_symplecticMap_coord :
    ((planeIn (symplecticMap (k := k))).app ⊤).hom (coord ⊤ 2) = 0 ∧
      ((planeIn (symplecticMap (k := k))).app ⊤).hom (coord ⊤ 3) = 0 := by
  rw [app_coord, app_coord]
  simp only [symplecticMap, aeval_X, Matrix.cons_val]
  exact ⟨RingHom.map_zero (specConst _), RingHom.map_zero (specConst _)⟩

section Field

variable {K : Type u} [Field K]

theorem ringKrullDim_stalk {n : ℕ} {x : Spec (.of (MvPolynomial (Fin n) K))}
    (h : IsClosed ({x} : Set (Spec (.of (MvPolynomial (Fin n) K))))) :
    ringKrullDim ((Spec (.of (MvPolynomial (Fin n) K))).presheaf.stalk x) = n := by
  let p : PrimeSpectrum (MvPolynomial (Fin n) K) := x
  have : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 h
  let : Algebra (MvPolynomial (Fin n) K)
      ((Spec (.of (MvPolynomial (Fin n) K))).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra _ p
  have : IsLocalization.AtPrime ((Spec (.of (MvPolynomial (Fin n) K))).presheaf.stalk x)
      p.asIdeal := StructureSheaf.IsLocalization.to_stalk _ p
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal
      ((Spec (.of (MvPolynomial (Fin n) K))).presheaf.stalk x),
    MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

theorem dimension_plane {φ : Coord K →ₐ[K] MvPolynomial (Fin 2) K} (hφ : Function.Surjective φ)
    (x : Spec (.of (MvPolynomial (Fin 2) K)))
    (hx : IsClosed ({x} : Set (Spec (.of (MvPolynomial (Fin 2) K))))) :
    ringKrullDim ((Spec (.of (MvPolynomial (Fin 2) K))).presheaf.stalk x) +
        ringKrullDim ((Spec (.of (MvPolynomial (Fin 2) K))).presheaf.stalk x) =
      ringKrullDim ((space K).presheaf.stalk (planeIn φ x)) := by
  have h1 : IsClosed ({planeIn φ x} : Set (space K)) := by
    have := isClosedImmersion_planeIn hφ
    rw [← Set.image_singleton]
    exact (planeIn φ).isClosedEmbedding.isClosedMap _ hx
  rw [ringKrullDim_stalk hx, ringKrullDim_stalk h1]
  norm_cast

theorem isConnected_univ_space : _root_.IsConnected (Set.univ : Set (space K)) := by
  have : IrreducibleSpace (PrimeSpectrum (Coord K)) := PrimeSpectrum.irreducibleSpace
  exact (IrreducibleSpace.isIrreducible_univ (space K)).isConnected

end Field

end AlgebraicGeometry.SymplecticSpace
