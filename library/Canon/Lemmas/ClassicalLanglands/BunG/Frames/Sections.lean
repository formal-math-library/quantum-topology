/-
Sections of twisted bundles of families of torsors and their frames.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Charts
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Sections of twisted associated bundles and frames

For a family of torsors on a two-chart curve and a comatrix the twisted Čech map is surjective
for a large twist.  When it is surjective it stays so after every change of the parameters, the
sections commute with change of parameters, so frames are carried to frames, and locally on the
parameters a frame exists.

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_surjective_cech`: large twists.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.surjective_cech`: stability under change of base.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.isFrame`: frames are carried to frames.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_localFrame`: frames exist locally.
-/

noncomputable section

open Polynomial TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.DetCohomology (Lattice.exists_surjective_twist Lattice.baseChange_ker
  Lattice.finite_projective_ker)

universe u

/-- A finite projective module becomes free on the parts of a cover by basic opens. -/
theorem Module.span_free_away_eq_top (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    Ideal.span {g : R | Module.Free (Localization.Away g) (Localization.Away g ⊗[R] M)} = ⊤ := by
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  have := Module.finitePresentation_of_projective R M
  have : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    (Module.freeLocus_eq_univ (R := R) (M := M)).ge
      (Set.mem_univ (⟨p, hp.isPrime⟩ : PrimeSpectrum R))
  obtain ⟨g, hg, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) (Localization.AtPrime p)
  exact hg (hle (Ideal.subset_span (Module.Free.of_equiv
    (LocalizedModule.equivTensorProduct (Submonoid.powers g) M))))

/-- Along isomorphisms with an extension of scalars of a split surjection the kernels are
identified after the extension. -/
theorem LinearMap.exists_kerBaseChangeEquiv {R R' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] {L L' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    [Module.Projective R L'] {M M' : Type*} [AddCommGroup M] [Module R' M] [AddCommGroup M']
    [Module R' M'] {D : L →ₗ[R] L'} {D' : M →ₗ[R'] M'} (hD : Function.Surjective D)
    (e : R' ⊗[R] L ≃ₗ[R'] M) (e' : R' ⊗[R] L' ≃ₗ[R'] M')
    (h : ∀ z, D' (e z) = e' (D.baseChange R' z)) :
    ∃ f : R' ⊗[R] LinearMap.ker D ≃ₗ[R'] LinearMap.ker D',
      ∀ s x, (f (s ⊗ₜ x)).1 = e (s ⊗ₜ x.1) := by
  obtain ⟨hinj, hrange⟩ := Lattice.baseChange_ker hD R'
  have hmem : ∀ z, e ((LinearMap.ker D).subtype.baseChange R' z) ∈ LinearMap.ker D' := fun z ↦ by
    rw [LinearMap.mem_ker, h, LinearMap.mem_ker.1 (hrange.le ⟨z, rfl⟩), map_zero]
  refine ⟨LinearEquiv.ofBijective ((e.toLinearMap ∘ₗ
    (LinearMap.ker D).subtype.baseChange R').codRestrict _ hmem)
      ⟨fun z w hzw ↦ hinj (e.injective (congrArg Subtype.val hzw)), fun y ↦ ?_⟩, fun s x ↦ rfl⟩
  have hy : D.baseChange R' (e.symm y.1) = 0 := e'.injective (by
    rw [← h, e.apply_symm_apply, map_zero]
    exact y.2)
  obtain ⟨w, hw⟩ := hrange.ge (LinearMap.mem_ker.2 hy)
  exact ⟨w, Subtype.ext ((congrArg e hw).trans (e.apply_symm_apply y.1))⟩

namespace ClassicalLanglands.BunG

open HopfAlgebra (AffineTorsor)

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}

/-- A map of the parameters carries the powers of the coordinate to those of the coordinate. -/
theorem TwoChartTorsor.map_coord_zpow (f : R →ₐ[k] R') (m : ℤ) :
    Algebra.TensorProduct.map f (AlgHom.id k C.A) (↑(C.coord R ^ m) : R ⊗[k] C.A) =
      ↑(C.coord R' ^ m) := by
  have h : Units.map (Algebra.TensorProduct.map f (AlgHom.id k C.A) : R ⊗[k] C.A →* R' ⊗[k] C.A)
      (C.coord R) = C.coord R' := Units.ext (by simp [TwoChartCurve.coord])
  rw [← h, ← map_zpow]
  rfl

namespace TwoChartTorsor

variable (T : TwoChartTorsor H C R) {T' : TwoChartTorsor H C R'} {m : ℤ}

variable (c) in
/-- The Čech map, linear over the parameters. -/
def cechBase (m : ℤ) : T.P₀.rows c × T.P₁.rows c →ₗ[R] T.P.rows c :=
  (T.ι₀.rowsRestrict c).coprod
    (-((T.shift c (C.coord R) ^ m).toLinearMap ∘ₗ T.ι₁.rowsRestrict c))

/-- `cechBase` has the values of `cech`. -/
theorem cechBase_apply (x : T.P₀.rows c × T.P₁.rows c) : T.cechBase c m x = T.cech c m x := by
  simp only [cechBase, LinearMap.coprod_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, ← map_zpow, shift_apply]
  exact (sub_eq_add_neg _ _).symm

/-- The Čech map is linear over the parameters. -/
theorem cech_baseSMul (r : R) (x : T.P₀.rows c × T.P₁.rows c) :
    T.cech c m (T.baseSMul c r x) = (r ⊗ₜ[k] (1 : C.A)) • T.cech c m x := by
  simp [cech, baseSMul, AffineTorsor.Hom.mapRows_smul, smul_sub, smul_comm (r ⊗ₜ[k] (1 : C.A))]

/-- Surjectivity over the parameters is surjectivity of the Čech map. -/
theorem surjective_cechBase_iff :
    Function.Surjective (T.cechBase c m) ↔ Function.Surjective (T.cech c m) := by
  rw [show ⇑(T.cechBase c m) = T.cech c m from funext T.cechBase_apply]

/-- The twisted Čech map is surjective for all large twists. -/
theorem exists_surjective_cech (hc : FDComod.IsComatrix (k := k) c) :
    ∃ m₀ : ℤ, ∀ m, m₀ ≤ m → Function.Surjective (T.cech c m) := by
  obtain ⟨i, hi, hfin, -, h₀⟩ := T.chart₀ hc
  obtain ⟨i', hi', -, -, h₁⟩ := T.chart₁ hc
  obtain ⟨m₀, hm₀⟩ := Lattice.exists_surjective_twist h₀ h₁
  refine ⟨m₀, fun m hm ↦ T.surjective_cechBase_iff.1 fun y ↦ ?_⟩
  obtain ⟨⟨p, q⟩, hpq⟩ := hm₀ m hm y
  exact ⟨(p, -q), by simpa [cechBase] using hpq⟩

/-- The second chart twisted by a power of the coordinate is again a chart. -/
theorem chartTwist (hc : FDComod.IsComatrix (k := k) c) (m : ℤ) :
    ∃ (_ : Module R[X] (T.P₁.rows c)) (_ : IsScalarTower R R[X] (T.P₁.rows c)),
      Module.Finite R[X] (T.P₁.rows c) ∧ Module.Projective R[X] (T.P₁.rows c) ∧
        DetCohomology.Lattice.IsChart (T.shift c (C.coord R)).symm
          (-((T.shift c (C.coord R) ^ m).toLinearMap ∘ₗ T.ι₁.rowsRestrict c)) := by
  obtain ⟨i', hi', hfin', hproj', h₁⟩ := T.chart₁ hc
  refine ⟨i', hi', hfin', hproj', ?_⟩
  have hsymm : (T.shift c (C.coord R)).symm = T.shift c (C.coord R)⁻¹ := by rw [map_inv]; rfl
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ h₁.injective
    ((T.shift c (C.coord R) ^ m).injective (neg_injective hpq)), fun y ↦ ?_⟩
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h₁.map_X, map_neg,
      hsymm, ← map_zpow, shift_apply]
    rw [smul_comm]
  · obtain ⟨j, p, hp⟩ := h₁.exists_pow_mem ((T.shift c (C.coord R) ^ m).symm (-y))
    refine ⟨j, p, ?_⟩
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hp]
    simp only [hsymm, ← LinearEquiv.coe_inv, ← map_zpow, ← map_inv, shift_apply, smul_smul,
      ← Units.val_mul, smul_neg, neg_neg]
    rw [mul_left_comm, mul_inv_cancel, mul_one]

/-- A finite free module makes the twisted Čech map surjective. -/
theorem exists_surjective_coprod (hc : FDComod.IsComatrix (k := k) c) (m : ℤ) :
    ∃ (a : ℕ) (ψ : (Fin a → R) →ₗ[R] T.P.rows c),
      Function.Surjective ((T.cechBase c m).coprod ψ) := by
  obtain ⟨i, hi, hfin, -, h₀⟩ := T.chart₀ hc
  obtain ⟨i', hi', -, -, h₁⟩ := T.chartTwist hc m
  exact DetCohomology.Lattice.exists_surjective_coprod h₀ h₁

/-- When the Čech map is surjective the sections are finite projective over the parameters. -/
theorem finite_projective_sections (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c m)) :
    Module.Finite R (LinearMap.ker (T.cechBase c m)) ∧
      Module.Projective R (LinearMap.ker (T.cechBase c m)) := by
  have := T.projective_overlap hc
  obtain ⟨i, hi, hfin, hproj, h₀⟩ := T.chart₀ hc
  obtain ⟨i', hi', hfin', hproj', h₁'⟩ := T.chartTwist hc m
  let ι' := -((T.shift c (C.coord R) ^ m).toLinearMap ∘ₗ T.ι₁.rowsRestrict c)
  have hd : Function.Surjective (((T.ι₀.rowsRestrict c).coprod ι').coprod
      (0 : (Fin 0 → R) →ₗ[R] T.P.rows c)) := fun y ↦ by
    obtain ⟨x, rfl⟩ := T.surjective_cechBase_iff.2 hT y
    exact ⟨(x, 0), by simp [cechBase, ι']⟩
  obtain ⟨hf, hp⟩ := Lattice.finite_projective_ker h₀ h₁' _ hd
  let e : LinearMap.ker (((T.ι₀.rowsRestrict c).coprod ι').coprod
      (0 : (Fin 0 → R) →ₗ[R] T.P.rows c)) ≃ₗ[R] LinearMap.ker (T.cechBase c m) :=
    { toFun := fun x ↦ ⟨x.1.1, LinearMap.mem_ker.2 (by
          have hx := LinearMap.mem_ker.1 x.2
          simpa only [cechBase, ι', LinearMap.coprod_apply, LinearMap.zero_apply, add_zero]
            using hx)⟩
      invFun := fun x ↦ ⟨(x.1, 0), LinearMap.mem_ker.2 (by
          have hx := LinearMap.mem_ker.1 x.2
          simpa only [cechBase, ι', LinearMap.coprod_apply, LinearMap.zero_apply, add_zero]
            using hx)⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

namespace Hom

variable {T} {f : R →ₐ[k] R'}

/-- The Čech maps commute with a map of families. -/
theorem cech_mapPair (h : Hom f T T') (x : T.P₀.rows c × T.P₁.rows c) :
    T'.cech c m (h.mapPair x) = h.homOverlap.mapRows (T.cech c m x) := by
  have e₀ : T'.ι₀.mapRows (h.hom₀.mapRows x.1) = h.homOverlap.mapRows (T.ι₀.mapRows x.1) :=
    Subtype.ext (funext fun j ↦ (DFunLike.congr_fun h.comm₀ _).symm)
  have e₁ : T'.ι₁.mapRows (h.hom₁.mapRows x.2) = h.homOverlap.mapRows (T.ι₁.mapRows x.2) :=
    Subtype.ext (funext fun j ↦ (DFunLike.congr_fun h.comm₁ _).symm)
  simp only [cech, LinearMap.coe_mk, AddHom.coe_mk, mapPair, LinearMap.prodMap_apply, e₀, e₁,
    map_sub, AffineTorsor.Hom.mapRows_smul, map_coord_zpow]

variable [Algebra R R'] [IsScalarTower k R R']

/-- The Čech map of a base-changed family is the extension of scalars of the Čech map. -/
theorem exists_cechEquiv (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (e : R' ⊗[R] (T.P₀.rows c × T.P₁.rows c) ≃ₗ[R'] T'.P₀.rows c × T'.P₁.rows c)
      (e' : R' ⊗[R] T.P.rows c ≃ₗ[R'] T'.P.rows c),
      (∀ s x, e (s ⊗ₜ x) = T'.baseSMul c s (h.mapPair x)) ∧
        ∀ z, T'.cechBase c m (e z) = e' ((T.cechBase c m).baseChange R' z) := by
  obtain ⟨e₀, he₀⟩ := h.hom₀.exists_rowsEquiv hc
  obtain ⟨e₁, he₁⟩ := h.hom₁.exists_rowsEquiv hc
  obtain ⟨e', he'⟩ := h.homOverlap.exists_rowsEquiv hc
  have he : ∀ s x, (TensorProduct.prodRight R R' R' _ _ ≪≫ₗ e₀.prodCongr e₁) (s ⊗ₜ x) =
      T'.baseSMul c s (h.mapPair x) := fun s x ↦ by
    simp [he₀, he₁, baseSMul, mapPair]
  refine ⟨_, e', he, fun z ↦ ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp [Prod.mk_zero_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    rw [he, LinearMap.baseChange_tmul, he', T.cechBase_apply, ← cech_mapPair, cechBase_apply,
      cech_baseSMul]

omit [Algebra R R'] [IsScalarTower k R R'] in
/-- Surjectivity of the Čech map is stable under change of parameters. -/
theorem surjective_cech (h : Hom f T T') (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c m)) : Function.Surjective (T'.cech c m) := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  obtain ⟨e, e', -, he⟩ := exists_cechEquiv (m := m) (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc
  refine T'.surjective_cechBase_iff.1 fun y ↦ ?_
  obtain ⟨z, hz⟩ := LinearMap.lTensor_surjective R' (T.surjective_cechBase_iff.2 hT) (e'.symm y)
  exact ⟨e z, (he z).trans ((congrArg e' hz).trans (e'.apply_symm_apply y))⟩

end Hom

/-- A family is a frame exactly when it is a basis of the sections. -/
theorem isFrame_iff {a : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c} :
    T.IsFrame c m v ↔ Function.Injective (Fintype.linearCombination R v) ∧
      LinearMap.range (Fintype.linearCombination R v) = LinearMap.ker (T.cechBase c m) := by
  have hker : ∀ x, x ∈ LinearMap.ker (T.cechBase c m) ↔ x ∈ T.sections c m := fun x ↦ by
    simp [T.cechBase_apply]
  have hsum : ∀ r : Fin a → R,
      Fintype.linearCombination R v r = ∑ i, T.baseSMul c (r i) (v i) := fun r ↦ rfl
  refine ⟨fun hv ↦ ⟨?_, le_antisymm ?_ fun x hx ↦ ?_⟩, fun ⟨hinj, hr⟩ ↦ ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun r hr ↦ ?_
    exact (hv.existsUnique 0 (Submodule.zero_mem _)).unique ((hsum r).symm.trans hr)
      ((hsum 0).symm.trans (map_zero _))
  · rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hker _).2 (hv.mem i)
  · obtain ⟨r, hr, -⟩ := hv.existsUnique x ((hker x).1 hx)
    exact ⟨r, hr⟩
  · refine (hker _).1 (hr ▸ ⟨Pi.single i 1, ?_⟩)
    simp [Fintype.linearCombination_apply_single]
  · obtain ⟨r, hr'⟩ : x ∈ LinearMap.range (Fintype.linearCombination R v) :=
      hr.symm ▸ (hker x).2 hx
    exact ⟨r, hr', fun r' hr'' ↦ hinj (((hsum r').trans hr'').trans hr'.symm)⟩

/-- A basis of the sections is a frame. -/
theorem isFrame_of_basis {a : ℕ} (b : Module.Basis (Fin a) R (LinearMap.ker (T.cechBase c m))) :
    T.IsFrame c m fun i ↦ (b i).1 := by
  have h : Fintype.linearCombination R (fun i ↦ (b i).1) =
      (LinearMap.ker (T.cechBase c m)).subtype ∘ₗ b.equivFun.symm.toLinearMap :=
    LinearMap.ext fun r ↦ by
      simp [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
  refine T.isFrame_iff.2 ⟨h ▸ Subtype.val_injective.comp b.equivFun.symm.injective, ?_⟩
  rw [h, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

variable {T}

set_option maxHeartbeats 400000 in -- unifying the module structures on the rows is slow
/-- When the Čech map is surjective the sections commute with change of parameters. -/
theorem Hom.exists_sectionsEquiv [Algebra R R'] [IsScalarTower k R R']
    (h : Hom (IsScalarTower.toAlgHom k R R') T T') (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c m)) :
    ∃ e : R' ⊗[R] LinearMap.ker (T.cechBase c m) ≃ₗ[R'] LinearMap.ker (T'.cechBase c m),
      ∀ s x, (e (s ⊗ₜ x)).1 = T'.baseSMul c s (h.mapPair x.1) := by
  have := T.projective_overlap hc
  obtain ⟨e, e', he, hde⟩ := exists_cechEquiv (m := m) h hc
  obtain ⟨eK, heK⟩ := LinearMap.exists_kerBaseChangeEquiv (T.surjective_cechBase_iff.2 hT) e e' hde
  exact ⟨eK, fun s x ↦ (heK s x).trans (he s x.1)⟩

/-- A map of families carries frames of a surjective Čech map to frames. -/
theorem Hom.isFrame {f : R →ₐ[k] R'} (h : Hom f T T') (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c m)) {a : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c m v) : T'.IsFrame c m (h.mapPair ∘ v) := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  obtain ⟨e, he⟩ := Hom.exists_sectionsEquiv (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc hT
  obtain ⟨hinj, hrange⟩ := T.isFrame_iff.1 hv
  let b : Module.Basis (Fin a) R (LinearMap.ker (T.cechBase c m)) := (Pi.basisFun R (Fin a)).map
    (LinearEquiv.ofInjective _ hinj ≪≫ₗ LinearEquiv.ofEq _ _ hrange)
  convert T'.isFrame_of_basis ((b.baseChange R').map e) using 2 with i
  simp [b, he, baseSMul, ← Algebra.TensorProduct.one_def, Fintype.linearCombination_apply_single]
  rfl

/-- When the Čech map is surjective frames exist locally on the parameters. -/
theorem exists_localFrame (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c m)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ g ∈ s, ∃ a : ℕ,
      ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R') (T' : TwoChartTorsor H C R'),
        Hom f T T' → IsUnit (f g) → ∃ v : Fin a → _, T'.IsFrame c m v := by
  obtain ⟨hfin, hproj⟩ := T.finite_projective_sections hc hT
  refine ⟨_, Module.span_free_away_eq_top R (LinearMap.ker (T.cechBase c m)), fun g hg ↦ ?_⟩
  have : Module.Free (Localization.Away g)
      (Localization.Away g ⊗[R] LinearMap.ker (T.cechBase c m)) := hg
  let b := (Module.Free.chooseBasis (Localization.Away g)
    (Localization.Away g ⊗[R] LinearMap.ker (T.cechBase c m))).reindex (Fintype.equivFin _)
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex (Localization.Away g)
    (Localization.Away g ⊗[R] LinearMap.ker (T.cechBase c m))), fun R' _ _ f T' h hunit ↦ ?_⟩
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  let : Algebra (Localization.Away g) R' :=
    (IsLocalization.Away.lift g (g := f.toRingHom) hunit).toAlgebra
  have : IsScalarTower R (Localization.Away g) R' :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.Away.lift_eq g hunit r).symm
  obtain ⟨e, -⟩ := Hom.exists_sectionsEquiv (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc hT
  exact ⟨_, T'.isFrame_of_basis ((b.baseChange R').map
    (AlgebraTensorModule.cancelBaseChange R (Localization.Away g) R' R' _ ≪≫ₗ e))⟩

end TwoChartTorsor

end ClassicalLanglands.BunG
