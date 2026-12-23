/-
Vanishing of the cohomology of a group nerve from invariant functions with total integrals.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.GroupTwist
import Canon.Lemmas.Homology.LocallyExactBound
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.Localization.BaseChange

/-!
# A vanishing criterion for the cohomology of a group

Let `U` be the nerve of a group over `k` and `A` a comodule algebra with a normalised invariant
functional and with `n` invariants generating the unit ideal whose localisations have total
integrals. Then the cohomology of every cartesian module vanishes from degree `max n 1` on.

The twisted module of a localisation is a retract of a functor with an added point, so it is
acyclic. Hence the cohomology of the twisted module of `A` is killed by powers of each of the
invariants, and it vanishes by the staircase lemma. The functional then gives it for the module.
-/

open CategoryTheory Limits TensorProduct

universe u w

namespace CochainComplex

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℕ)

/-- Cocycles of a complex without cohomology are boundaries. -/
theorem exists_d_eq {m : ℕ} (h : IsZero (K.homology (m + 1))) {x : K.X (m + 1)}
    (hx : (K.d (m + 1) (m + 2)).hom x = 0) : ∃ y, (K.d m (m + 1)).hom y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 ((K.exactAt_iff' m (m + 1) (m + 2) (by simp) (by simp)).1
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h)) x hx

/-- A class is killed by a power if a representing cocycle becomes a boundary. -/
theorem exists_pow_smul_eq_zero {r : R} {m : ℕ}
    (h : ∀ x : K.X (m + 1), (K.d (m + 1) (m + 2)).hom x = 0 →
      ∃ (n : ℕ) (y : K.X m), (K.d m (m + 1)).hom y = r ^ n • x)
    (c : K.homology (m + 1)) : ∃ n : ℕ, r ^ n • c = 0 := by
  let S := K.sc' m (m + 1) (m + 2)
  let e : K.homology (m + 1) ≅ S.moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' m (m + 1) (m + 2) (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (e.hom.hom c :
    LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
  obtain ⟨n, y, hy⟩ := h z.1 z.2
  refine ⟨n, (ConcreteCategory.bijective_of_isIso e.hom).1 ?_⟩
  change e.hom.hom (r ^ n • c) = e.hom.hom 0
  rw [map_smul, map_zero]
  refine (congrArg (r ^ n • ·) hz.symm).trans ?_
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, Subtype.ext hy⟩

end CochainComplex

namespace DerivedGeometry.SupportConditions.GroupNerve

open FintypeCat

attribute [local instance 100] vertexAlgebra valueModule valueTower

/-- The faces of the simplices, as maps of finite sets. -/
abbrev face (n : ℕ) (i : Fin (n + 2)) :
    FintypeCat.of.{0} (Fin (n + 1)) ⟶ FintypeCat.of.{0} (Fin (n + 2)) :=
  homMk i.succAbove

/-- An object with a section into a zero object is zero. -/
theorem isZero_of_retract {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y : C} (i : X ⟶ Y)
    (r : Y ⟶ X) (h : i ≫ r = 𝟙 X) (hY : IsZero Y) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (h.symm.trans (by rw [hY.eq_zero_of_src r, comp_zero]))

/-- The differential of cochains with values in modules, on elements. -/
theorem cochains_d_apply {R : Type u} [CommRing R] (F : FintypeCat.{0} ⥤ ModuleCat.{u} R) (n : ℕ)
    (x : F.obj (of (Fin (n + 1)))) :
    ((FintypeCat.cochains.obj F).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (F.map (face n i)).hom x := by
  refine (congrArg (fun f ↦ f.hom x) (cochains_obj_d F n)).trans ?_
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.map (face n i)).hom x = _
  simp [ModuleCat.hom_sum]

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}
  (hst : U.map (vertex (0 : two)) = U.map (vertex (1 : two))) (M : NerveModule U)
  {A : Type u} [CommRing A] [Algebra (U.obj point) A]
  (ρ : A →ₐ[U.obj point] A ⊗[U.obj point] U.obj two) {hU : IsGroupoidNerve U}

variable (A) in
/-- The alternating sum of the faces on `A ⊗ M(S + 1)`. -/
noncomputable def faceSum (n : ℕ) :
    A ⊗[U.obj point] value M ((appendRight point).obj (of (Fin (n + 1)))) →ₗ[A]
      A ⊗[U.obj point] value M ((appendRight point).obj (of (Fin (n + 2)))) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • fibreMap hst M A ((appendRight point).map (face n i))

/-- The differential of the twisted module. -/
theorem twisted_d_apply (n : ℕ) (x : twisted hst M ρ (of (Fin (n + 1)))) :
    (((FintypeCat.cochains.obj (twistedFunctor hst M ρ)).d n (n + 1)).hom x :
      twisted hst M ρ (of (Fin (n + 2)))).1 = faceSum hst M A n x.1 := by
  refine (congrArg Subtype.val (cochains_d_apply (twistedFunctor hst M ρ) n x)).trans ?_
  simp only [faceSum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  exact AddSubmonoidClass.coe_finsetSum _ _

/-- The differential of a module over the nerve. -/
theorem underlying_d_apply (n : ℕ) (x : value M (of (Fin (n + 1)))) :
    (((NerveModule.cochains U).obj M).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • restrictMap M (face n i) x := by
  change ((FintypeCat.cochains.obj ((NerveModule.underlying U).obj M)).d n (n + 1)).hom x = _
  let F : FintypeCat.{0} ⥤ AddCommGrpCat.{u} := (NerveModule.underlying U).obj M
  let ev : (F.obj (of (Fin (n + 1))) ⟶ F.obj (of (Fin (n + 2)))) →+
      F.obj (of (Fin (n + 2))) :=
    AddMonoidHom.mk' (fun f ↦ f.hom x) fun f g ↦ rfl
  refine (congrArg ev (cochains_obj_d F n)).trans ((map_sum ev _ _).trans ?_)
  exact Finset.sum_congr rfl fun i _ ↦ map_zsmul ev _ _

section Acyclic

variable {hst ρ}

/-- A total integral makes the twisted module acyclic. -/
theorem isZero_homology_twisted (hρ : IsCoaction hst hU ρ) (hM : NerveModule.IsCartesian M)
    {φ : U.obj two →ₗ[U.obj point] A}
    (hφ : ∀ h, ρ (φ h) = φ.rTensor (U.obj two) (comulHom hst hU h)) (hφ₁ : φ 1 = 1) {n : ℕ}
    (hn : 1 ≤ n) : IsZero ((FintypeCat.cochains.obj (twistedFunctor hst M ρ)).homology n) := by
  let Φ := FintypeCat.cochains (V := ModuleCat.{u} (invariants ρ)) ⋙
    HomologicalComplex.homologyFunctor _ _ n
  let η : coinduced hst M ρ ⟶ appendRight point ⋙ coinduced hst M ρ :=
    { app := fun S ↦ (coinduced hst M ρ).map (inlHom S point)
      naturality := fun S T f ↦
        ((coinduced hst M ρ).map_comp f (inlHom T point)).symm.trans
          ((congrArg (coinduced hst M ρ).map (FintypeCat.hom_ext _ _ fun _ ↦ rfl)).trans
            ((coinduced hst M ρ).map_comp (inlHom S point) ((appendRight point).map f))) }
  let ν : appendRight point ⋙ coinduced hst M ρ ⟶ coinduced hst M ρ :=
    { app := fun S ↦ ModuleCat.ofHom
        ((fibreMap hst M A (collapse (pt S))).restrictScalars (invariants ρ))
      naturality := fun S T f ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦
        fibreMap_congr hst M (by ext (x | x) <;> rfl) z }
  have hην : η ≫ ν = 𝟙 _ := NatTrans.ext <| funext fun S ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun z ↦ (fibreMap_comp hst M _ _ z).trans
      (Eq.trans (by congr 2; ext (x | x) <;> rfl) (fibreMap_id hst M z))
  have hco : IsZero (Φ.obj (coinduced hst M ρ)) :=
    isZero_of_retract (Φ.map η) (Φ.map ν) (by rw [← Φ.map_comp, hην, Φ.map_id])
      ((isZero_homology_cochains_appendRight PUnit.unit
        (Under.forget point ⋙ coinduced hst M ρ) hn).of_iso
        ((HomologicalComplex.homologyFunctor _ _ n).mapIso (FintypeCat.cochains.mapIso
          (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
            (Category.comp_id _).trans (Category.id_comp _).symm :
              appendRight point ⋙ coinduced hst M ρ ≅
                appendUnder point ⋙ Under.forget point ⋙ coinduced hst M ρ))))
  exact isZero_of_retract (Φ.map (twistedInclusion hst M ρ))
    (Φ.map (retractionHom M hρ hM hφ))
    ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map
      (twistedInclusion_comp_retractionHom M hρ hM hφ hφ₁)).trans (Φ.map_id _))) hco

end Acyclic

section Torsion

variable {B : Type u} [CommRing B] [Algebra (U.obj point) B] [Algebra A B]
  [IsScalarTower (U.obj point) A B] (σ : B →ₐ[U.obj point] B ⊗[U.obj point] U.obj two)

variable (A B) in
/-- The map to the localised values. -/
noncomputable def localizeMap (T : FintypeCat.{0}) [Nonempty T] :
    A ⊗[U.obj point] value M T →ₗ[A] B ⊗[U.obj point] value M T :=
  AlgebraTensorModule.rTensor (U.obj point) (value M T) (Algebra.linearMap A B)

/-- The map to the localised values on a pure tensor. -/
@[simp]
theorem localizeMap_tmul (T : FintypeCat.{0}) [Nonempty T] (a : A) (m : value M T) :
    localizeMap M A B T (a ⊗ₜ m) = algebraMap A B a ⊗ₜ m :=
  rfl

/-- Transition maps commute with localisation. -/
theorem localizeMap_fibreMap {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T)
    (z : A ⊗[U.obj point] value M S) :
    fibreMap hst M B f (localizeMap M A B S z) = localizeMap M A B T (fibreMap hst M A f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Twists commute with equivariant localisation. -/
theorem localizeMap_twist
    (hσρ : ∀ a, σ (algebraMap A B a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom (U.obj point) A B)
        (AlgHom.id (U.obj point) (U.obj two)) (ρ a))
    {T : FintypeCat.{0}} [Nonempty T] (x y : T) (z : A ⊗[U.obj point] value M T) :
    twist hst M σ x y (localizeMap M A B T z) = localizeMap M A B T (twist hst M ρ x y z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [localizeMap_tmul, twist_tmul, twist_tmul]
    simp only [edgeCoact, AlgHom.comp_apply, hσρ]
    induction ρ a using TensorProduct.induction_on with
    | zero => simp
    | tmul b h => simp
    | add p q hp hq => simp only [map_add, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The faces commute with localisation. -/
theorem localizeMap_faceSum (n : ℕ)
    (z : A ⊗[U.obj point] value M ((appendRight point).obj (of (Fin (n + 1))))) :
    faceSum hst M B n (localizeMap M A B _ z) = localizeMap M A B _ (faceSum hst M A n z) := by
  simp only [faceSum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
    localizeMap_fibreMap]

variable {hst ρ}

/-- If the twisted module of a localisation at an invariant is acyclic, a power of that invariant
sends cocycles of the twisted module to boundaries. -/
theorem exists_pow_smul_eq_d (r : invariants ρ) [IsLocalization.Away (r : A) B]
    (hσρ : ∀ a, σ (algebraMap A B a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom (U.obj point) A B)
        (AlgHom.id (U.obj point) (U.obj two)) (ρ a))
    {m : ℕ} (hB : IsZero ((FintypeCat.cochains.obj (twistedFunctor hst M σ)).homology (m + 1)))
    (x : twisted hst M ρ (of (Fin (m + 2))))
    (hx : faceSum hst M A (m + 1) x.1 = 0) :
    ∃ (n : ℕ) (y : twisted hst M ρ (of (Fin (m + 1)))),
      faceSum hst M A m y.1 = (r : A) ^ n • x.1 := by
  have hloc : ∀ T : FintypeCat.{0}, [Nonempty T] →
      IsLocalizedModule (Submonoid.powers (r : A)) (localizeMap M A B T) := fun T _ ↦
    IsLocalizedModule.rTensor (R := U.obj point) A (Submonoid.powers (r : A)) (N := value M T)
      (Algebra.linearMap A B)
  have hfB : ∀ n : ℕ, σ (algebraMap A B ((r : A) ^ n)) = algebraMap A B ((r : A) ^ n) ⊗ₜ 1 := by
    intro n
    have hr : ρ ((r : A) ^ n) = ((r : A) ^ n) ⊗ₜ 1 := (r ^ n).2
    rw [hσρ, hr, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  let xB : twisted hst M σ (of (Fin (m + 2))) := ⟨localizeMap M A B _ x.1, by
    rw [mem_twisted, localizeMap_fibreMap, localizeMap_fibreMap,
      localizeMap_twist hst M ρ σ hσρ, (mem_twisted M).1 x.2]⟩
  obtain ⟨yB, hyB'⟩ : ∃ yB : twisted hst M σ (of (Fin (m + 1))),
      faceSum hst M B m yB.1 = xB.1 := by
    obtain ⟨y, hy⟩ := CochainComplex.exists_d_eq _ hB (x := xB) (Subtype.ext <| by
      rw [twisted_d_apply, localizeMap_faceSum, hx, map_zero]
      rfl)
    exact ⟨y, (twisted_d_apply hst M σ m y).symm.trans (congrArg Subtype.val hy)⟩
  have := hloc ((appendRight point).obj (of (Fin (m + 1))))
  obtain ⟨⟨y₀, ⟨_, n₁, rfl⟩⟩, hy₀⟩ := IsLocalizedModule.surj (Submonoid.powers (r : A))
    (localizeMap M A B ((appendRight point).obj (of (Fin (m + 1))))) yB.1
  replace hy₀ : localizeMap M A B _ y₀ = algebraMap A B ((r : A) ^ n₁) • yB.1 :=
    hy₀.symm.trans (algebra_compatible_smul B ((r : A) ^ n₁) yB.1)
  -- the obstruction of the lift to lie in the twisted module is torsion
  let δ₁ := fibreMap hst M A (inlHom ((appendRight point).obj (of.{0} (Fin (m + 1)))) point) y₀
  let δ₂ := twist hst M ρ (ptOld (of.{0} (Fin (m + 1)))) (pt _)
    (fibreMap hst M A (skipFirst _) y₀)
  have hδ : localizeMap M A B _ δ₁ = localizeMap M A B _ δ₂ := by
    simp only [δ₁, δ₂]
    rw [← localizeMap_twist hst M ρ σ hσρ, ← localizeMap_fibreMap, ← localizeMap_fibreMap, hy₀,
      map_smul, map_smul, twist_smul hst M σ _ _ (hfB n₁), (mem_twisted M).1 yB.2]
  have := hloc ((appendRight point).obj ((appendRight point).obj (of (Fin (m + 1)))))
  obtain ⟨⟨_, n₂, rfl⟩, hn₂⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers (r : A))
    (f := localizeMap M A B _) hδ
  have hy₁ : (r : A) ^ n₂ • y₀ ∈ twisted hst M ρ (of (Fin (m + 1))) := by
    rw [mem_twisted, map_smul, map_smul,
      twist_smul hst M ρ _ _ (show ρ ((r : A) ^ n₂) = _ from (r ^ n₂).2)]
    exact hn₂
  have hd : localizeMap M A B _ (faceSum hst M A m ((r : A) ^ n₂ • y₀)) =
      localizeMap M A B _ (((r : A) ^ (n₁ + n₂)) • x.1) := by
    rw [map_smul, map_smul, ← localizeMap_faceSum, hy₀, map_smul, hyB', pow_add, mul_comm,
      mul_smul, map_smul]
    rw [map_smul]
    exact congrArg _ (algebra_compatible_smul B ((r : A) ^ n₁) (localizeMap M A B _ x.1)).symm
  have := hloc ((appendRight point).obj (of (Fin (m + 2))))
  obtain ⟨⟨_, n₃, rfl⟩, hn₃⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers (r : A))
    (f := localizeMap M A B _) hd
  refine ⟨n₃ + (n₁ + n₂), ⟨(r : A) ^ n₃ • (r : A) ^ n₂ • y₀, ?_⟩, ?_⟩
  · exact (twisted hst M ρ _).smul_mem (r ^ n₃) hy₁
  · rw [map_smul, pow_add, mul_smul]
    exact hn₃

end Torsion

section Criterion

variable {hst ρ}

/-- Cartesian modules have no cohomology above the number of invariants with total integrals
generating the unit ideal, given a normalised invariant functional. -/
theorem isZero_homology_cochains_of_invariant_cover (hρ : IsCoaction hst hU ρ)
    (hM : NerveModule.IsCartesian M) (ψ : A →ₗ[U.obj point] U.obj point) (hψ₁ : ψ 1 = 1)
    (hψ : ∀ a, TensorProduct.lid (U.obj point) (U.obj two) (ψ.rTensor (U.obj two) (ρ a)) =
      ψ a • (1 : U.obj two))
    {ι : Type w} [Fintype ι] (r : ι → invariants ρ)
    (hr : Ideal.span (Set.range fun i ↦ (r i : A)) = ⊤)
    (hB : ∀ i, ∃ (σ : Localization.Away (r i : A) →ₐ[U.obj point]
        Localization.Away (r i : A) ⊗[U.obj point] U.obj two)
      (φ : U.obj two →ₗ[U.obj point] Localization.Away (r i : A)),
        IsCoaction hst hU σ ∧ (∀ a, σ (algebraMap A _ a) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom (U.obj point) A _)
            (AlgHom.id (U.obj point) (U.obj two)) (ρ a)) ∧
          φ 1 = 1 ∧ ∀ h, σ (φ h) = φ.rTensor (U.obj two) (comulHom hst hU h))
    {j : ℕ} (hj₁ : 1 ≤ j) (hj : Fintype.card ι ≤ j) :
    IsZero (((NerveModule.cochains U).obj M).homology j) := by
  let K := FintypeCat.cochains.obj (twistedFunctor hst M ρ)
  have hK : ∀ i, ∀ q, 1 ≤ q → ∀ c : K.homology q, ∃ n : ℕ, r i ^ n • c = 0 := by
    intro i q hq c
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    refine CochainComplex.exists_pow_smul_eq_zero K (fun x hx ↦ ?_) c
    obtain ⟨σ, φ, hσ, hσρ, hφ₁, hφ⟩ := hB i
    obtain ⟨n, y, hy⟩ := exists_pow_smul_eq_d M σ (r i) hσρ
      (isZero_homology_twisted M hσ hM hφ hφ₁ (by omega)) x
      ((twisted_d_apply hst M ρ (m + 1) x).symm.trans (congrArg Subtype.val hx))
    exact ⟨n, y, Subtype.ext ((twisted_d_apply hst M ρ m y).trans hy)⟩
  have hb : ∀ q, ∃ b : ι → (K.X q →ₗ[invariants ρ] K.X q), ∑ i, r i • b i = LinearMap.id := by
    intro q
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
      (hr.ge (Submodule.mem_top : (1 : A) ∈ ⊤))
    obtain ⟨e, -⟩ := exists_equiv_twisted M hρ (S := of (Fin (q + 1))) (0 : Fin (q + 1))
    let b : ι → (twisted hst M ρ (of (Fin (q + 1))) →ₗ[invariants ρ]
        twisted hst M ρ (of (Fin (q + 1)))) := fun i ↦
      e.symm.toLinearMap ∘ₗ ((LinearMap.lsmul A _ (c i)).restrictScalars (invariants ρ)) ∘ₗ
        e.toLinearMap
    refine ⟨b, LinearMap.ext fun (z : twisted hst M ρ (of (Fin (q + 1)))) ↦ ?_⟩
    have h : ∑ i, r i • b i z = z := e.injective <| by
      rw [map_sum]
      simp only [b, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
      change ∑ i, (r i : A) • c i • e z = e z
      simp only [smul_smul, ← Finset.sum_smul]
      rw [show ∑ i, (r i : A) * c i = 1 from
        (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans hc, one_smul]
    exact (LinearMap.sum_apply _ _ z).trans h
  have hKj : IsZero (K.homology j) :=
    CochainComplex.isZero_homology_of_locally_exact K r hb hK (by omega)
  -- descend along the functional
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    ((NerveModule.cochains U).obj M).exactAt_iff' m (m + 1) (m + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  intro (x : value M (of (Fin (m + 2)))) hx
  have hx' : ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • restrictMap M (face (m + 1) i) x = 0 :=
    (underlying_d_apply M (m + 1) x).symm.trans hx
  have hxμ : ∀ n (z : value M (of (Fin (n + 1)))), faceSum hst M A n
      ((1 : A) ⊗ₜ restrictMap M (inlHom _ point) z) = (1 : A) ⊗ₜ restrictMap M (inlHom _ point)
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • restrictMap M (face n i) z) := by
    intro n z
    simp only [faceSum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, fibreMap_tmul,
      map_sum, map_zsmul, tmul_sum, restrictMap_comp, TensorProduct.tmul_smul]
    rfl
  let μx : twisted hst M ρ (of (Fin (m + 2))) :=
    ⟨(1 : A) ⊗ₜ restrictMap M (inlHom _ point) x, by
      rw [mem_twisted, fibreMap_tmul, fibreMap_tmul, twist_tmul, map_one, actOn]
      rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul,
        LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, one_smul,
        restrictMap_comp,
        restrictMap_comp]
      rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y : twisted hst M ρ (of (Fin (m + 1))),
      faceSum hst M A m y.1 = μx.1 := by
    obtain ⟨y, hy⟩ := CochainComplex.exists_d_eq K hKj (x := μx) (Subtype.ext <| by
      rw [twisted_d_apply]
      simp only [μx]
      rw [hxμ, hx', map_zero, tmul_zero]
      rfl)
    exact ⟨y, (twisted_d_apply hst M ρ m y).symm.trans (congrArg Subtype.val hy)⟩
  let π : ∀ T : FintypeCat.{0}, [Nonempty T] → (A ⊗[U.obj point] value M T →ₗ[U.obj point]
      value M T) := fun T _ ↦ (TensorProduct.lid (U.obj point) (value M T)).toLinearMap ∘ₗ
        ψ.rTensor (value M T)
  have hπ : ∀ (T : FintypeCat.{0}) [Nonempty T] (a : A) (v : value M T),
      π T (a ⊗ₜ v) = ψ a • v := fun T _ a v ↦ rfl
  have hπmap : ∀ (S T : FintypeCat.{0}) [Nonempty S] [Nonempty T] (f : S ⟶ T)
      (z : A ⊗[U.obj point] value M S),
      π T (fibreMap hst M A f z) = restrictMap M f (π S z) := by
    intro S T _ _ f z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => rw [fibreMap_tmul, hπ, hπ, ← valueMap_apply hst M f, ← map_smul]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have hπtwist : ∀ (T : FintypeCat.{0}) [Nonempty T] (p q : T)
      (z : A ⊗[U.obj point] value M T), π T (twist hst M ρ p q z) = π T z := by
    intro T _ p q z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      have h : ∀ w : A ⊗[U.obj point] U.obj two,
          π T (actOn M v (Algebra.TensorProduct.map (AlgHom.id (U.obj point) A)
            (edgeHom hst p q) w)) = edgeHom hst p q
              (TensorProduct.lid (U.obj point) (U.obj two) (ψ.rTensor (U.obj two) w)) • v := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul b g => simp [hπ, smul_assoc]
        | add u u' hu hu' => simp only [map_add, hu, hu', add_smul]
      refine (h (ρ a)).trans ?_
      rw [hψ, map_smul, map_one, smul_assoc, one_smul, hπ]
    | add u u' hu hu' => simp only [map_add, hu, hu']
  let S₀ : FintypeCat.{0} := of (Fin (m + 1))
  let z : value M ((appendRight point).obj S₀) := π _ y.1
  have hz : restrictMap M (inlHom ((appendRight point).obj S₀) point) z =
      restrictMap M (skipFirst S₀) z := by
    have h := congrArg (π _) ((mem_twisted M).1 y.2)
    rwa [hπtwist, hπmap, hπmap] at h
  let r₀ : (appendRight point).obj S₀ ⟶ S₀ := collapse (0 : Fin (m + 1))
  let g : (appendRight point).obj ((appendRight point).obj S₀) ⟶ (appendRight point).obj S₀ :=
    homMk (Sum.elim id fun _ ↦ old (0 : Fin (m + 1)))
  have hzd : z = restrictMap M (inlHom S₀ point) (restrictMap M r₀ z) := by
    have h := congrArg (restrictMap M g) hz
    rw [restrictMap_comp, restrictMap_comp,
      show inlHom ((appendRight point).obj S₀) point ≫ g = 𝟙 _ from rfl, restrictMap_id] at h
    rw [restrictMap_comp]
    exact h.trans (congrArg (fun f ↦ restrictMap M f z) (by ext (t | t) <;> rfl))
  refine ⟨restrictMap M r₀ z, ?_⟩
  refine (underlying_d_apply M m (restrictMap M r₀ z)).trans ?_
  -- the inclusion of the old points is split injective
  have hinj : Function.Injective (restrictMap M (inlHom (of (Fin (m + 2))) point)) :=
    Function.LeftInverse.injective (g := restrictMap M (collapse (0 : Fin (m + 2)))) fun v ↦ by
      rw [restrictMap_comp]
      exact restrictMap_id M v
  refine hinj ?_
  have h := congrArg (π _) hy'
  simp only [faceSum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum,
    map_zsmul, hπmap, μx, hπ, hψ₁, one_smul] at h
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, restrictMap_comp]
  conv_rhs => rw [show π _ y.1 = z from rfl, hzd, restrictMap_comp]
  rfl

end Criterion

end DerivedGeometry.SupportConditions.GroupNerve
