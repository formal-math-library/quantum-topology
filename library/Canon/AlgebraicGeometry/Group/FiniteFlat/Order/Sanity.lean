import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits
import Canon.Models.GroupSchemeOrder
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Data.Finsupp.Fintype
import Mathlib.AlgebraicGeometry.Morphisms.Etale

universe u

open CategoryTheory MonoidalCategory Limits Opposite Polynomial AlgebraicGeometry
open scoped MonObj

/-- Non-instance: for the constant functor at `ℚ` on the arrow `false ⟶ true`, the family
`Φ(false) = ℚ`, `Φ(true) = 0` is not a subfunctor: `F(false ⟶ true) = 𝟙` does not carry `ℚ` into
`0`. -/
theorem CategoryTheory.Functor.Subfunctor.not_exists_top_bot :
    ¬ ∃ Φ : ((Functor.const Bool).obj (ModuleCat.of ℚ ℚ)).Subfunctor,
      Φ.obj false = ⊤ ∧ Φ.obj true = ⊥ := by
  rintro ⟨Φ, h0, h1⟩
  have h := Φ.map_factors (homOfLE (show false ≤ true by decide))
  rw [h0, h1, Subobject.bot_factors_iff_zero, Functor.const_obj_map] at h
  erw [Category.comp_id] at h
  have h' : 𝟙 (ModuleCat.of ℚ ℚ) = 0 :=
    (cancel_epi (⊤ : Subobject (((Functor.const Bool).obj (ModuleCat.of ℚ ℚ)).obj false)).arrow).1
      ((Category.comp_id _).trans (h.trans Limits.comp_zero.symm))
  have := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1 : ℚ)) h'
  simp at this

/-- The kernels `ker(η_X)` of a natural transformation `η : F ⟶ G` form a subfunctor of `F`. -/
theorem CategoryTheory.Functor.Subfunctor.exists_kernel {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms D] [HasKernels D] {F G : C ⥤ D} (t : F ⟶ G) :
    ∃ Φ : F.Subfunctor, ∀ X, Φ.obj X = kernelSubobject (t.app X) :=
  ⟨⟨fun X => kernelSubobject (t.app X), fun φ => kernelSubobject_factors _ _ (by
      rw [Category.assoc, t.naturality, ← Category.assoc, kernelSubobject_arrow_comp,
        Limits.zero_comp])⟩, fun _ => rfl⟩

/-- A genuine subfunctor: the `2`-torsion `M ↦ M[2] = ker (2 : M → M)` of the identity functor on
`ℤ`-modules; a linear map `φ : M → N` carries `M[2]` into `N[2]` since `2 φ = φ 2`.
Not printed in Bernstein–Zelevinsky 1.10, which gives no example and no theorem about subfunctors
(p. 445); separation: `twoTorsion_ne_top`, `twoTorsion_ne_bot`. -/
noncomputable def CategoryTheory.Functor.Subfunctor.twoTorsion :
    (𝟭 (ModuleCat.{0} ℤ)).Subfunctor where
  obj M := kernelSubobject ((2 : ℤ) • 𝟙 M)
  map_factors {M N} φ := kernelSubobject_factors _ _ (by
    have h : φ ≫ ((2 : ℤ) • 𝟙 N) = ((2 : ℤ) • 𝟙 M) ≫ φ := by
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]
    rw [Functor.id_map, Category.assoc, h, ← Category.assoc, kernelSubobject_arrow_comp,
      Limits.zero_comp])

/-- `twoTorsion` is not the whole functor: `1 ∈ ℤ` is not `2`-torsion (its value at `ℤ` is `0`, so
this check alone does not tell it from the zero subfunctor; `twoTorsion_ne_bot` does). -/
theorem CategoryTheory.Functor.Subfunctor.twoTorsion_ne_top :
    Subfunctor.twoTorsion.obj (ModuleCat.of ℤ ℤ) ≠ ⊤ := by
  intro h
  have hf := (Subobject.top_factors (𝟙 (ModuleCat.of ℤ ℤ)))
  rw [← h] at hf
  change (kernelSubobject ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))).Factors _ at hf
  rw [kernelSubobject_factors_iff, Category.id_comp] at hf
  have := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ)) hf
  simp at this

/-- `twoTorsion` is not the zero subfunctor: `1 ∈ ℤ/2` is `2`-torsion. -/
theorem CategoryTheory.Functor.Subfunctor.twoTorsion_ne_bot :
    Subfunctor.twoTorsion.obj (ModuleCat.of ℤ (ZMod 2)) ≠ ⊥ := by
  intro h
  have hf : (Subfunctor.twoTorsion.obj (ModuleCat.of ℤ (ZMod 2))).Factors
      (𝟙 (ModuleCat.of ℤ (ZMod 2))) := by
    change (kernelSubobject ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 2)))).Factors _
    rw [kernelSubobject_factors_iff, Category.id_comp]
    ext x
    change (2 : ℤ) • x = 0
    revert x
    decide
  rw [h, Subobject.bot_factors_iff_zero] at hf
  exact absurd (congrArg (fun f : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) =>
    f.hom (1 : ZMod 2)) hf) (by decide)

/-- The inclusion `twoTorsion ⟶ 𝟭` is not an isomorphism: its value at `ℤ` is not all of `ℤ`. -/
theorem CategoryTheory.Functor.Subfunctor.not_isIso_twoTorsion_ι :
    ¬ IsIso Subfunctor.twoTorsion.ι := fun _ =>
  Subfunctor.twoTorsion_ne_top ((Subobject.isIso_arrow_iff_eq_top _).1
    (inferInstanceAs (IsIso (Subfunctor.twoTorsion.ι.app (ModuleCat.of ℤ ℤ)))))

/-- The functor `M ↦ M[2]` is not zero: its value at `ℤ/2` is not `0`. -/
theorem CategoryTheory.Functor.Subfunctor.not_isZero_twoTorsion_toFunctor :
    ¬ IsZero Subfunctor.twoTorsion.toFunctor := fun h => by
  have hz := h.obj (ModuleCat.of ℤ (ZMod 2))
  have hf : (Subfunctor.twoTorsion.obj (ModuleCat.of ℤ (ZMod 2))).Factors
      (𝟙 (ModuleCat.of ℤ (ZMod 2))) := by
    change (kernelSubobject ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 2)))).Factors _
    rw [kernelSubobject_factors_iff, Category.id_comp]
    ext x
    change (2 : ℤ) • x = 0
    revert x
    decide
  have h1 : 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 := by
    rw [← Subobject.factorThru_arrow _ _ hf,
      show Subobject.factorThru _ _ hf = 0 from hz.eq_of_tgt _ _]
    exact Limits.zero_comp
  exact absurd (congrArg (fun f : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) =>
    f.hom (1 : ZMod 2)) h1) (by decide)

namespace AlgebraicGeometry.GroupScheme

variable (A : Type u) {T : Type u} [CommRing A] [CommRing T] [Algebra A T]

/-- The `A`-algebra map `A[t] → T`, `t ↦ a`, as a convolution element. -/
noncomputable abbrev gaConv (a : T) : WithConv (SymmetricAlgebra A A →ₐ[A] T) :=
  WithConv.toConv (SymmetricAlgebra.lift (LinearMap.toSpanSingleton A T a))

/-- The `T`-point of `𝔾_a` with coordinate `t = a`. -/
noncomputable abbrev gaPoint (a : T) : (Spec (.of T)).asOver (Spec (.of A)) ⟶ (Ga A).X :=
  Spec.mapMulEquiv (gaConv A a)

/-- Convolution of the coordinate maps `t ↦ a`, `t ↦ b` is `t ↦ a + b` (`t` is primitive). -/
theorem gaConv_mul (a b : T) : gaConv A a * gaConv A b = gaConv A (a + b) := by
  apply WithConv.ofConv_injective
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext_ring
  simp [AlgHom.convMul_def, WithConv.ofConv_toConv]

/-- The convolution identity `A[t] → T` is `t ↦ 0`. -/
theorem gaConv_zero : gaConv A (0 : T) = 1 := by
  apply WithConv.ofConv_injective
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext_ring
  simp [AlgHom.convOne_def, WithConv.ofConv_toConv, SymmetricAlgebra.algebraMapInv_ι]

/-- The group law of `𝔾_a` on `T`-points is addition of coordinates: `t ↦ t₁ ⊗ 1 + 1 ⊗ t₂`. -/
theorem gaPoint_mul (a b : T) : gaPoint A a * gaPoint A b = gaPoint A (a + b) :=
  (map_mul (Spec.mapMulEquiv (R := A) (S := SymmetricAlgebra A A) (T := T)) _ _).symm.trans
    (congrArg _ (gaConv_mul A a b))

/-- The identity of `𝔾_a(T)` is the point `t ↦ 0`. -/
theorem gaPoint_zero : gaPoint A (0 : T) = 1 :=
  (congrArg _ (gaConv_zero A)).trans
    (map_one (Spec.mapMulEquiv (R := A) (S := SymmetricAlgebra A A) (T := T)))

/-- The inverse of the point `t ↦ a` of `𝔾_a` is `t ↦ -a`. -/
theorem gaPoint_inv (a : T) : (gaPoint A a)⁻¹ = gaPoint A (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [gaPoint_mul, add_neg_cancel, gaPoint_zero])

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.GroupScheme

variable (S : Scheme.{u}) {G : Type u} [Group G]

/-- The section `S = S_σ ⟶ ∐_{σ ∈ G} S` of the constant group scheme. -/
noncomputable abbrev constPoint (σ : G) : Over.mk (𝟙 S) ⟶ (constantGrp S G).X :=
  Over.homMk (Sigma.ι (fun _ : G => S) σ) (by simp [constantGrp])

/-- The section `S_σ` corresponds to the constant map `σ`. -/
theorem homEquiv_constPoint (σ : G) :
    (constantGrpRepresentableBy S G).homEquiv (constPoint S σ) = LocallyConstant.const _ σ :=
  LocallyConstant.ext fun x => by
    change ((sigmaMk fun _ : G => S).symm ((Sigma.ι (fun _ : G => S) σ) x)).1 = σ
    rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]

/-- The multiplication maps `S_σ ×_S S_τ` onto `S_{στ}`: on sections, `σ · τ = στ`. -/
theorem constPoint_mul (σ τ : G) : constPoint S σ * constPoint S τ = constPoint S (σ * τ) := by
  apply (constantGrpRepresentableBy S G).homEquiv.injective
  have hm := ((yonedaGrpObjIsoOfRepresentableBy _ (constantGrpFunctor S G)
    (constantGrpRepresentableBy S G)).hom.app (op (Over.mk (𝟙 S)))).hom.map_mul
    (constPoint S σ) (constPoint S τ)
  refine hm.trans ?_
  change (constantGrpRepresentableBy S G).homEquiv (constPoint S σ) *
    (constantGrpRepresentableBy S G).homEquiv (constPoint S τ) = _
  rw [homEquiv_constPoint, homEquiv_constPoint, homEquiv_constPoint]
  rfl

/-- Over a nonempty base, the constant group scheme of the non-abelian group `S₃` is not
commutative. -/
theorem not_isCommMonObj_constantGrp_perm (S : Scheme.{0}) [Nonempty S] :
    ¬ IsCommMonObj (constantGrp S (Equiv.Perm (Fin 3))).X := fun h => by
  obtain ⟨s⟩ := ‹Nonempty S›
  have hc := mul_comm (constPoint S (Equiv.swap (0 : Fin 3) 1)) (constPoint S (Equiv.swap 1 2))
  rw [constPoint_mul, constPoint_mul] at hc
  have h2 := congrArg (constantGrpRepresentableBy S (Equiv.Perm (Fin 3))).homEquiv hc
  rw [homEquiv_constPoint, homEquiv_constPoint] at h2
  have h3 := congrArg
    (fun φ : LocallyConstant (Over.mk (𝟙 S)).left (Equiv.Perm (Fin 3)) => φ s) h2
  simp only [LocallyConstant.coe_const, Function.const_apply] at h3
  exact absurd h3 (by decide)

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}}

/-- Over a nonempty base, a locally free rank `r` of `O_G` is the order: `#G = r`. -/
theorem HasOrder.order_eq [Nonempty S] {G : Over S} [GrpObj G] {r : ℕ} (h : HasOrder G r) :
    order G = r := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have hs : {r | HasOrder G r} = {r} := Set.eq_singleton_iff_unique_mem.2
    ⟨h, fun r' h' => (h'.finrank_eq s).symm.trans (h.finrank_eq s)⟩
  rw [order, hs, csInf_singleton]

/-- The trivial group scheme `S ⟶ S` over a nonempty base has order `1`. -/
theorem order_unit [Nonempty S] : order (𝟙_ (Over S)) = 1 :=
  HasOrder.order_eq ⟨show IsFinite (𝟙 S) from inferInstance, show Flat (𝟙 S) from inferInstance,
    show LocallyOfFinitePresentation (𝟙 S) from inferInstance,
    fun s => congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 S)) s⟩

/-- Degenerate case: over the empty base every group scheme has order `0`. -/
theorem order_of_isEmpty [IsEmpty S] (G : Over S) [GrpObj G] : order G = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨inferInstance, inferInstance, inferInstance, isEmptyElim⟩)

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.GroupScheme

/-- Degenerate inhabitant: the trivial group scheme `S ⟶ S` has order `1` over any base `S`; its
coordinate sheaf is `O_S` itself, so the rank clause holds with the least rank possible over a
nonempty base. -/
theorem hasOrder_unit (S : Scheme.{u}) : HasOrder (𝟙_ (Over S)) 1 :=
  ⟨show IsFinite (𝟙 S) from inferInstance, show Flat (𝟙 S) from inferInstance,
    show LocallyOfFinitePresentation (𝟙 S) from inferInstance,
    fun s => congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 S)) s⟩

/-- `μ_n = Spec O_S[ℤ/n]` has order `n` over any base `S`, for `n ≠ 0`: `μ_n ⟶ S` is finite, flat
and locally of finite presentation, and `O_{μ_n}` is free of rank `n` over `O_S` with basis
`1, T, …, T^{n-1}`. -/
theorem hasOrder_mu {S : Scheme.{u}} (n : ℕ) [NeZero n] : HasOrder (mu S n).X n :=
  ⟨Canon.Models.GroupSchemeOrder.isFinite_mu S n, Canon.Models.GroupSchemeOrder.flat_mu S n,
    Canon.Models.GroupSchemeOrder.locallyOfFinitePresentation_mu S n,
    Canon.Models.GroupSchemeOrder.finrank_mu S n⟩

/-- The group scheme `μ_2` of square roots of unity over `Spec ℤ` has order `2`.
Original citation: Poonen, Rational Points on Varieties, 5.1.5.
See more: Hoskins, Moduli problems and geometric invariant theory; Liedtke, Algebraic surfaces in
positive characteristic, arXiv:0912.4291; Edixhoven, van der Geer and Moonen, Abelian Varieties
(preliminary version), for the order of a finite group scheme and the group schemes `μ_n`. The order
of `μ_2` is standard. Here `μ_2` is the base change to `Spec ℤ` of `Spec Γ[ℤ/2]`, `Γ = Γ(Spec ℤ,
O)`, and `Γ[ℤ/2]` is free of rank `2` on `1, T`. -/
theorem hasOrder_mu_two_int : HasOrder (mu (Spec (.of ℤ)) 2).X 2 :=
  hasOrder_mu 2

/-- Identification of `μ_2` over `Spec ℤ`: its structure morphism is the base change along
`Spec ℤ ⟶ Spec Γ(Spec ℤ, O)` of `Spec Γ[ℤ/2] ⟶ Spec Γ`, and in the coordinate ring `Γ[ℤ/2]` the
generator `T` satisfies `T² = 1` but `T ≠ 1`. The isomorphism with `ℤ[T]/(T² - 1)` is not stated
here. -/
theorem mu_two_int_identification :
    (mu (Spec (.of ℤ)) 2).X.hom = pullback.snd
      (Spec (.of (MonoidAlgebra Γ(Spec (.of ℤ), ⊤) (Multiplicative (ZMod 2)))) ↘
        Spec Γ(Spec (.of ℤ), ⊤)) (Spec (.of ℤ)).toSpecΓ ∧
    (MonoidAlgebra.of Γ(Spec (.of ℤ), ⊤) (Multiplicative (ZMod 2)) (.ofAdd 1)) ^ 2 = 1 ∧
    MonoidAlgebra.of Γ(Spec (.of ℤ), ⊤) (Multiplicative (ZMod 2)) (.ofAdd 1) ≠ 1 := by
  obtain ⟨s⟩ : Nonempty (Spec (.of ℤ)) := inferInstance
  have := PrimeSpectrum.nontrivial ((Spec (.of ℤ)).toSpecΓ s)
  refine ⟨rfl, ?_, fun h => ?_⟩
  · rw [← map_pow]
    exact (congrArg _ (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1)).trans (map_one _)
  · exact absurd (MonoidAlgebra.of_injective (h.trans (map_one _).symm)) (by decide)

/-- The order at the term: over `Spec ℤ`, `#μ_2 = 2`. Poonen prints the scheme `µn`
(Example 5.1.13, p. 119) but not its order. -/
theorem order_mu_two_int : order (mu (Spec (.of ℤ)) 2).X = 2 :=
  hasOrder_mu_two_int.order_eq

/-- Separation from the degenerate terms on record: `μ_2` over `Spec ℤ` has order `r` exactly for
`r = 2`, so neither the empty-base rank `0` nor the trivial group scheme's rank `1` fits it. -/
theorem hasOrder_mu_two_int_iff (r : ℕ) : HasOrder (mu (Spec (.of ℤ)) 2).X r ↔ r = 2 := by
  obtain ⟨s⟩ : Nonempty (Spec (.of ℤ)) := inferInstance
  refine ⟨fun h => (h.finrank_eq s).symm.trans (hasOrder_mu_two_int.finrank_eq s), ?_⟩
  rintro rfl
  exact hasOrder_mu_two_int

/-- Separation from the degenerate term `hasOrder_unit`: over `Spec ℤ`, `#μ_2 = 2` while the
trivial group scheme has order `1`. -/
theorem order_mu_two_int_ne_order_unit :
    order (mu (Spec (.of ℤ)) 2).X ≠ order (𝟙_ (Over (Spec (.of ℤ)))) := by
  rw [order_mu_two_int, (hasOrder_unit _).order_eq]
  decide

/-- The constant group scheme `G_{Spec R} = ∐_{σ ∈ G} Spec R` of a finite group `G` over an affine
base has order `#G`: it is `Spec (G → R)`, and `G → R` is free of rank `#G` over `R`. -/
theorem hasOrder_constantGrp (R : CommRingCat.{u}) (G : Type u) [Group G] [Fintype G] :
    HasOrder (constantGrp (Spec R) G).X (Fintype.card G) :=
  ⟨Canon.Models.GroupSchemeOrder.isFinite_sigmaDesc_id R G,
    Canon.Models.GroupSchemeOrder.flat_sigmaDesc_id R G,
    Canon.Models.GroupSchemeOrder.locallyOfFinitePresentation_sigmaDesc_id R G,
    Canon.Models.GroupSchemeOrder.finrank_sigmaDesc_id R G⟩

/-- The constant group scheme of the symmetric group `S₃` over `Spec ℤ` has order `6`.
Original citation: Poonen, Rational Points on Varieties, 5.1.5.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291; Edixhoven, van der
Geer and Moonen, Abelian Varieties (preliminary version), for constant group schemes attached to
finite groups. Here the scheme is `∐_{σ ∈ S₃} Spec ℤ ≅ Spec (S₃ → ℤ)`, six copies of `Spec ℤ`, with
the section `S_σ` times `S_τ` equal to `S_{στ}`. -/
theorem hasOrder_constantS3 :
    HasOrder (constantGrp (Spec (.of ℤ)) (Equiv.Perm (Fin 3))).X 6 := by
  have h := hasOrder_constantGrp (.of ℤ) (Equiv.Perm (Fin 3))
  rw [Fintype.card_perm, Fintype.card_fin] at h
  exact h

/-- Identification of the constant group scheme of `S₃` over `Spec ℤ`: its structure morphism is
`∐_{σ ∈ S₃} Spec ℤ ≅ Spec (S₃ → ℤ) ⟶ Spec ℤ`, and its sections multiply as in `S₃`. -/
theorem constantS3_identification :
    (constantGrp (Spec (.of ℤ)) (Equiv.Perm (Fin 3))).X.hom =
      sigmaSpec (fun _ : Equiv.Perm (Fin 3) => CommRingCat.of ℤ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℤ (Equiv.Perm (Fin 3) → ℤ))) ∧
    ∀ σ τ : Equiv.Perm (Fin 3), constPoint (Spec (.of ℤ)) σ * constPoint (Spec (.of ℤ)) τ =
      constPoint (Spec (.of ℤ)) (σ * τ) :=
  ⟨Canon.Models.GroupSchemeOrder.sigmaDesc_id_eq _ _, constPoint_mul _⟩

/-- The source's assertion at the term (Example 5.1.10): the order of the constant group scheme
of `S₃` over `Spec ℤ` is `#S₃`, written `Fintype.card (Equiv.Perm (Fin 3))`; the value `6` is in
`hasOrder_constantS3_iff`. -/
theorem order_constantS3 :
    order (constantGrp (Spec (.of ℤ)) (Equiv.Perm (Fin 3))).X =
      Fintype.card (Equiv.Perm (Fin 3)) :=
  (hasOrder_constantGrp (.of ℤ) (Equiv.Perm (Fin 3))).order_eq

/-- Separation from the degenerate term `hasOrder_unit`: the constant group scheme of `S₃` over
`Spec ℤ` has order `r` exactly for `r = 6` (not `0`, not `1`); this follows from
`hasOrder_constantS3` and `Spec ℤ ≠ ∅`. The second conjunct records that the model is not
commutative, so it lies outside the commutative `GroupScheme.constant`; `HasOrder` has no field that
reads the group law. -/
theorem hasOrder_constantS3_iff (r : ℕ) :
    (HasOrder (constantGrp (Spec (.of ℤ)) (Equiv.Perm (Fin 3))).X r ↔ r = 6) ∧
      ¬ IsCommMonObj (constantGrp (Spec (.of ℤ)) (Equiv.Perm (Fin 3))).X := by
  obtain ⟨s⟩ : Nonempty (Spec (.of ℤ)) := inferInstance
  refine ⟨⟨fun h => (h.finrank_eq s).symm.trans (hasOrder_constantS3.finrank_eq s),
    ?_⟩, not_isCommMonObj_constantGrp_perm _⟩
  rintro rfl
  exact hasOrder_constantS3

/-- Non-example: the additive group scheme `𝔾_a = Spec ℤ[t]` over `ℤ` has no order. It fails the
finiteness clause: `ℤ[t]` is not a finitely generated `ℤ`-module, since its monomial basis is
infinite. -/
theorem not_hasOrder_Ga_int (r : ℕ) : ¬ HasOrder (Ga ℤ).X r := fun h => by
  have hf := h.isFinite
  change IsFinite (Spec (.of (SymmetricAlgebra ℤ ℤ)) ↘ Spec (.of ℤ)) at hf
  rw [specOverSpec_over, IsFinite.SpecMap_iff] at hf
  have : Module.Finite ℤ (SymmetricAlgebra ℤ ℤ) := RingHom.finite_algebraMap.1 hf
  have := Module.Finite.finite_basis (Module.Basis.singleton Unit ℤ).symmetricAlgebra
  exact not_finite (Unit →₀ ℕ)

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

omit [CharP k p] in
/-- The Artin–Schreier polynomial `Y^p - Y - α` is monic. -/
theorem artinSchreier_monic (α : k[X]) : (artinSchreier p α).Monic := by
  rw [artinSchreier, sub_sub]
  exact monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [CharP k p] in
/-- The Artin–Schreier covering has degree `p`: `k[T][Y]/(Y^p - Y - α)` is free of rank `p`. -/
theorem finrank_artinSchreierCovering (α : k[X]) :
    Module.finrank k[X] (AdjoinRoot (artinSchreier p α)) = p := by
  rw [(AdjoinRoot.powerBasis' (artinSchreier_monic p α)).finrank]
  change natDegree _ = p
  rw [artinSchreier, sub_sub, natDegree_sub_eq_left_of_natDegree_lt] <;>
    simp [(Fact.out : p.Prime).one_lt]

/-- The Artin–Schreier covering is étale: `k[T][Y]/(Y^p - Y - α)` is an étale `k[T]`-algebra
(the derivative of `Y^p - Y - α` is `-1` in characteristic `p`). -/
theorem etale_artinSchreierCovering (α : k[X]) :
    Algebra.Etale k[X] (AdjoinRoot (artinSchreier p α)) := by
  let P : StandardEtalePair k[X] :=
    { f := artinSchreier p α, monic_f := artinSchreier_monic p α, g := 1,
      cond := ⟨-1, 0, 0, by simp [artinSchreier, derivative_X_pow]⟩ }
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk _ 1)
    simp
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit _ _ _ hu).symm.restrictScalars k[X]))

/-- The Artin–Schreier covering `Spec k[T][Y]/(Y^p - Y - α) ⟶ 𝔸¹_k` has degree `p` at every point
of `𝔸¹_k`. -/
theorem finrank_artinSchreierCovering_hom (α : k[X]) (x : Spec (.of k[X])) :
    Scheme.Hom.finrank (artinSchreierCovering k p α).hom x = p := by
  have pb := AdjoinRoot.powerBasis' (artinSchreier_monic p α)
  have := pb.finite
  have : Module.Free k[X] (AdjoinRoot (artinSchreier p α)) := .of_basis pb.basis
  change Scheme.Hom.finrank
    (Spec.map (CommRingCat.ofHom (algebraMap k[X] (AdjoinRoot (artinSchreier p α))))) x = p
  have h := Scheme.Hom.finrank_SpecMap_algebraMap k[X] (AdjoinRoot (artinSchreier p α)) x
  rw [Module.rankAtStalk_eq_finrank_of_free, finrank_artinSchreierCovering] at h
  exact h

omit [Fact p.Prime] [CharP k p] in
/-- Test instance: the Artin–Schreier covering `Y^p - Y = T` of `𝔸¹_k` is connected; its
coordinate ring embeds in `k[Y]` via `T ↦ Y^p - Y`, so it is a domain. -/
theorem isDomain_artinSchreierCovering_X : IsDomain (AdjoinRoot (artinSchreier p (X : k[X]))) := by
  have key : ∀ {R : Type u} [CommRing R] (g : k[X] →+* R) (y : R),
      (artinSchreier p (X : k[X])).eval₂ g y = y ^ p - y - g X := by
    intro R _ g y
    simp [artinSchreier]
  have hψ : (artinSchreier p (X : k[X])).eval₂ (eval₂RingHom C (X ^ p - X : k[X])) (X : k[X]) =
      0 := by
    rw [key]
    simp
  let ψ : AdjoinRoot (artinSchreier p (X : k[X])) →+* k[X] := AdjoinRoot.lift _ _ hψ
  let φ : k[X] →+* AdjoinRoot (artinSchreier p (X : k[X])) :=
    eval₂RingHom ((AdjoinRoot.of _).comp C) (AdjoinRoot.root _)
  have hroot : AdjoinRoot.root (artinSchreier p (X : k[X])) ^ p - AdjoinRoot.root _ =
      AdjoinRoot.of _ X := by
    have := AdjoinRoot.eval₂_root (artinSchreier p (X : k[X]))
    rw [key] at this
    exact sub_eq_zero.1 this
  have hφψ : φ.comp ψ = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_) ?_
    · simp [φ, ψ, AdjoinRoot.lift_of]
    · simpa [φ, ψ, AdjoinRoot.lift_of] using hroot
    · simp [φ, ψ, AdjoinRoot.lift_root]
  have hinj : Function.Injective ψ := fun x y hxy => by
    have := congrArg φ hxy
    rwa [← RingHom.comp_apply, ← RingHom.comp_apply, hφψ, RingHom.id_apply,
      RingHom.id_apply] at this
  exact hinj.isDomain ψ

/-- The Artin–Schreier covering is finite over `𝔸¹_k`: `Spec` of the finite `k[T]`-algebra
`k[T][Y]/(Y^p - Y - α)`. -/
theorem isFinite_artinSchreierCovering (α : k[X]) :
    IsFinite (artinSchreierCovering k p α).hom := by
  have := (AdjoinRoot.powerBasis' (artinSchreier_monic p α)).finite
  change IsFinite (Spec.map _)
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 this

/-- The Artin–Schreier covering is finite étale over `𝔸¹_k`, as Milne's print asserts. -/
theorem isFinite_etale_artinSchreierCovering (α : k[X]) :
    IsFinite (artinSchreierCovering k p α).hom ∧ Etale (artinSchreierCovering k p α).hom := by
  refine ⟨isFinite_artinSchreierCovering p α, ?_⟩
  have := etale_artinSchreierCovering p α
  change Etale (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.2 this

end AlgebraicGeometry

namespace AlgebraicGeometry

/-- Sign dictionary: `artinSchreier p (-a)` is Milne's printed polynomial `Y^p - Y + a`. -/
theorem artinSchreier_neg {R : Type u} [CommRing R] (p : ℕ) (a : R) :
    artinSchreier p (-a) = X ^ p - X + C a := by
  rw [artinSchreier, map_neg, sub_neg_eq_add]

/-- For `p ≥ 2` the constant term of `artinSchreier p a` is `-a`: the sign opposite to the `+α` of
Milne's print. -/
theorem coeff_zero_artinSchreier {R : Type u} [CommRing R] {p : ℕ} (hp : 2 ≤ p) (a : R) :
    (artinSchreier p a).coeff 0 = -a := by
  simp only [artinSchreier, coeff_sub, coeff_X_pow, coeff_X_zero, coeff_C_zero,
    if_neg (show (0 : ℕ) ≠ p by omega), zero_sub, sub_zero]

/-- A closed value that fixes the sign: over `𝔽_3`, `artinSchreier 3 1 = Y^3 - Y - 1` takes the
value `-1` at every point, where Milne's printed `Y^3 - Y + 1` takes the value `1`. -/
theorem eval_artinSchreier_three_one :
    ∀ y : ZMod 3, (artinSchreier 3 (1 : ZMod 3)).eval y = -1 := by
  intro y
  simp only [artinSchreier, eval_sub, eval_pow, eval_X, eval_C]
  fin_cases y <;> decide

/-- Edge of the total definition: at `p = 0` the polynomial is `1 - Y - a`. -/
theorem artinSchreier_zero {R : Type u} [CommRing R] (a : R) :
    artinSchreier 0 a = 1 - X - C a := by
  rw [artinSchreier, pow_zero]

/-- In characteristic `2` the two signs agree: `artinSchreier 2 (-α) = artinSchreier 2 α`. -/
theorem artinSchreier_two_neg {k : Type u} [Field k] [CharP k 2] (α : k[X]) :
    artinSchreier 2 (-α) = artinSchreier 2 α := by
  rw [CharTwo.neg_eq]

/-- Evaluation of the Artin–Schreier polynomial: `Y^p - Y - a` at `y` is `y^p - y - f a`. -/
theorem eval₂_artinSchreier {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (a : R)
    (y : S) : (artinSchreier p a).eval₂ f y = y ^ p - y - f a := by
  simp only [artinSchreier, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]

/-- Over a ring with `(-1)^p = -1`, `root ↦ -root` identifies `R[Y]/(Y^p - Y - a)` with Milne's
printed `R[Y]/(Y^p - Y + a)` as `R`-algebras. -/
noncomputable def artinSchreierPrintedEquiv {R : Type u} [CommRing R] (p : ℕ)
    (hp : (-1 : R) ^ p = -1) (a : R) :
    AdjoinRoot (artinSchreier p a) ≃ₐ[R] AdjoinRoot (X ^ p - X + C a : R[X]) := by
  have neg_pow' : ∀ {S : Type u} [CommRing S] [Algebra R S] (y : S), (-y) ^ p = -y ^ p := by
    intro S _ _ y
    have h1 : (-1 : S) ^ p = -1 := by
      simpa only [map_pow, map_neg, map_one] using congrArg (algebraMap R S) hp
    rw [neg_pow, h1, neg_one_mul]
  refine AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (-AdjoinRoot.root _) ?_)
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (-AdjoinRoot.root _) ?_) ?_ ?_
  · have h := AdjoinRoot.eval₂_root (X ^ p - X + C a : R[X])
    simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h
    rw [eval₂_artinSchreier, neg_pow']
    change _ - _ - algebraMap R _ a = 0
    rw [← AdjoinRoot.algebraMap_eq] at h
    linear_combination (-1 : AdjoinRoot (X ^ p - X + C a : R[X])) * h
  · have h := AdjoinRoot.eval₂_root (artinSchreier p a)
    rw [eval₂_artinSchreier, ← AdjoinRoot.algebraMap_eq] at h
    simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    rw [neg_pow']
    change _ - _ + algebraMap R _ a = 0
    linear_combination (-1 : AdjoinRoot (artinSchreier p a)) * h
  · exact AdjoinRoot.algHom_ext (by simp)
  · exact AdjoinRoot.algHom_ext (by simp)

/-- `artinSchreierPrintedEquiv` sends the root `Y` to `-Y`. -/
theorem artinSchreierPrintedEquiv_root {R : Type u} [CommRing R] (p : ℕ)
    (hp : (-1 : R) ^ p = -1) (a : R) :
    artinSchreierPrintedEquiv p hp a (AdjoinRoot.root _) = -AdjoinRoot.root _ := by
  simp [artinSchreierPrintedEquiv]

section

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Milne's printed coordinate ring: `k[T][Y]/(Y^p - Y - α) ≅ k[T][Y]/(Y^p - Y + α)` as
`k[T]`-algebras, by `Y ↦ -Y`. -/
theorem exists_algEquiv_artinSchreier_printed (α : k[X]) :
    ∃ e : AdjoinRoot (artinSchreier p α) ≃ₐ[k[X]] AdjoinRoot (X ^ p - X + C α),
      e (AdjoinRoot.root _) = -AdjoinRoot.root _ :=
  ⟨artinSchreierPrintedEquiv p (neg_one_pow_char k[X] p) α,
    artinSchreierPrintedEquiv_root p _ α⟩

/-- The covering `artinSchreierCovering k p α` is Milne's printed `Spec k[T][Y]/(Y^p - Y + α)`
over `𝔸¹_k`, by `Y ↦ -Y`. -/
theorem nonempty_iso_artinSchreierCovering_printed (α : k[X]) :
    Nonempty (artinSchreierCovering k p α ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k[X] (AdjoinRoot (X ^ p - X + C α)))))) := by
  let e := artinSchreierPrintedEquiv p (neg_one_pow_char k[X] p) α
  refine ⟨Over.isoMk (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso e.symm.toRingEquiv).op) ?_⟩
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => e.symm.commutes x)

/-- The coverings for `α` and `-α` are isomorphic over `𝔸¹_k` (by `Y ↦ -Y`). -/
theorem nonempty_iso_artinSchreierCovering_neg (α : k[X]) :
    Nonempty (artinSchreierCovering k p (-α) ≅ artinSchreierCovering k p α) := by
  obtain ⟨i⟩ := nonempty_iso_artinSchreierCovering_printed p α
  refine ⟨eqToIso ?_ ≪≫ i.symm⟩
  change Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap k[X] (AdjoinRoot (artinSchreier p (-α)))))) = _
  rw [artinSchreier_neg]

end

end AlgebraicGeometry
