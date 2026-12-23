import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.Fusion.Examples.GroupoidGraded
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Field.ZMod

noncomputable section

universe u

namespace CategoryTheory.GrothendieckEquivalenceTwoFields

open MonoidalCategory Limits

section Dimension

variable (k : Type) [Field k]

/-- `Hom(𝟙, W) ≃ W` for a finite-dimensional `k`-vector space `W`, by `f ↦ f 1`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def homUnitEquiv (W : FGModuleCat.{0} k) : (𝟙_ (FGModuleCat.{0} k) ⟶ W) ≃ₗ[k] W where
  toFun f := f.hom.hom (1 : k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton k W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
  right_inv w := one_smul k w

variable {k}

/-- Dimension is additive on short exact sequences of finite-dimensional `k`-modules
(short complexes in `FGModuleCat k`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_shortExact {S : ShortComplex (FGModuleCat.{0} k)} (hS : S.ShortExact) :
    Module.finrank k S.X₂ = Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
  have h := hS.map_of_exact (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k))
  have : Module.Finite k (S.map (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k))).X₁ :=
    inferInstanceAs (Module.Finite k S.X₁)
  have : Module.Finite k (S.map (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k))).X₃ :=
    inferInstanceAs (Module.Finite k S.X₃)
  exact ModuleCat.free_shortExact_finrank_add h rfl rfl

/-- Isomorphic finite-dimensional `k`-vector spaces have the same dimension.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_eq_of_iso {X Y : FGModuleCat.{0} k} (e : X ≅ Y) :
    Module.finrank k X = Module.finrank k Y :=
  (FGModuleCat.isoToLinearEquiv e).finrank_eq

/-- A zero object of `Vec_k` has dimension `0`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_of_isZero {X : FGModuleCat.{0} k} (h : IsZero X) : Module.finrank k X = 0 := by
  have h0 : ∀ x : X, x = 0 := fun x =>
    congrArg (fun f : X ⟶ X => f.hom.hom x) ((IsZero.iff_id_eq_zero X).1 h)
  have : Subsingleton X := ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- A space of dimension `0` is a zero object of `Vec_k`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem isZero_of_finrank_eq_zero {X : FGModuleCat.{0} k} (h : Module.finrank k X = 0) :
    IsZero X := by
  have : Subsingleton X := Module.finrank_zero_iff.1 h
  exact (IsZero.iff_id_eq_zero X).2 (by ext x; exact Subsingleton.elim _ _)

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- `dim ⨁ⱼ Sⱼ = Σⱼ dim Sⱼ` in `Vec_k`, for a finite index.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_coproduct {J : Type} [Fintype J] (S : J → FGModuleCat.{0} k) [HasCoproduct S] :
    Module.finrank k (∐ S : FGModuleCat.{0} k) = ∑ j, Module.finrank k (S j) := by
  let e : (𝟙_ (FGModuleCat.{0} k) ⟶ ⨁ S) ≃ₗ[k] ((j : J) → (𝟙_ (FGModuleCat.{0} k) ⟶ S j)) :=
    { toFun := fun g j => g ≫ biproduct.π S j
      map_add' := fun f g => by funext j; exact Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c f => by funext j; exact Linear.smul_comp _ _ _ _ _ _
      invFun := fun h => biproduct.lift h
      left_inv := fun g => biproduct.hom_ext _ _ fun j => by simp only [biproduct.lift_π]
      right_inv := fun h => by funext j; simp only [biproduct.lift_π] }
  rw [← finrank_eq_of_iso (biproduct.isoCoproduct S), ← (homUnitEquiv k _).finrank_eq,
    e.finrank_eq, (LinearEquiv.piCongrRight fun j => homUnitEquiv k (S j)).finrank_eq,
    Module.finrank_pi_fintype]

end Dimension

open Classical

open scoped TensorProduct

section VecH

variable (k : Type) [Field k] (H : Type) [Group H] [Fintype H]

/-- `Vec_H` over the field `k`: finite-dimensional `H`-graded `k`-vector spaces with the
convolution tensor product `(V ⊗ W)_g = ⨁_{ab = g} V_a ⊗ W_b`; it is the multi-fusion category of
the one-object groupoid of `H`, with the simple objects `δ_h`, `h ∈ H`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
abbrev VecH : Type 1 := Groupoid.GradedVec k (SingleObj H)

variable {k H}

/-- The degree `h` of `Vec_H`: the arrow `h` of the one-object groupoid of `H`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def deg (h : H) : Groupoid.Arrows (SingleObj H) := ⟨SingleObj.star H, SingleObj.star H, h⟩

variable (k) in
/-- The functor `V ↦ V_a`, the component of degree `a`, from `Vec_H` to `Vec_k`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def evalDeg (a : Groupoid.Arrows (SingleObj H)) : VecH k H ⥤ FGModuleCat.{0} k :=
  (piEquivalenceFunctorDiscrete _ _).functor ⋙ (evaluation _ _).obj ⟨a⟩

/-- Taking the component of degree `a` sends zero morphisms to zero morphisms.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
instance (a : Groupoid.Arrows (SingleObj H)) : (evalDeg k a).PreservesZeroMorphisms :=
  ⟨fun _ _ => rfl⟩

/-- Taking the component of degree `a` preserves finite limits (limits are computed degreewise).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
instance (a : Groupoid.Arrows (SingleObj H)) : PreservesFiniteLimits (evalDeg k a) := by
  unfold evalDeg; infer_instance

/-- Taking the component of degree `a` preserves finite colimits (colimits are computed
degreewise). Together with the previous instance, this makes evaluation at degree `a` exact.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
instance (a : Groupoid.Arrows (SingleObj H)) : PreservesFiniteColimits (evalDeg k a) := by
  unfold evalDeg; infer_instance

omit [Fintype H] in
/-- Dimension is additive on short exact sequences of `Vec_H`, degree by degree.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_apply_shortExact {S : ShortComplex (VecH k H)} (hS : S.ShortExact)
    (a : Groupoid.Arrows (SingleObj H)) :
    Module.finrank k (S.X₂ a) = Module.finrank k (S.X₁ a) + Module.finrank k (S.X₃ a) :=
  finrank_shortExact (hS.map_of_exact (evalDeg k a))

/-- The graded dimension `Σ_h dim(V_h) h ∈ ℤH` of `V ∈ Vec_H`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def gdim (V : VecH k H) : MonoidAlgebra ℤ H :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm fun h => (Module.finrank k (V (deg h)) : ℤ))

/-- The coefficient of `h` in the graded dimension of `V` is `dim V_h`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem coeff_gdim (V : VecH k H) (h : H) :
    (gdim V).coeff h = Module.finrank k (V (deg h)) := rfl

/-- Isomorphic objects of `Vec_H` have the same graded dimension.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem gdim_eq_of_iso {V W : VecH k H} (e : V ≅ W) : gdim V = gdim W := by
  ext h
  rw [coeff_gdim, coeff_gdim]
  exact congrArg Nat.cast (finrank_eq_of_iso ((evalDeg k (deg h)).mapIso e))

/-- The graded dimension is additive on short exact sequences of `Vec_H`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem gdim_shortExact {S : ShortComplex (VecH k H)} (hS : S.ShortExact) :
    gdim S.X₂ = gdim S.X₁ + gdim S.X₃ := by
  ext h
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_gdim, coeff_gdim, coeff_gdim,
    finrank_apply_shortExact hS, Nat.cast_add]

/-- The graded dimension of the unit `𝟙 = δ_1` is the unit `1` of `ℤH`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem gdim_tensorUnit : gdim (𝟙_ (VecH k H)) = 1 := by
  ext h
  rw [coeff_gdim, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Groupoid.tensorUnit_def]
  unfold Groupoid.convolutionUnit
  by_cases hh : h = 1
  · subst hh
    rw [if_pos ⟨SingleObj.star H, rfl⟩, if_pos rfl]
    exact_mod_cast Module.finrank_self k
  · rw [if_neg, if_neg (Ne.symm hh), finrank_of_isZero initialIsInitial.isZero, Nat.cast_zero]
    rintro ⟨x, hx⟩
    exact hh (congrArg (fun a : Groupoid.Arrows (SingleObj H) => a.2.2) hx).symm

/-- The graded dimension is multiplicative: `gdim (V ⊗ W) = gdim V * gdim W` in `ℤH`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem gdim_tensor (V W : VecH k H) : gdim (V ⊗ W) = gdim V * gdim W := by
  ext g
  rw [MonoidAlgebra.coeff_mul_antidiag (gdim V) (gdim W) g
    (Finset.univ.filter fun p : H × H => p.1 * p.2 = g)
    (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, implies_true]), coeff_gdim,
    Groupoid.tensorObj_def]
  change ((Module.finrank k (∐ _ : FGModuleCat.{0} k) : ℕ) : ℤ) = _
  rw [finrank_coproduct, Nat.cast_sum,
    Finset.sum_subtype (F := inferInstance) _ (fun p => Finset.mem_filter_univ p)]
  let e : {p : Σ y : SingleObj H, (SingleObj.star H ⟶ y) × (y ⟶ SingleObj.star H) //
      p.2.1 ≫ p.2.2 = g} ≃ {p : H × H // p.1 * p.2 = g} :=
    { toFun := fun x => ⟨(x.1.2.2, x.1.2.1), by
        have := x.2
        rwa [SingleObj.comp_as_mul] at this⟩
      invFun := fun a => ⟨⟨SingleObj.star H, (a.1.2, a.1.1)⟩, by
        rw [SingleObj.comp_as_mul]
        exact a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [coeff_gdim, coeff_gdim, ← Nat.cast_mul]
  change ((Module.finrank k (V (deg x.1.2.2) ⊗[k] W (deg x.1.2.1)) : ℕ) : ℤ) = _
  rw [Module.finrank_tensorProduct]
  rfl

/-- The graded dimension, as a monoid homomorphism on isomorphism classes.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def gdimSkeleton : Skeleton (VecH k H) →* MonoidAlgebra ℤ H where
  toFun := _root_.Quotient.lift (fun X : VecH k H => gdim X) fun _ _ ⟨e⟩ => gdim_eq_of_iso e
  map_one' := by
    rw [Skeleton.one_eq]
    exact gdim_tensorUnit
  map_mul' x y := by
    induction x using _root_.Quotient.inductionOn
    induction y using _root_.Quotient.inductionOn
    rename_i X Y
    rw [← Skeleton.toSkeleton_tensorObj]
    exact gdim_tensor X Y

/-- The graded dimension on `K₀(Vec_H)`: the ring map `K₀(Vec_H) → ℤH`, `[V] ↦ gdim V`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def gdimK0 : GrothendieckRing (VecH k H) →+* MonoidAlgebra ℤ H :=
  RingQuot.lift ⟨(MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ H) (Skeleton (VecH k H))
    gdimSkeleton).toRingHom, by
    rintro _ _ ⟨S, hS, rfl, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MonoidAlgebra.lift_of]
    exact gdim_shortExact hS⟩

/-- `gdimK0 [X] = gdim X`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem gdimK0_cls (X : VecH k H) : gdimK0 (GrothendieckRing.cls X) = gdim X := by
  simp only [gdimK0, GrothendieckRing.cls, RingQuot.lift_mkRingHom_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MonoidAlgebra.lift_of]
  rfl

/-- `[X₂] = [X₁] + [X₃]` in `K₀(Vec_H)` for a short exact sequence `X₁ → X₂ → X₃`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem cls_shortExact {S : ShortComplex (VecH k H)} (hS : S.ShortExact) :
    GrothendieckRing.cls S.X₂ = GrothendieckRing.cls S.X₁ + GrothendieckRing.cls S.X₃ := by
  have := RingQuot.mkRingHom_rel (r := grothendieckRel (VecH k H))
    (x := MonoidAlgebra.of ℤ _ (toSkeleton S.X₂))
    (y := MonoidAlgebra.of ℤ _ (toSkeleton S.X₁) + MonoidAlgebra.of ℤ _ (toSkeleton S.X₃))
    ⟨S, hS, rfl, rfl⟩
  rw [map_add] at this
  exact this

/-- A zero object of `Vec_H` has class `0` in `K₀(Vec_H)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem cls_of_isZero {Z : VecH k H} (hZ : IsZero Z) : GrothendieckRing.cls Z = 0 := by
  let S : ShortComplex (VecH k H) := ShortComplex.mk (𝟙 Z) (𝟙 Z) (hZ.eq_of_src _ _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ (S := S) hZ
      mono_f := ⟨fun g h _ => hZ.eq_of_tgt g h⟩
      epi_g := ⟨fun g h _ => hZ.eq_of_src g h⟩ }
  have h := cls_shortExact hS
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

omit [Fintype H] in
/-- Distinct group elements give distinct degrees.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem deg_injective : Function.Injective (deg (H := H)) := fun _ _ h =>
  congrArg (fun a : Groupoid.Arrows (SingleObj H) => a.2.2) h

/-- The graded dimension of the simple object `δ_h` is the group element `h`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem gdim_simple (h : H) :
    gdim (Groupoid.simple k (deg h) : VecH k H) = MonoidAlgebra.single h 1 := by
  ext h'
  rw [coeff_gdim, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hh : h = h'
  · subst hh
    have e1 : Module.finrank k (Groupoid.simple k (deg h) (deg h)) = 1 := by
      convert (finrank_eq_of_iso (GradedObject.singleObjApplyIso (deg h)
        (𝟙_ (FGModuleCat.{0} k)))).trans (Module.finrank_self k)
    rw [if_pos rfl, e1, Nat.cast_one]
  · have e0 : Module.finrank k (Groupoid.simple k (deg h) (deg h')) = 0 := by
      convert finrank_of_isZero (GradedObject.isInitialSingleObjApply (deg h)
        (𝟙_ (FGModuleCat.{0} k)) (deg h') fun e => hh (deg_injective e).symm).isZero
    rw [if_neg hh, e0, Nat.cast_zero]

variable (k) in
/-- The classes of the simple objects, extended additively: `ℤH → K₀(Vec_H)`,
`Σ n_h h ↦ Σ n_h [δ_h]`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def clsOfCoeff : MonoidAlgebra ℤ H →+ GrothendieckRing (VecH k H) where
  toFun x := ∑ h, x.coeff h • GrothendieckRing.cls (Groupoid.simple k (deg h) : VecH k H)
  map_zero' := by
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, zsmul_eq_mul,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => add_smul _ _ _

/-- `clsOfCoeff h = [δ_h]`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem clsOfCoeff_single (h : H) : clsOfCoeff k (MonoidAlgebra.single h 1) =
    GrothendieckRing.cls (Groupoid.simple k (deg h) : VecH k H) := by
  change ∑ h', _ = _
  rw [Finset.sum_eq_single h (fun h' _ hh' => by
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hh'.symm]
      exact zero_smul ℤ _)
    (fun hh => absurd (Finset.mem_univ h) hh), MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  exact one_smul ℤ _

/-- `gdimK0 ∘ clsOfCoeff` is the identity of `ℤH`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem gdimK0_clsOfCoeff (x : MonoidAlgebra ℤ H) : gdimK0 (clsOfCoeff k x) = x := by
  change gdimK0 (∑ h, _) = _
  rw [map_sum]
  simp only [map_zsmul, gdimK0_cls, gdim_simple]
  ext h
  simp only [MonoidAlgebra.smul_single, Int.zsmul_eq_mul, mul_one, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single, Finsupp.univ_sum_single]

open Groupoid in
omit [Fintype H] in
/-- The map `δ_a → X` of a nonzero vector `v ∈ X_a` is nonzero.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem singleDesc_vecHom_ne_zero {X : VecH k H} {a : Arrows (SingleObj H)} {v : X a}
    (hv : v ≠ 0) : singleDesc (vecHom v) ≠ (0 : simple k a ⟶ X) := fun h0 => hv (by
  have h1 : (GradedObject.singleObjApplyIso a (𝟙_ (FGModuleCat.{0} k))).hom ≫ vecHom v =
      (GradedObject.singleObjApplyIso a (𝟙_ (FGModuleCat.{0} k))).hom ≫ 0 := by
    rw [← singleDesc_self, comp_zero]
    exact congrFun h0 a
  have h2 : (1 : k) • v = 0 := congrArg (fun g => g.hom.hom (1 : k)) ((cancel_epi _).1 h1)
  rwa [one_smul] at h2)

open Groupoid in
/-- Every class in `K₀(Vec_H)` is the combination of simple classes given by the graded
dimension: by induction on the total dimension, splitting off a simple `δ_h ↪ X`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem cls_eq_clsOfCoeff_gdim (n : ℕ) :
    ∀ X : VecH k H, ∑ h, Module.finrank k (X (deg h)) = n →
      GrothendieckRing.cls X = clsOfCoeff k (gdim X) := by
  induction n with
  | zero =>
    intro X hX
    have h0 : ∀ h, Module.finrank k (X (deg h)) = 0 := fun h =>
      (Finset.sum_eq_zero_iff.1 hX) h (Finset.mem_univ h)
    have hZ : IsZero X := (IsZero.iff_id_eq_zero X).2 (GradedObject.hom_ext _ _ fun a =>
      (isZero_of_finrank_eq_zero (h0 a.2.2)).eq_of_src _ _)
    have hg : gdim X = 0 := by
      ext h
      rw [coeff_gdim, h0 h]
      rfl
    rw [cls_of_isZero hZ, hg, map_zero]
  | succ n ih =>
    intro X hX
    obtain ⟨h, hh⟩ : ∃ h, 0 < Module.finrank k (X (deg h)) := by
      by_contra! hc
      rw [Finset.sum_eq_zero fun h _ => Nat.le_zero.1 (hc h)] at hX
      exact absurd hX (Nat.succ_ne_zero n).symm
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hh
    let f : simple k (deg h) ⟶ X := singleDesc (vecHom v)
    have hf : f ≠ 0 := singleDesc_vecHom_ne_zero hv
    have := mono_of_nonzero_from_simple hf
    have hS : (ShortComplex.cokernelSequence f).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f) ‹_› inferInstance
    have hd : ∀ h', Module.finrank k (X (deg h')) =
        Module.finrank k (simple k (deg h) (deg h') : FGModuleCat.{0} k)
        + Module.finrank k ((cokernel f : VecH k H) (deg h')) := fun h' =>
      finrank_apply_shortExact hS (deg h')
    have hδ : ∑ h', Module.finrank k (simple k (deg h) (deg h') : FGModuleCat.{0} k) = 1 := by
      have := congrArg (fun x : MonoidAlgebra ℤ H => ∑ h', x.coeff h')
        (gdim_simple (k := k) (H := H) h)
      simp only [coeff_gdim, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
      exact_mod_cast this
    have hc : ∑ h', Module.finrank k ((cokernel f : VecH k H) (deg h')) = n := by
      simp only [hd, Finset.sum_add_distrib, hδ] at hX
      omega
    change GrothendieckRing.cls (ShortComplex.cokernelSequence f).X₂ =
      clsOfCoeff k (gdim (ShortComplex.cokernelSequence f).X₂)
    rw [cls_shortExact hS, gdim_shortExact hS, map_add]
    change GrothendieckRing.cls (simple k (deg h) : VecH k H) +
        GrothendieckRing.cls (cokernel f : VecH k H) =
      clsOfCoeff k (gdim (simple k (deg h) : VecH k H)) +
        clsOfCoeff k (gdim (cokernel f : VecH k H))
    rw [ih _ hc, gdim_simple, clsOfCoeff_single]

/-- `clsOfCoeff ∘ gdimK0` is the identity of `K₀(Vec_H)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem clsOfCoeff_gdimK0 (z : GrothendieckRing (VecH k H)) : clsOfCoeff k (gdimK0 z) = z := by
  obtain ⟨a, rfl⟩ := RingQuot.mkRingHom_surjective (grothendieckRel (VecH k H)) z
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    obtain ⟨X, rfl⟩ := _root_.Quotient.exists_rep x
    change clsOfCoeff k (gdimK0 (GrothendieckRing.cls X)) = GrothendieckRing.cls X
    rw [gdimK0_cls, cls_eq_clsOfCoeff_gdim _ X rfl]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]

variable (k H) in
/-- `K₀(Vec_H) ≅ ℤH` as rings, by the graded dimension, for any field `k`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def gdimEquiv : GrothendieckRing (VecH k H) ≃+* MonoidAlgebra ℤ H :=
  RingEquiv.ofBijective gdimK0 ⟨fun z z' hz => by
    rw [← clsOfCoeff_gdimK0 z, hz, clsOfCoeff_gdimK0],
    fun x => ⟨clsOfCoeff k x, gdimK0_clsOfCoeff x⟩⟩

/-- The simple class `[δ_h] ∈ Π_{Vec_H}`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.1, unnumbered, p. 10.

Catalogue: qt-def-grothendieck-equivalence. -/
def simpleClassOf (h : H) : SimpleClass (VecH k H) :=
  ⟨⟦Groupoid.simple k (deg h)⟧, Simple.of_iso (Classical.choice (_root_.Quotient.mk_out
    (s := isIsomorphicSetoid (VecH k H)) (Groupoid.simple k (deg h))))⟩

open Groupoid in
/-- Every simple object of `Vec_H` is some `δ_h`: the map `h ↦ [δ_h]` onto `Π_{Vec_H}` is onto.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem simpleClassOf_surjective : Function.Surjective (simpleClassOf (k := k) (H := H)) := by
  rintro ⟨x, hx⟩
  have : Simple x.out := hx
  obtain ⟨a, ha⟩ : ∃ a, ¬ IsZero (x.out a) := by
    by_contra! h
    exact Simple.not_isZero x.out ((IsZero.iff_id_eq_zero _).2
      (GradedObject.hom_ext _ _ fun a => (h a).eq_of_src _ _))
  obtain ⟨v, hv⟩ : ∃ v : x.out a, v ≠ 0 := by
    by_contra! h
    exact ha ((IsZero.iff_id_eq_zero _).2 (by ext y; exact h y))
  have hφ := singleDesc_vecHom_ne_zero hv
  have := mono_of_nonzero_from_simple hφ
  have := isIso_of_mono_of_nonzero hφ
  refine ⟨a.2.2, Subtype.ext ?_⟩
  change ⟦simple k (deg a.2.2)⟧ = x
  rw [← _root_.Quotient.out_eq x]
  have i : Nonempty (simple k a ≅ x.out) := ⟨asIso (singleDesc (vecHom v))⟩
  exact _root_.Quotient.sound i

/-- The class of the chosen representative of `[δ_h]` is `[δ_h]`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem cls_simpleClassOf_out (h : H) :
    GrothendieckRing.cls (simpleClassOf (k := k) h).1.out =
      GrothendieckRing.cls (Groupoid.simple k (deg h) : VecH k H) :=
  congrArg (fun s : Skeleton (VecH k H) =>
      RingQuot.mkRingHom (grothendieckRel (VecH k H)) (MonoidAlgebra.of ℤ _ s))
    (congr_toSkeleton_of_iso (Classical.choice (_root_.Quotient.mk_out
      (s := isIsomorphicSetoid (VecH k H)) (Groupoid.simple k (deg h)))))

/-- The graded dimension sends the class of the simple `[δ_h]` to the group element `h`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem gdimEquiv_cls_simpleClassOf (h : H) :
    gdimEquiv k H (GrothendieckRing.cls (simpleClassOf (k := k) h).1.out) =
      MonoidAlgebra.single h 1 := by
  change gdimK0 _ = _
  rw [cls_simpleClassOf_out, gdimK0_cls, gdim_simple]

/-- Distinct simple classes of `Vec_H` have distinct classes in `K₀(Vec_H)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem cls_out_injective {i j : SimpleClass (VecH k H)}
    (hij : GrothendieckRing.cls i.1.out = GrothendieckRing.cls j.1.out) : i = j := by
  obtain ⟨g, rfl⟩ := simpleClassOf_surjective (k := k) i
  obtain ⟨h, rfl⟩ := simpleClassOf_surjective (k := k) j
  have := congrArg (gdimEquiv k H) hij
  rw [gdimEquiv_cls_simpleClassOf, gdimEquiv_cls_simpleClassOf] at this
  rw [(MonoidAlgebra.single_left_inj one_ne_zero).1 this]

/-- The simple classes of `Vec_H` are the `[δ_h]`, `h ∈ H`, each once.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem simpleClassOf_bijective : Function.Bijective (simpleClassOf (k := k) (H := H)) := by
  refine ⟨fun g h e => ?_, simpleClassOf_surjective⟩
  have := congrArg (fun i : SimpleClass (VecH k H) =>
    gdimEquiv k H (GrothendieckRing.cls i.1.out)) e
  simp only [gdimEquiv_cls_simpleClassOf] at this
  exact (MonoidAlgebra.single_left_inj one_ne_zero).1 this

/-- The rank of `Vec_H` (the number of simple objects up to isomorphism) is `|H|`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.3.1, p. 38.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem rank_vecH : SimpleClass.rank (VecH k H) = Fintype.card H := by
  rw [SimpleClass.rank, ← Nat.card_eq_of_bijective _ simpleClassOf_bijective,
    Nat.card_eq_fintype_card]

omit [Fintype H] in
/-- The dimension of a Hom space of `Vec_k`: `dim Hom(V, W) = dim V · dim W`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_hom (V W : FGModuleCat.{0} k) :
    Module.finrank k (V ⟶ W) = Module.finrank k V * Module.finrank k W :=
  ((InducedCategory.homLinearEquiv (F := fun X : FGModuleCat.{0} k => X.obj)).trans
    ModuleCat.homLinearEquiv).finrank_eq.trans (Module.finrank_linearMap k k V W)

/-- The degree-`h` component of the unit `𝟙 = δ_1` of `Vec_H` has dimension `1` at `h = 1` and
`0` elsewhere.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_tensorUnit_deg (h : H) :
    Module.finrank k ((𝟙_ (VecH k H)) (deg h)) = if h = 1 then 1 else 0 := by
  have := congrArg (fun x : MonoidAlgebra ℤ H => x.coeff h) (gdim_tensorUnit (k := k) (H := H))
  simp only [coeff_gdim, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at this
  rw [Finsupp.single_apply] at this
  by_cases h1 : h = 1
  · rw [if_pos h1.symm] at this
    rw [if_pos h1]
    exact_mod_cast this
  · rw [if_neg (Ne.symm h1)] at this
    rw [if_neg h1]
    exact_mod_cast this

/-- `End(𝟙) = k` in `Vec_H`: the endomorphisms of the unit form a one-dimensional space.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_end_tensorUnit :
    Module.finrank k (𝟙_ (VecH k H) ⟶ 𝟙_ (VecH k H)) = 1 := by
  let _ : Fintype (Groupoid.Arrows (SingleObj H)) := Fintype.ofFinite _
  change Module.finrank k (∀ a, (𝟙_ (VecH k H)) a ⟶ (𝟙_ (VecH k H)) a) = 1
  rw [Module.finrank_pi_fintype]
  let e : Groupoid.Arrows (SingleObj H) ≃ H :=
    { toFun := fun a => a.2.2
      invFun := deg
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv e.symm (fun h => Module.finrank k
    ((𝟙_ (VecH k H)) (deg h) ⟶ (𝟙_ (VecH k H)) (deg h))) _ (fun _ => rfl)]
  have ht : ∀ h : H, Module.finrank k ((𝟙_ (VecH k H)) (deg h) ⟶ (𝟙_ (VecH k H)) (deg h)) =
      if h = 1 then 1 else 0 := fun h => by
    rw [finrank_hom, finrank_tensorUnit_deg]
    split_ifs <;> rfl
  simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable (k H) in
/-- `Vec_H` over any field `k` is a fusion category: the library's multi-fusion structure of the
one-object groupoid of `H` (abelian, `k`-linear, rigid, semisimple with finitely many simples,
finite-dimensional Hom spaces), with `End(𝟙) = k`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem isFusionCategory_vecH : IsFusionCategory k (VecH k H) where
  toIsMultifusionCategory := inferInstance
  finrank_end_tensorUnit := finrank_end_tensorUnit

end VecH

section Equivalence

variable (H : Type) [Group H] [Fintype H]

/-- For a finite group `H` and any two fields `k`, `k'`, the fusion categories `Vec_H` over `k` and
`Vec_H` over `k'` are Grothendieck equivalent: `K₀(Vec_H ⊗ k) ≅ ℤH ≅ K₀(Vec_H ⊗ k')` is a ring
isomorphism carrying each simple class `[δ_h]` to the simple class `[δ_h]`, and back.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem isGrothendieckEquivalent_vecH (k k' : Type) [Field k] [Field k'] :
    IsGrothendieckEquivalent (VecH k H) (VecH k' H) := by
  refine ⟨(gdimEquiv k H).trans (gdimEquiv k' H).symm, fun i => ?_, fun j => ?_⟩
  · obtain ⟨h, rfl⟩ := simpleClassOf_surjective (k := k) i
    refine ⟨simpleClassOf h, ?_⟩
    rw [RingEquiv.trans_apply, gdimEquiv_cls_simpleClassOf, RingEquiv.symm_apply_eq,
      gdimEquiv_cls_simpleClassOf]
  · obtain ⟨h, rfl⟩ := simpleClassOf_surjective (k := k') j
    refine ⟨simpleClassOf h, ?_⟩
    rw [RingEquiv.symm_trans_apply, RingEquiv.symm_symm, gdimEquiv_cls_simpleClassOf,
      RingEquiv.symm_apply_eq, gdimEquiv_cls_simpleClassOf]

/-- The cyclic group `ℤ/3` of order three, written multiplicatively.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
abbrev Z3 : Type := Multiplicative (ZMod 3)

/-- The cyclic group `ℤ/2` of order two, written multiplicatively.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The example: `Vec_{ℤ/3}` over `ℚ` and `Vec_{ℤ/3}` over the field `𝔽₃ = ZMod 3` are
Grothendieck equivalent, both `K₀` being `ℤ[ℤ/3]` with the simple classes `[δ_0], [δ_1], [δ_2]`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem isGrothendieckEquivalent_vecZ3_rat_zmod3 :
    IsGrothendieckEquivalent (VecH ℚ Z3) (VecH (ZMod 3) Z3) :=
  isGrothendieckEquivalent_vecH Z3 ℚ (ZMod 3)

/-- Both categories of the example are fusion categories: `Vec_{ℤ/3}` over `ℚ` and over `𝔽₃`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories,
item 1, p. 3.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem isFusionCategory_vecZ3_rat_zmod3 :
    IsFusionCategory ℚ (VecH ℚ Z3) ∧ IsFusionCategory (ZMod 3) (VecH (ZMod 3) Z3) :=
  ⟨isFusionCategory_vecH ℚ Z3, isFusionCategory_vecH (ZMod 3) Z3⟩

/-- The isomorphism of the example is not the identity on a one-point set: both categories have
rank three, with the three simple classes `[δ_0], [δ_1], [δ_2]`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.3.1, p. 38.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem rank_vecZ3_rat_zmod3 :
    SimpleClass.rank (VecH ℚ Z3) = 3 ∧ SimpleClass.rank (VecH (ZMod 3) Z3) = 3 := by
  refine ⟨?_, ?_⟩ <;> rw [rank_vecH] <;> rfl

/-- The two categories of the example are not equivalent as linear categories: in `Vec_{ℤ/3}` over
`𝔽₃` the morphism `3 · id` of the unit is zero, in `Vec_{ℤ/3}` over `ℚ` it is not.
Only these two facts are proved here; the non-equivalence is not.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem three_smul_id_unit :
    (3 : ℕ) • 𝟙 (𝟙_ (VecH (ZMod 3) Z3)) = 0 ∧ (3 : ℕ) • 𝟙 (𝟙_ (VecH ℚ Z3)) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  · rw [← Nat.cast_smul_eq_nsmul ℚ] at h
    have h1 : 𝟙 (𝟙_ (VecH ℚ Z3)) = 0 := by
      rw [← inv_smul_smul₀ (three_ne_zero (α := ℚ)) (𝟙 (𝟙_ (VecH ℚ Z3)))]
      rw [show ((3 : ℕ) : ℚ) = 3 by norm_num] at h
      rw [h, smul_zero]
    have hz : IsZero (𝟙_ (VecH ℚ Z3)) := (IsZero.iff_id_eq_zero _).2 h1
    have := congrArg gdimK0 (cls_of_isZero hz)
    rw [gdimK0_cls, gdim_tensorUnit, map_zero] at this
    exact one_ne_zero this

variable {H} in
/-- Grothendieck equivalence of `Vec_H` and `Vec_{H'}` forces `|H| ≤ |H'|`: the based isomorphism
sends distinct simple classes to distinct simple classes.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem card_le_of_isGrothendieckEquivalent {H' : Type} [Group H'] [Fintype H'] (k k' : Type)
    [Field k] [Field k'] (he : IsGrothendieckEquivalent (VecH k H) (VecH k' H')) :
    Fintype.card H ≤ Fintype.card H' := by
  obtain ⟨e, h1, -⟩ := he
  choose f hf using h1
  have hinj : Function.Injective f := fun i i' hii' => cls_out_injective (k := k) (H := H)
    (e.injective ((hf i).trans ((congrArg (fun j : SimpleClass (VecH k' H') =>
      GrothendieckRing.cls j.1.out) hii').trans (hf i').symm)))
  have : Finite (SimpleClass (VecH k' H')) :=
    Finite.of_surjective _ (simpleClassOf_surjective (k := k') (H := H'))
  rw [← rank_vecH (k := k), ← rank_vecH (k := k')]
  exact Nat.card_le_card_of_injective f hinj

/-- The near miss: `Vec_{ℤ/3}` and `Vec_{ℤ/2}` over `ℚ`, both fusion categories, are not
Grothendieck equivalent (three simple classes cannot go bijectively onto two).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem not_isGrothendieckEquivalent_vecZ3_vecZ2 :
    ¬ IsGrothendieckEquivalent (VecH ℚ Z3) (VecH ℚ Z2) := fun he =>
  absurd (card_le_of_isGrothendieckEquivalent ℚ ℚ he) (by decide)

/-- The sign twist `g ↦ χ(g) g` of `ℤ[ℤ/2]`, `χ` the sign character: `1 ↦ 1`, `s ↦ -s` for the
generator `s`, as a monoid map `ℤ/2 → ℤ[ℤ/2]`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def signTwist : Z2 →* MonoidAlgebra ℤ Z2 where
  toFun g := if g = 1 then 1 else -MonoidAlgebra.single g 1
  map_one' := if_pos rfl
  map_mul' g h := by
    by_cases hg : g = 1
    · subst hg
      simp only [one_mul, if_true]
    · by_cases hh : h = 1
      · subst hh
        simp only [mul_one, if_true, hg, if_false]
      · have hgh : g * h = 1 := by
          revert g h
          decide
        rw [if_pos hgh, if_neg hg, if_neg hh, neg_mul_neg, MonoidAlgebra.single_mul_single, hgh,
          mul_one, MonoidAlgebra.one_def]

/-- The sign twist, extended to an algebra endomorphism of `ℤ[ℤ/2]`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def signTwistAlg : MonoidAlgebra ℤ Z2 →ₐ[ℤ] MonoidAlgebra ℤ Z2 :=
  MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ Z2) Z2 signTwist

/-- The sign twist on a group element: `1 ↦ 1`, `s ↦ -s`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem signTwistAlg_single (g : Z2) :
    signTwistAlg (MonoidAlgebra.single g 1) = if g = 1 then 1 else -MonoidAlgebra.single g 1 := by
  rw [signTwistAlg, MonoidAlgebra.lift_single, one_smul]
  rfl

/-- The sign twist is an involution.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem signTwistAlg_comp : signTwistAlg.comp signTwistAlg = AlgHom.id ℤ _ := by
  refine AlgHom.ext fun x => ?_
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [AlgHom.comp_apply, AlgHom.id_apply, MonoidAlgebra.of_apply, signTwistAlg_single]
    by_cases hg : g = 1
    · rw [if_pos hg, map_one, hg, MonoidAlgebra.one_def]
    · rw [if_neg hg, map_neg, signTwistAlg_single, if_neg hg, neg_neg]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, ha]

/-- The sign twist as a ring automorphism of `ℤ[ℤ/2]`; it does not carry the basis `{1, s}` into
itself (`s ↦ -s`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def signTwistEquiv : MonoidAlgebra ℤ Z2 ≃+* MonoidAlgebra ℤ Z2 :=
  (AlgEquiv.ofAlgHom signTwistAlg signTwistAlg signTwistAlg_comp signTwistAlg_comp).toRingEquiv

/-- The augmentation `ℤ[ℤ/2] → ℤ`, `Σ n_g g ↦ Σ n_g`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def augmentation : MonoidAlgebra ℤ Z2 →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ Z2 1

/-- The augmentation of a group element is `1`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem augmentation_single (g : Z2) : augmentation (MonoidAlgebra.single g 1) = 1 := by
  rw [augmentation, MonoidAlgebra.lift_single, one_smul]
  rfl

/-- The based clauses of the definition bite on fusion categories. `Vec_{ℤ/2}` over `ℚ` and over
`𝔽₃` are Grothendieck equivalent, and there is also a ring isomorphism
`K₀(Vec_{ℤ/2} ⊗ ℚ) ≅ K₀(Vec_{ℤ/2} ⊗ 𝔽₃)` (through the sign twist `s ↦ -s` of `ℤ[ℤ/2]`) that does
not carry the simple class `[δ_s]` to any simple class. It witnesses a bare ring isomorphism but
not a Grothendieck equivalence. Not shown: two fusion categories with isomorphic `K₀` that are not
Grothendieck equivalent.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem exists_ringEquiv_not_based :
    IsGrothendieckEquivalent (VecH ℚ Z2) (VecH (ZMod 3) Z2) ∧
      ∃ e : GrothendieckRing (VecH ℚ Z2) ≃+* GrothendieckRing (VecH (ZMod 3) Z2),
        ¬ ∀ i : SimpleClass (VecH ℚ Z2), ∃ j : SimpleClass (VecH (ZMod 3) Z2),
          e (GrothendieckRing.cls i.1.out) = GrothendieckRing.cls j.1.out := by
  refine ⟨isGrothendieckEquivalent_vecH Z2 ℚ (ZMod 3),
    ((gdimEquiv ℚ Z2).trans signTwistEquiv).trans (gdimEquiv (ZMod 3) Z2).symm, fun h => ?_⟩
  obtain ⟨j, hj⟩ := h (simpleClassOf (Multiplicative.ofAdd 1))
  obtain ⟨g, rfl⟩ := simpleClassOf_surjective (k := ZMod 3) j
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, gdimEquiv_cls_simpleClassOf,
    RingEquiv.trans_apply, gdimEquiv_cls_simpleClassOf] at hj
  change signTwistAlg _ = _ at hj
  rw [signTwistAlg_single, if_neg (by decide)] at hj
  have := congrArg augmentation hj
  rw [map_neg, augmentation_single, augmentation_single] at this
  exact absurd this (by decide)

end Equivalence

end CategoryTheory.GrothendieckEquivalenceTwoFields
