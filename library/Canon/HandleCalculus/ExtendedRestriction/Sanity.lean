import Canon.HandleCalculus.ExtendedRestriction
import Canon.AlgebraicTopology.TQFT.Extended.OnceExtended.Sanity
import Canon.Bordism.BallsRemoved
import Canon.Bordism.TQFT.Sanity
import Canon.Bordism.TwoCylinder
import Canon.Lemmas.Bicategory.RankOneTwoVect
import Canon.Lemmas.Bicategory.ThinSymmetricBundle
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.ConstantTheory.Theory
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Cells
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.EndSwap
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Euler
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.EulerRestriction
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Induced.Theory
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Unique
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Algebra.Order.PUnit
import Mathlib.Analysis.Complex.Cardinality
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.ScalarExtension

/-!
# Tests of restrictions of once-extended theories

Each closed 3-manifold is a 1-cell and its cylinder a 2-cell; a bordism with a point is not the
empty 2-cell; every bordism is a 2-cell, and a 2-cell is one bordism.  The Euler characteristic
theories with `ℓ = 0`, which are not trivial, are once-extendable to the Morita bicategory.
The trivial theory is the restriction of the constant homomorphism to the Morita
bicategory, the colouring theory with two colours is not; its values on 1-cells are those of the
`OnceExtendedTFT` of the same homomorphism.  No theory is the restriction of one with
values in the thin bicategory with one object, whose endomorphisms of the unit are a point.
Restrictions are unique up to isomorphism, so the Euler characteristic theory is not the
restriction of the constant homomorphism; every once-extended theory has a restriction, which is
once-extendable and unique up to isomorphism.
The interchange read by `Φ` does not depend on the comparison of the unitors.  The trivial theory
is once-extendable to the linear categories with the completed tensor product.
-/

namespace HandleCalculus.ExtendedRestrictionSanity

open BordismB

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Functor.LaxMonoidal Morita Morita.Alg2
open scoped Manifold ContDiff

noncomputable section

universe u w v x x'

/-- Example: the cylinder over a 3-manifold is the cylinder over its 1-cell. -/
theorem isCellOfBordism_cylinder (M : ClosedOrientedManifold 3)
    {f : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    (e : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (he : M.orientation.Preserves f.orientation e) :
    IsCellOfBordism (cylinder M) (TwoBordism.cylinder f) e e := by
  refine ⟨(cylinderDiffeomorph M).trans ((Diffeomorph.refl (𝓡∂ 1) _ ∞).prodCongr e), ?_,
    fun _ => rfl, fun _ => rfl⟩
  exact (preserves_cylinderDiffeomorph M).diffeomorph_trans
    (Manifold.Orientation.Preserves.prodMap
      (fun x => Manifold.Orientation.preservesAt_id _ x) he mdifferentiable_id
      (e.mdifferentiable (by simp)))

/-- Non-example: a bordism with a point is not a 2-cell without points. -/
theorem not_isCellOfBordism_of_isEmpty {M N : ClosedOrientedManifold 3} (W : BordismB M N)
    [Nonempty W.carrier]
    {f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    (V : TwoBordism f g) [IsEmpty V.carrier] (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier) : ¬ IsCellOfBordism W V eM eN :=
  fun ⟨ψ, _⟩ => IsEmpty.false (ψ (Classical.arbitrary W.carrier))

/-- On a cylinder the two identifications take each point to one component: exchanging two
components at one end only gives no 2-cell. -/
theorem mk_eq_of_isCellOfBordism_cylinder (M : ClosedOrientedManifold 3)
    (f : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    (eM eN : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier)
    (h : IsCellOfBordism (cylinder M) (TwoBordism.cylinder f) eM eN) (x : M.carrier) :
    ConnectedComponents.mk (eM x) = ConnectedComponents.mk (eN x) := by
  obtain ⟨ψ, -, h₀, h₁⟩ := h
  have hc : Continuous fun s : Set.Icc (0 : ℝ) 1 =>
      ConnectedComponents.mk (ψ ((cylinderDiffeomorph M).symm (s, x))).2 :=
    ConnectedComponents.continuous_coe.comp (continuous_snd.comp (ψ.continuous.comp
      ((cylinderDiffeomorph M).symm.continuous.comp (continuous_id.prodMk continuous_const))))
  have e := PreconnectedSpace.constant inferInstance hc
    (x := (cylinderInCollar M.carrier (Manifold.halfLineMk 0, x)).1)
    (y := (cylinderOutCollar M.carrier (Manifold.halfLineMk 0, x)).1)
  have e₀ := congrArg Prod.snd (h₀ x)
  have e₁ := congrArg Prod.snd (h₁ x)
  exact (congrArg ConnectedComponents.mk e₀).symm.trans
    (e.trans (congrArg ConnectedComponents.mk e₁))

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

variable (k : Type u) [Field k]

/-- Example: the trivial theory is the restriction of the constant homomorphism. -/
theorem isRestrictionOf_trivial :
    IsRestrictionOf (TQFTSanity.trivial 3 (ModuleCat.{u} k)) (C := symMonBicat.{u} k)
      (constHom k (BordismBicat 2)) (unitValues k) := by
  refine ⟨fun M f e _ => (OnceExtendedSanity.constValuesIso (k := k) 2).app f, ?_, ?_, ?_⟩
  · intro M N f g eM eN hM hN W V _
    exact (OnceExtendedSanity.constValuesIso (k := k) 2).hom.naturality (TwoBordism.Class.mk V)
  · intro e he
    exact OnceExtendedSanity.constValuesIso_isMonoidal.unit
  · intro M N f g eM eN hM hN e he _ _
    exact OnceExtendedSanity.constValuesIso_isMonoidal.tensor f g

/-- Example: the trivial theory is once-extendable to the Morita bicategory. -/
theorem isOnceExtendable_trivial :
    IsOnceExtendable (TQFTSanity.trivial 3 (ModuleCat.{u} k)) (symMonBicat.{u} k) := by
  have := endValues_isEquivalence k
  have : (unitValues k).Faithful := inferInstanceAs (endValues k).Faithful
  exact ⟨unitValues k, inferInstance, inferInstanceAs (endValues k).Full, this,
    .inl ⟨fun V => Functor.EssSurj.mem_essImage (F := endValues k) V⟩,
    fun f g => by
      rw [endSwap_eq _ (unitValues k) _ (unitorsIso k)]
      exact endValues_map_endSwap k f g,
    constHom k (BordismBicat 2), isRestrictionOf_trivial k⟩

/-- A theory restricting the constant homomorphism has one-dimensional values. -/
theorem nonempty_iso_of_isRestrictionOf_constHom (Z : TQFT 3 (ModuleCat.{u} k))
    (h : IsRestrictionOf Z (C := symMonBicat.{u} k)
      (constHom k (BordismBicat 2)) (unitValues k))
    (M : ClosedOrientedManifold 3) : Nonempty (Z.obj M ≅ 𝟙_ (ModuleCat.{u} k)) :=
  have ⟨α, _⟩ := h
  ⟨(α M _ _ (preserves_closedCellDiffeomorph M)).symm ≪≫
    (OnceExtendedSanity.constValuesIso (k := k) 2).app (closedCell M)⟩

/-- The link with `OnceExtendedTFT`: for one homomorphism, the values of the theory on the
1-cells are those of the restricted theory on the manifolds. -/
theorem nonempty_iso_onceExtendedTFT {C : SymMonBicat}
    {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k} [Φ.Monoidal]
    {Z' : OnceExtendedSanity.Closed 2 ⥤ ModuleCat.{u} k} [Z'.Monoidal]
    (T : OnceExtendedTFT Φ Z') (Z : TQFT 3 (ModuleCat.{u} k))
    (h : IsRestrictionOf Z T.toHomomorphism Φ) (M : ClosedOrientedManifold 3)
    (f : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    (e : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (he : M.orientation.Preserves f.orientation e) :
    Nonempty (Z.obj M ≅ Z'.obj f) :=
  have ⟨α, _⟩ := h
  ⟨(α M f e he).symm ≪≫ T.restrictionIso.app f⟩

/-- Non-example: the colouring theory with two colours is not the restriction of the constant
homomorphism, since its value on the sphere has dimension two. -/
theorem not_isRestrictionOf_colouring :
    ¬ IsRestrictionOf (colouringTQFT ℚ (Fin 2) 3) (C := symMonBicat.{0} ℚ)
      (constHom ℚ (BordismBicat 2)) (unitValues ℚ) := by
  intro h
  obtain ⟨i⟩ := nonempty_iso_of_isRestrictionOf_constHom ℚ _ h (ClosedOrientedManifold.sphere 3)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (ClosedOrientedManifold.sphere 3).carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  have := i.toLinearEquiv.finrank_eq
  classical
  let e : LocallyConstant (ClosedOrientedManifold.sphere 3).carrier (Fin 2) ≃ Fin 2 :=
    { toFun := fun c => c (Classical.arbitrary _)
      invFun := fun a => LocallyConstant.const _ a
      left_inv := fun c => LocallyConstant.ext fun x => c.apply_eq_of_preconnectedSpace _ x
      right_inv := fun _ => rfl }
  let _ := Fintype.ofEquiv _ e.symm
  change Module.finrank ℚ (LocallyConstant (ClosedOrientedManifold.sphere 3).carrier (Fin 2) → ℚ) =
    Module.finrank ℚ ℚ at this
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr e, Module.finrank_self] at this
  simp at this

/-- Non-example: no theory is once-extendable to the bicategory with one 1-cell and one 2-cell,
whose endomorphisms of the unit are not vector spaces. -/
theorem not_isOnceExtendable_thin (Z : TQFT 3 (ModuleCat.{0} ℚ)) :
    ¬ IsOnceExtendable Z (ThinModel.symMonBicat PUnit.{1}) := by
  rintro ⟨Φ, _, hfull, -⟩
  let u : EndMonoidal (ThinModel.symMonBicat PUnit.{1}).monoidal.tensorUnit.unit :=
    𝟙_ (EndMonoidal (ThinModel.symMonBicat PUnit.{1}).monoidal.tensorUnit.unit)
  obtain ⟨a, ha⟩ := Φ.map_surjective (0 : Φ.obj u ⟶ Φ.obj u)
  have : Subsingleton (u ⟶ u) := LocallyDiscrete.subsingleton2Hom _ _
  rw [Subsingleton.elim a (𝟙 u), Φ.map_id] at ha
  let i : 𝟙_ (ModuleCat.{0} ℚ) ≅ Φ.obj u := Functor.Monoidal.εIso Φ
  have h : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
    rw [← i.hom_inv_id, ← Category.id_comp i.inv, ha, Limits.zero_comp, Limits.comp_zero]
  exact one_ne_zero (α := ℚ) (congrArg (fun f => f.hom (1 : ℚ)) h)

/-- Non-example: a target over a smaller field.  No theory over `ℂ` is once-extendable to the
Morita bicategory of `ℚ`, the endomorphisms of whose unit are the rational vector spaces. -/
theorem not_isOnceExtendable_subfield (Z : TQFT 3 (ModuleCat.{0} ℂ)) :
    ¬ IsOnceExtendable Z (symMonBicat.{0} ℚ) := by
  rintro ⟨Φ, _, hfull, -⟩
  have := endValues_isEquivalence ℚ
  have : (unitValues ℚ).Faithful := inferInstanceAs (endValues ℚ).Faithful
  have : (endValues ℚ).Full := inferInstance
  let g : ℂ → ℚ := fun s =>
    ((ε (unitValues ℚ) ≫ (unitValues ℚ).map (Φ.preimage
        (Functor.OplaxMonoidal.η Φ ≫ (s • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) ≫ ε Φ)) ≫
      Functor.OplaxMonoidal.η (unitValues ℚ)).hom : ℚ →ₗ[ℚ] ℚ) 1
  have hg : Function.Injective g := fun s t h => by
    have h₁ := ModuleCat.hom_ext (LinearMap.ext_ring h)
    rw [cancel_epi, cancel_mono] at h₁
    have h₂ := congrArg Φ.map ((unitValues ℚ).map_injective h₁)
    rw [Φ.map_preimage, Φ.map_preimage, cancel_epi, cancel_mono] at h₂
    simpa using congrArg (fun m => m.hom (1 : ℂ)) h₂
  exact not_countable_complex (Set.countable_univ_iff.2 hg.countable)

/-- Non-example: a target over a ring with zero divisors.  No theory over `ℚ` is once-extendable to
the Morita bicategory of `ℚ × ℚ`: the first projection reads the endomorphisms of its unit as
vector spaces, but not faithfully. -/
theorem not_isOnceExtendable_prod (Z : TQFT 3 (ModuleCat.{0} ℚ)) :
    ¬ IsOnceExtendable Z (symMonBicat.{0} (ℚ × ℚ)) := by
  rintro ⟨Φ, _, hfull, hfaithful, -⟩
  have := endValues_isEquivalence (ℚ × ℚ)
  have : (unitValues (ℚ × ℚ)).Full := inferInstanceAs (endValues (ℚ × ℚ)).Full
  have : (unitValues (ℚ × ℚ)).Faithful := inferInstanceAs (endValues (ℚ × ℚ)).Faithful
  have h := ScalarExtension.eq_zero_or_eq_zero_of_fullyFaithful (unitValues (ℚ × ℚ)) Φ
    (a := (1, 0)) (b := (0, 1)) (by simp)
  simp at h

/-- The bicategory of 2-vector spaces of rank at most one over the field with two elements,
bundled. -/
abbrev rankOne : SymMonBicat.{0, 0, 0} :=
  @SymMonBicat.mk RankOneTwoVect.Obj RankOneTwoVect.bicategory RankOneTwoVect.monoidal
    RankOneTwoVect.symmetric.toSyllepticMonoidalBicategory RankOneTwoVect.symmetric.symmetric

/-- Non-example: endomorphisms of the unit which are only some of the vector spaces.  No theory
is once-extendable to the 2-vector spaces of rank at most one: there the endomorphisms of the
unit are the spaces of dimension at most one, and no one of them is the plane. -/
theorem not_isOnceExtendable_rankOne (Z : TQFT 3 (ModuleCat.{0} (ZMod 2))) :
    ¬ IsOnceExtendable Z rankOne := by
  rintro ⟨Φ, _, hfull, -, hess, -⟩
  obtain ⟨f, ⟨i⟩⟩ : Φ.essImage (ModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)) :=
    hess.elim (fun h => h.mem_essImage _) fun h => (h _).2 inferInstance
  let g : Fin 4 → Bool := fun c =>
    (Φ.preimage (i.hom ≫ ModuleCat.ofHom
      (![0, LinearMap.id, LinearMap.single _ _ 0 ∘ₗ LinearMap.proj 0,
        LinearMap.single _ _ 1 ∘ₗ LinearMap.proj 1] c) ≫ i.inv)).val
  have hg : Function.Injective g := fun c d h => by
    have h₁ := congrArg Φ.map (RankOneTwoVect.Cell.ext h)
    rw [Φ.map_preimage, Φ.map_preimage, cancel_epi, cancel_mono] at h₁
    have h₂ := fun v => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₁) v
    have e₀ := congrFun (h₂ ![1, 1]) 0
    have e₁ := congrFun (h₂ ![1, 1]) 1
    clear h h₁ h₂ g
    revert e₀ e₁
    fin_cases c <;> fin_cases d <;> simp [Pi.single_apply] <;> decide
  exact absurd (Fintype.card_le_of_injective g hg) (by decide)

/-- Every bordism is a 2-cell between any 1-cells identified with its ends. -/
theorem exists_cell {M N : ClosedOrientedManifold 3}
    {f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    (W : BordismB M N)
    (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier)
    (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN) :
    ∃ V : TwoBordism f g, IsCellOfBordism W V eM eN :=
  exists_isCellOfBordism W eM eN hM hN

/-- A 2-cell is at most one class of bordisms, orientation included. -/
theorem cell_unique : ∀ (M N : ClosedOrientedManifold 3)
    (f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier)
    (W W' : BordismB M N) (V : TwoBordism f g),
    IsCellOfBordism W V eM eN → IsCellOfBordism W' V eM eN →
      (Hom.mk W : M ⟶ N) = Hom.mk W' :=
  fun _ _ _ _ _ _ _ _ _ h h' => hom_mk_eq_of_isCellOfBordism h h'

/-- The tensor clause applies to every pair: a disjoint union is always the composite of its
1-cells, compatibly with given identifications of the summands. -/
theorem exists_diffeomorph_sum {M N : ClosedOrientedManifold 3}
    {f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier)
    (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN) :
    ∃ e : (M.sum N).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier,
      (M.sum N).orientation.Preserves (glue f g).orientation e ∧
        (∀ p, e (Sum.inl p) = glueL f g (eM p)) ∧ ∀ q, e (Sum.inr q) = glueR f g (eN q) :=
  exists_diffeomorph_glue eM eN hM hN

/-- Two restrictions of one homomorphism, read through one functor, are isomorphic. -/
theorem nonempty_iso_of_restrictions {C : SymMonBicat} {Z Z' : TQFT 3 (ModuleCat.{u} k)}
    {E : SymmetricMonoidalHomomorphism (BordismBicat 2) C}
    {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k} [Φ.Monoidal]
    (h : IsRestrictionOf Z E Φ) (h' : IsRestrictionOf Z' E Φ) : Nonempty (Z ≅ Z') :=
  nonempty_iso_of_isRestrictionOf h h'

/-- No homomorphism restricts both to the trivial theory and to the Euler characteristic theory
with parameters `1`, `0`, whose values on closed 3-manifolds are the same lines: the values on
bordisms are compared. -/
theorem not_isRestrictionOf_both : ∀ (C : SymMonBicat.{0, 0, 0})
    (E : SymmetricMonoidalHomomorphism (BordismBicat 2) C)
    (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{0} ℂ) [Φ.Monoidal],
    ¬ (IsRestrictionOf (eulerTQFT 3 1 0) E Φ ∧
      IsRestrictionOf (TQFT.ofBraided ((Functor.const (ClosedOrientedManifold 3)).obj
        (𝟙_ (ModuleCat.{0} ℂ))) (Functor.constUnitBraided (ClosedOrientedManifold 3))) E Φ) :=
  fun _ _ _ _ h => not_nonempty_iso_eulerTQFT_trivial (nonempty_iso_of_isRestrictionOf h.1 h.2)

/-- Non-example: the Euler characteristic theory with parameters `1`, `0` is not the restriction
of the constant homomorphism. -/
theorem not_isRestrictionOf_euler :
    ¬ IsRestrictionOf (eulerTQFT 3 1 0) (C := symMonBicat.{0} ℂ)
      (constHom ℂ (BordismBicat 2)) (unitValues ℂ) := fun h =>
  not_nonempty_iso_eulerTQFT_trivial
    (nonempty_iso_of_isRestrictionOf h (isRestrictionOf_trivial ℂ))

/-- Example, not the trivial theory: the Euler characteristic theory with parameters `1`, `0` is
once-extendable to the Morita bicategory, being the restriction of another homomorphism than the
constant one (`not_isRestrictionOf_euler`). -/
theorem isOnceExtendable_euler : IsOnceExtendable (eulerTQFT 3 1 0) (symMonBicat.{0} ℂ) :=
  HandleCalculus.isOnceExtendable_eulerTQFT 1

/-- Example: the Euler characteristic theories are the restrictions of their homomorphisms. -/
theorem isRestrictionOf_euler (κ : ℂ) :
    IsRestrictionOf (eulerTQFT 3 κ 0) (C := symMonBicat.{0} ℂ) (eulerHom 2 κ) (unitValues ℂ) :=
  HandleCalculus.isRestrictionOf_eulerTQFT κ

/-- The setting of the source: the endomorphisms of the unit of the Morita bicategory are the
vector spaces, read by an equivalence; through it the constant homomorphism restricts to the
trivial theory and to no theory not isomorphic to it. -/
theorem nonempty_iso_trivial_of_isRestrictionOf (Z : TQFT 3 (ModuleCat.{u} k)) :
    (unitValues k).IsEquivalence ∧
      (IsRestrictionOf Z (C := symMonBicat.{u} k) (constHom k (BordismBicat 2)) (unitValues k) →
        Nonempty (Z ≅ TQFTSanity.trivial 3 (ModuleCat.{u} k))) :=
  ⟨endValues_isEquivalence k,
    fun h => nonempty_iso_of_isRestrictionOf h (isRestrictionOf_trivial k)⟩

/-- The same for the Euler characteristic homomorphisms, which are not constant: read by the
equivalence, each has its theory as restriction, unique up to isomorphism. -/
theorem isRestrictionOf_euler_unique (κ : ℂ) (Z : TQFT 3 (ModuleCat.{0} ℂ)) :
    (unitValues ℂ).IsEquivalence ∧
      IsRestrictionOf (eulerTQFT 3 κ 0) (C := symMonBicat.{0} ℂ) (eulerHom 2 κ) (unitValues ℂ) ∧
      (IsRestrictionOf Z (C := symMonBicat.{0} ℂ) (eulerHom 2 κ) (unitValues ℂ) →
        Nonempty (Z ≅ eulerTQFT 3 κ 0)) :=
  ⟨endValues_isEquivalence ℂ, isRestrictionOf_euler κ,
    fun h => nonempty_iso_of_isRestrictionOf h (isRestrictionOf_euler κ)⟩

/-- The choice of `θ` is harmless: the interchange read by a faithful `Φ` is the symmetry for one
comparison of the unitors of the unit exactly when it is for the canonical one. -/
theorem map_endSwap_iff {k : Type x} [Field k] {C : SymMonBicat.{w, v, x'}}
    (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k) [Φ.Monoidal] [Φ.Faithful]
    (θ : C.monoidal.tensorUnit.lApp C.monoidal.tensorUnit.unit ≅
        C.monoidal.tensorUnit.rApp C.monoidal.tensorUnit.unit)
    (f g : EndMonoidal C.monoidal.tensorUnit.unit) :
    μ Φ f g ≫ Φ.map (C.monoidal.tensorUnit.endSwap θ f g).hom =
        (β_ (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f ↔
      μ Φ f g ≫
          Φ.map (C.monoidal.tensorUnit.endSwap C.monoidal.twoUnitors.unitorsIso f g).hom =
        (β_ (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f := by
  rw [endSwap_eq C.monoidal.tensorUnit Φ θ C.monoidal.twoUnitors.unitorsIso f g]

/-- The choice of the comparison of the unitors is harmless for being once-extendable: any
comparison may be used in place of the canonical one. -/
theorem isOnceExtendable_iff_any_comparison {k : Type x} [Field k]
    {C : SymMonBicat.{w, v, x'}} (Z : TQFT 3 (ModuleCat.{x} k))
    (θ : C.monoidal.tensorUnit.lApp C.monoidal.tensorUnit.unit ≅
        C.monoidal.tensorUnit.rApp C.monoidal.tensorUnit.unit) :
    IsOnceExtendable Z C ↔
      ∃ (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k) (_ : Φ.Monoidal),
        Φ.Full ∧ Φ.Faithful ∧ (Φ.EssSurj ∨ ∀ V : ModuleCat.{x} k, Φ.essImage V ↔ Module.Finite k V) ∧
        (∀ f g : EndMonoidal C.monoidal.tensorUnit.unit,
          μ Φ f g ≫ Φ.map (C.monoidal.tensorUnit.endSwap θ f g).hom =
            (β_ (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f) ∧
        ∃ E : SymmetricMonoidalHomomorphism (BordismBicat 2) C, IsRestrictionOf Z E Φ :=
  ⟨fun ⟨Φ, hm, hfull, hff, hess, hs, hE⟩ => have := hff
      ⟨Φ, hm, hfull, hff, hess, fun f g => (map_endSwap_iff Φ θ f g).2 (hs f g), hE⟩,
    fun ⟨Φ, hm, hfull, hff, hess, hs, hE⟩ => have := hff
      ⟨Φ, hm, hfull, hff, hess, fun f g => (map_endSwap_iff Φ θ f g).1 (hs f g), hE⟩⟩

/-- The notion of the source: the restriction of a once-extended theory is once-extendable. -/
theorem isOnceExtendable_of_onceExtendedTFT {C : SymMonBicat}
    {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k} [Φ.Monoidal]
    {Z' : OnceExtendedSanity.Closed 2 ⥤ ModuleCat.{u} k} [Z'.Monoidal]
    (T : OnceExtendedTFT Φ Z') {Z : TQFT 3 (ModuleCat.{u} k)}
    (h : IsRestrictionOf Z T.toHomomorphism Φ) : IsOnceExtendable Z C :=
  have := T.isEquivalence
  ⟨Φ, inferInstance, inferInstance, inferInstance,
    .inl inferInstance,
    fun f g => T.map_endSwap.elim fun θ hθ => (map_endSwap_iff Φ θ f g).1 (hθ f g),
    T.toHomomorphism, h⟩

/-- Every once-extended theory restricts to a theory on the bordism category, and, the
restrictions being unique up to isomorphism, to one theory. -/
theorem exists_restriction {C : SymMonBicat}
    {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k} [Φ.Monoidal]
    {Z' : OnceExtendedSanity.Closed 2 ⥤ ModuleCat.{u} k} [Z'.Monoidal]
    (T : OnceExtendedTFT Φ Z') :
    ∃ Z : TQFT 3 (ModuleCat.{u} k), IsRestrictionOf Z T.toHomomorphism Φ ∧
      IsOnceExtendable Z C ∧ ∀ Z₁, IsRestrictionOf Z₁ T.toHomomorphism Φ → Nonempty (Z₁ ≅ Z) :=
  have ⟨Z, h⟩ := exists_isRestrictionOf_onceExtendedTFT T
  ⟨Z, h, isOnceExtendable_of_onceExtendedTFT k T h,
    fun _ h₁ => nonempty_iso_of_isRestrictionOf h₁ h⟩

/-- The unit of the target, whose endomorphisms are read as vector spaces, satisfies the four
equations of a monoidal unit, one for each place of the unit among four objects.  Those for the
second and for the third place are fields of `MonoidalBicategory`; the other two follow from these
and the associahedron equation. -/
theorem unitPrisms (C : SymMonBicat.{w, v, x'}) :
    C.monoidal.twoUnitors.UnitPrism₁ C.monoidal.pentagonator ∧
      C.monoidal.twoUnitors.UnitPrism₂ C.monoidal.pentagonator ∧
      C.monoidal.twoUnitors.UnitPrism₃ C.monoidal.pentagonator ∧
      C.monoidal.twoUnitors.UnitPrism₄ C.monoidal.pentagonator :=
  ⟨(Checks.MonoidalBicategory.monoidalUnit C.monoidal).unitPrism₁, C.monoidal.unitPrism₂,
    C.monoidal.unitPrism₃, (Checks.MonoidalBicategory.monoidalUnit C.monoidal).unitPrism₄⟩

/-- **Example.**  The trivial theory is once-extendable to the linear categories with the
completed tensor product. -/
theorem isOnceExtendable_trivial_completed (k : Type u) [Field k] :
    IsOnceExtendable (TQFTSanity.trivial 3 (ModuleCat.{u} k))
      (CompletedTensor.Completed.completedStructure k).toSymMonBicat :=
  CompletedTensor.Completed.isOnceExtendable_trivial k

end

end HandleCalculus.ExtendedRestrictionSanity
