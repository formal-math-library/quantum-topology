import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrTensor.CenteredTorsion
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Modules on which an element acts surjectively

Let `a` be an element of a commutative ring `R`. The `R`-modules on which `a` acts surjectively are
closed under colimits and under tensor products with all modules, and they form a locally
presentable category. For `R = k[X]` and `a = X` this category is not locally finitely presentable:
multiplication by `X` on the module `k[X⁻¹]`, with `X · 1 = 0`, gives a tower with colimit zero, so
no compact object has a nonzero morphism to this module.

* `DivisibleModules.isLocallyPresentable_divisible`: the category is locally presentable.
* `DivisibleModules.not_isLocallyFinitelyPresentable`: it is not locally finitely presentable.
* `DivisibleModules.bimod`: it is a centered bimodule category over all `k[X]`-modules.
-/

universe u

noncomputable section

namespace HigherFusion.DivisibleModules

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Polynomial

attribute [local instance] Cardinal.fact_isRegular_aleph0

section Ring

variable {R : Type u} [CommRing R] (a : R)

/-- The modules on which the element `a` of the ring acts surjectively. -/
abbrev divisible : ObjectProperty (ModuleCat.{u} R) :=
  fun M => ∀ m : M, ∃ n : M, a • n = m

theorem divisible_iff (M : ModuleCat.{u} R) :
    divisible a M ↔ LinearMap.range (LinearMap.lsmul R M a) = ⊤ :=
  (LinearMap.range_eq_top (f := LinearMap.lsmul R M a)).symm

variable {a} in
/-- A quotient of a module on which `a` acts surjectively is such a module. -/
theorem divisible_of_surjective {M N : ModuleCat.{u} R} (hM : divisible a M) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : divisible a N := fun n => by
  obtain ⟨m, rfl⟩ := hf n
  obtain ⟨l, rfl⟩ := hM m
  exact ⟨f l, (map_smul f a l).symm⟩

instance : (divisible a).IsClosedUnderIsomorphisms where
  of_iso e hM := divisible_of_surjective hM e.hom.hom
    ((ModuleCat.epi_iff_surjective e.hom).1 inferInstance)

instance (J : Type u) [Category.{u} J] : (divisible a).IsClosedUnderColimitsOfShape J := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro M ⟨F, hF⟩
  rw [divisible_iff, eq_top_iff, ← PrTensorLemmas.iSup_range_ι_eq_top _ (colimit.isColimit F)]
  refine iSup_le fun j => ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hF j x
  exact ⟨(colimit.ι F j).hom y, (map_smul _ a y).symm⟩

instance : HasColimitsOfSize.{u, u} (divisible a).FullSubcategory := ⟨fun _ _ => inferInstance⟩

instance : PreservesColimitsOfSize.{u, u} (divisible a).ι := ⟨fun {_ _} => inferInstance⟩

theorem divisible_tensor_left (c m : ModuleCat.{u} R) (hm : divisible a m) :
    divisible a (c ⊗ m) := by
  rw [divisible_iff, eq_top_iff]
  rintro x -
  change TensorProduct R c m at x
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul y z =>
    obtain ⟨w, rfl⟩ := hm z
    exact ⟨y ⊗ₜ w, (TensorProduct.tmul_smul a y w).symm⟩
  | add y z hy hz => exact Submodule.add_mem _ hy hz

theorem divisible_tensor_right (m d : ModuleCat.{u} R) (hm : divisible a m) :
    divisible a (m ⊗ d) :=
  ObjectProperty.prop_of_iso _ (β_ d m) (divisible_tensor_left a d m hm)

/-- The universal module with a sequence of elements `e₀ = a • e₁`, `e₁ = a • e₂`, … -/
abbrev Sequence : Type u :=
  (ℕ →₀ R) ⧸ Submodule.span R (Set.range fun n : ℕ =>
    a • Finsupp.single (n + 1) (1 : R) - Finsupp.single n 1)

/-- The first element of the sequence. -/
abbrev start : Sequence a :=
  Submodule.Quotient.mk (Finsupp.single 0 1)

theorem divisible_sequence : divisible a (ModuleCat.of R (Sequence a)) := fun x => by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, smul_zero a⟩
  | add v w hv hw =>
    obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := And.intro hv hw
    exact ⟨y + z, by rw [smul_add, hy, hz]; rfl⟩
  | single n r =>
    refine ⟨r • Submodule.Quotient.mk (Finsupp.single (n + 1) 1), ?_⟩
    have h : a • (Submodule.Quotient.mk (Finsupp.single (n + 1) (1 : R)) : Sequence a) =
        Submodule.Quotient.mk (Finsupp.single n 1) :=
      (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨n, rfl⟩)
    change a • r • (Submodule.Quotient.mk (Finsupp.single (n + 1) (1 : R)) : Sequence a) = _
    rw [smul_comm, h, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

variable {a} in
/-- Each element of a module on which `a` acts surjectively is the first one of a sequence. -/
theorem exists_hom {M : ModuleCat.{u} R} (hM : divisible a M) (m : M) :
    ∃ f : Sequence a →ₗ[R] M, f (start a) = m := by
  choose d hd using hM
  let s : ℕ → M := fun n => Nat.rec m (fun _ => d) n
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R s) (Submodule.span_le.2 ?_), ?_⟩
  · rintro _ ⟨n, rfl⟩
    have : a • s (n + 1) = s n := hd (s n)
    simp [this]
  · exact (Finsupp.linearCombination_single R 1 0).trans (one_smul R m)

/-- The quotients of the universal module. -/
abbrev quotient (N : Submodule R (Sequence a)) : (divisible a).FullSubcategory :=
  ⟨ModuleCat.of R (Sequence a ⧸ N),
    divisible_of_surjective (divisible_sequence a) N.mkQ N.mkQ_surjective⟩

variable {a} in
/-- A map out of the universal module that kills a submodule, as a map out of the quotient. -/
abbrev ofQuotient {N : Submodule R (Sequence a)} {M : (divisible a).FullSubcategory}
    (f : Sequence a →ₗ[R] M.obj) (h : N ≤ LinearMap.ker f) : quotient a N ⟶ M :=
  ObjectProperty.homMk (ModuleCat.ofHom (N.liftQ f h))

/-- The quotients of the universal module are a strong generator: they detect elements, and
relations between them. -/
theorem isStrongGenerator : (ObjectProperty.ofObj (quotient a)).IsStrongGenerator := by
  refine ObjectProperty.isStrongGenerator_iff.2 ⟨fun M M' f g h => ?_, fun M M' i _ h => ?_⟩
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
    obtain ⟨s, rfl⟩ := exists_hom M.property m
    exact congrArg (fun t => t.hom.hom (Submodule.Quotient.mk (start a)))
      (h (quotient a ⊥) (ObjectProperty.ofObj_apply _ _) (ofQuotient s bot_le))
  · have hs : Function.Surjective i.hom.hom := fun y => by
      obtain ⟨s, rfl⟩ := exists_hom M'.property y
      obtain ⟨t, ht⟩ := h (quotient a ⊥) (ObjectProperty.ofObj_apply _ _) (ofQuotient s bot_le)
      exact ⟨t.hom.hom (Submodule.Quotient.mk (start a)),
        congrArg (fun t => t.hom.hom (Submodule.Quotient.mk (start a))) ht⟩
    have hi : Function.Injective i.hom.hom := by
      refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
      obtain ⟨s, rfl⟩ := exists_hom M.property m
      let N := LinearMap.ker (i.hom.hom ∘ₗ s)
      obtain ⟨t, ht⟩ := h (quotient a N) (ObjectProperty.ofObj_apply _ _)
        (ofQuotient (i.hom.hom ∘ₗ s) le_rfl)
      have h₁ : ofQuotient (N := ⊥) s bot_le =
          ofQuotient (N := ⊥) (t.hom.hom ∘ₗ N.mkQ) bot_le := by
        rw [← cancel_mono i]
        refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact (congrArg (fun t => t.hom.hom (Submodule.Quotient.mk y)) ht).symm
      have h₂ := congrArg (fun t => t.hom.hom (Submodule.Quotient.mk (start a))) h₁
      refine h₂.trans ((congrArg t.hom.hom ((Submodule.Quotient.mk_eq_zero N).2 hm)).trans
        (map_zero _))
    have : IsIso ((divisible a).ι.map i) :=
      (ConcreteCategory.isIso_iff_bijective i.hom).2 ⟨hi, hs⟩
    exact isIso_of_reflects_iso i (divisible a).ι

variable {a} in
/-- An object is presentable among the modules on which `a` acts surjectively when it is so among
all modules. -/
theorem isCardinalPresentable_of_obj {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (M : (divisible a).FullSubcategory) [IsCardinalPresentable M.obj κ] :
    IsCardinalPresentable M κ :=
  Functor.isCardinalAccessible_of_natIso (F := (divisible a).ι ⋙ coyoneda.obj (Opposite.op M.obj))
    (NatIso.ofComponents (fun N => Equiv.toIso
      { toFun := fun f : M.obj ⟶ N.obj => (ObjectProperty.homMk f : M ⟶ N)
        invFun := fun f : M ⟶ N => f.hom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) fun _ => rfl) κ

/-- The modules on which `a` acts surjectively form a locally presentable category. -/
theorem isLocallyPresentable_divisible :
    IsLocallyPresentable.{u} (divisible a).FullSubcategory := by
  let S : ModuleCat.{u} R := ∐ fun N => (quotient a N).obj
  have := PrTensor.isLocallyPresentable_moduleCat R
  obtain ⟨κ, hκ, hS⟩ := (inferInstance : IsPresentable.{u} S).exists_cardinal
  refine ⟨κ, hκ, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ κ).2
    ⟨_, inferInstance, isStrongGenerator a, ?_⟩⟩
  rintro _ ⟨N⟩
  have : IsCardinalPresentable S κ := hS
  have : IsCardinalPresentable (quotient a N).obj κ :=
    Retract.isCardinalPresentable (X := S)
      { i := Sigma.ι (fun N => (quotient a N).obj) N
        r := retraction (Sigma.ι (fun N => (quotient a N).obj) N)
        retract := IsSplitMono.id _ } κ
  exact isCardinalPresentable_of_obj _

variable {a} (E : (divisible a).FullSubcategory)

/-- The tower of the multiplications by `a` on a module. -/
def tower : ULift.{u} ℕ ⥤ (divisible a).FullSubcategory where
  obj _ := E
  map {i j} _ := a ^ (j.down - i.down) • 𝟙 E
  map_id i := by simp
  map_comp {i j l} f g := by
    have h : l.down - i.down = (j.down - i.down) + (l.down - j.down) := by
      have h₁ : i ≤ j := leOfHom f
      have h₂ : j ≤ l := leOfHom g
      have : i.down ≤ j.down := h₁
      have : j.down ≤ l.down := h₂
      omega
    rw [Linear.smul_comp, Category.id_comp, smul_smul, ← pow_add, h]

/-- If `a` is locally nilpotent on the module, the colimit of the tower is zero. -/
def isColimitTower (hE : ∀ e : E.obj, ∃ n : ℕ, a ^ n • e = 0)
    (Z : (divisible a).FullSubcategory) (hZ : IsZero Z) :
    IsColimit (Cocone.mk Z { app := fun _ => 0 } : Cocone (tower E)) where
  desc _ := 0
  fac s i := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun e => ?_))
    obtain ⟨n, hn⟩ := hE e
    have h := congrArg (fun t => t.hom.hom e)
      (s.w (homOfLE (show i ≤ ⟨i.down + n⟩ from Nat.le_add_right _ _)))
    have h₁ : a ^ (i.down + n - i.down) • e = 0 := by rwa [Nat.add_sub_cancel_left]
    exact (h.symm.trans ((congrArg (s.ι.app ⟨i.down + n⟩).hom.hom h₁).trans (map_zero _))).symm
  uniq _ _ _ := hZ.eq_of_src _ _

/-- If `a` acts surjectively on a nonzero module and each element is annihilated by a power of `a`,
the category is not locally finitely presentable. -/
theorem not_isLocallyFinitelyPresentable_of_nontrivial [Nontrivial E.obj]
    (hE : ∀ e : E.obj, ∃ n : ℕ, a ^ n • e = 0) :
    ¬ IsLocallyFinitelyPresentable.{u} (divisible a).FullSubcategory := fun h => by
  obtain ⟨P, _, hP, hP'⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator
    (divisible a).FullSubcategory Cardinal.aleph0.{u}).1 h
  let Z : (divisible a).FullSubcategory :=
    ⟨ModuleCat.of R PUnit, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hZ : IsZero Z := by
    rw [IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  obtain ⟨e, he⟩ := exists_ne (0 : E.obj)
  refine he (congrArg (fun t => t.hom.hom e) (hP.isSeparating (𝟙 E) 0 fun G hG g => ?_))
  have : IsFinitelyPresentable.{u} G := hP' G hG
  obtain ⟨m, p, q, hpq⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (isColimitTower E hE Z hZ) (i := ⟨0⟩) (j := ⟨0⟩) g 0 (hZ.eq_of_tgt _ _)
  have hg (x : G.obj) : g.hom.hom x = 0 := by
    obtain ⟨y, rfl⟩ : ∃ y : G.obj, a ^ m.down • y = x := by
      induction m.down with
      | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
      | succ n ih =>
        obtain ⟨y, rfl⟩ := ih
        obtain ⟨z, rfl⟩ := G.property y
        exact ⟨z, by rw [pow_succ, mul_smul]⟩
    refine (map_smul g.hom.hom _ y).trans ?_
    exact (congrArg (fun t => t.hom.hom y) hpq).trans (map_zero ((tower E).map q).hom.hom)
  have : g = 0 := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext hg))
  rw [this, Limits.zero_comp, Limits.zero_comp]

end Ring

variable (k : Type u) [Field k]

/-- The operator on `k[X⁻¹]` that takes `X⁻ⁿ⁻¹` to `X⁻ⁿ` and `1` to zero. -/
def shift : (ℕ →₀ k) →ₗ[k] ℕ →₀ k :=
  Finsupp.lsum k fun n => Nat.casesOn n 0 fun n => Finsupp.lsingle n

/-- Each element of `k[X⁻¹]` is annihilated by a power of `X`. -/
theorem exists_X_pow_smul_eq_zero (e : Module.AEval' (shift k)) :
    ∃ n : ℕ, (X : k[X]) ^ n • e = 0 := by
  obtain ⟨v, rfl⟩ := (Module.AEval'.of (shift k)).surjective e
  change Module.AEval'.of (shift k) v ∈ PrTensorLemmas.powerTorsionSubmodule (X : k[X]) _
  induction v using Finsupp.induction_linear with
  | zero => exact (map_zero (Module.AEval'.of (shift k))).symm ▸ zero_mem _
  | add v w hv hw => exact (map_add (Module.AEval'.of (shift k)) v w).symm ▸ add_mem hv hw
  | single n x =>
    induction n with
    | zero =>
      have h : shift k (Finsupp.single 0 x) = 0 := by simp [shift]
      exact ⟨1, by rw [pow_one, Module.AEval'.X_smul_of, h, map_zero]⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      have h : shift k (Finsupp.single (n + 1) x) = Finsupp.single n x := by simp [shift]
      exact ⟨m + 1, by rw [pow_succ, mul_smul, Module.AEval'.X_smul_of, h, hm]⟩

/-- The `k[X]`-module `k[X⁻¹]`. -/
def inverseSystem : (divisible (X : k[X])).FullSubcategory :=
  ⟨ModuleCat.of k[X] (Module.AEval' (shift k)), fun e => by
    obtain ⟨v, rfl⟩ := (Module.AEval'.of (shift k)).surjective e
    have h : shift k ∘ₗ Finsupp.lmapDomain k k Nat.succ = LinearMap.id :=
      Finsupp.lhom_ext fun n x => by simp [shift]
    exact ⟨Module.AEval'.of (shift k) (Finsupp.lmapDomain k k Nat.succ v),
      (Module.AEval'.X_smul_of _ _).trans (congrArg _ (LinearMap.congr_fun h v))⟩⟩

/-- The category of the `k[X]`-modules on which `X` acts surjectively is not locally finitely
presentable. -/
theorem not_isLocallyFinitelyPresentable :
    ¬ IsLocallyFinitelyPresentable.{u} (divisible (X : k[X])).FullSubcategory := by
  have : Nontrivial (inverseSystem k).obj :=
    (Module.AEval'.of (shift k)).injective.nontrivial
  exact not_isLocallyFinitelyPresentable_of_nontrivial (inverseSystem k)
    (exists_X_pow_smul_eq_zero k)

/-- The `k[X]`-modules on which `X` acts surjectively, as a centered bimodule category over all
`k[X]`-modules. -/
def bimod : CenteredBimod (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k k[X]))
    (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k k[X])) :=
  @PrTensorLemmas.idealCenteredBimod k _ _ _
    (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k k[X])) (divisible (X : k[X]))
    (divisible_tensor_left X) (divisible_tensor_right X)
    (inferInstance : PreservesColimitsOfSize.{u, u} (divisible (X : k[X])).ι)
    (isLocallyPresentable_divisible X)

/-- A cocontinuous functor on the modules over a Noetherian ring preserves compact objects when its
value on the ring is compact: a compact module is the cokernel of a map between free modules of
finite rank. -/
theorem isFinitelyPresentable_obj {R : Type u} [CommRing R] [IsNoetherianRing R]
    {D : Type (u + 1)} [Category.{u} D] (F : ModuleCat.{u} R ⥤ D) [PreservesColimitsOfSize.{u, u} F]
    (h : IsFinitelyPresentable.{u} (F.obj (ModuleCat.of R R))) (c : ModuleCat.{u} R)
    (hc : IsFinitelyPresentable.{u} c) : IsFinitelyPresentable.{u} (F.obj c) := by
  have hfree (n : ℕ) : IsFinitelyPresentable.{u} (F.obj (ModuleCat.of R (Fin n → R))) := by
    have (j : Discrete (Fin n)) : IsCardinalPresentable
        ((Discrete.functor (fun _ : Fin n => ModuleCat.of R R) ⋙ F).obj j) Cardinal.aleph0.{u} := h
    have : IsFinitelyPresentable.{u} (F.obj (⨁ fun _ : Fin n => ModuleCat.of R R)) :=
      isCardinalPresentable_of_isColimit _
        (isColimitOfPreserves F (biproduct.isColimit fun _ : Fin n => ModuleCat.of R R))
        Cardinal.aleph0.{u} ((hasCardinalLT_aleph0_iff _).2 inferInstance)
    exact isCardinalPresentable_of_iso
      (F.mapIso (ModuleCat.biproductIsoPi fun _ : Fin n => ModuleCat.of R R)) Cardinal.aleph0.{u}
  have := PrTensorLemmas.moduleFinite_of_isFinitelyPresentable c hc
  have := Module.finitePresentation_of_finite R c
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R c
  obtain ⟨m, g, rfl⟩ := K.fg_iff_exists_fin_linearMap.mp hK
  let f : ModuleCat.of R (Fin m → R) ⟶ ModuleCat.of R (Fin n → R) := ModuleCat.ofHom g
  have (j : WalkingParallelPair) :
      IsCardinalPresentable ((parallelPair f 0 ⋙ F).obj j) Cardinal.aleph0.{u} := by
    cases j
    · exact hfree m
    · exact hfree n
  have : IsFinitelyPresentable.{u}
      (F.obj (ModuleCat.of R ((Fin n → R) ⧸ LinearMap.range f.hom))) :=
    isCardinalPresentable_of_isColimit _
      (isColimitOfPreserves F (ModuleCat.cokernelIsColimit f)) Cardinal.aleph0.{u}
      ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact isCardinalPresentable_of_iso (F.mapIso e.symm.toModuleIso) Cardinal.aleph0.{u}

open scoped MonoidalLeftAction MonoidalRightAction in
/-- Both actions on this bimodule category preserve compact objects. -/
theorem isFinitelyPresentable_action
    (c : (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k k[X])).carrier)
    (m : (bimod k).carrier) (hc : IsFinitelyPresentable.{u} c) (hm : IsFinitelyPresentable.{u} m) :
    IsFinitelyPresentable.{u} (c ⊙ₗ m) ∧ IsFinitelyPresentable.{u} (m ⊙ᵣ c) := by
  let M := (bimod k).toBimodCatB
  let l : ModuleCat.{u} k[X] ⥤ M.carrier :=
    (MonoidalLeftAction.curriedAction
      (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k k[X])).carrier M.carrier).flip.obj m
  let r : ModuleCat.{u} k[X] ⥤ M.carrier :=
    (MonoidalRightAction.curriedAction
      (CentralAlg.regular (PrTensorLemmas.moduleBrTensCat k k[X])).carrier M.carrier).flip.obj m
  have : PreservesColimitsOfSize.{u, u} l := (M.leftAction_bilinear.2 m).2.2
  have : PreservesColimitsOfSize.{u, u} r := (M.rightAction_bilinear.2 m).2.2
  exact ⟨isFinitelyPresentable_obj l
      (isCardinalPresentable_of_iso (λₗ m).symm Cardinal.aleph0.{u}) c hc,
    isFinitelyPresentable_obj r
      (isCardinalPresentable_of_iso (ρᵣ m).symm Cardinal.aleph0.{u}) c hc⟩

end HigherFusion.DivisibleModules
