import Canon.AlgebraicTopology.Spectrum.Symmetric.Connective
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Data.ZMod.Defs

section

open CategoryTheory Limits

universe w v u v₁ u₁

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

/-- An `n`-connected symmetric spectrum has `π_n X = 0`: the bound `k ≤ n` is inclusive.
Catalogue: ht-def-n-connected-spectrum. -/
theorem isZero_trueHomotopy_of_isNConnected {n : ℤ} {X : C} (h : S.IsNConnected n X) :
    IsZero ((S.trueHomotopy n).obj X) := h n le_rfl

/-- `n`-connectivity is invariant under stable equivalences (it is read off true homotopy groups).
Catalogue: ht-def-n-connected-spectrum. -/
theorem isNConnected_iff_of_stableEquivalence {X Y : C} (f : X ⟶ Y) (hf : S.stableEquivalence f)
    (n : ℤ) : S.IsNConnected n X ↔ S.IsNConnected n Y := by
  have e : ∀ k, IsIso ((S.trueHomotopy k).map f) := fun k =>
    S.isIso_naive k (S.Q.map f) (S.stableEquivalence_Q f hf) (S.isOmegaSpectrum_Q X)
      (S.isOmegaSpectrum_Q Y)
  exact ⟨fun h k hk => (h k hk).of_iso (@asIso _ _ _ _ _ (e k)).symm,
    fun h k hk => (h k hk).of_iso (@asIso _ _ _ _ _ (e k))⟩

/-- `n`-connectivity is monotone in `n`: an `n`-connected spectrum is `m`-connected for `m ≤ n`.
Catalogue: ht-def-n-connected-spectrum. -/
theorem IsNConnected.mono {m n : ℤ} {X : C} (hmn : m ≤ n) (h : S.IsNConnected n X) :
    S.IsNConnected m X :=
  fun k hk => h k (hk.trans hmn)

/-- A connective (`(-1)`-connected) symmetric spectrum is bounded below.
Catalogue: ht-def-bounded-below-spectrum. -/
theorem isBoundedBelow_of_connective {X : C} (h : S.IsNConnected (-1) X) : S.IsBoundedBelow X :=
  ⟨-1, h⟩

/-- Being bounded below is invariant under stable equivalences.
Catalogue: ht-def-bounded-below-spectrum. -/
theorem isBoundedBelow_iff_of_stableEquivalence {X Y : C} (f : X ⟶ Y)
    (hf : S.stableEquivalence f) : S.IsBoundedBelow X ↔ S.IsBoundedBelow Y :=
  exists_congr fun n => S.isNConnected_iff_of_stableEquivalence f hf n

/-- If `A` is already connective, `τ≥0 A → A` is an isomorphism on every `π_k`, `k ∈ ℤ`.
Catalogue: ht-con-connective-cover-2. -/
theorem ConnectiveCover.isIso_of_connective {A : Type u₁} [Category.{v₁} A] {U : A ⥤ C}
    (T : S.ConnectiveCover U) (a : A) (ha : S.IsNConnected (-1) (U.obj a)) (k : ℤ) :
    IsIso ((S.trueHomotopy k).map (U.map (T.toSelf.app a))) := by
  rcases le_or_gt 0 k with hk | hk
  · exact T.isIso_map_toSelf a k hk
  · exact isIso_of_source_target_iso_zero _ (T.isNConnected_cover a k (by omega)).isoZero
      (ha k (by omega)).isoZero

/-- If every `U a` is already connective, `τ≥0 = 𝟭` with the identity `τ≥0 A → A` is a connective
cover.
Catalogue: ht-con-connective-cover-2. -/
theorem nonempty_connectiveCover_of_connective {A : Type u₁} [Category.{v₁} A] {U : A ⥤ C}
    (h : ∀ a, S.IsNConnected (-1) (U.obj a)) : Nonempty (S.ConnectiveCover U) :=
  ⟨{ cover := 𝟭 A
     toSelf := 𝟙 _
     isNConnected_cover := h
     isIso_map_toSelf := fun a k _ => by
       simp only [Functor.id_obj, NatTrans.id_app]
       infer_instance }⟩

end SymmetricSpectrum.HomotopySetting

namespace SymmetricSpectrum.LambdaSetting

variable {C : Type u} [Category.{v} C] (L : LambdaSetting C)

/-- `λ̄_A` is the `(Σ, sh)`-adjoint of `λ̃_A`.
Catalogue: ht-con-the-natural-morphisms-a-a-a-and-a-s-1-a-a. -/
theorem lambdaBar_app_eq (A : C) :
    L.lambdaBar.app A = (L.shiftAdj.homEquiv _ _).symm (L.lambdaTilde.app A) := by
  rw [Adjunction.homEquiv_counit]
  simp only [lambdaBar, NatTrans.comp_app, Functor.comp_obj, Functor.id_obj,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Category.comp_id, Category.id_comp]

/-- `λ̂_A` is the `(S¹ ∧ −, Ω)`-adjoint of `λ̄_A`.
Catalogue: ht-con-the-natural-morphisms-a-a-a-and-a-s-1-a-a. -/
theorem lambdaHat_app_eq (A : C) :
    L.lambdaHat.app A = (L.adj.homEquiv _ _).symm (L.lambdaBar.app A) := by
  rw [Adjunction.homEquiv_counit]
  simp only [Functor.comp_obj, Functor.id_obj, lambdaHat, NatTrans.comp_app,
    Functor.whiskerRight_app]

/-- Helper model on abelian groups: every functor the identity, both adjunctions the identity,
`λ = 1`, and the interchange `Ω sh ≅ sh Ω` equal to `-1`. -/
def negModel : LambdaSetting AddCommGrpCat.{0} where
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  shift := 𝟭 _
  desusp := 𝟭 _
  shiftAdj := Adjunction.id
  shiftLoop := { hom := -𝟙 _, inv := -𝟙 _ }
  lambda := 𝟙 _

/-- In the model with `λ = 1` and interchange `-1`, `λ̂_A = -1`: `λ̂` passes through `λ̃`, hence
through the interchange, exactly once.
Catalogue: ht-con-the-natural-morphisms-a-a-a-and-a-s-1-a-a. -/
theorem negModel_lambdaHat_app (A : AddCommGrpCat.{0}) : negModel.lambdaHat.app A = -𝟙 A := by
  simp only [negModel, Functor.comp_obj, Functor.id_obj, lambdaHat, lambdaBar, lambdaTilde,
    Adjunction.id_unit, Functor.whiskerRight_id', Preadditive.comp_neg, Category.comp_id,
    Adjunction.id_counit, Functor.whiskerLeft_id', Category.id_comp, Functor.whiskerRight_comp,
    Functor.whiskerRight_twice, Category.assoc, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.leftUnitor_inv_app, Functor.id_map, Functor.associator_hom_app, NatTrans.app_neg,
    NatTrans.id_app, Functor.comp_map, Functor.associator_inv_app, Functor.rightUnitor_hom_app]

/-- `n ↦ n - 1` on `ℤ`, so that its inverse `n ↦ n + 1` is the shift of indices. -/
noncomputable def predOrderIso : ℤ ≃o ℤ := (OrderIso.addRight (1 : ℤ)).symm

/-- Precomposition with `n ↦ n + 1` on `ℤ`-indexed sequences of abelian groups (with their
structure maps `X_n → X_m`, `n ≤ m`), an equivalence with inverse precomposition with
`n ↦ n - 1`. -/
noncomputable def seqShiftEquiv : (ℤ ⥤ AddCommGrpCat.{0}) ≌ (ℤ ⥤ AddCommGrpCat.{0}) :=
  predOrderIso.equivalence.congrLeft

/-- The structure map `X_n → X_{n+1}` as a natural morphism `X → sh X`. -/
noncomputable def seqLambda : 𝟭 (ℤ ⥤ AddCommGrpCat.{0}) ⟶ seqShiftEquiv.functor where
  app X :=
    { app := fun n => X.map (homOfLE (show n ≤ n + 1 by omega))
      naturality := fun _ _ _ => (X.map_comp _ _).symm.trans
        ((congrArg X.map (Subsingleton.elim _ _)).trans (X.map_comp _ _)) }
  naturality _ _ φ := by
    ext n : 2
    exact (φ.naturality _).symm

/-- The sequence model of (4.27): `ℤ`-indexed sequences of abelian groups `X_n` with structure
maps `X_n → X_{n+1}` (a linear stand-in for levels `Xₙ` with `S¹ ∧ Xₙ → X_{n+1}`). Levelwise
`S¹ ∧ −` and `Ω` are the identity (the suspension coordinate is absorbed in the indexing), the
shift is `(sh X)_n = X_{n+1}` with left adjoint `(Σ X)_n = X_{n-1}`, the interchange is the
identity, and `λ_X : X → sh X` is the structure map `X_n → X_{n+1}` in each level, as in (3.12).
So `sh` is not `S¹ ∧ −`, and `λ` and `λ̂` are not isomorphisms (`seqModel_not_isIso_lambda`,
`seqModel_not_isIso_lambdaHat`). -/
noncomputable def seqModel : LambdaSetting (ℤ ⥤ AddCommGrpCat.{0}) where
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  shift := seqShiftEquiv.functor
  desusp := seqShiftEquiv.inverse
  shiftAdj := seqShiftEquiv.symm.toAdjunction
  shiftLoop := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
  lambda := seqLambda

/-- `n ↦ 0` for `n ≤ 0`, `n ↦ 1` for `n > 0`. -/
noncomputable def stepMap : ℤ →o Fin 2 where
  toFun n := if n ≤ 0 then 0 else 1
  monotone' a b h := by
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Fin.zero_le _
    · omega
    · exact le_rfl

/-- The sequence `ℤ` in degrees `≤ 0` and `0` in degrees `> 0`, with zero structure map
`X_0 → X_1`. -/
noncomputable def stepSeq : ℤ ⥤ AddCommGrpCat.{0} :=
  stepMap.monotone.functor ⋙
    ComposableArrows.mk₁ (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of PUnit)

theorem not_isZero_int : ¬ IsZero (AddCommGrpCat.of ℤ) := fun h =>
  one_ne_zero (α := ℤ) (ConcreteCategory.congr_hom (h.eq_of_src (𝟙 _) 0) 1)

theorem not_isZero_stepSeq_zero : ¬ IsZero (stepSeq.obj 0) := not_isZero_int

theorem isZero_stepSeq_one : IsZero (stepSeq.obj 1) :=
  AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)

/-- In the sequence model `λ` is not an isomorphism: at the sequence `ℤ` in degrees `≤ 0` and `0`
above, `λ` in degree `0` is `ℤ → 0`. In particular `λ ≠ 1` and `sh ≠ S¹ ∧ −`.
Catalogue: ht-con-the-natural-morphisms-a-a-a-and-a-s-1-a-a. -/
theorem seqModel_not_isIso_lambda : ¬ IsIso (seqModel.lambda.app stepSeq) := by
  intro h
  exact not_isZero_stepSeq_zero (isZero_stepSeq_one.of_iso
    (@asIso _ _ _ _ _ (NatIso.isIso_app_of_isIso (seqModel.lambda.app stepSeq) 0)))

/-- In the sequence model `λ̂ : S¹ ∧ ΣA → A` is not an isomorphism (as `λ̂_𝕊 : F_1 S¹ → 𝕊` in
the source): at the same sequence, in degree `1` it is a map `ℤ → 0`.
Catalogue: ht-con-the-natural-morphisms-a-a-a-and-a-s-1-a-a. -/
theorem seqModel_not_isIso_lambdaHat : ¬ IsIso (seqModel.lambdaHat.app stepSeq) := by
  intro h
  exact not_isZero_stepSeq_zero (isZero_stepSeq_one.of_iso
    (@asIso _ _ _ _ _ (NatIso.isIso_app_of_isIso (seqModel.lambdaHat.app stepSeq) 1)))

end SymmetricSpectrum.LambdaSetting

namespace CategoryTheory.Functor

/-- The constant `W`-space at a point is strictly connective.
Catalogue: ht-def-strictly-connective-w-space. -/
theorem isStrictlyConnective_const_point :
    ((Functor.const _).obj (PointedTopCat.of PUnit.{1} PUnit.unit)).IsStrictlyConnective
      (𝟭 PointedTopCat.{0}) :=
  fun _ _ _ _ _ _ => ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
    congrArg _ (GenLoop.ext _ _ fun _ => rfl)⟩

/-- The constant `W`-space at `S⁰ = {true, false}` is not strictly connective: the point is
`0`-connected but `S⁰` is not path-connected.
Catalogue: ht-def-strictly-connective-w-space. -/
theorem not_isStrictlyConnective_const_bool :
    ¬ ((Functor.const _).obj (PointedTopCat.of Bool true)).IsStrictlyConnective
      (𝟭 PointedTopCat.{0}) := by
  intro h
  have h0 := h (PointedTopCat.of PUnit.{1} PUnit.unit) 0 (fun _ _ _ => ⟨fun a b =>
    Quotient.inductionOn₂ a b fun _ _ => congrArg _ (GenLoop.ext _ _ fun _ => rfl)⟩) 0 le_rfl
    (true : Bool)
  have h1 : (ZerothHomotopy.mk true : ZerothHomotopy Bool) = ZerothHomotopy.mk false :=
    (HomotopyGroup.pi0EquivZerothHomotopy (X := Bool) (x := true)).symm.injective
      (@Subsingleton.elim _ h0 _ _)
  obtain ⟨γ⟩ := Quotient.exact h1
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    γ.continuous (x := 0) (y := 1)
  simp only [Path.source, Path.target, Bool.true_eq_false] at this

end CategoryTheory.Functor

namespace GSpectrum

/-- The zero `G`-spectrum is `n`-connected for every `n` (homotopy groups preserve zero objects).
Catalogue: ht-def-connective-spectrum. -/
theorem isNConnected_of_isZero {G : Type u₁} [Group G] [TopologicalSpace G] {C : Type u}
    [Category.{v} C] [HasZeroMorphisms C]
    (pi : ℤ → {H : Subgroup G // IsClosed (H : Set G)} → C ⥤ AddCommGrpCat.{w})
    [∀ q H, (pi q H).PreservesZeroMorphisms] {E : C} (hE : IsZero E) (n : ℤ) :
    IsNConnected pi n E :=
  fun q _ H => (pi q H).map_isZero hE

/-- A connective `G`-spectrum is bounded below.
Catalogue: ht-def-connective-spectrum. -/
theorem isBoundedBelow_of_isConnective {G : Type u₁} [Group G] [TopologicalSpace G] {C : Type u}
    [Category.{v} C] (pi : ℤ → {H : Subgroup G // IsClosed (H : Set G)} → C ⥤ AddCommGrpCat.{w})
    {E : C} (h : IsConnective pi E) : IsBoundedBelow pi E :=
  ⟨-1, h⟩

/-- A `G`-spectrum is connective iff `π_q^H E = 0` for every `q < 0` and closed `H` (not `q = 0`).
Catalogue: ht-def-connective-spectrum. -/
theorem isConnective_iff {G : Type u₁} [Group G] [TopologicalSpace G] {C : Type u} [Category.{v} C]
    (pi : ℤ → {H : Subgroup G // IsClosed (H : Set G)} → C ⥤ AddCommGrpCat.{w}) (E : C) :
    IsConnective pi E ↔ ∀ q < 0, ∀ H, IsZero ((pi q H).obj E) :=
  ⟨fun h q hq => h q (by omega), fun h q hq => h q (by omega)⟩

/-- The group `ℤ/2`, discrete. -/
def Z2 : Type := Multiplicative (ZMod 2)

instance : Group Z2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : TopologicalSpace Z2 := ⊥

instance : DiscreteTopology Z2 := ⟨rfl⟩

open Classical in
/-- ⸢homotopy groups⸣ on abelian groups that vanish for `H = G` and are the identity
for `H ≠ G`. -/
noncomputable def piModel :
    ℤ → {H : Subgroup Z2 // IsClosed (H : Set Z2)} → AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  fun _ H => if H.1 = ⊤ then (Functor.const _).obj (AddCommGrpCat.of PUnit) else 𝟭 _

/-- Connectivity asks for all closed subgroups, not only `H = G`: in `piModel`, `ℤ` has
`π_q^G = 0` for all `q` and is still not connective.
Catalogue: ht-def-connective-spectrum. -/
theorem not_isConnective_piModel : ¬ IsConnective piModel (AddCommGrpCat.of ℤ) := by
  intro h
  have hne : (⊥ : Subgroup Z2) ≠ ⊤ := by
    intro hb
    have hm : (show Z2 from Multiplicative.ofAdd (1 : ZMod 2)) ∈ (⊥ : Subgroup Z2) :=
      hb ▸ Subgroup.mem_top _
    rw [Subgroup.mem_bot] at hm
    exact absurd (congrArg (Multiplicative.toAdd : Multiplicative (ZMod 2) → ZMod 2) hm)
      (by decide)
  have h0 := h (-1) le_rfl ⟨⊥, isClosed_discrete _⟩
  simp only [piModel, if_neg hne, Functor.id_obj] at h0
  have := congrArg (fun g : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => g.hom (1 : ℤ))
    (h0.eq_of_src (𝟙 _) 0)
  simp only [AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply, one_ne_zero] at this

end GSpectrum

namespace ContinuousMap

/-- The identity of any space is `m`-connected for every `m`.
Catalogue: ht-def-n-connected-map. -/
theorem isNConnected_id (X : Type u) [TopologicalSpace X] (m : ℕ) :
    (ContinuousMap.id X).IsNConnected m :=
  fun _ _ _ β hβ => ⟨β, hβ, by rw [ContinuousMap.id_comp]; exact ContinuousMap.HomotopicRel.refl _⟩

/-- The point of `ℝ⁰` is `0`, so `∂D⁰ = ∅`. -/
private theorem eq_zero_fin_zero (x : EuclideanSpace ℝ (Fin 0)) : x = 0 :=
  (WithLp.ext_iff _).2 (funext fun i => i.elim0)

/-- `∅ → ∗` is not `0`-connected (`π₀` is not surjective): the condition starts at `k = 0`.
Catalogue: ht-def-n-connected-map. -/
theorem not_isNConnected_empty : ¬ (ContinuousMap.const Empty ()).IsNConnected 0 := by
  intro h
  have hS : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun x => by
      simpa only [eq_zero_fin_zero x.1, mem_sphere_iff_norm, sub_self, norm_zero, zero_ne_one]
        using x.2⟩
  obtain ⟨l, -⟩ := h 0 le_rfl ⟨isEmptyElim, continuous_def.2 fun s _ => by
    rw [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' s)]; exact isOpen_empty⟩
    (ContinuousMap.const _ ()) isEmptyElim
  exact (l ⟨0, Metric.mem_closedBall_self zero_le_one⟩).elim

/-- The inclusion `0 : ∗ → ℝ` is `0`-connected; `f ∘ λ` only agrees with `β` up to homotopy.
Catalogue: ht-def-n-connected-map. -/
theorem isNConnected_zero_real : (ContinuousMap.const Unit (0 : ℝ)).IsNConnected 0 := by
  intro k hk α β _
  obtain rfl : k = 0 := Nat.le_zero.mp hk
  refine ⟨ContinuousMap.const _ (), fun x => ?_, ⟨{
      toFun := fun p => (p.1 : ℝ) * β p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun _ => by
        simp only [Set.Icc.coe_zero, zero_mul, const_zero, comp_const, zero_apply]
      map_one_left := fun _ => by simp only [Set.Icc.coe_one, one_mul]
      prop' := fun _ x hx => ?_ }⟩⟩
  · exact absurd x.2 (by
      simp only [eq_zero_fin_zero x.1, mem_sphere_iff_norm, sub_self, norm_zero, zero_ne_one,
        not_false_eq_true])
  · exact absurd hx (by
      simp only [mem_sphere_iff_norm, sub_zero, Set.mem_ofPred_eq, eq_zero_fin_zero x.1, norm_zero,
        zero_ne_one, not_false_eq_true])

end ContinuousMap

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- `τ_{≤n} X` lies in `GH_{≤n}`: `π_k(τ_{≤n} X) = 0` for `k > n` (cohomologically `≥ -n`).
Catalogue: ht-con-postnikov-section. -/
theorem isGE_postnikovSection_obj (n : ℤ) (X : C) : t.IsGE ((t.postnikovSection n).obj X) (-n) := by
  unfold postnikovSection; infer_instance

/-- If `π_k X = 0` for `k > n`, the unit `X → τ_{≤n} X` is an isomorphism.
Catalogue: ht-con-postnikov-section. -/
theorem isIso_postnikovUnit_app (n : ℤ) (X : C) [t.IsGE X (-n)] :
    IsIso ((t.postnikovUnit n).app X) := by
  unfold postnikovUnit postnikovSection; infer_instance

end CategoryTheory.Triangulated.TStructure

namespace SymmetricSpectrum.Connective.Sanity

open SymmetricSpectrum

/-- The trivial group `0`, the value of every homotopy group of the point setting. -/
abbrev pointGroup : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit

theorem isZero_pointGroup : IsZero pointGroup := AddCommGrpCat.isZero_of_subsingleton _

/-- The one-object category `∗` of the point setting. -/
abbrev PointCat : Type := Discrete PUnit.{1}

/-- The unique object of `∗`. -/
abbrev pt : PointCat := ⟨⟨⟩⟩

/-- The unique map between objects of `∗`. -/
def toPt (X Y : PointCat) : X ⟶ Y := eqToHom (Discrete.ext (Subsingleton.elim _ _))

theorem exact_mk₂_point (a : pointGroup ⟶ pointGroup) (b : pointGroup ⟶ pointGroup) :
    (ComposableArrows.mk₂ a b).Exact :=
  (ShortComplex.exact_of_isZero_X₂ (ShortComplex.mk a b (isZero_pointGroup.eq_of_src _ _))
    isZero_pointGroup).exact_toComposableArrows

theorem exact_mk₄_point (a b c d : pointGroup ⟶ pointGroup) :
    (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ (exact_mk₂_point a b)
    (ComposableArrows.exact_of_δ₀ (exact_mk₂_point b c) (exact_mk₂_point c d))

/-- The degenerate homotopy setting on `∗`: every `π̂_k` is `0`, every map a stable equivalence,
every object an Ω-spectrum, all constructions the point. -/
def pointHomotopySetting : HomotopySetting.{0} PointCat where
  naive _ := (Functor.const _).obj pointGroup
  stableEquivalence := ⊤
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstanceAs (⊤ : MorphismProperty _).HasTwoOutOfThreeProperty
  stableEquivalence_of_isIso_naive _ _ := trivial
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η _ := trivial
  stableEquivalence_Q _ _ := trivial
  isIso_naive _ _ _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 pointGroup))
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ _ := trivial
  stableEquivalence_loop _ _ := trivial
  stableEquivalence_unit _ := trivial
  isOmegaSpectrum_loop _ := trivial
  naiveSusp _ := 𝟙 _
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ _ := isZero_pointGroup.eq_of_src _ _
  free _ _ := pt
  freeClass _ _ _ _ := 0
  freeClass_comp _ _ _ _ _ _ := Subsingleton.elim (α := PUnit) _ _
  freeClass_surjective _ _ X _ _ := ⟨toPt _ X, Subsingleton.elim (α := PUnit) _ _⟩
  sphere := pt
  sphereIso := Iso.refl _
  fiber := (Functor.const _).obj pt
  fiberIncl := { app := fun _ ↦ toPt _ _ }
  fiberProj := { app := fun _ ↦ toPt _ _ }
  exact_naive_fiber _ _ _ _ := exact_mk₄_point _ _ _ _
  stableEquivalence_fiber_map _ _ _ := trivial
  isOmegaSpectrum_fiber _ _ := trivial
  cone := (Functor.const _).obj pt
  coneIncl := { app := fun _ ↦ toPt _ _ }
  coneProj := { app := fun _ ↦ toPt _ _ }
  exact_naive_cone _ _ _ _ := exact_mk₄_point _ _ _ _
  stableEquivalence_cone_map _ _ _ := trivial
  fiberToLoopCone := { app := fun _ ↦ toPt _ _ }
  stableEquivalence_fiberToLoopCone _ := trivial
  map_fiberIncl_comp_fiberToLoopCone _ _ := isZero_pointGroup.eq_of_src _ _
  map_fiberToLoopCone_comp_loop_map_coneProj _ _ := isZero_pointGroup.eq_of_src _ _

/-- The degenerate connective cover over `pointHomotopySetting`: `O`-algebras the point, `U` the
identity, `τ≥0 = 𝟭` and `τ≥0 A → A` the identity; every `π_k` is `0`. -/
def pointConnectiveCover : pointHomotopySetting.ConnectiveCover (𝟭 PointCat) where
  cover := 𝟭 _
  toSelf := 𝟙 _
  isNConnected_cover _ _ _ := isZero_pointGroup
  isIso_map_toSelf _ _ _ := isIso_of_source_target_iso_zero _ isZero_pointGroup.isoZero
    isZero_pointGroup.isoZero

noncomputable section

/-- ℤ-graded abelian groups. -/
abbrev Gr : Type 1 := Discrete ℤ ⥤ AddCommGrpCat.{0}

/-- `k ↦ 1 + k` on `Discrete ℤ`, inverse `k ↦ k - 1`. -/
def succEquiv : Discrete ℤ ≌ Discrete ℤ :=
  Discrete.equivalence ⟨fun k => 1 + k, fun k => k - 1, fun k => by simp only [add_sub_cancel_left],
    fun k => by simp only [add_sub_cancel]⟩

/-- The shift equivalence of `Gr`: `(S¹ ∧ X)_k = X_{k-1}`, inverse `(ΩX)_k = X_{1+k}`. -/
def shiftEquiv : Gr ≌ Gr := succEquiv.congrLeft

theorem map_eq_map (X : Gr) {a b : Discrete ℤ} (g g' : a ⟶ b) : X.map g = X.map g' :=
  congrArg X.map (Subsingleton.elim _ _)

/-- `ker a × coker b`. -/
def kc {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (a.hom.ker × (D ⧸ b.hom.range))

/-- The map `ker a × coker b → ker a' × coker b'` of compatible squares. -/
def kcMap {A B C D A' B' C' D' : AddCommGrpCat.{0}} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : kc a b ⟶ kc a' b' :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    ((p.hom.comp a.hom.ker.subtype).codRestrict a'.hom.ker fun x => by
      change a' (p x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply, x.2, map_zero])
    (QuotientAddGroup.map _ _ s.hom fun _ ⟨x, hx⟩ =>
      ⟨r x, by rw [← hx, ← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply]⟩))

/-- The homotopy fibre `F(f)_k = ker f_k × coker f_{1+k}`. -/
def fib (f : Arrow Gr) : Gr :=
  Discrete.functor fun k => kc (f.hom.app ⟨k⟩) (f.hom.app ⟨1 + k⟩)

/-- The homotopy fibre on arrows. -/
def fibFunctor : Arrow Gr ⥤ Gr where
  obj := fib
  map φ := Discrete.natTrans fun k => kcMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨1 + k.as⟩) (φ.right.app ⟨1 + k.as⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨_, y⟩
    induction y using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨_, y⟩
    induction y using QuotientAddGroup.induction_on
    rfl

/-- `coker a × ker b`. -/
def ck {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of ((B ⧸ a.hom.range) × b.hom.ker)

/-- The map `coker a × ker b → coker a' × ker b'` of compatible squares. -/
def ckMap {A B C D A' B' C' D' : AddCommGrpCat.{0}} {a : A ⟶ B} {b : C ⟶ D} {a' : A' ⟶ B'}
    {b' : C' ⟶ D'} (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') (hp : a ≫ q = p ≫ a')
    (hr : b ≫ s = r ≫ b') : ck a b ⟶ ck a' b' :=
  AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    (QuotientAddGroup.map _ _ q.hom fun _ ⟨x, hx⟩ =>
      ⟨p x, by rw [← hx, ← ConcreteCategory.comp_apply, ← hp, ConcreteCategory.comp_apply]⟩)
    ((r.hom.comp b.hom.ker.subtype).codRestrict b'.hom.ker fun x => by
      change b' (r x.1) = 0
      rw [← ConcreteCategory.comp_apply, ← hr, ConcreteCategory.comp_apply, x.2, map_zero]))

/-- The mapping cone `C(f)_k = coker f_k × ker f_{k-1}`. -/
def cone (f : Arrow Gr) : Gr :=
  Discrete.functor fun k => ck (f.hom.app ⟨k⟩) (f.hom.app ⟨k - 1⟩)

/-- The mapping cone on arrows. -/
def coneFunctor : Arrow Gr ⥤ Gr where
  obj := cone
  map φ := Discrete.natTrans fun k => ckMap (φ.left.app k) (φ.right.app k)
    (φ.left.app ⟨k.as - 1⟩) (φ.right.app ⟨k.as - 1⟩)
    (NatTrans.congr_app (Arrow.w φ) k).symm (NatTrans.congr_app (Arrow.w φ) _).symm
  map_id _ := by
    ext k ⟨y, _⟩
    induction y using QuotientAddGroup.induction_on
    rfl
  map_comp _ _ := by
    ext k ⟨y, _⟩
    induction y using QuotientAddGroup.induction_on
    rfl

/-- `S¹ ∧ −`: `(S¹ ∧ X)_k = X_{k-1}`. -/
abbrev susp : Gr ⥤ Gr := shiftEquiv.functor

/-- `Ω`: `(ΩX)_k = X_{1+k}`. -/
abbrev loop : Gr ⥤ Gr := shiftEquiv.inverse

/-- `π_k X = X_k`. -/
abbrev naive (k : ℤ) : Gr ⥤ AddCommGrpCat.{0} := (evaluation _ _).obj ⟨k⟩

/-- The morphism `a ⟶ b` of `Discrete ℤ` for `a = b`. -/
def dh {a b : Discrete ℤ} (h : a.as = b.as) : a ⟶ b := eqToHom (Discrete.ext h)

/-- The inclusion `D → coker b → ker a × coker b`. -/
def kcIncl {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : D ⟶ kc a b :=
  AddCommGrpCat.ofHom ((AddMonoidHom.inr _ _).comp (QuotientAddGroup.mk' _))

/-- The projection `ker a × coker b → A`. -/
def kcProj {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : kc a b ⟶ A :=
  AddCommGrpCat.ofHom (a.hom.ker.subtype.comp (AddMonoidHom.fst _ _))

/-- The inclusion `B → coker a → coker a × ker b`. -/
def ckIncl {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : B ⟶ ck a b :=
  AddCommGrpCat.ofHom ((AddMonoidHom.inl _ _).comp (QuotientAddGroup.mk' _))

/-- The projection `coker a × ker b → C`. -/
def ckProj {A B C D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : C ⟶ D) : ck a b ⟶ C :=
  AddCommGrpCat.ofHom (b.hom.ker.subtype.comp (AddMonoidHom.snd _ _))

/-- The inclusion `i : ΩY → F(f)`, `y ↦ (0, [y])`. -/
def fiberIncl : Arrow.rightFunc ⋙ loop ⟶ fibFunctor where
  app f := Discrete.natTrans fun k => kcIncl (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext (Subtype.ext (map_zero _).symm) rfl

/-- The projection `p : F(f) → X`, `(x, c) ↦ x`. -/
def fiberProj : fibFunctor ⟶ Arrow.leftFunc where
  app f := Discrete.natTrans fun k => kcProj (f.hom.app k) (f.hom.app ⟨1 + k.as⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- The inclusion `Y → C(f)`, `y ↦ ([y], 0)`. -/
def coneIncl : Arrow.rightFunc ⟶ coneFunctor where
  app f := Discrete.natTrans fun k => ckIncl (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    exact Prod.ext rfl (Subtype.ext (map_zero _).symm)

/-- The projection `C(f) → S¹ ∧ X`, `(c, x) ↦ x`. -/
def coneProj : coneFunctor ⟶ Arrow.leftFunc ⋙ susp where
  app f := Discrete.natTrans fun k => ckProj (f.hom.app k) (f.hom.app ⟨k.as - 1⟩)
  naturality _ _ _ := by
    ext k y
    rfl

/-- Transport of kernels along a morphism of degrees. -/
def kerTr {X Y : Gr} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) :
    (f.app a).hom.ker →+ (f.app b).hom.ker :=
  ((X.map g).hom.comp (f.app a).hom.ker.subtype).codRestrict _ fun x => by
    change f.app b (X.map g x.1) = 0
    rw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply, x.2, map_zero]

theorem kerTr_kerTr {X Y : Gr} (f : X ⟶ Y) {a b : Discrete ℤ} (g : a ⟶ b) (g' : b ⟶ a)
    (x : (f.app a).hom.ker) : kerTr f g' (kerTr f g x) = x := by
  refine Subtype.ext ?_
  change X.map g' (X.map g x.1) = x.1
  rw [← ConcreteCategory.comp_apply, ← X.map_comp, map_eq_map X _ (𝟙 _), X.map_id]
  rfl

/-- `F(f)_k → (Ω C(f))_k`, `(x, c) ↦ (-c, x)`. -/
def fiberToLoopConeApp (f : Arrow Gr) (k : Discrete ℤ) :
    kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) ⟶
      ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) :=
  AddCommGrpCat.ofHom (AddMonoidHom.prod ((-AddMonoidHom.id _).comp (AddMonoidHom.snd _ _))
    ((kerTr f.hom (dh (by simp only [add_sub_cancel_left]))).comp (AddMonoidHom.fst _ _)))

/-- The inverse of `fiberToLoopConeApp`, `(c, x) ↦ (x, -c)`. -/
def fiberToLoopConeInv (f : Arrow Gr) (k : Discrete ℤ) :
    ck (f.hom.app ⟨1 + k.as⟩) (f.hom.app ⟨1 + k.as - 1⟩) ⟶
      kc (f.hom.app k) (f.hom.app ⟨1 + k.as⟩) :=
  AddCommGrpCat.ofHom (AddMonoidHom.prod
    ((kerTr f.hom (dh (by simp only [add_sub_cancel_left]))).comp (AddMonoidHom.snd _ _))
    ((-AddMonoidHom.id _).comp (AddMonoidHom.fst _ _)))

/-- The comparison `F(f) → Ω C(f)`. -/
def fiberToLoopCone : fibFunctor ⟶ coneFunctor ⋙ loop where
  app f := Discrete.natTrans fun k => fiberToLoopConeApp f k
  naturality f g φ := by
    ext k ⟨x, c⟩
    induction c using QuotientAddGroup.induction_on
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change QuotientAddGroup.mk (-_) = QuotientAddGroup.mk (φ.right.app _ (-_))
      rw [map_neg]
    · exact (NatTrans.naturality_apply φ.left _ x.1).symm

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂ {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D) (w : ∀ x, b (a x) = 0)
    (h : ∀ y, b y = 0 → ∃ x, a x = y) : (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃)
    (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact) (h₂ : (ComposableArrows.mk₂ b c).Exact)
    (h₃ : (ComposableArrows.mk₂ c d).Exact) : (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- The part of `ℤ` in degree `j` of `F_m Sⁿ`: all of `ℤ` if `j = n - m`, else `0`. -/
def freeSub (m n : ℕ) (j : ℤ) : AddSubgroup ℤ where
  carrier := {z | j ≠ (n : ℤ) - m → z = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

/-- The free spectrum `F_m Sⁿ`: `ℤ` in degree `n - m`, `0` elsewhere. -/
def free (m n : ℕ) : Gr := Discrete.functor fun j => AddCommGrpCat.of (freeSub m n j)

/-- The generator of `(F_m Sⁿ)_{n-m} = ℤ`. -/
def freeGen (m n : ℕ) : freeSub m n ((n : ℤ) - m) := ⟨1, fun h => absurd rfl h⟩

/-- The map `F_m Sⁿ → X` classifying `x ∈ X_{n-m}`. -/
def freeMap (m n : ℕ) (X : Gr) (x : X.obj ⟨(n : ℤ) - m⟩) : free m n ⟶ X :=
  Discrete.natTrans fun j => AddCommGrpCat.ofHom
    { toFun := fun g => if h : j.as = (n : ℤ) - m then (g : ℤ) • X.map (dh h.symm) x else 0
      map_zero' := by split_ifs <;> simp only [ZeroMemClass.coe_zero, zero_smul]
      map_add' := fun g g' => by
        split_ifs <;> simp only [AddSubgroup.coe_add, add_smul, add_zero] }

/-- The graded model of the homotopy setting (see the module doc). -/
def gradedSetting : HomotopySetting.{0} Gr where
  naive := naive
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h := by
    have : ∀ k, IsIso (f.app k) := fun k => h k.as
    exact (NatIso.isIso_of_isIso_app f : IsIso f)
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive k _ _ f hf _ _ := by
    have : IsIso f := hf
    exact (inferInstance : IsIso ((naive k).map f))
  susp := susp
  loop := loop
  adj := shiftEquiv.toAdjunction
  stableEquivalence_susp f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (susp.map f))
  stableEquivalence_loop f hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (loop.map f))
  stableEquivalence_unit X := (inferInstance : IsIso (shiftEquiv.unit.app X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp k :=
    { app := fun X => X.map (dh (show k = 1 + k - 1 by omega))
      naturality := fun _ _ f => (f.naturality _).symm }
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app k X := by
    simp only [evaluation_obj_obj, Functor.comp_obj, Iso.refl_inv, NatTrans.id_app, Functor.id_obj,
      shiftEquiv, Equivalence.toAdjunction_unit, Equivalence.congrLeft_unitIso_hom_app]
    exact map_eq_map X _ _
  free := free
  freeClass m n X f := f.app ⟨(n : ℤ) - m⟩ (freeGen m n)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective m n X _ x := ⟨freeMap m n X x, by
    change (if h : (n : ℤ) - m = (n : ℤ) - m then ((1 : ℤ)) • X.map (dh h.symm) x else 0) = x
    rw [dif_pos rfl, one_smul, dh, eqToHom_refl, X.map_id]
    rfl⟩
  sphere := free 0 0
  sphereIso := Iso.refl _
  fiber := fibFunctor
  fiberIncl := fiberIncl
  fiberProj := fiberProj
  exact_naive_fiber k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _ (fun x => x.1.2) (fun y hy => ⟨(⟨y, hy⟩, 0), rfl⟩)
    · exact exact_mk₂ _ _
        (fun x => Prod.ext rfl ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩))
        (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.snd hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.2
        exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (fibFunctor.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := coneFunctor
  coneIncl := coneIncl
  coneProj := coneProj
  exact_naive_cone k X Y f := by
    refine exact_mk₄ _ _ _ _ ?_ ?_ ?_
    · exact exact_mk₂ _ _
        (fun x => Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩) rfl)
        (fun _ hy => (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.fst hy))
    · exact exact_mk₂ _ _ (fun _ => rfl) (fun z hz => by
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective z.1
        exact ⟨y, Prod.ext hy (Subtype.ext hz.symm)⟩)
    · exact exact_mk₂ _ _ (fun x => x.2.2) (fun y hy => ⟨(0, ⟨y, hy⟩), rfl⟩)
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (coneFunctor.map φ))
  fiberToLoopCone := fiberToLoopCone
  stableEquivalence_fiberToLoopCone f := by
    have : ∀ k, IsIso ((fiberToLoopCone.app f).app k) := fun k =>
      ⟨fiberToLoopConeInv f k, by
        ext ⟨x, c⟩
        exact Prod.ext (kerTr_kerTr _ _ _ x) (neg_neg c), by
        ext ⟨c, x⟩
        exact Prod.ext (neg_neg c) (kerTr_kerTr _ _ _ x)⟩
    exact (NatIso.isIso_of_isIso_app (fiberToLoopCone.app f) : IsIso _)
  map_fiberIncl_comp_fiberToLoopCone k f := by
    ext y
    exact Prod.ext rfl (Subtype.ext ((map_zero _).trans neg_zero.symm))
  map_fiberToLoopCone_comp_loop_map_coneProj k f := by
    ext x
    change (f.left.map (dh (show k = 1 + k - 1 by omega))) x.1.1 =
      (shiftEquiv.unit.app f.left).app ⟨k⟩ x.1.1
    simp only [Functor.id_obj, shiftEquiv, Functor.comp_obj, Equivalence.congrLeft_unitIso_hom_app,
      Equivalence.funInvIdAssoc_inv_app]
    rw [map_eq_map f.left (succEquiv.unit.app _) (dh (show k = 1 + k - 1 by omega))]
    rfl

/-- `τ≥0 X` in degree `k`: all of `X_k` for `k ≥ 0`, `0` for `k < 0`. -/
def coverSub (X : Gr) (k : Discrete ℤ) : AddSubgroup (X.obj k) where
  carrier := {x | k.as < 0 → x = 0}
  zero_mem' _ := rfl
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  neg_mem' ha h := by rw [ha h, neg_zero]

/-- The connective cover `τ≥0 X` of a graded group: `X` in degrees `≥ 0`, `0` below. -/
def coverObj (X : Gr) : Gr := Discrete.functor fun k => AddCommGrpCat.of (coverSub X ⟨k⟩)

/-- `τ≥0` on morphisms. -/
def coverMap {X Y : Gr} (f : X ⟶ Y) : coverObj X ⟶ coverObj Y :=
  Discrete.natTrans fun k => AddCommGrpCat.ofHom
    (((f.app k).hom.comp (coverSub X k).subtype).codRestrict (coverSub Y k) fun x h => by
      change f.app k x.1 = 0
      rw [x.2 h, map_zero])

/-- The functor `τ≥0`. -/
def cover : Gr ⥤ Gr where
  obj := coverObj
  map := coverMap

/-- The inclusion `τ≥0 X → X`. -/
def coverIncl : cover ⟶ 𝟭 Gr where
  app X := Discrete.natTrans fun k => AddCommGrpCat.ofHom (coverSub X k).subtype

/-- The connective cover in the graded model: the category `A` is the graded groups themselves,
`U` the identity, and `τ≥0 X → X` the inclusion of the degrees `≥ 0`. It kills `π_k` for `k < 0`
and is the identity on `π_k` for `k ≥ 0`. Not the source's `O`-algebras in `Sp_sS`. -/
def gradedConnectiveCover : gradedSetting.ConnectiveCover (𝟭 Gr) where
  cover := cover
  toSelf := coverIncl
  isNConnected_cover X k hk := by
    have : Subsingleton (coverSub X ⟨k⟩) :=
      ⟨fun a b => Subtype.ext ((a.2 (show k < 0 by omega)).trans (b.2 (show k < 0 by omega)).symm)⟩
    exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (coverSub X ⟨k⟩))
  isIso_map_toSelf X k hk := by
    refine ⟨AddCommGrpCat.ofHom
      { toFun := fun x => ⟨x, fun h => absurd h (not_lt.2 hk)⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }, ?_, ?_⟩
    · ext x
      rfl
    · ext x
      rfl

/-- The model is not the point: `π_0 𝕊 = ℤ` in the graded setting is nonzero. -/
theorem not_isZero_trueHomotopy_sphere :
    ¬ IsZero ((gradedSetting.trueHomotopy 0).obj gradedSetting.sphere) := fun h =>
  one_ne_zero (α := ℤ) (congrArg Subtype.val
    (ConcreteCategory.congr_hom (h.eq_of_src (𝟙 _) 0) (freeGen 0 0)))

/-- In the graded model, where `π_0 𝕊 = ℤ ≠ 0`, the sphere is `(-1)`-connected and not
`0`-connected.
Catalogue: ht-def-n-connected-spectrum. -/
theorem isNConnected_sphere :
    gradedSetting.IsNConnected (-1) gradedSetting.sphere ∧
      ¬ gradedSetting.IsNConnected 0 gradedSetting.sphere := by
  refine ⟨fun k hk => ?_, fun h => not_isZero_trueHomotopy_sphere (h 0 le_rfl)⟩
  have : Subsingleton (freeSub 0 0 k) :=
    ⟨fun a b => Subtype.ext ((a.2 (by omega)).trans (b.2 (by omega)).symm)⟩
  exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (freeSub 0 0 k))

/-- The graded group with `ℤ` in every degree. -/
def constZ : Gr := (Functor.const _).obj (AddCommGrpCat.of ℤ)

/-- The graded group with `ℤ` in every degree is not bounded below.
Catalogue: ht-def-bounded-below-spectrum. -/
theorem not_isBoundedBelow_constZ : ¬ gradedSetting.IsBoundedBelow constZ :=
  fun ⟨n, h⟩ => LambdaSetting.not_isZero_int (h n le_rfl)

/-- In the graded model, no connective cover `τ≥0 A → A` is an isomorphism at the graded group
with `ℤ` in every degree (nonzero in degree `-1`); `gradedConnectiveCover` is one such cover.
Catalogue: ht-con-connective-cover-2. -/
theorem not_isIso_toSelf_constZ (T : gradedSetting.ConnectiveCover (𝟭 Gr)) :
    ¬ IsIso (T.toSelf.app constZ) := fun _ =>
  LambdaSetting.not_isZero_int ((T.isNConnected_cover constZ (-1) le_rfl).of_iso
    (asIso ((gradedSetting.trueHomotopy (-1)).map ((𝟭 Gr).map (T.toSelf.app constZ)))).symm)

end

end SymmetricSpectrum.Connective.Sanity

end
