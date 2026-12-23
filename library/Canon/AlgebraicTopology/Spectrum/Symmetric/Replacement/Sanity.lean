import Canon.AlgebraicTopology.Spectrum.Symmetric.Replacement
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.SimplicialEnrichment.Sanity
import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.SymmetricSpectrum

/-- The symmetric spectrum with levels `Kₙ`, trivial `Σₙ`-actions and constant structure
maps. -/
def constStructure (K : ℕ → PointedSSet.{u}) : SSet.SymmetricSpectrum.{u} where
  X n := (K n).right
  base n := (K n).hom
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ n := toUnit _ ≫ (K (n + 1)).hom
  σ_base _ := by rw [← Category.assoc, comp_toUnit]
  σ_boundary _ := by rw [← Category.assoc, comp_toUnit]
  equivariant n m γ τ k x v := by
    have hpt : ∀ a b : (𝟙_ SSet.{u}).obj k, a = b := fun a b =>
      (SSet.yonedaEquiv (n := k.unop)).symm.injective (toUnit_unique _ _)
    cases m with
    | zero => rfl
    | succ m => exact congrArg (fun t => ((K (n + m + 1)).hom).app k t) (hpt _ _)

/-- The discrete simplicial set on `ℝ`, pointed at `0`. -/
noncomputable def realLevel : PointedSSet.{u} :=
  Under.mk ({ app _ := ↾fun _ => (⟨0⟩ : ULift.{u} ℝ), naturality _ _ _ := rfl } :
    𝟙_ SSet.{u} ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} ℝ) : SSet.{u}))

/-- A point in level `0` and the discrete `ℝ` in every level `≥ 1`. -/
noncomputable def realSpectrum : SSet.SymmetricSpectrum.{u} :=
  constStructure fun n =>
    Nat.rec (motive := fun _ => PointedSSet.{u}) (Under.mk (𝟙 (𝟙_ SSet.{u})))
      (fun _ _ => realLevel) n

/-- The unique map `X → ∗` to the trivial spectrum. -/
def toTrivialSpectrum (X : SSet.SymmetricSpectrum.{u}) : X ⟶ trivial.{u} where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

/-- `Map_{S∗}(K, ∗)` is a point, so any two maps into it agree. -/
lemma hom_ext_mappingSpace_trivial {K A : PointedSSet.{u}} (n : ℕ)
    (a b : A ⟶ PointedSSet.mappingSpace K (trivial.{u}.level n)) : a = b :=
  Under.UnderMorphism.ext (by ext k x; exact Subtype.ext (toUnit_unique _ _))

/-- Every symmetric spectrum has at least `ℵ₀` simplices (a basepoint in every level). -/
theorem aleph0_le_cardinality (X : SSet.SymmetricSpectrum.{u}) :
    Cardinal.aleph0 ≤ X.cardinality :=
  Cardinal.infinite_iff.mp (Infinite.of_injective (fun n : ℕ =>
    (⟨n, 0, SSet.yonedaEquiv (toUnit _ ≫ X.base n)⟩ : X.Simplices))
      fun _ _ h => congrArg Sigma.fst h)

/-- The trivial spectrum is countable. -/
theorem isCountable_trivial : trivial.{u}.IsCountable := by
  have : ∀ k : ℕ, Subsingleton ((𝟙_ SSet.{u}).obj (op ⦋k⦌)) := fun k =>
    ⟨fun a b => (SSet.yonedaEquiv (n := ⦋k⦌)).symm.injective (toUnit_unique _ _)⟩
  exact inferInstanceAs (Countable (Σ n : ℕ, Σ k : ℕ, (𝟙_ SSet.{u}).obj (op ⦋k⦌)))

/-- The trivial spectrum has exactly `ℵ₀` simplices (one in every level and degree). -/
theorem cardinality_trivial : trivial.{u}.cardinality = Cardinal.aleph0 :=
  le_antisymm (Cardinal.mk_le_aleph0_iff.mpr isCountable_trivial) (aleph0_le_cardinality _)

/-- A spectrum is countable iff its cardinality is `ℵ₀`. -/
theorem isCountable_iff_cardinality_eq (X : SSet.SymmetricSpectrum.{u}) :
    X.IsCountable ↔ X.cardinality = Cardinal.aleph0 :=
  ⟨fun h => le_antisymm (Cardinal.mk_le_aleph0_iff.mpr h) (aleph0_le_cardinality X),
    fun h => Cardinal.mk_le_aleph0_iff.mp h.le⟩

/-- A spectrum whose level `1` is uncountable is not countable, although level `0` is a point. -/
theorem not_isCountable_realSpectrum : ¬ realSpectrum.{u}.IsCountable := fun h => by
  have : Countable realSpectrum.{u}.Simplices := h
  have : Countable (ULift.{u} ℝ) := Function.Injective.countable
    (f := fun r : ULift.{u} ℝ =>
      (⟨1, 0, (show (realSpectrum.{u}.X 1).obj (op ⦋0⦌) from r)⟩ : realSpectrum.{u}.Simplices))
    fun a b hab => eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hab).2)).2
  exact Uncountable.not_countable (α := ℝ) (Countable.of_equiv _ Equiv.ulift)

end SSet.SymmetricSpectrum

namespace PointedSSet

/-- The first component of `Map⟨f,g⟩` is the restriction `f* : Map(V, X) → Map(U, X)`. -/
theorem cornerMap_hom_fst {U V X Y : PointedSSet.{u}} (f : U ⟶ V) (g : X ⟶ Y) :
    (cornerMap f g).hom ≫ (Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor f g).fst =
      mappingSpaceMap f (𝟙 X) :=
  (Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor f g).π_fst

/-- The corner map `Map⟨id_V, g⟩` is an isomorphism. -/
theorem isIso_cornerMap_id {V X Y : PointedSSet.{u}} (g : X ⟶ Y) :
    IsIso (cornerMap (𝟙 V) g).hom := by
  let P := Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor.{u} (𝟙 V) g
  have e : ∀ Z, (mappingSpaceFunctor.{u}.map (𝟙 V).op).app Z = 𝟙 _ := fun Z => by
    simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  refine ⟨⟨P.fst, P.π_fst.trans (e X), P.hom_ext ?_ ?_⟩⟩
  · change (P.fst ≫ P.π) ≫ P.fst = 𝟙 _ ≫ P.fst
    rw [Category.assoc, P.π_fst, e, Category.comp_id, Category.id_comp]
  · change (P.fst ≫ P.π) ≫ P.snd = 𝟙 _ ≫ P.snd
    rw [Category.assoc, P.π_snd, Category.id_comp, P.isPullback.w, e, Category.comp_id]

/-- If `g : X → Y` is null (through `∗`), then `Map(f, g) : Map(V, X) → Map(U, Y)` is null: every
`φ` goes to `g ∘ φ ∘ (f × Δ[k])`, the constant map at the basepoint. -/
theorem mappingSpaceMap_right_of_null {U V X Y : PointedSSet.{u}} (f : U ⟶ V) (g : X ⟶ Y)
    (hg : g.right = toUnit _ ≫ Y.hom) :
    (mappingSpaceMap f g).right = toUnit _ ≫ (mappingSpace U Y).hom := by
  ext k φ
  apply Subtype.ext
  change (f.right ▷ _) ≫ φ.1 ≫ g.right = toUnit _ ≫ Y.hom
  rw [hg, comp_toUnit_assoc, comp_toUnit_assoc]

end PointedSSet

namespace SSet.SymmetricSpectrum.CornerHom

variable {U V : PointedSSet.{u}} {X Y : SSet.SymmetricSpectrum.{u}} {f : U ⟶ V} {g : X ⟶ Y}

/-- `Hom⟨f,g⟩` is determined by its levels `Map⟨f, gₙ⟩`. -/
theorem hom_unique (c : CornerHom f g) (h : c.powVX.spectrum ⟶ c.target)
    (hh : ∀ n, Under.homMk (Hom.app h n) (h.base n) ≫ (c.iso n).hom = (c.powVX.iso n).hom ≫
      (PointedSSet.cornerMap f (Under.homMk (Hom.app g n) (g.base n) :
        X.level n ⟶ Y.level n)).hom) : h = c.hom :=
  Hom.ext (funext fun n => congrArg (fun φ => CommaMorphism.right φ)
    ((cancel_mono (c.iso n).hom).mp ((hh n).trans (c.hom_app n).symm)))

/-- `Hom⟨id_V, g⟩` is levelwise an isomorphism. -/
theorem isIso_app_of_id (c : CornerHom (𝟙 V) g) (n : ℕ) : IsIso (Hom.app c.hom n) := by
  have h2 : IsIso ((c.powVX.iso n).hom ≫ (PointedSSet.cornerMap (𝟙 V) (Under.homMk (Hom.app g n)
      (g.base n) : X.level n ⟶ Y.level n)).hom) := IsIso.comp_isIso' inferInstance
    (PointedSSet.isIso_cornerMap_id (V := V) _)
  rw [← c.hom_app n] at h2
  have h3 : IsIso ((Under.homMk (Hom.app c.hom n) (c.hom.base n) :
      c.powVX.spectrum.level n ⟶ c.target.level n) ≫ (c.iso n).hom) := h2
  have := IsIso.of_isIso_comp_right (Under.homMk (Hom.app c.hom n) (c.hom.base n) :
    c.powVX.spectrum.level n ⟶ c.target.level n) (c.iso n).hom
  exact inferInstanceAs (IsIso ((Under.forget _).map (Under.homMk (Hom.app c.hom n)
    (c.hom.base n) : c.powVX.spectrum.level n ⟶ c.target.level n)))

/-- Non-vacuity: `Hom⟨f, id_∗⟩` exists at the trivial spectrum (powers, pullback, map all `∗`). -/
theorem nonempty_trivial (f : U ⟶ V) : Nonempty (CornerHom f (𝟙 trivial.{u})) := by
  obtain ⟨PV⟩ := SimplicialEnrichment.Sanity.Power.nonempty_trivial V
  obtain ⟨PU⟩ := SimplicialEnrichment.Sanity.Power.nonempty_trivial U
  let P := fun n : ℕ => Functor.PullbackObjObj.ofHasPullback PointedSSet.mappingSpaceFunctor f
    (Under.homMk (Hom.app (𝟙 trivial.{u}) n) (Hom.base (𝟙 trivial.{u}) n) :
      trivial.{u}.level n ⟶ trivial.{u}.level n)
  have hP : ∀ n {A : PointedSSet.{u}} (a b : A ⟶ (P n).pt), a = b := fun n _ a b =>
    (P n).hom_ext (hom_ext_mappingSpace_trivial n _ _) (hom_ext_mappingSpace_trivial n _ _)
  exact ⟨{ powVX := PV, powUX := PU, powVY := PV, target := trivial
           iso := fun n =>
             { hom := Under.homMk (P n).pt.hom (Category.id_comp _)
               inv := Under.homMk (toUnit _) (toUnit_unique _ _)
               hom_inv_id := Under.UnderMorphism.ext (toUnit_unique _ _)
               inv_hom_id := hP n _ _ }
           fst := fromTrivial _
           snd := fromTrivial _
           fst_app := fun n => hom_ext_mappingSpace_trivial n _ _
           snd_app := fun n => hom_ext_mappingSpace_trivial n _ _
           hom := toTrivialSpectrum _
           hom_app := fun n => hP n _ _ }⟩

end SSet.SymmetricSpectrum.CornerHom

namespace SymmetricSpectrum.ReplacementSetting

/-- The reduced cone `C(id)` on a point is a point. -/
lemma mappingCone_punit_eq
    (q : ContinuousMap.ReducedCone (ContinuousMap.id PUnit.{w + 1}) PUnit.unit) :
    q = Quot.mk _ (.inr PUnit.unit) := by
  induction q using Quot.ind with
  | mk x => cases x with
    | inl _ => exact Quot.sound (.inr (.inl ⟨rfl, rfl⟩))
    | inr _ => rfl

/-- The identity setting on a category with an initial object: every level a point,
`F_mSⁿ = ⊥`, `C = sh = Ω = 𝟭` and `λ̃ = 𝟙`. -/
noncomputable def idSetting (C : Type u) [Category.{v} C] [HasInitial C] :
    ReplacementSetting.{u, v, w} C where
  level _ := (Functor.const C).obj (TopCat.of PUnit.{w + 1})
  base _ _ := PUnit.unit
  map_base _ _ _ _ := rfl
  act _ _ _ := ContinuousMap.id _
  act_natural _ _ _ _ _ _ := rfl
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  σ _ _ := ContinuousMap.const _ PUnit.unit
  σ_base _ _ _ := rfl
  σ_infty _ _ _ := rfl
  σ_natural _ _ _ _ _ _ := rfl
  free _ _ := ⊥_ C
  freeEquiv _ _ X :=
    { toFun _ := ⟨ContinuousMap.const _ PUnit.unit, rfl⟩
      invFun _ := initial.to X
      left_inv _ := initial.hom_ext _ _
      right_inv _ := rfl }
  freeEquiv_comp _ _ _ _ _ _ := rfl
  lambda _ _ := initial.to _
  lambda_spec _ _ _ _ := rfl
  cone := 𝟭 C
  coneIncl := 𝟙 _
  contractible_cone _ _ := inferInstanceAs (ContractibleSpace PUnit)
  coneLevel _ _ :=
    { toFun _ := Quot.mk _ (.inr PUnit.unit)
      invFun _ := PUnit.unit
      left_inv _ := rfl
      right_inv q := (mappingCone_punit_eq q).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  coneLevel_coneIncl _ _ _ := rfl
  coneLevel_natural _ _ _ _ _ _ := (mappingCone_punit_eq _).symm
  coneLevel_σ _ _ _ _ _ := (mappingCone_punit_eq _).symm
  shift := 𝟭 C
  shiftLevel _ _ := Homeomorph.refl _
  shiftLevel_natural _ _ _ _ _ := rfl
  loop := 𝟭 C
  loopLevel _ _ :=
    { toFun _ := ⟨ContinuousMap.const _ PUnit.unit, rfl⟩
      invFun _ := PUnit.unit
      left_inv _ := rfl
      right_inv _ := rfl }
  loopLevel_natural _ _ _ _ _ := rfl
  lambdaTilde := 𝟙 _
  lambdaTilde_spec _ _ _ _ := rfl
  continuous_loopLevel _ _ := continuous_const
  continuous_loopLevel_symm _ _ := @continuous_const _ _ (TopologicalSpace.compactlyGenerated _)
    (TopologicalSpace.compactlyGenerated _) PUnit.unit
  act_base _ _ _ := rfl
  iter_equivariant _ _ _ _ _ _ _ := rfl
  cone_act _ _ _ _ _ := (mappingCone_punit_eq _).symm
  shift_σ _ _ _ _ := rfl
  shift_act _ _ _ _ := rfl
  loop_σ _ _ _ _ _ := rfl
  loop_act _ _ _ _ _ := rfl

section Ties

variable {C : Type u} [Category.{v} C] (S : ReplacementSetting.{u, v, w} C)

/-- The structure map of `sh (sh X)` is `σₘ₊₂` under `(sh (sh X))ₘ = (sh X)ₘ₊₁ = Xₘ₊₂`. -/
theorem shift_shift_σ (m : ℕ) (X : C) (x : (S.level m).obj (S.shift.obj (S.shift.obj X)))
    (t : OnePoint.sphere 1) :
    S.shiftLevel (m + 2) X (S.shiftLevel (m + 1) (S.shift.obj X)
      (S.σ m (S.shift.obj (S.shift.obj X)) (x, t))) =
        S.σ (m + 2) X (S.shiftLevel (m + 1) X (S.shiftLevel m (S.shift.obj X) x), t) := by
  rw [S.shift_σ, S.shift_σ]

/-- In levels `≥ 1` the basepoint of `ΩX` is the constant loop: by the structure map of `ΩX`
at `(∗, ∞)`. -/
theorem loopLevel_base_succ (m : ℕ) (X : C) (s : OnePoint.sphere 1) :
    (S.loopLevel (m + 1) X (S.base (m + 1) (S.loop.obj X))).1 s = S.base (m + 1) X := by
  have h := S.loop_σ m X (S.base m (S.loop.obj X)) OnePoint.infty s
  rw [S.σ_base, S.σ_infty] at h
  exact h

/-- Level `m` of the unit `Y → S|Y|` is `Yₘ → Sing|Yₘ| ≅ Sing(|Y|ₘ) ≅ (S|Y|)ₘ`. -/
theorem unit_app_level (R : S.Realization) (m : ℕ) (Y : SSet.SymmetricSpectrum.{w}) :
    SSet.SymmetricSpectrum.Hom.app (R.adj.unit.app Y) m = sSetTopAdj.unit.app (Y.X m) ≫
      TopCat.toSSet.map (R.realLevel m Y).inv ≫ (R.singLevel m (R.real.obj Y)).inv := by
  rw [← R.unit_level m Y]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- `|γ|` on `|Yₘ|` is `γ` on `|Y|ₘ`, read back through `|Y|ₘ ≅ |Yₘ|`. -/
theorem realLevel_inv_act (R : S.Realization) (m : ℕ) (Y : SSet.SymmetricSpectrum.{w})
    (γ : Equiv.Perm (Fin m)) (y : SSet.toTop.obj (Y.X m)) :
    (R.realLevel m Y).inv (SSet.toTop.map (Y.act m γ).hom y) =
      S.act m (R.real.obj Y) γ ((R.realLevel m Y).inv y) := by
  have h := R.realLevel_act m Y γ ((R.realLevel m Y).inv y)
  rw [Iso.inv_hom_id_apply] at h
  rw [← h, Iso.hom_inv_id_apply]

end Ties

variable {C : Type u} [Category.{v} C] (S : ReplacementSetting.{u, v, w} C) [HasPushouts C]

/-- A map `K_{m,n} → X` is a map `φ : F_mSⁿ → X` with a null-homotopy `H` of `φ ∘ λⁿₘ`. -/
theorem nonempty_K_hom_equiv (m n : ℕ) (X : C) : Nonempty ((S.K m n ⟶ X) ≃
    {p : (S.free m n ⟶ X) × (S.cone.obj (S.free (m + 1) (n + 1)) ⟶ X) //
      S.coneIncl.app _ ≫ p.2 = S.lambda m n ≫ p.1}) :=
  ⟨{ toFun := fun φ => ⟨(pushout.inr _ _ ≫ φ, pushout.inl _ _ ≫ φ), pushout.condition_assoc φ⟩
     invFun := fun p => pushout.desc p.1.2 p.1.1 p.2
     left_inv := fun _ => pushout.hom_ext (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
     right_inv := fun _ => Subtype.ext (Prod.ext (pushout.inr_desc _ _ _)
       (pushout.inl_desc _ _ _)) }⟩

/-- The composite `F_{m+1}S^{n+1} → F_mSⁿ → K_{m,n}` extends over the cone. -/
theorem lambda_comp_inr_null (m n : ℕ) : ∃ h : S.cone.obj (S.free (m + 1) (n + 1)) ⟶ S.K m n,
    S.coneIncl.app _ ≫ h = S.lambda m n ≫ pushout.inr _ _ :=
  ⟨pushout.inl _ _, pushout.condition⟩

omit [HasPushouts C] in
/-- The pinned cone is based: the basepoint of `(CA)ₘ` is the cone point `[∗]` of `C(id_{Aₘ})`. -/
theorem coneLevel_base (m : ℕ) (A : C) :
    S.coneLevel m A (S.base m (S.cone.obj A)) = ContinuousMap.mappingConeIncl _ _ (S.base m A) := by
  rw [← S.coneLevel_coneIncl]
  exact congrArg (S.coneLevel m A) (S.map_base m _).symm

/-- For `f : K_{m,n} → X`, the adjoint `S^{n+1} → Xₘ₊₁` of `F_{m+1}S^{n+1} → F_mSⁿ → K_{m,n} → X`
is null-homotopic: it factors through the contractible level `(C F_{m+1}S^{n+1})ₘ₊₁`. -/
theorem lambda_comp_inr_homotopic_const (m n : ℕ) (X : C) (f : S.K m n ⟶ X) :
    ContinuousMap.Homotopic (S.freeEquiv (m + 1) (n + 1) X (S.lambda m n ≫ pushout.inr _ _ ≫ f)).1
      (ContinuousMap.const _ (S.base (m + 1) X)) := by
  let P := (S.level (m + 1)).obj (S.cone.obj (S.free (m + 1) (n + 1)))
  have := S.contractible_cone (m + 1) (S.free (m + 1) (n + 1))
  obtain ⟨y, hy⟩ := id_nullhomotopic P
  have hP : (ContinuousMap.id P).Homotopic (ContinuousMap.const P (S.base (m + 1) _)) :=
    hy.trans ((ContinuousMap.homotopic_const_iff).mpr (PathConnectedSpace.joined _ _))
  have h := (ContinuousMap.Homotopic.refl ((S.level (m + 1)).map (pushout.inl _ _ ≫ f)).hom).comp
    (hP.comp (ContinuousMap.Homotopic.refl
      (S.freeEquiv (m + 1) (n + 1) _ (S.coneIncl.app (S.free (m + 1) (n + 1)))).1))
  have hc : S.lambda m n ≫ pushout.inr _ _ ≫ f = S.coneIncl.app _ ≫ pushout.inl _ _ ≫ f :=
    (pushout.condition_assoc f).symm
  rw [hc, S.freeEquiv_comp]
  convert h using 1
  · rfl
  · ext x
    exact (S.map_base (m + 1) _).symm

omit [HasPushouts C] in
/-- `λ̃` recovers the structure map: `σₘ(x, t) = χ_{m,1}⁻¹ · λ̃_X(x)(t)`, reading `λ̃_X(x)` in
`Map∗(S¹, (sh X)ₘ)` and `(sh X)ₘ = Xₘ₊₁`. A null `λ̃` therefore forces every `σₘ` to be null. -/
theorem σ_eq_act_lambdaTilde (m : ℕ) (X : C) (x : (S.level m).obj X) (t : OnePoint.sphere 1) :
    S.σ m X (x, t) = S.act (m + 1) X (Equiv.Perm.blockShuffle m 1)⁻¹ (S.shiftLevel m X
      ((S.loopLevel m (S.shift.obj X) ((S.level m).map (S.lambdaTilde.app X) x)).1 t)) := by
  rw [S.lambdaTilde_spec, Homeomorph.apply_symm_apply, ← ContinuousMap.comp_apply, ← S.act_mul,
    inv_mul_cancel, S.act_one, ContinuousMap.id_apply]

/-- The adjoint `σ̃ₘ : Xₘ → ΩXₘ₊₁ = Map∗(S¹, Xₘ₊₁)` of the structure map `σₘ`. -/
def sigmaTilde (m : ℕ) (X : C) : C((S.level m).obj X,
    {γ : C(OnePoint.sphere 1, (S.level (m + 1)).obj X) // γ OnePoint.infty = S.base (m + 1) X}) :=
  ⟨fun x => ⟨(S.σ m X).curry x, S.σ_infty m X x⟩, (S.σ m X).curry.continuous.subtype_mk _⟩

/-- The representing map of `K_{m,n}` into the homotopy fibre of `σ̃ₘ`: a map `f : K_{m,n} → X`
gives a based map `Sⁿ → F(σ̃ₘ)` lifting the adjoint `φ : Sⁿ → Xₘ` of `F_mSⁿ → K_{m,n} → X`; at `x`
the path `t ↦ (s ↦ f(t ∧ λ(x ∧ s)))` runs through the pinned cone from `∗` to `σ̃ₘ(φ x)`. -/
theorem exists_homotopyFiber_lift (m n : ℕ) (X : C) (f : S.K m n ⟶ X) :
    ∃ ψ : C(OnePoint.sphere n, ContinuousMap.HomotopyFiber (S.sigmaTilde m X) (S.base m X)),
      ψ OnePoint.infty = ⟨(ContinuousMap.const _ (S.sigmaTilde m X (S.base m X)), S.base m X),
        rfl, rfl⟩ ∧
      (ContinuousMap.homotopyFiberProj _ _).comp ψ =
        (S.freeEquiv m n X (pushout.inr _ _ ≫ f)).1 := by
  let F' := S.free (m + 1) (n + 1)
  let ι := (S.freeEquiv (m + 1) (n + 1) F' (𝟙 _)).1
  let g := ((S.level (m + 1)).map (pushout.inl _ _ ≫ f)).hom
  let e := (S.coneLevel (m + 1) F').symm
  let φ := (S.freeEquiv m n X (pushout.inr _ _ ≫ f)).1
  let H : C((OnePoint.sphere n × unitInterval) × OnePoint.sphere 1, (S.level (m + 1)).obj X) :=
    ⟨fun p => g (e (Quot.mk _ (.inl (p.1.2, ι (OnePoint.sphereSmash n 1 (p.1.1, p.2)))))),
      g.continuous.comp (e.continuous.comp (continuous_quot_mk.comp (continuous_inl.comp
        ((continuous_snd.comp continuous_fst).prodMk (ι.continuous.comp
          ((OnePoint.sphereSmash n 1).continuous.comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))))))⟩
  have hH : ∀ x t s, H ((x, t), s) =
      g (e (Quot.mk _ (.inl (t, ι (OnePoint.sphereSmash n 1 (x, s)))))) := fun _ _ _ => rfl
  have hg : g (S.base (m + 1) (S.cone.obj F')) = S.base (m + 1) X := S.map_base _ _
  have he0 : ∀ a, e (Quot.mk _ (.inl (0, a))) = S.base (m + 1) (S.cone.obj F') := fun a => by
    apply (S.coneLevel (m + 1) F').injective
    rw [Homeomorph.apply_symm_apply, coneLevel_base]
    exact Quot.sound (.inl ⟨rfl, rfl⟩)
  have heb : ∀ t, e (Quot.mk _ (.inl (t, S.base (m + 1) F'))) =
      S.base (m + 1) (S.cone.obj F') := fun t => by
    apply (S.coneLevel (m + 1) F').injective
    rw [Homeomorph.apply_symm_apply, coneLevel_base]
    exact Quot.sound (.inr (.inl ⟨rfl, rfl⟩))
  have he1 : ∀ a, e (Quot.mk _ (.inl (1, a))) = (S.level (m + 1)).map (S.coneIncl.app F') a :=
    fun a => by
      apply (S.coneLevel (m + 1) F').injective
      rw [Homeomorph.apply_symm_apply, coneLevel_coneIncl]
      exact Quot.sound (.inr (.inr ⟨rfl, rfl⟩))
  have hι : ι OnePoint.infty = S.base (m + 1) F' := (S.freeEquiv (m + 1) (n + 1) F' (𝟙 _)).2
  have hsm : ∀ x, OnePoint.sphereSmash n 1 (x, OnePoint.infty) = OnePoint.infty := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe _ => rfl
  have hφ : ∀ x, (S.level m).map (pushout.inr _ _ ≫ f)
      ((S.freeEquiv m n (S.free m n) (𝟙 _)).1 x) = φ x := fun x => by
    have := S.freeEquiv_comp m n (𝟙 _) (pushout.inr _ _ ≫ f)
    rw [Category.id_comp] at this
    exact (DFunLike.congr_fun this x).symm
  have hlam : ∀ x s, g ((S.level (m + 1)).map (S.coneIncl.app F')
      (ι (OnePoint.sphereSmash n 1 (x, s)))) = S.σ m X (φ x, s) := fun x s => by
    have hc : S.lambda m n ≫ pushout.inr _ _ ≫ f =
        𝟙 F' ≫ S.coneIncl.app F' ≫ pushout.inl _ _ ≫ f := by
      rw [Category.id_comp]; exact (pushout.condition_assoc f).symm
    have h3 := DFunLike.congr_fun (S.freeEquiv_comp (m + 1) (n + 1) (S.lambda m n)
      (pushout.inr _ _ ≫ f)) (OnePoint.sphereSmash n 1 (x, s))
    rw [ContinuousMap.comp_apply, S.lambda_spec, S.σ_natural, hφ, hc, S.freeEquiv_comp,
      ContinuousMap.comp_apply, Functor.map_comp] at h3
    exact h3
  have hb : ∀ p, H.curry p OnePoint.infty = S.base (m + 1) X := fun p => by
    change H ((p.1, p.2), _) = _
    rw [hH, hsm, hι, heb, hg]
  let Γ : C(OnePoint.sphere n, C(unitInterval, {γ : C(OnePoint.sphere 1, (S.level (m + 1)).obj X) //
      γ OnePoint.infty = S.base (m + 1) X})) :=
    ContinuousMap.curry ⟨fun p => ⟨H.curry p, hb p⟩, H.curry.continuous.subtype_mk hb⟩
  have hΓ : ∀ x t s, (Γ x t).1 s = H ((x, t), s) := fun _ _ _ => rfl
  have h0 : ∀ x, Γ x 0 = S.sigmaTilde m X (S.base m X) := fun x => by
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    rw [hΓ, hH, he0, hg]
    exact (S.σ_base m X s).symm
  have h1 : ∀ x, Γ x 1 = S.sigmaTilde m X (φ x) := fun x => by
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    rw [hΓ, hH, he1, hlam]
    rfl
  refine ⟨⟨fun x => ⟨(Γ x, φ x), h0 x, h1 x⟩,
    (Γ.continuous.prodMk φ.continuous).subtype_mk _⟩, ?_, ContinuousMap.ext fun _ => rfl⟩
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => Subtype.ext
    (ContinuousMap.ext fun s => ?_)) (S.freeEquiv m n X _).2)
  change H ((OnePoint.infty, t), s) = S.σ m X (S.base m X, s)
  rw [hH, S.σ_base]
  change g (e (Quot.mk _ (.inl (t, ι OnePoint.infty)))) = _
  rw [hι, heb, hg]

variable [HasCoproducts.{v} C]

/-- Every map `f : K_{m,n} → X` becomes null in `GX`: `i_X ∘ f` extends over the cone. -/
theorem exists_cone_extension_G (X : C) (m n : ℕ) (f : S.K m n ⟶ X) :
    ∃ h : S.cone.obj (S.K m n) ⟶ S.G.obj X,
      S.coneIncl.app _ ≫ h = f ≫ (S.coneOffι fun p : ℕ × ℕ => S.K p.1 p.2).app X := by
  let W := ∐ fun p : Σ i : ℕ × ℕ, S.K i.1 i.2 ⟶ X => S.K p.1.1 p.1.2
  let ev : W ⟶ X := Sigma.desc fun p : Σ i : ℕ × ℕ, S.K i.1 i.2 ⟶ X => p.2
  let ι := Sigma.ι (fun p : Σ i : ℕ × ℕ, S.K i.1 i.2 ⟶ X => S.K p.1.1 p.1.2) ⟨(m, n), f⟩
  have h1 := S.coneIncl.naturality_assoc ι (pushout.inl (S.coneIncl.app W) ev)
  have h2 := pushout.condition (f := S.coneIncl.app W) (g := ev)
  exact ⟨S.cone.map ι ≫ pushout.inl _ _,
    h1.symm.trans ((congrArg (ι ≫ ·) h2).trans (Sigma.ι_desc_assoc _ _ _))⟩

variable [HasColimitsOfShape ℕ C]

/-- Every map `K_{m,n} → GᵏX` becomes null in `G^∞X`. -/
theorem exists_cone_extension_gInfty (X : C) (k m n : ℕ) (f : S.K m n ⟶ (S.gSeq.obj k).obj X) :
    ∃ h : S.cone.obj (S.K m n) ⟶ S.gInfty.obj X,
      S.coneIncl.app _ ≫ h = f ≫ (colimit.ι S.gSeq k).app X := by
  obtain ⟨h, hh⟩ := S.exists_cone_extension_G ((S.gSeq.obj k).obj X) m n f
  have hm : (S.gSeq.map (homOfLE (Nat.le_add_right k 1))).app X =
      (S.coneOffι fun p : ℕ × ℕ => S.K p.1 p.2).app ((S.gPow k).obj X) := by
    simp only [gSeq, Functor.ofSequence_map_homOfLE_succ]
    exact Category.id_comp _
  have hw := NatTrans.congr_app (colimit.w S.gSeq (homOfLE (Nat.le_add_right k 1))) X
  rw [NatTrans.comp_app, hm] at hw
  exact ⟨h ≫ (colimit.ι S.gSeq (k + 1)).app X, ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (colimit.ι S.gSeq (k + 1)).app X) hh)).trans
      ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) hw))⟩

/-- In full: if `K_{m,n}` is compact relative to the tower `X → GX → G²X → ⋯` (maps
out of it commute with its colimit), every map `K_{m,n} → G^∞X` is null: it extends over the cone
`C K_{m,n}`. -/
theorem exists_cone_extension_gInfty_of_preserves (X : C) (m n : ℕ)
    [PreservesColimit (S.gSeq ⋙ (evaluation C C).obj X) (coyoneda.obj (op (S.K m n)))]
    (f : S.K m n ⟶ S.gInfty.obj X) :
    ∃ h : S.cone.obj (S.K m n) ⟶ S.gInfty.obj X, S.coneIncl.app _ ≫ h = f := by
  have hX : IsColimit (((evaluation C C).obj X).mapCocone (colimit.cocone S.gSeq)) :=
    isColimitOfPreserves _ (colimit.isColimit _)
  have hK := isColimitOfPreserves (coyoneda.obj (op (S.K m n))) hX
  obtain ⟨k, f', hf'⟩ := Types.jointly_surjective _ hK f
  obtain ⟨h, hh⟩ := S.exists_cone_extension_gInfty X k m n f'
  exact ⟨h, hh.trans hf'⟩

/-- In the identity setting (`C = sh = Ω = 𝟭`, `λ̃ = 𝟙`) every map of the tower is an
isomorphism, so `η_X : X → QX` is an isomorphism. -/
theorem isIso_η_idSetting (C : Type u) [Category.{v} C] [HasInitial C] [HasPushouts C]
    [HasCoproducts.{v} C] [HasColimitsOfShape ℕ C] (X : C) :
    IsIso ((idSetting.{u, v, w} C).η.app X : X ⟶ (idSetting.{u, v, w} C).Q.obj X) := by
  let S := idSetting.{u, v, w} C
  have hsucc : ∀ k, IsIso (S.gSeq.map (homOfLE (Nat.le_add_right k 1))) := fun k => by
    simp only [gSeq, Functor.ofSequence_map_homOfLE_succ]
    have hY : ∀ Y, IsIso ((S.coneOffι fun p : ℕ × ℕ => S.K p.1 p.2).app Y) := fun Y =>
      inferInstanceAs (IsIso (pushout.inr (𝟙 _) _))
    have : ∀ Y, IsIso ((Functor.whiskerLeft (S.gPow k)
        (S.coneOffι fun p : ℕ × ℕ => S.K p.1 p.2)).app Y) := fun Y => hY _
    have : IsIso (Functor.whiskerLeft (S.gPow k) (S.coneOffι fun p : ℕ × ℕ => S.K p.1 p.2)) :=
      NatIso.isIso_of_isIso_app _
    exact IsIso.comp_isIso' (Iso.isIso_inv _) this
  have hc : S.gSeq.IsEventuallyConstantFrom 0 := fun j φ => by
    induction j with
    | zero => rw [Subsingleton.elim φ (𝟙 _), CategoryTheory.Functor.map_id]; infer_instance
    | succ j ih =>
      rw [Subsingleton.elim φ (homOfLE (Nat.zero_le j) ≫ homOfLE (Nat.le_add_right j 1)),
        CategoryTheory.Functor.map_comp]
      have := ih (homOfLE (Nat.zero_le j))
      have := hsucc j
      infer_instance
  have : IsIso (colimit.ι S.gSeq 0) := hc.isIso_ι_of_isColimit (colimit.isColimit _)
  change IsIso ((colimit.ι S.gSeq 0).app X ≫ 𝟙 _ ≫ 𝟙 _)
  infer_instance

/-- `η_X` factors through every stage `GᵏX` of the tower, into `QX`. -/
theorem η_factors (X : C) (k : ℕ) : ∃ φ : (S.gSeq.obj k).obj X ⟶ S.Q.obj X,
    (S.gSeq.map (homOfLE (Nat.zero_le k))).app X ≫ φ = S.η.app X := by
  refine ⟨(colimit.ι S.gSeq k).app X ≫ S.lambdaTilde.app _, ?_⟩
  have hw := NatTrans.congr_app (colimit.w S.gSeq (homOfLE (Nat.zero_le k))) X
  rw [NatTrans.comp_app] at hw
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.lambdaTilde.app _) hw).trans ?_)
  rw [η, gInftyι]
  exact congrArg ((colimit.ι S.gSeq 0).app X ≫ ·) (Category.id_comp _).symm

/-- `η` for spectra of simplicial sets is the adjunct of `η_{|X|}` under `|−| ⊣ S` (for the identity
adjunction it would be `η` itself). -/
theorem simplicialη_app_eq_homEquiv (R : S.Realization) (X : SSet.SymmetricSpectrum.{w}) :
    (S.simplicialη R).app X = R.adj.homEquiv _ _ (S.η.app (R.real.obj X)) := by
  rw [Adjunction.homEquiv_unit]
  rfl

end SymmetricSpectrum.ReplacementSetting

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  PointedSSet

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Replacement

/-- The pointed simplicial set `S⁰`, discrete on two points, based at `false`. -/
def sphereZero : PointedSSet.{u} :=
  Under.mk ({ app _ := ↾fun _ => (⟨false⟩ : ULift.{u} Bool), naturality _ _ _ := rfl } :
    𝟙_ SSet.{u} ⟶ ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool) : SSet.{u}))

section Sphere

variable (Y : PointedSSet.{u})

lemma mapSimplex_ext {K : PointedSSet.{u}} {k : SimplexCategoryᵒᵖ}
    {φ ψ : (mappingSpaceObj K Y).obj k}
    (h : ∀ j (a : K.right.obj j) (θ : (SSet.stdSimplex.obj k.unop).obj j),
      φ.1.app j (a, θ) = ψ.1.app j (a, θ)) : φ = ψ := by
  apply Subtype.ext
  apply NatTrans.ext
  funext j
  ext ⟨a, θ⟩
  exact h j a θ

/-- A `k`-simplex `y` of `Y` as the map `S⁰ × Δ[k] → Y`, `(1, θ) ↦ θ*y`, `(0, θ) ↦ ∗`. -/
def toMapSimplex (k : SimplexCategoryᵒᵖ) (y : Y.right.obj k) :
    (mappingSpaceObj sphereZero Y).obj k :=
  ⟨{ app j := ↾fun p => if p.1.down then ((SSet.yonedaEquiv (n := k.unop)).symm y).app j p.2
        else (toUnit _ ≫ Y.hom).app j p.2
     naturality j j' θ := by
       ext p
       change (if p.1.down then _ else _) = Y.right.map θ (if p.1.down then _ else _)
       split_ifs
       · exact NatTrans.naturality_apply ((SSet.yonedaEquiv (n := k.unop)).symm y) θ p.2
       · exact NatTrans.naturality_apply (toUnit _ ≫ Y.hom) θ p.2 }, by
    ext j p
    rfl⟩

/-- A `k`-simplex of `Map_{S∗}(S⁰, Y)` read at the non-base point, a `k`-simplex of `Y`. -/
def ofMapSimplex (k : SimplexCategoryᵒᵖ) (φ : (mappingSpaceObj sphereZero Y).obj k) :
    Y.right.obj k :=
  φ.1.app k (⟨true⟩, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 k.unop))

lemma ofMap_toMap (k : SimplexCategoryᵒᵖ) (y : Y.right.obj k) :
    ofMapSimplex Y k (toMapSimplex Y k y) = y := by
  change Y.right.map
    (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 k.unop))).op y = y
  rw [Equiv.apply_symm_apply, op_id, Functor.map_id_apply]

lemma stdSimplex_map_id {k j : SimplexCategoryᵒᵖ} (θ : (SSet.stdSimplex.obj k.unop).obj j) :
    (SSet.stdSimplex.obj k.unop).map (SSet.stdSimplex.objEquiv.{u} θ).op
      (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 k.unop)) = θ := by
  apply SSet.stdSimplex.objEquiv.{u}.injective
  exact Category.comp_id (SSet.stdSimplex.objEquiv.{u} θ)

lemma toMap_ofMap (k : SimplexCategoryᵒᵖ) (φ : (mappingSpaceObj sphereZero Y).obj k) :
    toMapSimplex Y k (ofMapSimplex Y k φ) = φ := by
  refine mapSimplex_ext Y fun j ⟨b⟩ θ => ?_
  cases b
  · have h := φ.2
    change sphereZero.hom ▷ _ ≫ φ.1 = toUnit _ ≫ Y.hom at h
    exact (congrArg (fun ψ => ψ.app j (PUnit.unit, θ)) h).symm
  · refine (NatTrans.naturality_apply φ.1 (SSet.stdSimplex.objEquiv.{u} θ).op _).symm.trans ?_
    exact congrArg (φ.1.app j) (Prod.ext rfl (stdSimplex_map_id θ))

/-- `Y ≅ Map_{S∗}(S⁰, Y)` on underlying simplicial sets. -/
def mapSphereZeroIsoRight : Y.right ≅ mappingSpaceObj sphereZero Y where
  hom := { app k := ↾toMapSimplex Y k
           naturality j k θ := by
             ext y
             refine mapSimplex_ext Y fun i ⟨b⟩ ψ => ?_
             cases b
             · rfl
             · change Y.right.map _ (Y.right.map θ y) = Y.right.map _ y
               rw [← Functor.map_comp_apply]
               rfl }
  inv := { app k := ↾ofMapSimplex Y k
           naturality j k θ := by
             ext φ
             change φ.1.app k _ = Y.right.map θ (φ.1.app j _)
             refine Eq.trans ?_ (NatTrans.naturality_apply φ.1 θ _)
             exact congrArg (φ.1.app k) (Prod.ext rfl (SSet.stdSimplex.objEquiv.{u}.injective
               ((Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm))) }
  hom_inv_id := by ext k y; exact ofMap_toMap Y k y
  inv_hom_id := by ext k φ; exact toMap_ofMap Y k φ

/-- `Y ≅ Map_{S∗}(S⁰, Y)` as pointed simplicial sets. -/
def mapSphereZeroIso : Y ≅ mappingSpace sphereZero Y :=
  Under.isoMk (mapSphereZeroIsoRight Y) (by
    ext k x
    refine mapSimplex_ext Y fun i ⟨b⟩ ψ => ?_
    cases b
    · rfl
    · change Y.right.map _ (Y.hom.app k x) = Y.hom.app i _
      rw [← NatTrans.naturality_apply]
      rfl)

end Sphere

section Power

open SSet.SymmetricSpectrum

variable (X : SSet.SymmetricSpectrum.{u})

/-- The power `X^{S⁰}` of a symmetric spectrum by `S⁰`: `X` itself, with
`Xₙ ≅ Map_{S∗}(S⁰, Xₙ)`. -/
def powerSphereZero : X.Power sphereZero where
  spectrum := X
  iso n := mapSphereZeroIso (X.level n)
  act n γ k f := by
    apply NatTrans.ext
    funext j
    ext ⟨⟨b⟩, θ⟩
    cases b
    · change (toUnit _ ≫ X.base n).app j θ = (X.act n γ).hom.app j ((toUnit _ ≫ X.base n).app j θ)
      change _ = ((toUnit _ ≫ X.base n) ≫ (X.act n γ).hom).app j θ
      rw [Category.assoc, X.act_base]
    · exact (NatTrans.naturality_apply (X.act n γ).hom _ f).symm
  σ n k f t := by
    apply NatTrans.ext
    funext j
    ext ⟨⟨b⟩, θ⟩
    cases b
    · exact (congrArg (fun φ => φ.app j (PUnit.unit, (SSet.yonedaEquiv (n := k.unop)).symm t
        |>.app j θ)) (X.σ_base n)).symm
    · exact (NatTrans.naturality_apply (X.σ n) _
        (show (X.X n ⊗ Δ[1]).obj k from (f, t))).symm

end Power

section Corner

open SSet.SymmetricSpectrum

/-- The one-point pointed simplicial set `∗`. -/
abbrev ptSSet : PointedSSet.{u} := Under.mk (𝟙 (𝟙_ SSet.{u}))

/-- The inclusion `∗ → S⁰` of the basepoint, a cofibration of pointed simplicial sets. -/
def basepointIncl : ptSSet.{u} ⟶ sphereZero.{u} :=
  Under.homMk sphereZero.hom (Category.id_comp _)

/-- Every simplex of `Map_{S∗}(∗, K)` is the constant map at the basepoint. -/
lemma simplexHom_pt {K : PointedSSet.{u}} {k : SimplexCategoryᵒᵖ}
    (e : (mappingSpaceObj ptSSet K).obj k) : simplexHom e = toUnit _ ≫ K.hom := by
  have he := e.2
  change (𝟙 (𝟙_ SSet.{u}) ▷ _) ≫ simplexHom e = toUnit _ ≫ K.hom at he
  rwa [id_whiskerRight, Category.id_comp] at he

/-- Maps into `Map_{S∗}(∗, K)` agree (it is a point). -/
lemma hom_ext_pt {A K : PointedSSet.{u}} (a b : A ⟶ mappingSpace ptSSet K) : a = b :=
  Under.UnderMorphism.ext (by
    ext k x
    exact Subtype.ext ((simplexHom_pt _).trans (simplexHom_pt _).symm))

/-- The map `A → Map_{S∗}(∗, K)` to the point. -/
def toMapPt (A K : PointedSSet.{u}) : A ⟶ mappingSpace ptSSet K :=
  Under.homMk (toUnit _ ≫ (mappingSpace ptSSet K).hom) (by
    rw [← Category.assoc, toUnit_unique (A.hom ≫ toUnit _) (𝟙 _), Category.id_comp])

/-- The power `X^∗` of a symmetric spectrum by the point: the trivial spectrum. -/
def powerPt (X : SSet.SymmetricSpectrum.{u}) : X.Power ptSSet where
  spectrum := trivial
  iso n :=
    { hom := Under.homMk (mappingSpace ptSSet _).hom (Category.id_comp _)
      inv := Under.homMk (toUnit _) (toUnit_unique _ _)
      hom_inv_id := Under.UnderMorphism.ext (toUnit_unique _ _)
      inv_hom_id := hom_ext_pt _ _ }
  act n γ k f := by
    have h := simplexHom_pt (K := X.level n) (k := k)
    refine (h _).trans (Eq.trans ?_ (congrArg (· ≫ (X.act n γ).hom) (h _).symm))
    change toUnit _ ≫ X.base n = (toUnit _ ≫ X.base n) ≫ _
    rw [Category.assoc, X.act_base]
  σ n k f t := by
    have h0 := simplexHom_pt (K := X.level n) (k := k)
    have h1 := simplexHom_pt (K := X.level (n + 1)) (k := k)
    refine (h1 _).trans (Eq.trans ?_ (congrArg (fun a => lift a (snd _ _ ≫
      (SSet.yonedaEquiv (n := k.unop)).symm t) ≫ X.σ n) (h0 _).symm))
    change toUnit _ ≫ X.base (n + 1) = lift (toUnit _ ≫ X.base n) _ ≫ X.σ n
    have : lift (toUnit _ ≫ X.base n) (snd ptSSet.{u}.right (SSet.stdSimplex.obj k.unop) ≫
          (SSet.yonedaEquiv (n := k.unop)).symm t) =
        lift (toUnit _) (snd ptSSet.{u}.right (SSet.stdSimplex.obj k.unop) ≫
          (SSet.yonedaEquiv (n := k.unop)).symm t) ≫ (X.base n ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [this, Category.assoc, X.σ_base, ← Category.assoc, comp_toUnit]

variable {X Y : SSet.SymmetricSpectrum.{u}} (g : X ⟶ Y)

/-- The pullback square `Map(∗, Xₙ) → Map(∗, Yₙ) ← Map(S⁰, Yₙ)` of `Hom⟨∗ → S⁰, g⟩`. -/
noncomputable abbrev cornerSquare (n : ℕ) :=
  Functor.PullbackObjObj.ofHasPullback mappingSpaceFunctor basepointIncl.{u}
    (Under.homMk (Hom.app g n) (g.base n) : X.level n ⟶ Y.level n)

/-- `Map(f, g)` for `f = id_{S⁰}` commutes with `Y ≅ Map_{S∗}(S⁰, Y)`. -/
lemma mapSphereZeroIso_natural {A B : PointedSSet.{u}} (h : A ⟶ B) :
    h ≫ (mapSphereZeroIso B).hom = (mapSphereZeroIso A).hom ≫ mappingSpaceMap (𝟙 _) h := by
  apply Under.UnderMorphism.ext
  ext k y
  refine mapSimplex_ext B fun i ⟨b⟩ θ => ?_
  cases b
  · change B.hom.app i _ = h.right.app i (A.hom.app i _)
    rw [← Under.w h]
    rfl
  · exact (NatTrans.naturality_apply h.right _ y).symm

/-- The leg `Map(∗, Xₙ) → Map(∗, Yₙ)` of the square. -/
noncomputable abbrev legX (n : ℕ) :
    (mappingSpaceFunctor.obj (op ptSSet)).obj (X.level n) ⟶
      (mappingSpaceFunctor.obj (op ptSSet)).obj (Y.level n) :=
  (mappingSpaceFunctor.obj (op ptSSet)).map (Under.homMk (Hom.app g n) (g.base n))

/-- The leg `Map(S⁰, Yₙ) → Map(∗, Yₙ)` of the square. -/
noncomputable abbrev legY (n : ℕ) :
    (mappingSpaceFunctor.obj (op sphereZero)).obj (Y.level n) ⟶
      (mappingSpaceFunctor.obj (op ptSSet)).obj (Y.level n) :=
  (mappingSpaceFunctor.map basepointIncl.op).app (Y.level n)

/-- `Yₙ ≅ Map(S⁰, Yₙ)` with the bifunctor's spelling of the target. -/
abbrev sphereZeroHom (A : PointedSSet.{u}) :
    A ⟶ (mappingSpaceFunctor.obj (op sphereZero)).obj A :=
  (mapSphereZeroIso A).hom

/-- `A → Map(∗, K)` with the bifunctor's spelling of the target. -/
abbrev ptHom (A K : PointedSSet.{u}) : A ⟶ (mappingSpaceFunctor.obj (op ptSSet)).obj K :=
  toMapPt A K

/-- `Yₙ → Map(∗, Xₙ) ×_{Map(∗, Yₙ)} Map(S⁰, Yₙ)`. -/
noncomputable def cornerLift (n : ℕ) : Y.level n ⟶ pullback (legX g n) (legY n) :=
  pullback.lift (ptHom _ _) (sphereZeroHom _) (hom_ext_pt _ _)

lemma cornerLift_snd (n : ℕ) :
    cornerLift g n ≫ pullback.snd (legX g n) (legY n) = sphereZeroHom _ :=
  pullback.lift_snd _ _ _

lemma cornerLift_hom_inv (n : ℕ) :
    cornerLift g n ≫ pullback.snd (legX g n) (legY n) ≫ (mapSphereZeroIso (Y.level n)).inv =
      𝟙 _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (mapSphereZeroIso (Y.level n)).inv)
    (cornerLift_snd g n)).trans (mapSphereZeroIso _).hom_inv_id)

lemma cornerLift_inv_hom (n : ℕ) :
    (pullback.snd (legX g n) (legY n) ≫ (mapSphereZeroIso (Y.level n)).inv) ≫ cornerLift g n =
      𝟙 _ :=
  pullback.hom_ext (hom_ext_pt _ _) ((Category.assoc _ _ _).trans
    ((congrArg ((pullback.snd (legX g n) (legY n) ≫ (mapSphereZeroIso (Y.level n)).inv) ≫ ·)
      (cornerLift_snd g n)).trans (((Category.assoc _ _ _).trans
        (congrArg (pullback.snd (legX g n) (legY n) ≫ ·) (mapSphereZeroIso _).inv_hom_id)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))))

lemma cornerLift_natural (n : ℕ) :
    (Under.homMk (Hom.app g n) (g.base n) : X.level n ⟶ Y.level n) ≫ cornerLift g n =
      sphereZeroHom _ ≫ (cornerSquare g n).π :=
  pullback.hom_ext (hom_ext_pt _ _) ((Category.assoc _ _ _).trans
    ((congrArg ((Under.homMk (Hom.app g n) (g.base n) : X.level n ⟶ Y.level n) ≫ ·)
      (cornerLift_snd g n)).trans ((mapSphereZeroIso_natural _).trans
        ((congrArg (sphereZeroHom _ ≫ ·) (cornerSquare g n).π_snd.symm).trans
          (Category.assoc _ _ _).symm))))

/-- The level isomorphism `Yₙ ≅ Map(∗, Xₙ) ×_{Map(∗, Yₙ)} Map(S⁰, Yₙ)`. -/
noncomputable def cornerIso (n : ℕ) : Y.level n ≅ (cornerSquare g n).pt where
  hom := cornerLift g n
  inv := pullback.snd (legX g n) (legY n) ≫ (mapSphereZeroIso (Y.level n)).inv
  hom_inv_id := cornerLift_hom_inv g n
  inv_hom_id := cornerLift_inv_hom g n

/-- `Hom⟨f, g⟩` for the basepoint inclusion `f : ∗ → S⁰` and a map `g : X → Y` of symmetric
spectra: `X^{S⁰} = X → X^∗ ×_{Y^∗} Y^{S⁰} ≅ Y`, levelwise `Map⟨f, gₙ⟩`, which is `g` itself. -/
noncomputable def cornerHomBasepoint : CornerHom basepointIncl.{u} g where
  powVX := powerSphereZero X
  powUX := powerPt X
  powVY := powerSphereZero Y
  target := Y
  iso n := cornerIso g n
  fst := toTrivialSpectrum Y
  snd := 𝟙 Y
  fst_app _ := hom_ext_pt _ _
  snd_app n := (Category.id_comp _).trans (cornerLift_snd g n).symm
  hom := g
  hom_app n := cornerLift_natural g n

end Corner

/-- The corner map `Hom⟨∗ → S⁰, id⟩ : X^{S⁰} → X^∗ ×_{X^∗} X^{S⁰}` (HSS §3.3, before Proposition
3.3.5) of the spectrum `X = realSpectrum` (levels `∗, ℝ, ℝ, …`, discrete). -/
noncomputable def cornerHomReal :
    SSet.SymmetricSpectrum.CornerHom basepointIncl.{u}
      (𝟙 SSet.SymmetricSpectrum.realSpectrum.{u}) :=
  cornerHomBasepoint _

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Replacement
