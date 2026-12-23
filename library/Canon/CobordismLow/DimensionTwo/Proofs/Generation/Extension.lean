import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Extending maps of diagrams over chosen components

A map `α : X ⟶ Y` extends over a set of components of the maps from `X` to a target when maps
with values there extend along `α`, relative to a monomorphism of parameters.  For a monomorphism
this says that restriction along `α` is a weak equivalence from the components over the chosen
ones onto them.  Extensions compose, pass to cobase changes and are invariant under local maps,
so they are read off on cells.

## Main definitions

* `CobordismLow.Local.classesOver α T`: the components of maps out of the target of `α` that
  restrict to `T`.
* `CobordismLow.Local.ExtendsOver C T α`: the extension property.

## Main results

* `CobordismLow.Local.ExtendsOver.comp`, `ExtendsOver.of_isPushout`, `ExtendsOver.of_square`,
  `extendsOver_iff`.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
  {X Y W X' Y' : Diagram N}

/-- The components of maps out of the target of `α` whose restriction lies in `T`. -/
def classesOver (α : X ⟶ Y) (T : Set (SSet.π₀ (mapSpace X (model C)))) :
    Set (SSet.π₀ (mapSpace Y (model C))) :=
  SSet.mapπ₀ (mapSpace.precomp α (model C)) ⁻¹' T

/-- A vertex is over `T` when its restriction is in `T`. -/
theorem mk_mem_classesOver {α : X ⟶ Y} {T : Set (SSet.π₀ (mapSpace X (model C)))}
    {y : (mapSpace Y (model C)) _⦋0⦌} :
    SSet.π₀.mk y ∈ classesOver α T ↔
      SSet.π₀.mk ((mapSpace.precomp α (model C)).app _ y) ∈ T := by
  rw [classesOver, Set.mem_preimage, SSet.mapπ₀_mk]

/-- Restriction as a map from the components over `T` to `T`. -/
noncomputable def restrictOver (α : X ⟶ Y) (T : Set (SSet.π₀ (mapSpace X (model C)))) :
    (componentsSubcomplex _ (classesOver α T) : SSet.{0}) ⟶
      (componentsSubcomplex _ T : SSet.{0}) :=
  componentsLift T ((componentsSubcomplex _ (classesOver α T)).ι ≫ mapSpace.precomp α (model C))
    fun y ↦ mk_mem_classesOver.1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ y)

/-- Restriction over components is restriction. -/
@[reassoc]
theorem restrictOver_ι (α : X ⟶ Y) (T : Set (SSet.π₀ (mapSpace X (model C)))) :
    restrictOver α T ≫ (componentsSubcomplex _ T).ι =
      (componentsSubcomplex _ (classesOver α T)).ι ≫ mapSpace.precomp α (model C) :=
  Canon.componentsLift_ι _ _ _

variable (C) in
/-- Maps out of `X` in the components `T` extend along `α`, relative to any monomorphism of
parameters. -/
def ExtendsOver (T : Set (SSet.π₀ (mapSpace X (model C)))) (α : X ⟶ Y) : Prop :=
  ∀ ⦃A B : SSet.{0}⦄ (i : A ⟶ B) [Mono i] (u : A ⟶ mapSpace Y (model C))
    (v : B ⟶ mapSpace X (model C)), u ≫ mapSpace.precomp α (model C) = i ≫ v →
    (∀ b, SSet.π₀.mk (v.app (op ⦋0⦌) b) ∈ T) →
    ∃ w : B ⟶ mapSpace Y (model C), i ≫ w = u ∧ w ≫ mapSpace.precomp α (model C) = v

variable {T : Set (SSet.π₀ (mapSpace X (model C)))}

/-- Extension over components is extension over fewer. -/
theorem ExtendsOver.mono {α : X ⟶ Y} (h : ExtendsOver C T α)
    {T₀ : Set (SSet.π₀ (mapSpace X (model C)))} (hT : T₀ ⊆ T) : ExtendsOver C T₀ α :=
  fun _ _ i _ u v e hv ↦ h i u v e fun b ↦ hT (hv b)

/-- Extensions compose. -/
theorem ExtendsOver.comp {α : X ⟶ Y} {β : Y ⟶ W} (hα : ExtendsOver C T α)
    (hβ : ExtendsOver C (classesOver α T) β) : ExtendsOver C T (α ≫ β) := by
  intro A B i _ u v e hv
  rw [Canon.mapSpace.precomp_comp, ← Category.assoc] at e
  obtain ⟨w, hw, hw'⟩ := hα i _ v e hv
  obtain ⟨w', hw₁, hw₂⟩ := hβ i u w hw.symm fun b ↦ mk_mem_classesOver.2 (by
    rw [← NatTrans.comp_app_apply, hw']
    exact hv b)
  exact ⟨w', hw₁, by rw [Canon.mapSpace.precomp_comp, ← Category.assoc, hw₂, hw']⟩

/-- Local monomorphisms extend over all components. -/
theorem ExtendsOver.of_isLocal (hC : IsTarget C) {α : X ⟶ Y} [Mono α] (h : IsLocal α) :
    ExtendsOver C T α := by
  intro A B i _ u v e _
  have := h.rlp_precomp hC i (inferInstanceAs (Mono i))
  exact ⟨(CommSq.mk e).lift, (CommSq.mk e).fac_left, (CommSq.mk e).fac_right⟩

/-- A cobase change extends when the map does, over the components that restrict to good ones. -/
theorem ExtendsOver.of_isPushout {P R : Diagram N} {a : P ⟶ X} {b : P ⟶ R} {c : X ⟶ Y}
    {d : R ⟶ Y} (sq : IsPushout a b c d) {T' : Set (SSet.π₀ (mapSpace P (model C)))}
    (hb : ExtendsOver C T' b) (hT : T ⊆ classesOver a T') : ExtendsOver C T c := by
  intro A B i _ u v e hv
  have pb := Canon.mapSpace.isPullback_precomp sq (model C)
  obtain ⟨w, hw, hw'⟩ := hb i (u ≫ mapSpace.precomp d (model C))
    (v ≫ mapSpace.precomp a (model C))
    (by rw [Category.assoc, ← pb.w, reassoc_of% e]) fun x ↦ by
      rw [NatTrans.comp_app_apply]
      exact mk_mem_classesOver.1 (hT (hv x))
  refine ⟨pb.lift v w hw'.symm, pb.hom_ext ?_ ?_, pb.lift_fst _ _ _⟩
  · rw [Category.assoc, pb.lift_fst, e]
  · rw [Category.assoc, pb.lift_snd, hw]

/-- A monomorphism extends over `T` exactly when restriction along it is a weak equivalence from
the components over `T` onto `T`. -/
theorem extendsOver_iff (hC : IsTarget C) (α : X ⟶ Y) [Mono α]
    (T : Set (SSet.π₀ (mapSpace X (model C)))) :
    ExtendsOver C T α ↔ Canon.IsWeakEquivalence (restrictOver α T) := by
  have hmem : ∀ {A : SSet.{0}} (u : A ⟶ mapSpace Y (model C))
      (v : A ⟶ (componentsSubcomplex _ T : SSet.{0})),
      u ≫ mapSpace.precomp α (model C) = v ≫ (componentsSubcomplex _ T).ι →
        ∀ a, SSet.π₀.mk (u.app (op ⦋0⦌) a) ∈ classesOver α T := fun u v e a ↦
    mk_mem_classesOver.2 (by
      rw [← NatTrans.comp_app_apply, e, NatTrans.comp_app_apply]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex T _)
  constructor
  · intro h
    refine Canon.IsWeakEquivalence.of_rlp fun A B i hi ↦ ⟨fun {u v} sq ↦ ?_⟩
    have : Mono i := hi
    obtain ⟨w, hw, hw'⟩ := h i (u ≫ (componentsSubcomplex _ (classesOver α T)).ι)
      (v ≫ (componentsSubcomplex _ T).ι)
      (by rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc]; rfl)
      fun b ↦ Canon.π₀_mk_mem_of_componentsSubcomplex T _
    refine CommSq.HasLift.mk' ⟨componentsLift _ w (hmem w v hw'), ?_, ?_⟩
    · exact (cancel_mono (componentsSubcomplex _ (classesOver α T)).ι).1 hw
    · exact (cancel_mono (componentsSubcomplex _ T).ι).1 hw'
  · intro h A B i _ u v e hv
    have := fibration_precomp_model α hC
    have := kanComplex_mapSpace_model hC X
    have := Canon.fibration_componentsSubcomplex_ι _ (classesOver (C := C) α T)
    have : Fibration (componentsSubcomplex _ T).ι := Canon.fibration_componentsSubcomplex_ι _ T
    have : SSet.KanComplex (componentsSubcomplex _ T : SSet.{0}) :=
      isFibrant_of_fibration (componentsSubcomplex _ T).ι
    have hr : Fibration (restrictOver (C := C) α T) :=
      Canon.fibration_of_comp_mono (by rw [restrictOver_ι]; infer_instance)
    let v' := componentsLift T v hv
    let u' := componentsLift (classesOver α T) u (hmem u (i ≫ v') e)
    have := h.rlp_of_fibration i (inferInstanceAs (Mono i))
    have sq : CommSq u' i (restrictOver (C := C) α T) v' :=
      ⟨(cancel_mono (componentsSubcomplex _ T).ι).1 e⟩
    refine ⟨sq.lift ≫ (componentsSubcomplex _ (classesOver α T)).ι, ?_, ?_⟩
    · exact congrArg (fun t ↦ t ≫ (componentsSubcomplex _ (classesOver α T)).ι) sq.fac_left
    · exact congrArg (fun t ↦ t ≫ (componentsSubcomplex _ T).ι) sq.fac_right

/-- In a square with local sides the monomorphisms extend over corresponding components
alike. -/
theorem ExtendsOver.of_square (hC : IsTarget C) {α : X ⟶ Y} {α' : X' ⟶ Y'} [Mono α] [Mono α']
    {p : X' ⟶ X} {q : Y' ⟶ Y} (w : α' ≫ q = p ≫ α) (hp : IsLocal p) (hq : IsLocal q)
    {T' : Set (SSet.π₀ (mapSpace X' (model C)))} (h : ExtendsOver C T' α') :
    ExtendsOver C (classesOver p T') α := by
  refine (extendsOver_iff hC α _).2 ?_
  have := kanComplex_mapSpace_model hC X
  have := kanComplex_mapSpace_model hC X'
  have := kanComplex_mapSpace_model hC Y
  have := kanComplex_mapSpace_model hC Y'
  have hS : ∀ c, c ∈ classesOver α (classesOver p T') ↔
      SSet.mapπ₀ (mapSpace.precomp q (model C)) c ∈ classesOver α' T' := fun c ↦ by
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [mk_mem_classesOver, mk_mem_classesOver, SSet.mapπ₀_mk, mk_mem_classesOver,
      ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp, w]
  let q' : (componentsSubcomplex _ (classesOver α (classesOver p T')) : SSet.{0}) ⟶
      (componentsSubcomplex _ (classesOver α' T') : SSet.{0}) :=
    componentsLift _ ((componentsSubcomplex _ _).ι ≫ mapSpace.precomp q (model C)) fun y ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact (hS _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ y)
  have hq' : Canon.IsWeakEquivalence q' :=
    Canon.isWeakEquivalence_componentsLift (hq.isWeakEquivalence hC) hS
      (Canon.componentsLift_ι _ _ _)
  have hp' : Canon.IsWeakEquivalence (restrictOver (C := C) p T') :=
    Canon.isWeakEquivalence_componentsLift (hp.isWeakEquivalence hC) (fun _ ↦ Iff.rfl)
      (restrictOver_ι p T')
  refine (Canon.IsWeakEquivalence.comp_iff_left hp').1 ?_
  have e : restrictOver (C := C) α (classesOver p T') ≫ restrictOver (C := C) p T' =
      q' ≫ restrictOver (C := C) α' T' := by
    refine (cancel_mono (componentsSubcomplex _ T').ι).1 ?_
    simp only [Category.assoc, restrictOver_ι, restrictOver_ι_assoc, q',
      Canon.componentsLift_ι_assoc, ← Canon.mapSpace.precomp_comp, w]
  rw [e]
  exact hq'.comp ((extendsOver_iff hC α' T').1 h)

/-- An extension followed by a local map is an extension. -/
theorem ExtendsOver.comp_isLocal (hC : IsTarget C) {α : X ⟶ Y} {β : Y ⟶ W} [Mono α]
    [Mono (α ≫ β)] (h : ExtendsOver C T α) (hβ : IsLocal β) : ExtendsOver C T (α ≫ β) :=
  (h.of_square hC (p := 𝟙 X) (q := β) (Category.id_comp _).symm (isLocal_of_isIso _) hβ).mono
    fun c hc ↦ by
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
      rw [mk_mem_classesOver, Canon.mapSpace.precomp_id]
      exact hc

end CobordismLow.Local
