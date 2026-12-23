import Canon.Bridge.Proofs.InfinityCat.KanExtensions.ConstantSliceFibre
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial

/-!
# Copowers in coherent nerves are colimits of constant diagrams

Let `el : W ⟶ Hom(Z, P)` be a family of maps in a simplicial category with Kan mapping objects
such that composition with it identifies maps out of `P`, up to weak equivalence, with families
over `W` of maps out of `Z`.  Then the family is a colimit cocone in the coherent nerve of the
constant diagram of shape `W` at `Z`.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.9.

## Main results

* `InfinityCat.KanExtensions.isColimitCocone_family`
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SimplicialCategory
  CoherentNerve SSet Limits SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)

namespace InfinityCat.KanExtensions

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {W : SSet.{max u v}} {Z P : C}

/-- The composition with a family of maps, as a family. -/
noncomputable def familyComp (el : W ⟶ liftedHom Z P) (T : C) :
    W ⊗ liftedHom P T ⟶ liftedHom Z T where
  app d := ↾fun q => ULift.up (sComp (el.app d q.1).down q.2.down)
  naturality d d' θ := by
    ext q
    refine ULift.ext _ _ ?_
    change sComp (el.app d' (W.map θ q.1)).down ((sHom P T).map θ q.2.down) =
      (sHom Z T).map θ (sComp (el.app d q.1).down q.2.down)
    rw [sComp_map, NatTrans.naturality_apply el θ q.1]
    rfl

/-- A cylinder starting at a constant is constant over `0`. -/
theorem isConstantAtZero_of_ι₀ {K : SSet.{max u v}} {m : C} (h : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (h₀ : ι₀ ≫ h = SSet.const (CoherentNerve.vertexOf m)) :
    BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩ (fun _ => h) (snd K Δ[1]) :=
  ⟨fun _ _ x hx => app_of_forall_zero h h₀ x hx, fun _ _ _ _ => rfl⟩

variable [∀ X Y : C, KanComplex (sHom X Y)] (el : W ⟶ liftedHom Z P) (T : C)

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- Precomposing the family of maps out of `P` at the bottom with `el` is the family of the
composites. -/
theorem family_familyComp
    {νP : liftedHom P T ⟶ SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf P)
      (CoherentNerve.vertexOf T)}
    (hP : MapSpace.family νP = BottomAction.nerveMap (fst (liftedHom P T) Δ[1])
      (isConstantAtZero_const T (snd (liftedHom P T) Δ[1])))
    {νZ : liftedHom Z T ⟶ SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf Z)
      (CoherentNerve.vertexOf T)}
    (hZ : MapSpace.family νZ = BottomAction.nerveMap (fst (liftedHom Z T) Δ[1])
      (isConstantAtZero_const T (snd (liftedHom Z T) Δ[1]))) :
    BottomAction.nerveMap (fst (W ⊗ liftedHom P T) Δ[1] ≫ fst _ _ ≫ el)
        (isConstantAtZero_of_ι₀ (MapSpace.family (snd W (liftedHom P T) ≫ νP))
          (MapSpace.ι₀_family _)) =
      MapSpace.family (familyComp el T ≫ νZ) := by
  have eP : MapSpace.family (snd W (liftedHom P T) ≫ νP) =
      BottomAction.nerveMap ((snd W (liftedHom P T) ▷ Δ[1]) ≫ fst _ _)
        ((isConstantAtZero_const T (snd (liftedHom P T) Δ[1])).comp (snd W (liftedHom P T) ▷ Δ[1])) := by
    rw [MapSpace.family_comp, hP]
    exact BottomAction.comp_nerveMap _ _ _
  have eZ : MapSpace.family (familyComp el T ≫ νZ) =
      BottomAction.nerveMap ((familyComp el T ▷ Δ[1]) ≫ fst _ _)
        ((isConstantAtZero_const T (snd (liftedHom Z T) Δ[1])).comp (familyComp el T ▷ Δ[1])) := by
    rw [MapSpace.family_comp, hZ]
    exact BottomAction.comp_nerveMap _ _ _
  rw [eZ]
  refine (BottomAction.nerveMap_congr _ _ (isConstantAtZero_of_ι₀ _
    (by rw [← eP]; exact MapSpace.ι₀_family _)) rfl eP rfl).trans ?_
  refine (BottomAction.nerveMap_nerveMap _ _ _ ((familyComp el T ▷ Δ[1]) ≫ fst _ _)
    (fun d x => rfl) _).trans ?_
  exact BottomAction.nerveMap_congr _ _ _ rfl rfl rfl

/-- The maps out of `P`, in the fibre of the slice under the point at `P`. -/
theorem exists_sliceUnit :
    ∃ (a : liftedHom P T ⟶ altSlice (SSet.const (CoherentNerve.vertexOf P) :
        (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C))
      (k : liftedHom P T ⟶ pullback (altSlice.forget (SSet.const (CoherentNerve.vertexOf P) :
          (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C))
        (SSet.const (CoherentNerve.vertexOf T) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C))
      (νP : liftedHom P T ⟶ SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf P)
        (CoherentNerve.vertexOf T))
      (h₀ : _) (h₁ : _),
      MapSpace.family νP = BottomAction.nerveMap (fst (liftedHom P T) Δ[1])
        (isConstantAtZero_const T (snd (liftedHom P T) Δ[1])) ∧
      a = altSlice.lift (MapSpace.family (snd (Δ[0] : SSet.{max u v}) (liftedHom P T) ≫ νP))
        (SSet.const (CoherentNerve.vertexOf T)) h₀ h₁ ∧
      k ≫ pullback.fst _ _ = a ∧ HigherCat.IsWeakEquivalence k := by
  obtain ⟨νP, hP, hPw⟩ := exists_mappingUnit P T
  let j : liftedHom P T ⟶ (ihom (Δ[0] : SSet.{max u v})).obj (liftedHom P T) := curry (snd _ _)
  have : IsIso j := by
    refine ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (ihom.ev _).app _, ?_, ?_⟩
    · rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id,
        show lift (j ≫ stdSimplex.isTerminalObj₀.from _) j =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ((Δ[0] : SSet.{max u v}) ◁ j) from by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp, Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]
    · refine uncurry_injective ?_
      rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
      refine (CartesianMonoidalCategory.whiskerLeft_snd _ _).trans
        ((Category.assoc _ _ _).symm.trans ?_)
      refine congrArg (· ≫ (ihom.ev _).app _) ?_ |>.trans (Category.id_comp _)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
  have := isIso_constFibre (Δ[0] : SSet.{max u v}) (CoherentNerve.vertexOf P) (CoherentNerve.vertexOf T)
  have : KanComplex (SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf P)
      (CoherentNerve.vertexOf T)) := kanComplex_homSpace_of_quasicategory _ _
  let c := j ≫ (ihom (Δ[0] : SSet.{max u v})).map νP
  have hc : uncurry c = snd (Δ[0] : SSet.{max u v}) (liftedHom P T) ≫ νP := by
    rw [uncurry_natural_right, uncurry_curry]
  refine ⟨_, c ≫ constFibre (Δ[0] : SSet.{max u v}) _ _, νP,
    (MapSpace.ι₀_family _).trans (comp_const _ _).symm,
    (MapSpace.ι₁_family _).trans (comp_const _ _).symm, hP, rfl, ?_,
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (((Canon.IsWeakEquivalence.of_isIso j).comp
      (isWeakEquivalence_ihom_map _ hPw)).comp (.of_isIso _))⟩
  rw [Category.assoc, constFibre, pullback.lift_fst]
  refine (altSlice.comp_lift c _ _ _ _).trans ?_
  congr 1
  rw [evalCylinder, ← MapSpace.family_comp, ← uncurry_eq, hc]

/-- A map of slices precomposing with `el` is a weak equivalence on the fibres over `T`. -/
theorem isWeakEquivalence_onFibre (hμ : Canon.IsWeakEquivalence (curry (familyComp el T)))
    (Φ : altSlice (SSet.const (CoherentNerve.vertexOf P) :
        (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) ⟶
      altSlice (SSet.const (CoherentNerve.vertexOf Z) : W ⟶ SimplicialNerve C))
    (hΦ : Φ ≫ altSlice.forget _ = altSlice.forget _)
    (hΦl : ∀ (M : SSet.{max u v}) (G₀ : ((Δ[0] : SSet.{max u v}) ⊗ M) ⊗ Δ[1] ⟶ SimplicialNerve C)
        (v₀ : M ⟶ SimplicialNerve C)
        (h₀ : ι₀ ≫ G₀ = fst _ M ≫ SSet.const (CoherentNerve.vertexOf P))
        (h₁ : ι₁ ≫ G₀ = snd _ M ≫ v₀)
        (hh : ι₀ ≫ ((stdSimplex.isTerminalObj₀.from W ▷ M) ▷ Δ[1]) ≫ G₀ =
          SSet.const (CoherentNerve.vertexOf P)),
        ∃ (k₀ : _) (k₁ : _), altSlice.lift G₀ v₀ h₀ h₁ ≫ Φ = altSlice.lift
          (BottomAction.nerveMap (fst (W ⊗ M) Δ[1] ≫ fst W M ≫ el)
            (isConstantAtZero_of_ι₀ _ hh)) v₀ k₀ k₁) :
    HigherCat.IsWeakEquivalence (SSet.leftFibrations.onFibre Φ hΦ
      (SSet.const (CoherentNerve.vertexOf T))) := by
  obtain ⟨a, k, νP, a₀, a₁, hP, rfl, hk, hkw⟩ := exists_sliceUnit (P := P) T
  obtain ⟨νZ, hZ, hZw⟩ := exists_mappingUnit Z T
  have : KanComplex (SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf Z)
      (CoherentNerve.vertexOf T)) := kanComplex_homSpace_of_quasicategory _ _
  have := isIso_constFibre W (CoherentNerve.vertexOf Z) (CoherentNerve.vertexOf T)
  let c := curry (familyComp el T) ≫ (ihom W).map νZ
  have hcw : HigherCat.IsWeakEquivalence
      (c ≫ constFibre W (CoherentNerve.vertexOf Z) (CoherentNerve.vertexOf T)) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).1
      ((hμ.comp (isWeakEquivalence_ihom_map _ hZw)).comp (.of_isIso _))
  refine hkw.of_comp_left ?_
  suffices k ≫ SSet.leftFibrations.onFibre Φ hΦ _ =
      c ≫ constFibre W (CoherentNerve.vertexOf Z) (CoherentNerve.vertexOf T) by
    rw [this]; exact hcw
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, SSet.leftFibrations.onFibre_fst, reassoc_of% hk, Category.assoc,
    constFibre, pullback.lift_fst]
  have hh : (stdSimplex.isTerminalObj₀.from W ▷ liftedHom P T) ▷ Δ[1] ≫
      MapSpace.family (snd (Δ[0] : SSet.{max u v}) (liftedHom P T) ≫ νP) =
      MapSpace.family (snd W (liftedHom P T) ≫ νP) := by
    rw [← MapSpace.family_comp, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
  obtain ⟨k₀, k₁, hl⟩ := hΦl _ _ _ a₀ a₁ (by rw [hh]; exact MapSpace.ι₀_family _)
  refine hl.trans (Eq.trans ?_ (altSlice.comp_lift c _ _ _ _).symm)
  congr 1
  rw [evalCylinder, ← MapSpace.family_comp (W ◁ c), ← uncurry_eq, uncurry_natural_right,
    uncurry_curry]
  exact (BottomAction.nerveMap_congr _ _ _ rfl hh rfl).trans (family_familyComp el T hP hZ)

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- Precomposition at the bottom with `el`, as a map of slices: on every family it is the
precomposed family. -/
theorem exists_precompBottom :
    ∃ Φ : altSlice (SSet.const (CoherentNerve.vertexOf P) :
        (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) ⟶
      altSlice (SSet.const (CoherentNerve.vertexOf Z) : W ⟶ SimplicialNerve C),
      Φ ≫ altSlice.forget _ = altSlice.forget _ ∧
      ∀ (M : SSet.{max u v}) (G₀ : ((Δ[0] : SSet.{max u v}) ⊗ M) ⊗ Δ[1] ⟶ SimplicialNerve C)
        (v₀ : M ⟶ SimplicialNerve C)
        (h₀ : ι₀ ≫ G₀ = fst _ M ≫ SSet.const (CoherentNerve.vertexOf P))
        (h₁ : ι₁ ≫ G₀ = snd _ M ≫ v₀)
        (hh : ι₀ ≫ ((stdSimplex.isTerminalObj₀.from W ▷ M) ▷ Δ[1]) ≫ G₀ =
          SSet.const (CoherentNerve.vertexOf P)),
        ∃ (k₀ : _) (k₁ : _), altSlice.lift G₀ v₀ h₀ h₁ ≫ Φ = altSlice.lift
          (BottomAction.nerveMap (fst (W ⊗ M) Δ[1] ≫ fst W M ≫ el)
            (isConstantAtZero_of_ι₀ _ hh)) v₀ k₀ k₁ := by
  let pP : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C := SSet.const (CoherentNerve.vertexOf P)
  let pZ : W ⟶ SimplicialNerve C := SSet.const (CoherentNerve.vertexOf Z)
  let A := altSlice pP
  obtain ⟨G, v, g₀, g₁, hG⟩ := altSlice.exists_lift_eq (𝟙 A)
  let toPt := stdSimplex.isTerminalObj₀.from W
  have H₀ : ι₀ ≫ ((toPt ▷ A) ▷ Δ[1]) ≫ G = SSet.const (CoherentNerve.vertexOf P) := by
    rw [ι₀_comp_assoc, g₀, comp_const, comp_const]
  let e := fst (W ⊗ A) Δ[1] ≫ fst W A ≫ el
  let G' := BottomAction.nerveMap e (isConstantAtZero_of_ι₀ _ H₀)
  have e₀ : ι₀ ≫ G' = fst W A ≫ pZ := by
    refine Eq.trans ?_ (comp_const _ _).symm
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    exact BottomAction.nerveMap_app_of_zero e (isConstantAtZero_of_ι₀ _ H₀)
      ((ι₀ : W ⊗ A ⟶ _).app d y) (fun _ => rfl)
  have e₁ : ι₁ ≫ G' = snd W A ≫ v := by
    refine Eq.trans (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_) (show
      ι₁ ≫ ((toPt ▷ A) ▷ Δ[1]) ≫ G = snd W A ≫ v by
        rw [ι₁_comp_assoc, g₁, CartesianMonoidalCategory.whiskerRight_snd_assoc])
    exact BottomAction.nerveMap_app_of_one e (isConstantAtZero_of_ι₀ _ H₀)
      ((ι₁ : W ⊗ A ⟶ _).app d y) (fun _ => rfl)
  refine ⟨altSlice.lift G' v e₀ e₁, ?_, fun M G₀ v₀ h₀ h₁ hh => ?_⟩
  · rw [altSlice.lift_forget', ← altSlice.lift_forget' G v g₀ g₁, hG, Category.id_comp]
  let a := altSlice.lift G₀ v₀ h₀ h₁
  have ha := congrArg (a ≫ ·) hG
  rw [Category.comp_id, altSlice.comp_lift] at ha
  obtain ⟨haG, hav⟩ := altSlice.eq_of_lift_eq (ha : _ = altSlice.lift G₀ v₀ h₀ h₁)
  have hcyl : ((W ◁ a) ▷ Δ[1]) ≫ G' =
      BottomAction.nerveMap (fst (W ⊗ M) Δ[1] ≫ fst W M ≫ el) (isConstantAtZero_of_ι₀ _ hh) :=
    (BottomAction.comp_nerveMap _ _ _).trans (BottomAction.nerveMap_congr _ _ _ rfl
      (Eq.trans rfl (congrArg ((toPt ▷ M) ▷ Δ[1] ≫ ·) haG)) rfl)
  refine ⟨?_, ?_, (altSlice.comp_lift a G' v e₀ e₁).trans ?_⟩
  · rw [← hcyl, ι₀_comp_assoc, e₀, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [← hcyl, ι₁_comp_assoc, e₁, CartesianMonoidalCategory.whiskerLeft_snd_assoc, hav]
  · congr 1

/-- A family of maps inducing weak equivalences on maps out is a colimit cocone of the constant
diagram in the coherent nerve. -/
theorem isColimitCocone_family
    (hμ : ∀ T : C, Canon.IsWeakEquivalence (curry (familyComp el T)))
    (ν : liftedHom Z P ⟶ SSet.mapSpace (SimplicialNerve C) (CoherentNerve.vertexOf Z)
      (CoherentNerve.vertexOf P))
    (hν : MapSpace.family ν = BottomAction.nerveMap (fst (liftedHom Z P) Δ[1])
      (isConstantAtZero_const P (snd (liftedHom Z P) Δ[1]))) :
    IsColimitCocone (MapSpace.family (el ≫ ν)) (CoherentNerve.vertexOf P) := by
  obtain ⟨Φ, hΦ, hΦl⟩ := exists_precompBottom el
  have hWE : ∀ s, HigherCat.IsWeakEquivalence (SSet.leftFibrations.onFibre Φ hΦ s) := by
    intro s
    obtain ⟨T, rfl⟩ : ∃ T : C, s = SSet.const (CoherentNerve.vertexOf T) := by
      refine ⟨coneSlice.point (SSet.yonedaEquiv s), ?_⟩
      rw [show CoherentNerve.vertexOf (coneSlice.point (SSet.yonedaEquiv s)) = SSet.yonedaEquiv s
        from coneSlice.vertex_ext rfl]
      exact (Equiv.symm_apply_apply _ s).symm.trans (altSliceOver.yonedaEquiv_symm_eq_const _)
    exact isWeakEquivalence_onFibre el T (hμ T) Φ hΦ hΦl
  let pP : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C := SSet.const (CoherentNerve.vertexOf P)
  let G₀ : ((Δ[0] : SSet.{max u v}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ SimplicialNerve C :=
    SSet.const (CoherentNerve.vertexOf P)
  let v₀ : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C := SSet.const (CoherentNerve.vertexOf P)
  have a₀h : ι₀ ≫ G₀ = fst _ _ ≫ pP := (comp_const _ _).trans (comp_const _ _).symm
  have a₁h : ι₁ ≫ G₀ = snd _ _ ≫ v₀ := (comp_const _ _).trans (comp_const _ _).symm
  have hh : ι₀ ≫ ((stdSimplex.isTerminalObj₀.from W ▷ (Δ[0] : SSet.{max u v})) ▷ Δ[1]) ≫ G₀ =
      SSet.const (CoherentNerve.vertexOf P) :=
    (congrArg (ι₀ ≫ ·) (comp_const _ _)).trans (comp_const _ _)
  obtain ⟨k₀, k₁, hk⟩ := hΦl (Δ[0] : SSet.{max u v}) G₀ v₀ a₀h a₁h hh
  have hcyl : (fst W Δ[0] ▷ Δ[1]) ≫ MapSpace.family (el ≫ ν) = BottomAction.nerveMap
      (fst (W ⊗ Δ[0]) Δ[1] ≫ fst W (Δ[0] : SSet.{max u v}) ≫ el) (isConstantAtZero_of_ι₀ _ hh) := by
    rw [← MapSpace.family_comp, ← Category.assoc, MapSpace.family_comp, hν]
    refine (BottomAction.comp_nerveMap _ _ _).trans ?_
    exact BottomAction.nerveMap_congr _ _ _ rfl ((comp_const _ _).trans (comp_const _ _).symm) rfl
  let x₀ : (Δ[0] : SSet.{max u v}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hx₀ : SSet.yonedaEquiv.symm x₀ = 𝟙 (Δ[0] : SSet.{max u v}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let a₀ : (altSlice pP) _⦋0⦌ := altSlice.coconeVertexOf (p := pP)
    (SSet.const (CoherentNerve.vertexOf P)) (CoherentNerve.vertexOf P) (comp_const _ _)
    (comp_const _ _)
  have hi := (SSet.leftFibrations.isStronglyInitial_app_iff (altSlice.leftFibrations_forget pP)
    (altSlice.leftFibrations_forget _) Φ hΦ hWE a₀).2 (HomInitial.isStronglyInitial_identity _)
  have ea : (altSlice.lift G₀ v₀ a₀h a₁h).app (op ⦋0⦌) x₀ = a₀ :=
    altSlice.obj_ext ((comp_const _ _).trans (comp_const _ _).symm) (comp_const _ _)
  have eb : (altSlice.lift _ v₀ k₀ k₁).app (op ⦋0⦌) x₀ =
      altSlice.coconeVertexOf (MapSpace.family (el ≫ ν)) (CoherentNerve.vertexOf P)
        (MapSpace.ι₀_family _) (MapSpace.ι₁_family _) := by
    refine altSlice.obj_ext ?_ (comp_const _ _)
    refine Eq.trans ?_ hcyl.symm
    refine Eq.trans ?_ (Category.id_comp _)
    refine congrArg (· ≫ _) ?_
    refine Eq.trans (congrArg (fun q => (W ◁ q) ▷ Δ[1]) hx₀) ?_
    rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
  have key : Φ.app (op ⦋0⦌) a₀ = altSlice.coconeVertexOf (MapSpace.family (el ≫ ν))
      (CoherentNerve.vertexOf P) (MapSpace.ι₀_family _) (MapSpace.ι₁_family _) := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hk (op ⦋0⦌)) x₀
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ea, eb] at e
    exact e
  rw [key] at hi
  exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (MapSpace.ι₀_family _) _).2 hi

end InfinityCat.KanExtensions
