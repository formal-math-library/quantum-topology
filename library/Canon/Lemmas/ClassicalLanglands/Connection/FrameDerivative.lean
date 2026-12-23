import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame
import Canon.Lemmas.ClassicalLanglands.Connection.PullbackDerivative

/-!
# Commuting derivatives along an invariant frame, and their pullback

On the pullback to `A × T` of an invertible module `M` on `A × B`, commuting derivatives along the
lifted invariant frame pull back along every map `T' ⟶ T` over `B`. The pullback is determined by
its values on the pullbacks of the generators of `M`, so it is functorial.

## Main results

* `ClassicalLanglands.FrameDerivative`: the tuples of derivatives.
* `ClassicalLanglands.FrameDerivative.exists_isPullbackDerivative`: pullback, with horizontality.
* `ClassicalLanglands.IsPullbackDerivative.unique`,
  `ClassicalLanglands.IsPullbackDerivative.comp`: functoriality.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}

/-- The canonical map between the pullbacks of a module along a factorisation. -/
def transitionHom (h : a ≫ b = c) (M : Z.Modules) :
    (pullback b).obj M ⟶ (pushforward a).obj ((pullback c).obj M) :=
  (pullbackPushforwardAdjunction a).homEquiv _ _ (pullbackPullbackIso h M).hom

/-- Its adjoint is an isomorphism. -/
theorem isIso_transitionHom (h : a ≫ b = c) (M : Z.Modules) :
    IsIso (((pullbackPushforwardAdjunction a).homEquiv _ _).symm (transitionHom h M)) := by
  rw [transitionHom, Equiv.symm_apply_apply]
  infer_instance

/-- The canonical map between the pullbacks along a factorisation, on pulled back sections. -/
theorem res_pushApp_transitionHom (h : a ≫ b = c) (M : Z.Modules) {U : Z.Opens}
    (hle : c ⁻¹ᵁ U ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U)) (s : Γ(M, U)) :
    ((pullback c).obj M).res hle (pushApp a (transitionHom h M) (b ⁻¹ᵁ U)
        (pullbackSectionHom b M (le_refl (b ⁻¹ᵁ U)) s)) =
      pullbackSectionHom c M (le_refl (c ⁻¹ᵁ U)) s := by
  subst h
  rw [transitionHom, pushApp_homEquiv]
  simp only [pullbackPullbackIso, Iso.trans_hom, Iso.app_hom]
  change ((pullback (a ≫ b)).obj M).res hle (((pullbackCongr rfl).hom.app M).app _
    (((pullbackComp a b).hom.app M).app _ _)) = _
  rw [pullbackComp_hom_pullbackSection, pullbackCongr_hom_pullbackSection, res_pullbackSection]

/-- A map between the pullbacks of a module along a factorisation, on a smaller open of the middle
scheme. -/
private theorem pushApp_res_pullbackSectionHom {M : Z.Modules}
    (φ : (pullback b).obj M ⟶ (pushforward a).obj ((pullback c).obj M)) {U : Z.Opens} {W : Y.Opens}
    (hW : W ≤ b ⁻¹ᵁ U) (hle : c ⁻¹ᵁ U ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U)) (hW' : a ⁻¹ᵁ W ≤ c ⁻¹ᵁ U) {s : Γ(M, U)}
    (h : ((pullback c).obj M).res hle (pushApp a φ (b ⁻¹ᵁ U)
        (pullbackSectionHom b M (le_refl (b ⁻¹ᵁ U)) s)) =
      pullbackSectionHom c M (le_refl (c ⁻¹ᵁ U)) s) :
    pushApp a φ W (((pullback b).obj M).res hW (pullbackSectionHom b M (le_refl (b ⁻¹ᵁ U)) s)) =
      ((pullback c).obj M).res hW' (pullbackSectionHom c M (le_refl (c ⁻¹ᵁ U)) s) := by
  rw [← h, res_res]
  exact (res_app_pushforward a φ hW _).symm

/-- The same on a smaller open of the middle scheme. -/
theorem pushApp_transitionHom_res (h : a ≫ b = c) (M : Z.Modules) {U : Z.Opens} {W : Y.Opens}
    (hW : W ≤ b ⁻¹ᵁ U) (hle : c ⁻¹ᵁ U ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U)) (hW' : a ⁻¹ᵁ W ≤ c ⁻¹ᵁ U) (s : Γ(M, U)) :
    pushApp a (transitionHom h M) W
        (((pullback b).obj M).res hW (pullbackSectionHom b M (le_refl (b ⁻¹ᵁ U)) s)) =
      ((pullback c).obj M).res hW' (pullbackSectionHom c M (le_refl (c ⁻¹ᵁ U)) s) :=
  pushApp_res_pullbackSectionHom (transitionHom h M) hW hle hW'
    (res_pushApp_transitionHom h M hle s)

/-- A horizontal operator takes the pullback of a section with value `r` times it to the pullback
of that section with the pulled back value. -/
theorem value_pullbackSection_of_horizontal (h : a ≫ b = c) (M : Z.Modules)
    {D' : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)}
    {α : ∀ W : Y.Opens, Γ((pullback b).obj M, W) →+ Γ((pullback b).obj M, W)}
    {α' : ∀ W : X.Opens, Γ((pullback c).obj M, W) →+ Γ((pullback c).obj M, W)}
    (hα' : IsDerivativeAlong D' ((pullback c).obj M) α')
    (hhor : ∀ W s, pushApp a (transitionHom h M) W (α W s) =
      α' (a ⁻¹ᵁ W) (pushApp a (transitionHom h M) W s))
    {U : Z.Opens} (e : Γ(M, U)) (r : Γ(Y, b ⁻¹ᵁ U))
    (hr : α (b ⁻¹ᵁ U) (pullbackSectionHom b M (le_refl (b ⁻¹ᵁ U)) e) =
      r • pullbackSectionHom b M (le_refl (b ⁻¹ᵁ U)) e)
    (hle : c ⁻¹ᵁ U ≤ a ⁻¹ᵁ (b ⁻¹ᵁ U)) :
    α' (c ⁻¹ᵁ U) (pullbackSectionHom c M (le_refl (c ⁻¹ᵁ U)) e) =
      a.appLE (b ⁻¹ᵁ U) (c ⁻¹ᵁ U) hle r • pullbackSectionHom c M (le_refl (c ⁻¹ᵁ U)) e := by
  rw [← res_pushApp_transitionHom h M hle e, ← hα'.res, ← hhor, hr, app_smul_pushforward, res_smul]
  rfl

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A B T T' T'' : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- Commuting derivatives along the lifts of an invariant frame. -/
@[ext]
structure FrameDerivative (F : InvariantFrame A) (N : (A ⊗ T).left.Modules) where
  /-- The derivatives. -/
  op : Fin F.rank → ∀ W : (A ⊗ T).left.Opens, Γ(N, W) →+ Γ(N, W)
  /-- Each is a derivative along its lifted field. -/
  isDerivativeAlong : ∀ i,
    Scheme.Modules.IsDerivativeAlong (globalDerivation (F.lift T i)) N (op i)
  /-- They commute. -/
  comm : ∀ i j (W : (A ⊗ T).left.Opens) (s : Γ(N, W)), op i W (op j W s) = op j W (op i W s)

variable {F : InvariantFrame A} {M : (A ⊗ B).left.Modules} {y : T ⟶ B} {y' : T' ⟶ B}
  {y'' : T'' ⟶ B}

/-- A section of `M` pulled back along a point of `B`. -/
private abbrev sectionAt (M : (A ⊗ B).left.Modules) {S : Over (Spec (CommRingCat.of k))}
    (z : S ⟶ B) {U : (A ⊗ B).left.Opens} (e : Γ(M, U)) :
      Γ((Scheme.Modules.pullback (A ◁ z).left).obj M, (A ◁ z).left ⁻¹ᵁ U) :=
  Scheme.Modules.pullbackSectionHom (A ◁ z).left M (le_refl ((A ◁ z).left ⁻¹ᵁ U)) e

omit [GrpObj A] in
/-- A preimage of an open of `A × B` lies in that along a map over `B`. -/
theorem preimage_le_preimage_whiskerLeft {f : T' ⟶ T} (hf : f ≫ y = y')
    (U : (A ⊗ B).left.Opens) :
    (A ◁ y').left ⁻¹ᵁ U ≤ (A ◁ f).left ⁻¹ᵁ ((A ◁ y).left ⁻¹ᵁ U) := by
  subst hf
  rw [whiskerLeft_comp]
  exact le_rfl

/-- On the pullbacks of generators the values of `a'` are the pullbacks of those of `a`. -/
def IsPullbackDerivative (f : T' ⟶ T) (hf : f ≫ y = y')
    (a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y).left).obj M))
    (a' : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y').left).obj M)) : Prop :=
  ∀ (i : Fin F.rank) (U : (A ⊗ B).left.Opens) (e : Γ(M, U)), Scheme.Modules.IsGenerator M e →
    ∀ c : Γ((A ⊗ T).left, (A ◁ y).left ⁻¹ᵁ U),
      a.op i _ (sectionAt M y e) = c • (sectionAt M y e) →
      a'.op i _ ((sectionAt M y' e)) =
        (A ◁ f).left.appLE _ _ (preimage_le_preimage_whiskerLeft hf U) c • (sectionAt M y' e)

/-- Derivatives agreeing on the pullbacks of generators are equal. -/
theorem FrameDerivative.eq_of_pulledSection (hM : Scheme.Modules.IsInvertible M)
    {a a' : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y).left).obj M)}
    (h : ∀ (i : Fin F.rank) (U : (A ⊗ B).left.Opens) (e : Γ(M, U)),
      Scheme.Modules.IsGenerator M e →
        a.op i _ (sectionAt M y e) = a'.op i _ (sectionAt M y e)) : a = a' := by
  choose U hxU e he using fun x => hM.exists_isGenerator x
  refine FrameDerivative.ext (funext fun i => ?_)
  exact (a.isDerivativeAlong i).eq_of_generators (a'.isDerivativeAlong i)
    (U := fun x => (A ◁ y).left ⁻¹ᵁ U x) (fun x => ⟨(A ◁ y).left x, hxU _⟩)
    (fun x => (sectionAt M y (e x)))
    (fun x => (he x).pullbackSection _ hM.isQuasicoherent) fun x => h i _ _ (he x)

omit [GrpObj A] in
/-- The pullback of a generator is a generator. -/
theorem isGenerator_pulledSection (hM : Scheme.Modules.IsInvertible M) (y : T ⟶ B)
    {U : (A ⊗ B).left.Opens} {e : Γ(M, U)} (he : Scheme.Modules.IsGenerator M e) :
    Scheme.Modules.IsGenerator ((Scheme.Modules.pullback (A ◁ y).left).obj M) (sectionAt M y e) :=
  he.pullbackSection _ hM.isQuasicoherent

/-- Values on pulled back generators are multiples of them. -/
theorem exists_eq_smul_pulledSection (hM : Scheme.Modules.IsInvertible M)
    (a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y).left).obj M)) (i : Fin F.rank)
    {U : (A ⊗ B).left.Opens} {e : Γ(M, U)} (he : Scheme.Modules.IsGenerator M e) :
    ∃ c : Γ((A ⊗ T).left, (A ◁ y).left ⁻¹ᵁ U),
      a.op i _ (sectionAt M y e) = c • (sectionAt M y e) := by
  obtain ⟨c, hc⟩ := (isGenerator_pulledSection hM y he _ le_rfl).2 (a.op i _ (sectionAt M y e))
  simp only [Scheme.Modules.res_self] at hc
  exact ⟨c, hc.symm⟩

/-- The pullback is unique. -/
theorem IsPullbackDerivative.unique (hM : Scheme.Modules.IsInvertible M)
    {f : T' ⟶ T} {hf : f ≫ y = y'}
    {a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y).left).obj M)}
    {a₁ a₂ : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y').left).obj M)}
    (h₁ : IsPullbackDerivative f hf a a₁) (h₂ : IsPullbackDerivative f hf a a₂) : a₁ = a₂ :=
  FrameDerivative.eq_of_pulledSection hM fun i U e he => by
    obtain ⟨c, hc⟩ := exists_eq_smul_pulledSection hM a i he
    rw [h₁ i U e he c hc, h₂ i U e he c hc]

/-- Pulling back twice is pulling back along the composite. -/
theorem IsPullbackDerivative.comp {f : T' ⟶ T} {g : T'' ⟶ T'}
    {hf : f ≫ y = y'} {hg : g ≫ y' = y''} {h : (g ≫ f) ≫ y = y''}
    {a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y).left).obj M)}
    {a' : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y').left).obj M)}
    {a'' : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y'').left).obj M)}
    (h₁ : IsPullbackDerivative f hf a a') (h₂ : IsPullbackDerivative g hg a' a'') :
    IsPullbackDerivative (g ≫ f) h a a'' := fun i U e he c hc => by
  rw [h₂ i U e he _ (h₁ i U e he c hc), ← ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_comp_appLE]
  simp only [whiskerLeft_comp, Over.comp_left]

/-- Derivatives are their own pullback along an identity. -/
theorem isPullbackDerivative_id
    (a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y).left).obj M)) :
    IsPullbackDerivative (𝟙 T) (Category.id_comp y) a a := fun i U e _ c hc => by
  refine hc.trans ?_
  congr 1
  have hid : ∀ (q : (A ⊗ T).left ⟶ (A ⊗ T).left) (_ : q = 𝟙 _)
      (h : (A ◁ y).left ⁻¹ᵁ U ≤ q ⁻¹ᵁ ((A ◁ y).left ⁻¹ᵁ U)), q.appLE _ _ h c = c := by
    rintro q rfl h
    simp [Scheme.Hom.appLE]
    exact ConcreteCategory.congr_hom ((A ⊗ T).left.presheaf.map_id _) c
  exact (hid _ (by rw [whiskerLeft_id, Over.id_left]) _).symm

omit [GrpObj A] in
/-- Whiskering a commutative triangle of points. -/
theorem whiskerLeft_comp_left {f : T' ⟶ T} (hf : f ≫ y = y') :
    (A ◁ f).left ≫ (A ◁ y).left = (A ◁ y').left := by
  rw [← Over.comp_left, ← whiskerLeft_comp, hf]

/-- Derivatives pull back, horizontally for the canonical map. -/
theorem FrameDerivative.exists_isPullbackDerivative [IsCommMonObj A]
    (hM : Scheme.Modules.IsInvertible M)
    (f : T' ⟶ T) (hf : f ≫ y = y')
    (a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y).left).obj M)) :
    ∃ a' : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y').left).obj M),
      IsPullbackDerivative f hf a a' ∧
      ∀ (i : Fin F.rank) (W : (A ⊗ T).left.Opens)
          (s : Γ(((Scheme.Modules.pullback (A ◁ y).left).obj M), W)),
        Scheme.Modules.pushApp (A ◁ f).left
            (Scheme.Modules.transitionHom (whiskerLeft_comp_left hf) M) W (a.op i W s) =
          a'.op i _ (Scheme.Modules.pushApp (A ◁ f).left
            (Scheme.Modules.transitionHom (whiskerLeft_comp_left hf) M) W s) := by
  have := Scheme.Modules.isIso_transitionHom (whiskerLeft_comp_left (A := A) hf) M
  have hN : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (A ◁ y).left).obj M) :=
    hM.pullback _
  choose b hb hbh using fun i => (Scheme.Modules.existsUnique_derivative_pullback
    (φ := Scheme.Modules.transitionHom (whiskerLeft_comp_left hf) M) hN
    (isSheafDerivation_globalDerivation (F.lift T' i))
    ((F.isLiftedField_lift T i).app_whiskerLeft (F.isLiftedField_lift T' i) f)
    (a.isDerivativeAlong i)).exists
  have hcomm : ∀ i j W (s : Γ(((Scheme.Modules.pullback (A ◁ y').left).obj M), W)),
      b i W (b j W s) = b j W (b i W s) := fun i j =>
    Scheme.Modules.derivative_comm_of_horizontal
      (φ := Scheme.Modules.transitionHom (whiskerLeft_comp_left hf) M) hN (hM.pullback _)
      (fun W r =>
        (F.isLiftedField_lift T' i).comm (F.isLiftedField_lift T' j) (F.bracket_eq_zero i j) W r)
      (hb i) (hb j) (hbh i) (hbh j) (a.comm i j)
  refine ⟨⟨b, hb, hcomm⟩, fun i U e he c hc => ?_, hbh⟩
  exact Scheme.Modules.value_pullbackSection_of_horizontal (whiskerLeft_comp_left hf) M (hb i)
    (hbh i) e c hc (preimage_le_preimage_whiskerLeft hf U)

end ClassicalLanglands

end
