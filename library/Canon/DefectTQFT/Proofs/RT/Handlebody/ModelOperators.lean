/-
The operators of the twists about the handle curves of the standard surface.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapColumn
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapTurn
import Canon.DefectTQFT.Proofs.RT.Handlebody.TopColumn
import Canon.DefectTQFT.Proofs.RT.Handlebody.TopTurn
import Canon.DefectTQFT.Proofs.RT.Handlebody.TurnElements
import Canon.DefectTQFT.Proofs.RT.Handlebody.TwistTransport
import Canon.DefectTQFT.Proofs.RT.Handlebody.Vectors
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# The operators of the twists of the standard surface

With the invariants of `F ^ (g + 1)` identified with the state space by the vectors of the
fillings, the twists about the curves across the holes act by the inverse twist elements of the
second loops and the twists about the ovals over the gaps by those of the conjugated joining
loops.  A twist whose operator is known under all the closings has that operator on the vectors.

## Main results

* `DefectTQFT.HandlebodyModel.hasTwistOperator_meridian`.
* `DefectTQFT.HandlebodyModel.hasTwistOperator_gap`.
* `DefectTQFT.HandlebodyModel.hasTwistOperator_of_closing`: the criterion by closings.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
open DGGPR DGGPR.Spanning RibbonGraphB Canon.StandardSurface
open FactorizationHomology hiding Surface
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel


/-- The second foot of a handle in the row of the pairs of feet. -/
theorem pairRow_second_foot {C : Type u} : ∀ {n : ℕ} (X : Fin n → C) (j : ℕ) (hj : j < n),
    ((pairRow X).drop (2 * j + 1)).take 1 = [(X ⟨j, hj⟩, true)]
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, X, j, hj => by
    have hlen : (pairRow fun i : Fin n => X i.castSucc).length = 2 * n := length_pairRow _
    rw [pairRow_succ, List.drop_append, hlen]
    rcases Nat.lt_or_ge j n with h | h
    · rw [show 2 * j + 1 - 2 * n = 0 by omega, List.drop_zero,
        List.take_append_of_le_length (by rw [List.length_drop, hlen]; omega),
        pairRow_second_foot _ j h]
      rfl
    · obtain rfl : j = n := by omega
      rw [List.drop_eq_nil_of_le (by omega), show 2 * j + 1 - 2 * j = 1 by omega]
      rfl

/-- A turn of a leg carried along an equality of the objects in which the leg ends. -/
private theorem comp_eqToHom_turn {C : Type u} [Category.{v} C] {R P Q : C} (e : P = Q)
    {l : R ⟶ Q} {r : R ⟶ R} {K₀ : Q ⟶ Q} {K : P ⟶ P} (h : l ≫ K₀ = r ≫ l)
    (hK : eqToHom e.symm ≫ K ≫ eqToHom e = K₀) :
    (l ≫ eqToHom e.symm) ≫ K = r ≫ l ≫ eqToHom e.symm := by
  subst e
  have hK' : K = K₀ := by simpa using hK
  subst hK'
  simpa using h

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular ℂ θ)
  {F : CoendAlgebra C} {D : ℂ} (hD : D ^ 2 = premodularDim ℂ θ) (Z : RTTheory ℂ θ D) {g : ℕ}
  {L₀ : (𝟙_ C ⟶ GluingPattern.tensorPow F.X (g + 1)) ≃ₗ[ℂ] Z.obj (handleSurface g)}
  (hL : ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)),
    L₀ (φ ≫ powLegs F (g + 1) X) = fillingVector Z.map Z.unit (handleFilling g X φ))

omit [BraidedCategory C] [IsFusion ℂ C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The turn of the second foot of a handle whose colour has a scalar twist is that scalar. -/
theorem rowTurn_second_foot {n : ℕ} (X : Fin n → C) (j : Fin n) {s : ℂ}
    (hs : θ.hom.app (X j) = s • 𝟙 (X j)) :
    rowTurn θ (pairRow X) (2 * j + 1) 1 = s • 𝟙 (rowObj (pairRow X)) := by
  have key : ∀ R : List (C × Bool), R = [(X j, true)] →
      θ.hom.app (rowObj R) = s • 𝟙 (rowObj R) := by
    rintro _ rfl
    exact hs
  rw [rowTurn, key _ (pairRow_second_foot X j j.2), MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul]
  erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.hom_inv_id]

omit [MonoidalLinear ℂ C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Linear maps on the invariants of `F ^ n` which agree on the coupons at simple colours followed
by the legs are equal. -/
theorem linearMap_ext_simpleLegs {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f f' : (𝟙_ C ⟶ Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n) →ₗ[ℂ] V}
    (h : ∀ (col : Fin n → TensorCat.SimpleClass C)
      (φ : 𝟙_ C ⟶ rowObj (pairRow fun j => (col j).out)),
      f (φ ≫ pairLegs F n fun j => (col j).out) = f' (φ ≫ pairLegs F n fun j => (col j).out)) :
    f = f' := by
  obtain ⟨r, hr⟩ := exists_sum_comp_pairLegs F n
  refine LinearMap.ext fun x => ?_
  rw [← Category.comp_id x, ← hr, Preadditive.comp_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [← Category.assoc]
  exact h col _

omit [MonoidalLinear ℂ C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The same for the legs ending in the power on which the loops act. -/
private theorem linearMap_ext_powLegs {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f f' : (𝟙_ C ⟶ GluingPattern.tensorPow F.X n) →ₗ[ℂ] V}
    (h : ∀ (col : Fin n → TensorCat.SimpleClass C)
      (φ : 𝟙_ C ⟶ rowObj (pairRow fun j => (col j).out)),
      f (φ ≫ powLegs F n fun j => (col j).out) = f' (φ ≫ powLegs F n fun j => (col j).out)) :
    f = f' := by
  have key : ∀ (col : Fin n → TensorCat.SimpleClass C)
      (φ : 𝟙_ C ⟶ rowObj (pairRow fun j => (col j).out)),
      f ((φ ≫ pairLegs F n fun j => (col j).out) ≫ eqToHom (tensorPow_eq_rec F n).symm) =
        f' ((φ ≫ pairLegs F n fun j => (col j).out) ≫
          eqToHom (tensorPow_eq_rec F n).symm) := fun col φ => by
    rw [Category.assoc]
    exact h col φ
  have hff := linearMap_ext_simpleLegs (F := F) (n := n)
    (f := f ∘ₗ Linear.rightComp ℂ (𝟙_ C) (eqToHom (tensorPow_eq_rec F n).symm))
    (f' := f' ∘ₗ Linear.rightComp ℂ (𝟙_ C) (eqToHom (tensorPow_eq_rec F n).symm)) key
  refine LinearMap.ext fun x => ?_
  have hx : f ((x ≫ eqToHom (tensorPow_eq_rec F n)) ≫ eqToHom (tensorPow_eq_rec F n).symm) =
      f' ((x ≫ eqToHom (tensorPow_eq_rec F n)) ≫ eqToHom (tensorPow_eq_rec F n).symm) :=
    LinearMap.congr_fun hff (x ≫ eqToHom (tensorPow_eq_rec F n))
  rwa [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hx

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
include hθ hD hL in
/-- A turn of the handlebody whose values on the graphs at simple colours are those of `K⁻¹`. -/
theorem hasTwistOperator_of_turned {Φ : HandlebodyDiffeo g}
    (hΦ : (StateSpace.Handlebody.bordism g).orientation.Preserves
      (StateSpace.Handlebody.bordism g).orientation Φ)
    {f : (handleSurface (C := C) g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (handleSurface (C := C) g).surface.carrier}
    (hbd : ∀ y, Φ ((StateSpace.Handlebody.bordism g).outEnd y) =
      (StateSpace.Handlebody.bordism g).outEnd (f y))
    {c : Set (handleSurface (C := C) g).surface.carrier}
    (hf : ∀ t : Surface.Mod (handleSurface (C := C) g).surface.orientation
        (∅ : Set (handleSurface (C := C) g).surface.carrier),
      Surface.IsDehnTwist (handleSurface (C := C) g).surface.orientation ∅ c t →
      ∃ G : Surface.diffeoGroup (handleSurface (C := C) g).surface.orientation
          (∅ : Set (handleSurface (C := C) g).surface.carrier),
        QuotientGroup.mk G = t ∧ (G : _ ≃ₜ _) = f.toHomeomorph)
    {K : Aut (GluingPattern.tensorPow F.X (g + 1))}
    {b : ℂ} (hb : b ≠ 0)
    (hval : ∀ (col : Fin (g + 1) → TensorCat.SimpleClass C)
      (φ : 𝟙_ C ⟶ rowObj (footRow g fun j => (col j).out)),
      fillingVector Z.map Z.unit (turnedFilling Φ hΦ (fun j => (col j).out) φ) =
        b • L₀ ((φ ≫ powLegs F (g + 1) fun j => (col j).out) ≫ K.inv)) :
    HasTwistOperator Z.map L₀ c K := by
  intro t ht
  obtain ⟨G, hG, hGf⟩ := hf t ht
  have hfp : (handleSurface (C := C) g).surface.orientation.Preserves
      (handleSurface (C := C) g).surface.orientation f := by
    rw [show (f : _ → _) = (G : _ ≃ₜ _) from (congrArg DFunLike.coe hGf).symm]
    exact G.2.1.1.2.2
  obtain ⟨A, hA, -⟩ :=
    MappingCylinder.exists_isCylinderOperator Z.isGraphTQFT.1 f hfp (Set.image_empty _)
  obtain ⟨a, ha, hturn⟩ := exists_fillingVector_turned hθ hD Z Φ hΦ hfp hbd hA
  refine ⟨G, f, A.hom, a * b, hG, hGf.symm, hA, mul_ne_zero ha hb, fun v => ?_⟩
  refine LinearMap.congr_fun (f := A.hom.hom ∘ₗ L₀.toLinearMap)
    (g := (a * b) • L₀.toLinearMap ∘ₗ Linear.rightComp ℂ (𝟙_ C) K.inv)
    (linearMap_ext_powLegs (F := F) (n := g + 1) fun col φ => ?_) v
  show A.hom.hom (L₀ (φ ≫ _)) = (a * b) • L₀ ((φ ≫ _) ≫ K.inv)
  exact (congrArg A.hom.hom (hL _ φ)).trans
    ((hturn _ φ).trans ((congrArg (a • ·) (hval col φ)).trans (smul_smul a b _)))

variable {Ψ : ∀ V : C, V ⊗ F.X ⟶ V ⊗ F.X}
  (hΨ : ∀ (V X : C) [HasRightDual X], (V ◁ F.ι X) ≫ Ψ V =
    conjLeft (Xᘁ : C) ((β_ V X).hom ≫ (β_ X V).hom) ≫ (V ◁ F.ι X))

include hθ hD hL hΨ in
/-- **The twist about a curve across a hole.** -/
theorem hasTwistOperator_meridian (j : Fin (g + 1))
    (hr : _root_.AGS.IsActionFamily (slotFamily F Ψ (g + 1) j)) :
    HasTwistOperator Z.map L₀ (arcCurve (g + 1) true j.2).range (twistAut hθ F hr) := by
  obtain ⟨Φ, f, hΦ, hbd, hT, hf⟩ := exists_topTurnDiffeo j
  obtain ⟨K₀, b, hb, hK₀, hK₀'⟩ := exists_turnsLegs_meridian hΨ hθ j hr
  obtain ⟨K, hK, hK'⟩ : ∃ K : GluingPattern.tensorPow F.X (g + 1) ⟶
      GluingPattern.tensorPow F.X (g + 1),
      (∀ X : Fin (g + 1) → C, powLegs F (g + 1) X ≫ K =
        rowTurn θ (pairRow X) (2 * (j : ℕ) + 1) 1 ≫ powLegs F (g + 1) X) ∧
      K = b • (twistAut hθ F hr).inv := by
    refine ⟨_, fun X => ?_, rfl⟩
    first
    | exact comp_eqToHom_turn (tensorPow_eq_rec F (g + 1)) (hK₀ X) (by rw [hK₀'])
    | exact comp_eqToHom_turn (tensorPow_eq_rec F (g + 1)) (hK₀ X)
        (by rw [hK₀', Linear.smul_comp, Linear.comp_smul])
    | exact comp_eqToHom_turn (tensorPow_eq_rec F (g + 1)) (hK₀ X)
        (by
          rw [← hK₀']
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
            Category.comp_id, Category.id_comp])
    | (rw [← hK₀']
       exact hK₀ X)
  refine hasTwistOperator_of_turned hθ hD Z hL hΦ hbd hf hb fun col φ => ?_
  have hs := (twistScalar_smul_id ℂ θ
    (IsLocallyFinite.bijective_algebraMap_end ℂ (col j).out)).symm
  rw [fillingVector_topTurn hθ hD Z Φ hΦ j hT _ φ hs, ← hL, ← map_smul, ← map_smul,
    ← Linear.comp_smul]
  refine congrArg L₀ ?_
  rw [← hK']
  refine ((Linear.comp_smul _ _ _ φ _ _).symm.trans (congrArg (φ ≫ ·) ?_)).trans
    (Category.assoc φ _ K).symm
  refine Eq.trans ?_ (hK _).symm
  erw [rowTurn_second_foot _ j hs, Linear.smul_comp, Category.id_comp]
  rfl

include hθ hD hL hΨ in
/-- **The twist about an oval over a gap.** -/
theorem hasTwistOperator_gap (hΨa : _root_.AGS.IsActionFamily Ψ)
    (htw : ∀ V : C, η_ V (Vᘁ : C) ≫ ((θ.hom.app V ≫ θ.hom.app V) ▷ (Vᘁ : C)) ≫
      (β_ V (Vᘁ : C)).hom ≫ (β_ (Vᘁ : C) V).hom = η_ V (Vᘁ : C))
    (hφ : _root_.AGS.IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) (g + 1)
      (loopSlotFamily F Ψ (g + 1)))
    (i : Fin g) (h : (i.castSucc : ℕ) < i.succ) :
    HasTwistOperator Z.map L₀ (gapOval (g + 1) (i + 1))
      (gapImplementer F hθ hφ i.succ * twistAut hθ F (isActionFamily_chain hφ h) *
        (gapImplementer F hθ hφ i.succ)⁻¹) := by
  obtain ⟨Φ, f, hΦ, hbd, hT, hf⟩ := exists_gapTurnDiffeo i
  obtain ⟨K₀, b, hb, hK₀, hK₀'⟩ :=
    exists_turnsLegs_gap hΨ hθ hΨa htw hφ (i := i.castSucc) (i' := i.succ) (by simp)
  obtain ⟨K, hK, hK'⟩ : ∃ K : GluingPattern.tensorPow F.X (g + 1) ⟶
      GluingPattern.tensorPow F.X (g + 1),
      (∀ X : Fin (g + 1) → C, powLegs F (g + 1) X ≫ K =
        rowTurn θ (pairRow X) (2 * (i.castSucc : ℕ) + 1) 2 ≫ powLegs F (g + 1) X) ∧
      K = b • (gapImplementer F hθ hφ i.succ * twistAut hθ F (isActionFamily_chain hφ h) *
        (gapImplementer F hθ hφ i.succ)⁻¹).inv := by
    refine ⟨_, fun X => ?_, rfl⟩
    first
    | exact comp_eqToHom_turn (tensorPow_eq_rec F (g + 1)) (hK₀ X) (by rw [hK₀'])
    | exact comp_eqToHom_turn (tensorPow_eq_rec F (g + 1)) (hK₀ X)
        (by rw [hK₀', Linear.smul_comp, Linear.comp_smul])
    | exact comp_eqToHom_turn (tensorPow_eq_rec F (g + 1)) (hK₀ X)
        (by
          rw [← hK₀']
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
            Category.comp_id, Category.id_comp])
    | (rw [← hK₀']
       exact hK₀ X)
  refine hasTwistOperator_of_turned hθ hD Z hL hΦ hbd hf hb fun col φ => ?_
  rw [fillingVector_gapTurn hθ hD Z Φ hΦ i hT, ← hL, ← map_smul, ← Linear.comp_smul]
  refine congrArg L₀ ?_
  rw [← hK']
  exact (Category.assoc φ _ _).trans
    ((congrArg (φ ≫ ·) (hK _).symm).trans (Category.assoc φ _ K).symm)

omit [MonoidalLinear ℂ C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
include hL in
/-- A twist whose operator is that of `K⁻¹` under every closing has this operator. -/
theorem hasTwistOperator_of_closing
    (hclose : ∀ ψ : GluingPattern.tensorPow F.X (g + 1) ⟶ 𝟙_ C,
      ∃ (Λ : Z.obj (handleSurface g) →ₗ[ℂ] ℂ) (c : ℂ), c ≠ 0 ∧
        ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)),
          Λ (fillingVector Z.map Z.unit (handleFilling g X φ)) • 𝟙 (𝟙_ C) =
            c • (φ ≫ powLegs F (g + 1) X ≫ ψ))
    {c : Set (handleSurface (C := C) g).surface.carrier}
    {K : Aut (GluingPattern.tensorPow F.X (g + 1))}
    (h : ∀ t : Surface.Mod (handleSurface (C := C) g).surface.orientation
        (∅ : Set (handleSurface (C := C) g).surface.carrier),
      Surface.IsDehnTwist (handleSurface (C := C) g).surface.orientation ∅ c t →
      ∃ (f : Surface.diffeoGroup (handleSurface (C := C) g).surface.orientation
            (∅ : Set (handleSurface (C := C) g).surface.carrier))
        (f' : (handleSurface (C := C) g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
            (handleSurface (C := C) g).surface.carrier)
        (A : Z.obj (handleSurface g) ⟶ Z.obj (handleSurface g)) (a : ℂ),
        QuotientGroup.mk f = t ∧ f'.toHomeomorph = (f : _ ≃ₜ _) ∧
          IsCylinderOperator Z.map f' A ∧ a ≠ 0 ∧
          ∀ (X : Fin (g + 1) → C) (φ₀ : 𝟙_ C ⟶ rowObj (footRow g X))
            (ψ : GluingPattern.tensorPow F.X (g + 1) ⟶ 𝟙_ C)
            (Λ : Z.obj (handleSurface g) →ₗ[ℂ] ℂ),
            (∀ (Y : Fin (g + 1) → C) (φ₁ : 𝟙_ C ⟶ rowObj (footRow g Y)),
              Λ (fillingVector Z.map Z.unit (handleFilling g Y φ₁)) • 𝟙 (𝟙_ C) =
                φ₁ ≫ powLegs F (g + 1) Y ≫ ψ) →
            Λ (A.hom (fillingVector Z.map Z.unit (handleFilling g X φ₀))) • 𝟙 (𝟙_ C) =
              a • (φ₀ ≫ powLegs F (g + 1) X ≫ K.inv ≫ ψ)) :
    HasTwistOperator Z.map L₀ c K := by
  intro t ht
  obtain ⟨f, f', A, a, hf, hf', hA, ha, hΛA⟩ := h t ht
  refine ⟨f, f', A, a, hf, hf', hA, ha, fun v => ?_⟩
  refine LinearMap.congr_fun (f := A.hom ∘ₗ L₀.toLinearMap)
    (g := a • L₀.toLinearMap ∘ₗ Linear.rightComp ℂ (𝟙_ C) K.inv)
    (linearMap_ext_powLegs (F := F) (n := g + 1) fun col φ => ?_) v
  refine L₀.symm.injective (sub_eq_zero.1 (eq_zero_of_forall_comp_eq_zero fun ψ => ?_))
  obtain ⟨Λ, b, hb, hΛ⟩ := hclose ψ
  have hΛ' : ∀ (Y : Fin (g + 1) → C) (φ₁ : 𝟙_ C ⟶ rowObj (footRow g Y)),
      (b⁻¹ • Λ) (fillingVector Z.map Z.unit (handleFilling g Y φ₁)) • 𝟙 (𝟙_ C) =
        φ₁ ≫ powLegs F (g + 1) Y ≫ ψ := fun Y φ₁ => by
    rw [LinearMap.smul_apply, smul_eq_mul, mul_smul, hΛ, smul_smul, inv_mul_cancel₀ hb, one_smul]
  -- the closing reads the coupon of every vector
  have hev : ∀ y, (b⁻¹ • Λ) (L₀ y) • 𝟙 (𝟙_ C) = y ≫ ψ := fun y => by
    refine LinearMap.congr_fun
      (f := ((b⁻¹ • Λ) ∘ₗ L₀.toLinearMap).smulRight (𝟙 (𝟙_ C)))
      (g := Linear.rightComp ℂ (𝟙_ C) ψ)
      (linearMap_ext_powLegs (F := F) (n := g + 1) fun col₁ φ₁ => ?_) y
    show (b⁻¹ • Λ) (L₀ (φ₁ ≫ _)) • _ = (φ₁ ≫ _) ≫ ψ
    exact (congrArg (fun w => (b⁻¹ • Λ) w • 𝟙 (𝟙_ C)) (hL (fun j => (col₁ j).out) φ₁)).trans
      ((hΛ' (fun j => (col₁ j).out) φ₁).trans (Category.assoc φ₁ _ ψ).symm)
  rw [Preadditive.sub_comp, sub_eq_zero, ← hev, ← hev, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  show (b⁻¹ • Λ) (A.hom (L₀ (φ ≫ _))) • _ = (b⁻¹ • Λ) (a • L₀ ((φ ≫ _) ≫ K.inv)) • _
  refine ((congrArg (fun w => (b⁻¹ • Λ) (A.hom w) • 𝟙 (𝟙_ C))
    (hL (fun j => (col j).out) φ)).trans
    (hΛA (fun j => (col j).out) φ ψ _ hΛ')).trans ?_
  rw [map_smul, smul_eq_mul, mul_smul, hev]
  exact congrArg (a • ·) ((Category.assoc φ _ _).symm.trans (Category.assoc _ _ _).symm)

end DefectTQFT.HandlebodyModel

end
