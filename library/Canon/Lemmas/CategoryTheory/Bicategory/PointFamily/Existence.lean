/-
Split separable monads realise the adjointable retracts of a generator.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.OfRetraction
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.SplitCounit

/-!
# Existence of realisations

Let `X` be a retract of `R` whose point is left adjoint to the 1-morphism back, the projection
being the counit, and let `ψ` be multiplicative on the endomorphisms of `R`, with a unit. The
monad of the adjunction goes to a separable monad on `I`; if that splits through `Y` and the
idempotents of 2-morphisms split, the 1-morphisms `I ⟶ Y` belonging to the modules `ψ (x ≫ b)`
realise `X`.

## Main results

* `CategoryTheory.Bicategory.EndoMap.exists_monad_map`: monads go to monads.
* `CategoryTheory.Bicategory.Realisation.nonempty_of_separableMonadsSplit`: existence.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {R : M} {I : D} (ψ : EndoMap R I)

namespace EndoMap

variable {ψ}

@[reassoc]
theorem comp_inv_naturality_left {c c' : R ⟶ R} (η : c ⟶ c') (d : R ⟶ R) :
    ψ.functor.map η ▷ ψ.functor.obj d ≫ (ψ.comp c' d).inv =
      (ψ.comp c d).inv ≫ ψ.functor.map (η ▷ d) := by
  rw [Iso.comp_inv_eq, Category.assoc, ψ.comp_naturality_left, Iso.inv_hom_id_assoc]

@[reassoc]
theorem comp_inv_naturality_right (c : R ⟶ R) {d d' : R ⟶ R} (η : d ⟶ d') :
    ψ.functor.obj c ◁ ψ.functor.map η ≫ (ψ.comp c d').inv =
      (ψ.comp c d).inv ≫ ψ.functor.map (c ◁ η) := by
  rw [Iso.comp_inv_eq, Category.assoc, ψ.comp_naturality_right, Iso.inv_hom_id_assoc]

@[reassoc]
theorem comp_inv_assoc (c d e : R ⟶ R) :
    (ψ.comp c d).inv ▷ ψ.functor.obj e ≫ (ψ.comp (c ≫ d) e).inv ≫ ψ.functor.map (α_ c d e).hom =
      (α_ _ _ _).hom ≫ ψ.functor.obj c ◁ (ψ.comp d e).inv ≫ (ψ.comp c (d ≫ e)).inv := by
  rw [← cancel_mono (ψ.comp c (d ≫ e)).hom,
    ← cancel_mono (ψ.functor.obj c ◁ (ψ.comp d e).hom)]
  simp [ψ.comp_assoc]

@[reassoc]
theorem comp_reassociate_inv (c d e : R ⟶ R) :
    ψ.functor.obj c ◁ (ψ.comp d e).hom ≫ (α_ _ _ _).inv ≫
        (ψ.comp c d).inv ▷ ψ.functor.obj e =
      (ψ.comp c (d ≫ e)).inv ≫ ψ.functor.map (α_ c d e).inv ≫ (ψ.comp (c ≫ d) e).hom := by
  rw [← cancel_epi (ψ.comp c (d ≫ e)).hom, ← cancel_epi (ψ.functor.map (α_ c d e).hom),
    ψ.comp_assoc_assoc]
  simp [← Functor.map_comp_assoc]

@[reassoc]
theorem comp_reassociate (c d e : R ⟶ R) :
    (ψ.comp c d).hom ▷ ψ.functor.obj e ≫ (α_ _ _ _).hom ≫
        ψ.functor.obj c ◁ (ψ.comp d e).inv =
      (ψ.comp (c ≫ d) e).inv ≫ ψ.functor.map (α_ c d e).hom ≫ (ψ.comp c (d ≫ e)).hom := by
  rw [← cancel_epi (ψ.comp (c ≫ d) e).hom, ← ψ.comp_assoc_assoc]
  simp

/-- Multiplicative functors with a unit send monads to monads. -/
theorem exists_monad_map (e : ψ.functor.obj (𝟙 R) ≅ 𝟙 I)
    (hel : ∀ d : R ⟶ R, (ψ.comp (𝟙 R) d).hom ≫ e.hom ▷ ψ.functor.obj d ≫ (λ_ _).hom =
      ψ.functor.map (λ_ d).hom)
    (her : ∀ c : R ⟶ R, (ψ.comp c (𝟙 R)).hom ≫ ψ.functor.obj c ◁ e.hom ≫ (ρ_ _).hom =
      ψ.functor.map (ρ_ c).hom)
    {t : R ⟶ R} (m : t ≫ t ⟶ t) (u : 𝟙 R ⟶ t)
    (hl : u ▷ t ≫ m = (λ_ t).hom) (hr : t ◁ u ≫ m = (ρ_ t).hom)
    (ha : m ▷ t ≫ m = (α_ t t t).hom ≫ t ◁ m ≫ m) :
    ∃ T : MonObj (ψ.functor.obj t),
      (T.mul : ψ.functor.obj t ≫ ψ.functor.obj t ⟶ ψ.functor.obj t) =
          (ψ.comp t t).inv ≫ ψ.functor.map m ∧
        (T.one : 𝟙 I ⟶ ψ.functor.obj t) = e.inv ≫ ψ.functor.map u := by
  let one : 𝟙 I ⟶ ψ.functor.obj t := e.inv ≫ ψ.functor.map u
  let mul : ψ.functor.obj t ≫ ψ.functor.obj t ⟶ ψ.functor.obj t :=
    (ψ.comp t t).inv ≫ ψ.functor.map m
  have h₁ : one ▷ ψ.functor.obj t ≫ mul = (λ_ _).hom := by
    simp only [one, mul, comp_whiskerRight, Category.assoc, comp_inv_naturality_left_assoc,
      ← Functor.map_comp, hl, ← hel]
    simp
  have h₂ : ψ.functor.obj t ◁ one ≫ mul = (ρ_ _).hom := by
    simp only [one, mul, Bicategory.whiskerLeft_comp, Category.assoc,
      comp_inv_naturality_right_assoc, ← Functor.map_comp, hr, ← her]
    simp
  have h₃ : mul ▷ ψ.functor.obj t ≫ mul = (α_ _ _ _).hom ≫ ψ.functor.obj t ◁ mul ≫ mul := by
    simp only [mul, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
      comp_inv_naturality_left_assoc, comp_inv_naturality_right_assoc, ← Functor.map_comp, ha]
    simp only [Functor.map_comp, comp_inv_assoc_assoc]
  exact ⟨{ one := one, mul := mul, one_mul := h₁, mul_one := h₂, mul_assoc := h₃ }, rfl, rfl⟩

end EndoMap

namespace Realisation

variable {ψ} {X : M} {r : PointRetraction R X}

/-- The monad of an adjointable retraction is separable, also after a multiplicative functor. -/
theorem exists_separable_monad_map (adj : r.point ⊣ r.back) (hc : adj.counit = r.ret)
    (e : ψ.functor.obj (𝟙 R) ≅ 𝟙 I)
    (hel : ∀ d : R ⟶ R, (ψ.comp (𝟙 R) d).hom ≫ e.hom ▷ ψ.functor.obj d ≫ (λ_ _).hom =
      ψ.functor.map (λ_ d).hom)
    (her : ∀ c : R ⟶ R, (ψ.comp c (𝟙 R)).hom ≫ ψ.functor.obj c ◁ e.hom ≫ (ρ_ _).hom =
      ψ.functor.map (ρ_ c).hom) :
    ∃ T : MonObj (ψ.functor.obj (r.point ≫ r.back)),
      (T.mul : _ ≫ _ ⟶ _) = (ψ.comp _ _).inv ≫ ψ.functor.map (rightAct r.ret r.point) ∧
        (T.one : 𝟙 I ⟶ _) = e.inv ≫ ψ.functor.map adj.unit ∧
        @IsSeparableMonad D _ I (ψ.functor.obj (r.point ≫ r.back)) T := by
  obtain ⟨T, hm, hu⟩ := EndoMap.exists_monad_map e hel her (t := r.point ≫ r.back)
    (rightAct r.ret r.point) adj.unit
    (by
      rw [← hc]
      calc adj.unit ▷ (r.point ≫ r.back) ≫ rightAct adj.counit r.point
          = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ r.back ⊗≫ 𝟙 _ := by
            rw [rightAct, leftZigzag]; bicategory
        _ = _ := by rw [adj.left_triangle]; bicategory)
    (by rw [← hc, rightAct_unit])
    (rightAct_assoc r.ret r.point)
  refine ⟨T, hm, hu,
    ψ.functor.map (𝟙 _ ⊗≫ r.point ◁ r.sec ▷ r.back ⊗≫ 𝟙 _) ≫ (ψ.comp _ _).hom, ?_, ?_, ?_⟩
  · rw [hm]
    simp only [Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight,
      EndoMap.comp_reassociate_inv_assoc, ← ψ.comp_naturality_left]
    rw [EndoMap.comp_inv_naturality_right_assoc]
    simp only [← Functor.map_comp_assoc]
    congr 3
    calc rightAct r.ret r.point ≫ (𝟙 _ ⊗≫ r.point ◁ r.sec ▷ r.back ⊗≫ 𝟙 _)
        = 𝟙 _ ⊗≫ r.point ◁ (r.ret ▷ 𝟙 X ≫ 𝟙 X ◁ r.sec) ▷ r.back ⊗≫ 𝟙 _ := by
          rw [rightAct]; bicategory
      _ = 𝟙 _ ⊗≫ r.point ◁ ((r.back ≫ r.point) ◁ r.sec ≫ r.ret ▷ (r.back ≫ r.point)) ▷ r.back ⊗≫
            𝟙 _ := by rw [whisker_exchange]
      _ = _ := by rw [rightAct]; bicategory
  · rw [hm]
    simp only [Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight,
      EndoMap.comp_reassociate_assoc, ← ψ.comp_naturality_right]
    rw [EndoMap.comp_inv_naturality_left_assoc]
    simp only [← Functor.map_comp_assoc]
    congr 3
    calc rightAct r.ret r.point ≫ (𝟙 _ ⊗≫ r.point ◁ r.sec ▷ r.back ⊗≫ 𝟙 _)
        = 𝟙 _ ⊗≫ r.point ◁ (𝟙 X ◁ r.ret ≫ r.sec ▷ 𝟙 X) ▷ r.back ⊗≫ 𝟙 _ := by
          rw [rightAct]; bicategory
      _ = 𝟙 _ ⊗≫ r.point ◁ (r.sec ▷ (r.back ≫ r.point) ≫ (r.back ≫ r.point) ◁ r.ret) ▷ r.back ⊗≫
            𝟙 _ := by rw [← whisker_exchange]
      _ = _ := by rw [rightAct]; bicategory
  · rw [hm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
    rw [← ψ.functor.map_id]
    congr 1
    calc _ = 𝟙 _ ⊗≫ r.point ◁ (r.sec ≫ r.ret) ▷ r.back ⊗≫ 𝟙 _ := by rw [rightAct]; bicategory
      _ = _ := by rw [r.sec_ret]; bicategory

variable (hI : ∀ a b : D, IsIdempotentComplete (a ⟶ b))

include hI in
/-- **Split separable monads give realisations.** -/
theorem nonempty_of_separableMonadsSplit (adj : r.point ⊣ r.back) (hc : adj.counit = r.ret)
    (hD : SeparableMonadsSplit D) (e : ψ.functor.obj (𝟙 R) ≅ 𝟙 I)
    (hel : ∀ d : R ⟶ R, (ψ.comp (𝟙 R) d).hom ≫ e.hom ▷ ψ.functor.obj d ≫ (λ_ _).hom =
      ψ.functor.map (λ_ d).hom)
    (her : ∀ c : R ⟶ R, (ψ.comp c (𝟙 R)).hom ≫ ψ.functor.obj c ◁ e.hom ≫ (ρ_ _).hom =
      ψ.functor.map (ρ_ c).hom) :
    Nonempty (Realisation ψ r) := by
  obtain ⟨T, hm, hu, hsep⟩ := exists_separable_monad_map adj hc e hel her
  obtain ⟨Y, l, rr, S, hS⟩ := @hD I (ψ.functor.obj (r.point ≫ r.back)) T hsep
  have : IsSplitEpi S.adj.counit := hS
  set σ := section_ S.adj.counit
  have hσ : σ ≫ S.adj.counit = 𝟙 _ := IsSplitEpi.id _
  have hmul : rightAct S.adj.counit l ≫ S.ψ.hom =
      S.ψ.hom ▷ (l ≫ rr) ≫ _ ◁ S.ψ.hom ≫ (ψ.comp _ _).inv ≫
        ψ.functor.map (rightAct r.ret r.point) := by
    rw [← hm]
    refine Eq.trans ?_ S.mul_ψ
    rw [rightAct]; bicategory
  have hunit : S.adj.unit ≫ S.ψ.hom = e.inv ≫ ψ.functor.map adj.unit := S.unit_ψ.trans hu
  let N (x : R ⟶ X) : I ⟶ I := ψ.functor.obj (x ≫ r.back)
  let ac (x : R ⟶ X) : N x ≫ l ≫ rr ⟶ N x :=
    N x ◁ S.ψ.hom ≫ (ψ.comp _ _).inv ≫ ψ.functor.map (rightAct r.ret x)
  have hassoc (x : R ⟶ X) : ac x ▷ (l ≫ rr) ≫ ac x =
      (α_ _ _ _).hom ≫ N x ◁ rightAct S.adj.counit l ≫ ac x := by
    rw [← Bicategory.whiskerLeft_comp_assoc, hmul]
    simp only [ac, N, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
      EndoMap.comp_inv_naturality_right_assoc]
    rw [← whisker_exchange_assoc (ψ.functor.map _), ← whisker_exchange_assoc (ψ.comp _ _).inv]
    simp only [EndoMap.comp_inv_naturality_left_assoc, ← Functor.map_comp, rightAct_assoc]
    simp only [Functor.map_comp, EndoMap.comp_inv_assoc_assoc]
    simp
  have hone (x : R ⟶ X) : N x ◁ S.adj.unit ≫ ac x = (ρ_ (N x)).hom := by
    simp only [ac, N, ← Bicategory.whiskerLeft_comp_assoc, hunit]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc,
      EndoMap.comp_inv_naturality_right_assoc, ← Functor.map_comp]
    rw [← hc, rightAct_unit, ← her]
    simp
  choose P φ hφ using fun x => exists_rightAct_iso S.adj hσ (hI _ _) (N x) (ac x) (hassoc x)
    (hone x)
  have hlin {x y : R ⟶ X} (θ : x ⟶ y) :
      ψ.functor.map (θ ▷ r.back) ▷ (l ≫ rr) ≫ ac y = ac x ≫ ψ.functor.map (θ ▷ r.back) := by
    simp only [ac, N]
    rw [← whisker_exchange_assoc, EndoMap.comp_inv_naturality_left_assoc]
    simp only [Category.assoc, ← Functor.map_comp, rightAct_naturality]
  have hlift {x y : R ⟶ X} (θ : x ⟶ y) : ∃ γ : P x ⟶ P y,
      γ ▷ rr = (φ x).hom ≫ ψ.functor.map (θ ▷ r.back) ≫ (φ y).inv := by
    refine exists_whiskerRight_eq_of_rightAct hσ _ ?_
    rw [← cancel_mono (φ y).hom]
    simp only [comp_whiskerRight, Category.assoc, hφ, Iso.inv_hom_id, Category.comp_id]
    rw [← comp_whiskerRight_assoc (φ y).inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      hlin, ← reassoc_of% (hφ x)]
  choose γ hγ using @hlift
  let F : (R ⟶ X) ⥤ (I ⟶ Y) :=
    { obj := P
      map := fun θ => γ θ
      map_id := fun x => eq_of_whiskerRight_eq_of_counit hσ (by simp [hγ, N])
      map_comp := fun θ θ' => eq_of_whiskerRight_eq_of_counit hσ (by
        rw [comp_whiskerRight, hγ, hγ, hγ]
        simp [N]) }
  let Φ (c : R ⟶ R) (x : R ⟶ X) : (ψ.functor.obj c ≫ P x) ≫ rr ≅ P (c ≫ x) ≫ rr :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ (φ x) ≪≫ (ψ.comp c (x ≫ r.back)).symm ≪≫
      ψ.functor.mapIso (α_ c x r.back).symm ≪≫ (φ (c ≫ x)).symm
  have hΦ (c : R ⟶ R) (x : R ⟶ X) : ∃ a : ψ.functor.obj c ≫ P x ≅ P (c ≫ x),
      a.hom ▷ rr = (Φ c x).hom ∧ a.inv ▷ rr = (Φ c x).inv := by
    refine exists_iso_whiskerRight_eq_of_rightAct hσ _ ?_
    have hK : (Φ c x).hom ≫ (φ (c ≫ x)).hom = (α_ _ _ _).hom ≫ ψ.functor.obj c ◁ (φ x).hom ≫
        (ψ.comp c (x ≫ r.back)).inv ≫ ψ.functor.map (α_ c x r.back).inv := by simp [Φ, N]
    have hac : ψ.functor.map (α_ c x r.back).inv ▷ (l ≫ rr) ≫ ac (c ≫ x) =
        ψ.functor.obj (c ≫ x ≫ r.back) ◁ S.ψ.hom ≫ (ψ.comp _ _).inv ≫
          ψ.functor.map (α_ c (x ≫ r.back) _).hom ≫ ψ.functor.map (c ◁ rightAct r.ret x) ≫
            ψ.functor.map (α_ c x r.back).inv := by
      simp only [ac, N]
      rw [← whisker_exchange_assoc, EndoMap.comp_inv_naturality_left_assoc]
      simp only [← Functor.map_comp, rightAct_comp, inv_hom_whiskerRight_assoc]
    have hback : (ψ.comp c (x ≫ r.back)).inv ▷ (l ≫ rr) ≫
        ψ.functor.map (α_ c x r.back).inv ▷ (l ≫ rr) ≫ ac (c ≫ x) =
        (α_ _ _ _).hom ≫ ψ.functor.obj c ◁ ac x ≫ (ψ.comp c (x ≫ r.back)).inv ≫
          ψ.functor.map (α_ c x r.back).inv := by
      rw [hac, ← whisker_exchange_assoc, EndoMap.comp_inv_assoc_assoc]
      simp [ac, N, EndoMap.comp_inv_naturality_right_assoc]
    rw [← cancel_mono (φ (c ≫ x)).hom, Category.assoc, hφ, ← comp_whiskerRight_assoc, hK,
      Category.assoc, hK]
    simp only [comp_whiskerRight, Category.assoc, hback, rightAct_comp, Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc (ψ.functor.obj c) (rightAct S.adj.counit (P x)), hφ]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_middle_assoc]
  choose act hact hacti using hΦ
  let W : PointFamily ψ X Y :=
    { functor := F
      act := act
      act_naturality_left := fun {c c'} η x => eq_of_whiskerRight_eq_of_counit hσ (by
        simp [hact, F, hγ, Φ, N]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          EndoMap.comp_inv_naturality_left_assoc, ← Functor.map_comp_assoc,
          ← Functor.map_comp_assoc, associator_inv_naturality_left])
      act_naturality_right := fun c {x y} θ => eq_of_whiskerRight_eq_of_counit hσ (by
        simp [hact, F, hγ, Φ, N]
        rw [EndoMap.comp_inv_naturality_right_assoc])
      act_assoc := fun c d x => eq_of_whiskerRight_eq_of_counit hσ (by
        simp [hact, F, hγ, Φ, N]
        rw [associator_naturality_left_assoc, ← associator_naturality_right_assoc,
          ← whisker_exchange_assoc, EndoMap.comp_reassociate_assoc,
          EndoMap.comp_inv_naturality_right_assoc]
        simp only [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
        rw [show (α_ c d (x ≫ r.back)).hom ≫ c ◁ (α_ d x r.back).inv ≫
            (α_ c (d ≫ x) r.back).inv =
          (α_ (c ≫ d) x r.back).inv ≫ (α_ c d x).hom ▷ r.back by bicategory]) }
  let pb : W.postcomp rr ≅ (PointFamily.regular ψ).precomp r.back :=
    PointFamily.isoMk (NatIso.ofComponents φ fun {x y} θ => by
      change γ θ ▷ rr ≫ (φ y).hom = (φ x).hom ≫ ψ.functor.map (θ ▷ r.back)
      simp [hγ]) fun c x => by
      change ψ.functor.obj c ◁ (φ x).hom ≫ (ψ.comp c (x ≫ r.back)).inv ≫
          ψ.functor.map (α_ c x r.back).inv =
        ((α_ _ _ _).inv ≫ (act c x).hom ▷ rr) ≫ (φ (c ≫ x)).hom
      simp [hact, Φ]
  obtain ⟨κ, hκ, hκi⟩ := exists_iso_whiskerRight_eq_of_rightAct hσ
    (φ r.point ≪≫ S.ψ.symm : P r.point ≫ rr ≅ l ≫ rr) (by
      rw [← cancel_mono S.ψ.hom]
      simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc, hmul,
        Iso.inv_hom_id, Category.comp_id, inv_hom_whiskerRight_assoc, hφ, ac, N])
  refine nonempty_of_ret r W rr pb (rr ◁ κ.hom ≫ S.adj.counit) (σ ≫ rr ◁ κ.inv)
    (by simp [hσ]) fun x => eq_of_whiskerRight_eq_of_counit hσ ?_
  change (P x ◁ (rr ◁ κ.hom ≫ S.adj.counit)) ▷ rr =
    ((α_ _ _ _).inv ≫ (φ x).hom ▷ P r.point ≫
      ((act (x ≫ r.back) r.point).hom ≫ γ ((α_ _ _ _).hom ≫ x ◁ r.ret ≫ (ρ_ x).hom)) ≫
        (ρ_ _).inv) ▷ rr
  simp [hact, hγ, Φ, N]
  have h : (P x ≫ rr) ◁ κ.hom ▷ rr ≫ rightAct S.adj.counit (P x) =
      (φ x).hom ▷ (P r.point ≫ rr) ≫ N x ◁ (φ r.point).hom ≫ (ψ.comp _ _).inv ≫
        ψ.functor.map (rightAct r.ret x) ≫ (φ x).inv := by
    rw [← cancel_mono (φ x).hom, Category.assoc, hφ, hκ, ← Category.assoc, whisker_exchange]
    simp [ac, N]
  have hr : ψ.functor.map (α_ (x ≫ r.back) r.point r.back).inv ≫
      ψ.functor.map ((α_ x r.back r.point).hom ▷ r.back) ≫
        ψ.functor.map (α_ x (r.back ≫ r.point) r.back).hom ≫
          ψ.functor.map (x ◁ r.ret ▷ r.back) ≫ ψ.functor.map (x ◁ (λ_ r.back).hom) =
      ψ.functor.map (rightAct r.ret x) := by
    simp only [← Functor.map_comp]
    congr 1
    rw [rightAct]
    bicategory
  calc _ = 𝟙 _ ⊗≫ ((P x ≫ rr) ◁ κ.hom ▷ rr ≫ rightAct S.adj.counit (P x)) ⊗≫ 𝟙 _ := by
        rw [rightAct]; bicategory
    _ = _ := by
      rw [h, ← hr]
      simp [N, bicategoricalComp]

end Realisation

end CategoryTheory.Bicategory

end
