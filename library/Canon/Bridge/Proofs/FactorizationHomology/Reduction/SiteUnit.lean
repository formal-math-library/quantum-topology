/-
The twist of a modelled site vanishes by the two coherences with the unit.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachDiscNatural
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SiteTwist

/-!
# A modelled site with exact unit

When the unit of a modelled site is that of the action and no disc is a unit of the product of
discs on the two sides, the twist of associativity vanishes: associativity is the associator.
Every model has a change of coordinates after which the unit is that of the action.

* `DiskFunctor.AttachSite.Model.exists_isUnital`: the change of coordinates.
* `DiskFunctor.AttachSite.Model.IsUnital.assoc_intoIso`: associativity is the associator.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.AttachSite.Model

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  {A : Type*} [Category A] [MonoidalCategory A] {M : Type*} [Category M] [MonoidalRightAction A M]
  {N : AttachSite D} {eA : A ⥤ F.obj D.disc} {eM : M ⥤ F.obj N.base}

/-- The unit read through attaching the unit object. -/
abbrev unitComposite (W : N.Model eA eM) (one : D.one ≅ eA.obj (𝟙_ A)) (m : M) :
    (N.act.obj D.one).obj (eM.obj m) ≅ eM.obj m :=
  (N.act.mapIso one).app (eM.obj m) ≪≫ W.intoIso m (𝟙_ A) ≪≫ eM.mapIso (ρᵣ[A] m)

/-- The unit is that of the action. -/
def IsUnital (W : N.Model eA eM) (one : D.one ≅ eA.obj (𝟙_ A)) : Prop :=
  ∀ m, (W.unitComposite one m).hom = (N.unit (eM.obj m)).hom

/-- An automorphism of the object, on pairs. -/
abbrev pairShift (φ : eM ≅ eM) : eM.prod eA ⋙ N.pair.value ≅ eM.prod eA ⋙ N.pair.value :=
  Functor.isoWhiskerRight (NatIso.prod φ (Iso.refl eA)) N.pair.value

/-- Changing the coordinate of the object. -/
def shiftCoord (W : N.Model eA eM) (φ : eM ≅ eM) : N.Model eA eM :=
  { W with
    coord := pairShift φ ≪≫ W.coord
    product_snd := fun m a b => by
      refine Eq.trans (congrArg (fun t => _ ≫ t) ?_) (W.product_snd m a b)
      refine (congrArg (· ≫ N.pair.proj₂ (eM.obj m) (eA.obj (a ⊗ b))) (lift_comp_lift
        (W.coord.inv.app (m, a ⊗ b)) ((pairShift φ).inv.app (m, a ⊗ b))).symm).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (lift (W.coord.inv.app (m, a ⊗ b)) ≫ ·) ?_)
      refine (N.pair.liftMap_proj₂ (φ.inv.app m) (𝟙 (eA.obj (a ⊗ b)))).trans ?_
      rw [lift_id]
      exact Category.comp_id _ }

theorem shiftCoord_intoIso (W : N.Model eA eM) (φ : eM ≅ eM) (m : M) (a : A) :
    ((W.shiftCoord φ).intoIso m a).hom =
      (N.act.obj (eA.obj a)).map (φ.hom.app m) ≫ (W.intoIso m a).hom :=
  (congrArg (· ≫ W.attachIso.hom.app (m, a)) ((F.app N.attach).map_comp
    ((pairShift φ).hom.app (m, a)) (W.coord.hom.app (m, a)))).trans (Category.assoc _ _ _)

theorem shiftCoord_mulIso (W : N.Model eA eM) (φ : eM ≅ eM) (a b : A) :
    (W.shiftCoord φ).mulIso a b = W.mulIso a b := by
  rfl

theorem unitComposite_natural (W : N.Model eA eM) (one : D.one ≅ eA.obj (𝟙_ A)) {m m' : M}
    (f : m ⟶ m') :
    (N.act.obj D.one).map (eM.map f) ≫ (W.unitComposite one m').hom =
      (W.unitComposite one m).hom ≫ eM.map f := by
  simp only [unitComposite, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
    NatTrans.naturality_assoc, ← Functor.map_comp]
  rw [reassoc_of% W.intoIso_natural f, ← Functor.map_comp, actionUnitIso_hom_naturality]

/-- Some change of coordinates makes the unit that of the action. -/
theorem exists_isUnital (W : N.Model eA eM) (one : D.one ≅ eA.obj (𝟙_ A)) :
    ∃ φ : eM ≅ eM, (W.shiftCoord φ).IsUnital one := by
  refine ⟨NatIso.ofComponents (fun m => (W.unitComposite one m).symm ≪≫ N.unit (eM.obj m))
    fun {m m'} f => ?_, fun m => ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← N.unit_natural (eM.map f), ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ (N.unit (eM.obj m')).hom) ?_
    rw [Iso.comp_inv_eq, Category.assoc, W.unitComposite_natural one f, Iso.inv_hom_id_assoc]
  · obtain ⟨φ, hφ⟩ : ∃ φ, φ = (W.unitComposite one m).symm ≪≫ N.unit (eM.obj m) := ⟨_, rfl⟩
    have h := N.unit_natural φ.hom
    rw [← Iso.eq_comp_inv, Category.assoc] at h
    simp only [unitComposite, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      shiftCoord_intoIso, NatIso.ofComponents_hom_app, Category.assoc]
    rw [← NatTrans.naturality_assoc]
    have hu : (N.act.map one.hom).app (eM.obj m) ≫ (W.intoIso m (𝟙_ A)).hom ≫ eM.map (ρᵣ[A] m).hom =
        (W.unitComposite one m).hom := by
      simp only [unitComposite, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    rw [hu]
    have h' : (N.act.obj D.one).map φ.hom ≫ (W.unitComposite one m).hom =
        (N.unit (eM.obj m)).hom := by
      rw [h, hφ, Iso.trans_hom, Iso.symm_hom]
      simp
    subst hφ
    exact h'

variable {W : N.Model eA eM} {one : D.one ≅ eA.obj (𝟙_ A)} (hW : W.IsUnital one)
  (hlast : ∀ (m : M) (a : A),
    (N.assoc (eM.obj m) (eA.obj a) D.one).hom ≫
        (N.act.map ((D.mul.obj (eA.obj a)).map one.hom ≫ (W.mulIso a (𝟙_ A)).hom ≫
          eA.map (ρ_ a).hom)).app (eM.obj m) =
      (N.unit ((N.act.obj (eA.obj a)).obj (eM.obj m))).hom)
  (hfirst : ∀ (m : M) (b : A),
    (N.assoc (eM.obj m) D.one (eA.obj b)).hom ≫
        (N.act.map ((D.mul.map one.hom).app (eA.obj b) ≫ (W.mulIso (𝟙_ A) b).hom ≫
          eA.map (λ_ b).hom)).app (eM.obj m) =
      (N.act.obj (eA.obj b)).map (N.unit (eM.obj m)).hom)

include hW hlast in
/-- The last disc empty, a twist is the identity. -/
theorem IsUnital.twist_last {m : M} {a : A}
    {K : (N.act.obj (eA.obj (𝟙_ A))).obj (eM.obj (m ⊙ᵣ a)) ⟶
      (N.act.obj (eA.obj (𝟙_ A))).obj (eM.obj (m ⊙ᵣ a))}
    (h : (N.assoc (eM.obj m) (eA.obj a) (eA.obj (𝟙_ A))).hom ≫
          (N.act.map (W.mulIso a (𝟙_ A)).hom).app (eM.obj m) ≫ (W.intoIso m (a ⊗ 𝟙_ A)).hom =
        (N.act.obj (eA.obj (𝟙_ A))).map (W.intoIso m a).hom ≫ K ≫
          (W.intoIso (m ⊙ᵣ a) (𝟙_ A)).hom ≫ eM.map (αᵣ m a (𝟙_ A)).inv) :
    K = 𝟙 _ := by
  let P := (N.act.map one.hom).app ((N.act.obj (eA.obj a)).obj (eM.obj m))
  let r := eM.map (ρᵣ[A] (m ⊙ᵣ a)).hom
  let i := (W.intoIso (m ⊙ᵣ a) (𝟙_ A)).hom
  have hu : (N.act.map one.hom).app (eM.obj (m ⊙ᵣ a)) ≫ i ≫ r =
      (N.unit (eM.obj (m ⊙ᵣ a))).hom := hW (m ⊙ᵣ a)
  have hnat : P ≫ (N.act.obj (eA.obj (𝟙_ A))).map (W.intoIso m a).hom =
      (N.act.obj D.one).map (W.intoIso m a).hom ≫ (N.act.map one.hom).app _ :=
    ((N.act.map one.hom).naturality (W.intoIso m a).hom).symm
  have hn := N.assoc_natural_disc (eM.obj m) (𝟙 (eA.obj a)) one.hom
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hn
  have h₁ : P ≫ ((N.assoc (eM.obj m) (eA.obj a) (eA.obj (𝟙_ A))).hom ≫
      (N.act.map (W.mulIso a (𝟙_ A)).hom).app (eM.obj m) ≫ (W.intoIso m (a ⊗ 𝟙_ A)).hom) ≫
        eM.map (m ⊴ᵣ (ρ_ a).hom) =
      (N.act.obj D.one).map (W.intoIso m a).hom ≫ (N.act.map one.hom).app _ ≫ i ≫ r := by
    rw [hu, N.unit_natural, ← hlast m a, Category.assoc, Category.assoc,
      ← W.intoIso_natural_disc m (ρ_ a).hom, reassoc_of% hn]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  have h₂ : P ≫ ((N.act.obj (eA.obj (𝟙_ A))).map (W.intoIso m a).hom ≫ K ≫ i ≫
      eM.map (αᵣ m a (𝟙_ A)).inv) ≫ eM.map (m ⊴ᵣ (ρ_ a).hom) =
      (N.act.obj D.one).map (W.intoIso m a).hom ≫ (N.act.map one.hom).app _ ≫ K ≫ i ≫ r := by
    simp only [Category.assoc]
    rw [← eM.map_comp, actionHom_rightUnitor, Iso.inv_hom_id_assoc, reassoc_of% hnat]
  rw [h, h₂, cancel_epi, cancel_epi] at h₁
  rw [← cancel_mono (i ≫ r), Category.id_comp, h₁]

include hW hfirst in
/-- The first disc empty, a twist is the identity. -/
theorem IsUnital.twist_first {m : M} {b : A}
    {K : (N.act.obj (eA.obj b)).obj (eM.obj (m ⊙ᵣ 𝟙_ A)) ⟶
      (N.act.obj (eA.obj b)).obj (eM.obj (m ⊙ᵣ 𝟙_ A))}
    (h : (N.assoc (eM.obj m) (eA.obj (𝟙_ A)) (eA.obj b)).hom ≫
          (N.act.map (W.mulIso (𝟙_ A) b).hom).app (eM.obj m) ≫ (W.intoIso m (𝟙_ A ⊗ b)).hom =
        (N.act.obj (eA.obj b)).map (W.intoIso m (𝟙_ A)).hom ≫ K ≫
          (W.intoIso (m ⊙ᵣ 𝟙_ A) b).hom ≫ eM.map (αᵣ m (𝟙_ A) b).inv) :
    K = 𝟙 _ := by
  let P := (N.act.obj (eA.obj b)).map ((N.act.map one.hom).app (eM.obj m))
  let Φ := (N.act.obj (eA.obj b)).map (W.intoIso m (𝟙_ A)).hom
  let R := (N.act.obj (eA.obj b)).map (eM.map (ρᵣ[A] m).hom)
  have hu : (N.act.map one.hom).app (eM.obj m) ≫ (W.intoIso m (𝟙_ A)).hom ≫ eM.map (ρᵣ[A] m).hom =
      (N.unit (eM.obj m)).hom := hW m
  have hn := N.assoc_natural_disc (eM.obj m) one.hom (𝟙 (eA.obj b))
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at hn
  have h₁ : P ≫ ((N.assoc (eM.obj m) (eA.obj (𝟙_ A)) (eA.obj b)).hom ≫
      (N.act.map (W.mulIso (𝟙_ A) b).hom).app (eM.obj m) ≫ (W.intoIso m (𝟙_ A ⊗ b)).hom) ≫
        eM.map (m ⊴ᵣ (λ_ b).hom) = P ≫ Φ ≫ R ≫ (W.intoIso m b).hom := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp only [Category.assoc]
    rw [hu, ← hfirst m b, Category.assoc,
      ← W.intoIso_natural_disc m (λ_ b).hom, reassoc_of% hn]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  have h₂ : P ≫ (Φ ≫ K ≫ (W.intoIso (m ⊙ᵣ 𝟙_ A) b).hom ≫
      eM.map (αᵣ m (𝟙_ A) b).inv) ≫ eM.map (m ⊴ᵣ (λ_ b).hom) =
      P ≫ Φ ≫ K ≫ R ≫ (W.intoIso m b).hom := by
    simp only [Category.assoc]
    rw [← eM.map_comp, actionHom_leftUnitor, Iso.inv_hom_id_assoc,
      ← W.intoIso_natural (ρᵣ[A] m).hom b]
  rw [h, h₂, cancel_epi, cancel_epi] at h₁
  rw [← cancel_mono (R ≫ (W.intoIso m b).hom), Category.id_comp, h₁]

include hW hlast hfirst in
/-- **With exact units associativity is the associator.** -/
theorem IsUnital.assoc_intoIso [HasZeroMorphisms A] [HasZeroMorphisms M] (m : M) (a b : A) :
    (N.assoc (eM.obj m) (eA.obj a) (eA.obj b)).hom ≫
        (N.act.map (W.mulIso a b).hom).app (eM.obj m) ≫ (W.intoIso m (a ⊗ b)).hom =
      (N.act.obj (eA.obj b)).map (W.intoIso m a).hom ≫ (W.intoIso (m ⊙ᵣ a) b).hom ≫
        eM.map (αᵣ m a b).inv := by
  obtain ⟨ζ, ε, hT⟩ := W.exists_assoc_twist
  suffices hK : (N.act.obj (eA.obj b)).map (ζ m a).hom ≫
      (N.act.map (ε b).hom).app (eM.obj (m ⊙ᵣ a)) = 𝟙 _ by
    rw [hT m a b, hK, Category.id_comp]
  have h₁ := hW.twist_last hlast (hT m a (𝟙_ A))
  have h₂ := hW.twist_last hlast (hT (m ⊙ᵣ a) (𝟙_ A) (𝟙_ A))
  have h₃ := hW.twist_first hfirst (hT (m ⊙ᵣ a) (𝟙_ A) b)
  let r := eM.mapIso (ρᵣ[A] (m ⊙ᵣ a))
  let ζ' := r.inv ≫ (ζ (m ⊙ᵣ a) (𝟙_ A)).hom ≫ r.hom
  have hconj : ∀ c : A, (N.act.obj (eA.obj c)).map (ζ (m ⊙ᵣ a) (𝟙_ A)).hom ≫
      (N.act.map (ε c).hom).app _ = 𝟙 _ →
      (N.act.obj (eA.obj c)).map ζ' ≫ (N.act.map (ε c).hom).app (eM.obj (m ⊙ᵣ a)) = 𝟙 _ := by
    intro c hc
    simp only [ζ', Functor.map_comp, Category.assoc]
    rw [(N.act.map (ε c).hom).naturality r.hom, reassoc_of% hc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hζ : (ζ m a).hom = ζ' := by
    have h := (cancel_mono ((N.act.map (ε (𝟙_ A)).hom).app (eM.obj (m ⊙ᵣ a)))).1
      (h₁.trans (hconj _ h₂).symm)
    have h' := congrArg (fun t => (N.act.map one.hom).app _ ≫ t) h
    simp only [← NatTrans.naturality, cancel_mono] at h'
    rw [← cancel_epi (N.unit (eM.obj (m ⊙ᵣ a))).hom, ← N.unit_natural, ← N.unit_natural, h']
  rw [hζ]
  exact hconj b h₃

end FactorizationHomology.Bridge.DiskFunctor.AttachSite.Model

end
