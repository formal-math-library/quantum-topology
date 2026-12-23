/-
The values of a cocone on a round model inside one family come from those inside the planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ComparisonTransport
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.OrbitFunctors

/-!
# The values of a cocone inside one family

When the families of a round model are joined to the discs inside one plane, the values of a
cocone inside each family are those inside the planes followed by the linear functor of the family,
by a unique comparison which at the whole discs is the defining isomorphism.

* `PlaneProducts.exists_comparison_one`, `PlaneProducts.exists_comparison`
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY

/-- A transformation fixed after an isomorphism is fixed before it. -/
theorem app_comp_eq_of_iso {X Y : Type*} [Category X] [Category Y] {Λ Φ : X ⥤ Y} (θ : Λ ⟶ Φ)
    {a b : X} (u : a ≅ b) {t : Y} (K : Φ.obj a ≅ t) (W : Λ.obj a ⟶ t)
    (h : θ.app b = Λ.map u.inv ≫ W ≫ K.inv ≫ Φ.map u.hom) : θ.app a ≫ K.hom = W := by
  rw [← cancel_epi (Λ.map u.inv), ← cancel_mono (K.inv ≫ Φ.map u.hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [θ.naturality_assoc, ← Functor.map_comp, Iso.inv_hom_id, Φ.map_id, Category.comp_id, h]

/-- Three commuting squares in a row commute. -/
theorem comp_squares {Y : Type*} [Category Y] {a a' b b' c c' d d' : Y} {f₁ : a ⟶ b} {f₂ : b ⟶ c}
    {f₃ : c ⟶ d} {g₁ : a' ⟶ b'} {g₂ : b' ⟶ c'} {g₃ : c' ⟶ d'} {p : a ⟶ a'} {q : b ⟶ b'}
    {r : c ⟶ c'} {t : d ⟶ d'} (h₁ : f₁ ≫ q = p ≫ g₁) (h₂ : q ≫ g₂ = f₂ ≫ r)
    (h₃ : r ≫ g₃ = f₃ ≫ t) : (f₁ ≫ f₂ ≫ f₃) ≫ t = p ≫ g₁ ≫ g₂ ≫ g₃ := by
  rw [Category.assoc, Category.assoc, ← h₃, ← reassoc_of% h₂, reassoc_of% h₁]

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {D : PlaneModel P} {A : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier]

namespace PlaneProducts

variable {L : F.LinearStructure k} {Q : PlaneProducts F D A.carrier}
  {E : PresentableLinearCategory.{w, w, w + 1} k}
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {M : C} {R : RoundModel.{vC, uC, uY} D M}
  (σ : DiscSystem.Cocone R.system A.carrier E.carrier k) (hQ : Q.IsUniversal L)

/-- At the whole discs: the value inside the planes, followed by the linear functor. -/
def wholeIso {n : ℕ} (y : R.system.Y n) :
    (Q.selfValue n n).obj ⟨(DiscConfiguration.relabel (1 : Equiv.Perm (Fin n)))⟩ ⋙ (orbitLeg σ hQ
        n).obj ⟨y⟩ ≅
      (σ.value n).obj ⟨R.system.pre ((DiscConfiguration.relabel (1 : Equiv.Perm (Fin n)))) y⟩ :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Q.mult n) (wholeMapIso F D n))
      ((orbitLeg σ hQ n).obj ⟨y⟩) ≪≫
    (orbitLegIso σ hQ n).app ⟨y⟩ ≪≫
      eqToIso (congrArg (fun z ↦ (σ.value n).obj ⟨z⟩) (R.system.pre_one y).symm)

theorem wholeIso_app {n : ℕ} (y : R.system.Y n) (X : Fin n → A.carrier) :
    (wholeIso σ hQ y).hom.app X =
      ((orbitLeg σ hQ n).obj ⟨y⟩).map ((wholeMapIso F D n).hom.app ((Q.mult n).obj X)) ≫
        ((orbitLegIso σ hQ n).hom.app ⟨y⟩).app X ≫
          (σ.value.cast (R.system.pre_one y).symm rfl).hom := by
  show _ ≫ _ ≫ (eqToHom (congrArg (fun z ↦ (σ.value n).obj ⟨z⟩)
    (R.system.pre_one y).symm)).app X = _
  rw [eqToHom_app]
  rfl

/-- A comparison of the values inside a family with those inside the planes, normalised at the
whole discs. -/
def IsNormalised {n : ℕ} {y : R.system.Y n}
    (κ : DiscSystem.Comparison (Q.selfOps n) σ.ops (R.system.orbitMap y)
      ((orbitLeg σ hQ n).obj ⟨y⟩)) : Prop :=
  (κ.app n).hom.app ⟨(DiscConfiguration.relabel (1 : Equiv.Perm (Fin n)))⟩ = (wholeIso σ hQ y).hom

theorem exists_normalised {n : ℕ} {y : R.system.Y n} {Φ : F.obj (D.obj n) ⥤ E.carrier}
    (hΦ : L.IsLinearLeg Φ)
    (κ : DiscSystem.Comparison (Q.selfOps n) σ.ops (R.system.orbitMap y) Φ) :
    ∃ κ' : DiscSystem.Comparison (Q.selfOps n) σ.ops (R.system.orbitMap y)
      ((orbitLeg σ hQ n).obj ⟨y⟩), IsNormalised σ hQ κ' := by
  let u := wholeMapIso F D n
  let K : (Q.selfValue n n).obj ⟨(DiscConfiguration.relabel (1 : Equiv.Perm (Fin n)))⟩ ⋙ Φ ≅
      (σ.value n).obj ⟨R.system.pre ((DiscConfiguration.relabel (1 : Equiv.Perm (Fin n)))) y⟩ :=
    (κ.app n).app ⟨(DiscConfiguration.relabel (1 : Equiv.Perm (Fin n)))⟩
  let e : Q.mult n ⋙ (orbitLeg σ hQ n).obj ⟨y⟩ ≅ Q.mult n ⋙ Φ :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Q.mult n) u.symm) _ ≪≫
      wholeIso σ hQ y ≪≫ K.symm ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Q.mult n) u) Φ
  obtain ⟨θ, hθ⟩ := (hQ n).exists_iso (D := asPr E)
    (isTested_leg (isLinearLeg_legObj σ hQ ⟨y⟩))
    (isTested_leg hΦ) e
  refine ⟨κ.changeFunctor θ, NatTrans.ext (funext fun X ↦ ?_)⟩
  exact app_comp_eq_of_iso θ.hom (u.app ((Q.mult n).obj X)) (K.app X)
    ((wholeIso σ hQ y).hom.app X) (NatTrans.congr_app hθ X)

variable (hl : Q.Laws)

include hl in
/-- Inside a plane the values come from those inside the planes. -/
theorem exists_comparison_one (e : R.system.Y 1) :
    Nonempty (DiscSystem.Comparison (Q.selfOps 1) σ.ops (R.system.orbitMap e)
      ((orbitLeg σ hQ 1).obj ⟨e⟩)) := by
  let Φ := (orbitLeg σ hQ 1).obj ⟨e⟩
  let := L.preadditive (D.obj 1)
  let := L.linear (D.obj 1)
  have : Φ.Additive := (isLinearLeg_legObj σ hQ ⟨e⟩).additive
  have : Φ.Linear k := (isLinearLeg_legObj σ hQ ⟨e⟩).linear
  have : PreservesColimitsOfSize.{w, w} Φ := (isLinearLeg_legObj σ hQ ⟨e⟩).preservesColimits
  obtain ⟨f, -⟩ := DiscSystem.exists_iso_of_wholeDisc (σ := (selfCocone hQ hl 1).postcomp Φ)
    (σ' := σ.comap (R.system.orbitMap e))
    (Functor.isoWhiskerLeft (DiscTuple.update (fun _ ↦ 𝟙_ A.carrier) (0 : Fin 1))
      (wholeIso σ hQ e))
  exact ⟨(((Q.selfOps 1).postcompComparison Φ).comp f.hom.comparison).comp
    (σ.ops.pullbackComparison (R.system.orbitMap e))⟩

include hl in
/-- Inside every family the values come from those inside the planes. -/
theorem exists_comparison (e₁ : R.system.Y 1)
    (hgen : ∀ (r : ℕ) (y : R.system.Y r), ∃ c : DiscConfiguration r 1,
      Joined (R.system.pre c e₁) y) {n : ℕ} (y : R.system.Y n) :
    ∃ κ : DiscSystem.Comparison (Q.selfOps n) σ.ops (R.system.orbitMap y)
      ((orbitLeg σ hQ n).obj ⟨y⟩), IsNormalised σ hQ κ := by
  obtain ⟨c, hc⟩ := hgen n y
  obtain ⟨κ₁⟩ := exists_comparison_one σ hQ hl e₁
  let κ := (Q.orbitComparison (RoundModel.self D 1) (F.tautCocone (D.obj 1)) c).comp κ₁
  have h : (DiscSystem.orbitMap (DiscSystem.conf 1) c).comp (R.system.orbitMap e₁) =
      R.system.orbitMap (R.system.pre c e₁) := DiscSystem.orbitMap_comp c e₁
  exact exists_normalised σ hQ ((isLinearLeg_legObj σ hQ ⟨e₁⟩).map_comp (D.hom c))
    ((h ▸ κ).movePath hc.somePath)

/-- A choice of normalised comparisons at all families. -/
structure Transfer : Type (max uY (w + 1)) where
  /-- The comparison at a family. -/
  compare : ∀ {n : ℕ} (y : R.system.Y n), DiscSystem.Comparison (Q.selfOps n) σ.ops
    (R.system.orbitMap y) ((orbitLeg σ hQ n).obj ⟨y⟩)
  isNormalised : ∀ {n : ℕ} (y : R.system.Y n), IsNormalised σ hQ (compare y)

include hl in
/-- There are normalised comparisons when the discs inside one plane generate. -/
theorem nonempty_transfer (e₁ : R.system.Y 1)
    (hgen : ∀ (r : ℕ) (y : R.system.Y r), ∃ c : DiscConfiguration r 1,
      Joined (R.system.pre c e₁) y) : Nonempty (Transfer σ hQ) :=
  ⟨⟨fun y ↦ (exists_comparison σ hQ hl e₁ hgen y).choose,
    fun y ↦ (exists_comparison σ hQ hl e₁ hgen y).choose_spec⟩⟩

namespace Transfer

variable {σ hQ} (T : Transfer σ hQ) {n r s : ℕ}

theorem exists_cell (c : DiscConfiguration s r) (y : R.system.Y r) :
    ∃ θ : (F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩ ⋙ (orbitLeg σ hQ r).obj ⟨y⟩ ≅
        (orbitLeg σ hQ s).obj ⟨R.system.pre c y⟩,
      Functor.whiskerLeft (Q.mult s) θ.hom =
        ((T.compare y).app s).hom.app ⟨c⟩ ≫
          (orbitLegIso σ hQ s).inv.app ⟨R.system.pre c y⟩ :=
  (hQ s).exists_iso (D := asPr E)
    (isTested_leg ((isLinearLeg_legObj σ hQ ⟨y⟩).map_comp (D.hom c)))
    (isTested_leg (isLinearLeg_legObj σ hQ ⟨R.system.pre c y⟩))
    (((T.compare y).app s).app ⟨c⟩ ≪≫
      ((orbitLegIso σ hQ s).app ⟨R.system.pre c y⟩).symm)

/-- The linear functor of smaller discs inside a family is that of the family after the morphism
of the configuration. -/
def cell (c : DiscConfiguration s r) (y : R.system.Y r) :
    (F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩ ⋙ (orbitLeg σ hQ r).obj ⟨y⟩ ≅
      (orbitLeg σ hQ s).obj ⟨R.system.pre c y⟩ :=
  (T.exists_cell c y).choose

theorem cell_spec (c : DiscConfiguration s r) (y : R.system.Y r) (X : Fin s → A.carrier) :
    (T.cell c y).hom.app ((Q.mult s).obj X) =
      (((T.compare y).app s).hom.app ⟨c⟩).app X ≫
        ((orbitLegIso σ hQ s).inv.app ⟨R.system.pre c y⟩).app X :=
  NatTrans.congr_app (T.exists_cell c y).choose_spec X

/-- The comparisons follow paths of families. -/
theorem compare_natural {y y' : R.system.Y r} (δ : Path y y') (c : DiscConfiguration s r)
    (X : Fin s → A.carrier) :
    (((T.compare y).app s).hom.app ⟨c⟩).app X ≫
        (σ.value.transport (δ.map (R.system.pre c).continuous) X).hom =
      ((orbitLeg σ hQ r).map (X := ⟨y⟩) (Y := ⟨y'⟩) (Path.Homotopic.Quotient.mk δ)).app
          (((Q.selfValue r s).obj ⟨c⟩).obj X) ≫
        (((T.compare y').app s).hom.app ⟨c⟩).app X := by
  let q : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y' := Path.Homotopic.Quotient.mk δ
  have h := DiscSystem.Comparison.app_eq_conf (κ := (T.compare y).movePath δ)
    (κ' := (T.compare y').changeFunctor (asIso ((orbitLeg σ hQ r).map q))) ?_
  · exact NatTrans.congr_app (congrArg (fun a ↦ a.hom.app ⟨c⟩) (congrFun h s)) X
  · refine NatTrans.ext (funext fun Z ↦ ?_)
    change (((T.compare y).app r).hom.app ⟨(DiscConfiguration.relabel (1 : Equiv.Perm (Fin
        r)))⟩).app Z ≫
        (σ.value.transport (δ.map (R.system.pre ((DiscConfiguration.relabel (1 : Equiv.Perm (Fin
            r))))).continuous) Z).hom =
      ((orbitLeg σ hQ r).map q).app (((Q.selfValue r r).obj ⟨(DiscConfiguration.relabel (1 :
          Equiv.Perm (Fin r)))⟩).obj Z) ≫
        (((T.compare y').app r).hom.app ⟨(DiscConfiguration.relabel (1 : Equiv.Perm (Fin r)))⟩).app
            Z
    rw [T.isNormalised y, T.isNormalised y']
    have h₁ := ((orbitLeg σ hQ r).map q).naturality
      ((wholeMapIso F D r).hom.app ((Q.mult r).obj Z))
    have h₂ := NatTrans.congr_app ((orbitLegIso σ hQ r).hom.naturality q) Z
    have h₃ := σ.value.transport_cast δ (δ.map (R.system.pre ((DiscConfiguration.relabel (1 :
        Equiv.Perm (Fin r))))).continuous)
      (R.system.pre_one y).symm (R.system.pre_one y').symm
      (fun t ↦ (R.system.pre_one (δ t)).symm) Z
    exact (congrArg (· ≫ _) (wholeIso_app σ hQ y Z)).trans
      ((comp_squares h₁ h₂ h₃).trans (congrArg (_ ≫ ·) (wholeIso_app σ hQ y' Z).symm))

end Transfer

end PlaneProducts

end FactorizationHomology.Bridge

end
