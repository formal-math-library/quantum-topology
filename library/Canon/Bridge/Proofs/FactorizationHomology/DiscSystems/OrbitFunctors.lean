/-
Linear functors on the values of planes from a cocone on a round model.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingLegs

/-!
# The linear functors of a cocone on a round model

The universal functors of several variables turn the values of a cocone on a round model into
cocontinuous linear functors on the values of the planes, functorially in paths of families.

## Main definitions

* `PlaneProducts.selfCocone`: the cocone of the configurations inside `n` planes.
* `PlaneProducts.orbitLeg`: the linear functors.
* `PlaneProducts.orbitLegIso`: after the universal functors they are the values.
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {D : PlaneModel P} {A : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier]

namespace PlaneProducts

variable {L : F.LinearStructure k} {Q : PlaneProducts F D A.carrier}
  {E : PresentableLinearCategory.{w, w, w + 1} k}

/-- The functors of the morphisms of planes are linear. -/
theorem isLinearLeg_map (X Y : {D : C // P D}) (f : X.1 ⟶ Y.1) :
    L.IsLinearLeg (E := L.value Y) ((F.map X Y).obj ⟨f⟩) :=
  ⟨L.map_additive f, L.map_linear f, L.map_preservesColimits f⟩

variable [BraidedCategory A.carrier] [BalancedBraided A.carrier]

/-- The cocone of the configurations inside `n` planes. -/
def selfCocone (hQ : Q.IsUniversal L) (hl : Q.Laws) (n : ℕ) :
    letI := L.preadditive (D.obj n)
    letI := L.linear (D.obj n)
    DiscSystem.Cocone (DiscSystem.conf n) A.carrier (F.obj (D.obj n)) k :=
  cocone (E := L.value (D.obj n)) (RoundModel.self D n) hQ hl (F.tautCocone (D.obj n))
    fun X f ↦ isLinearLeg_map X (D.obj n) f

variable (F D) in
/-- The whole discs inside the planes give the identity. -/
def wholeMapIso (n : ℕ) :
    (F.map (D.obj n) (D.obj n)).obj ⟨D.hom (DiscConfiguration.relabel (1 : Equiv.Perm (Fin n)))⟩ ≅
      𝟭 _ :=
  eqToIso (by rw [D.hom_one]) ≪≫ F.mapId (D.obj n)

variable {M : C} {R : RoundModel.{vC, uC, uY} D M}
  (σ : DiscSystem.Cocone R.system A.carrier E.carrier k)

theorem isTested_value {r : ℕ} (y : FundamentalGroupoid (R.system.Y r)) :
    IsTested (piTests fun _ : Fin r ↦ idTests A) (D := asPr E) ((σ.value r).obj y) := by
  refine isTested_multi_iff.2 fun i X ↦ ?_
  have h : Canon.IsCocontinuousLinear k (DiscTuple.update X i ⋙ (σ.value r).obj y) :=
    ⟨σ.additive y.as X i, σ.linear y.as X i, σ.preservesColimits y.as X i⟩
  obtain ⟨h₁, h₂, h₃⟩ := isCocontinuousLinear_of_iso (C := A.carrier) (D := E.carrier)
    (Functor.isoWhiskerRight (updateSingleIso X i) ((σ.value r).obj y)) h
  exact ⟨h₁, h₂, h₃⟩

variable (hQ : Q.IsUniversal L)

/-- The linear functor of a family. -/
def legObj {r : ℕ} (y : FundamentalGroupoid (R.system.Y r)) : F.obj (D.obj r) ⥤ E.carrier :=
  ((hQ r).exists_factor (isTested_value σ y)).choose

theorem isLinearLeg_legObj {r : ℕ} (y : FundamentalGroupoid (R.system.Y r)) :
    L.IsLinearLeg (legObj σ hQ y) :=
  let := L.preadditive (D.obj r)
  let := L.linear (D.obj r)
  have h := isTested_id_iff.1 ((hQ r).exists_factor (isTested_value σ y)).choose_spec.1
  ⟨h.additive, h.linear, h.preservesColimits⟩

/-- The linear functor of a family after the universal functor is the value. -/
def legObjIso {r : ℕ} (y : FundamentalGroupoid (R.system.Y r)) :
    Q.mult r ⋙ legObj σ hQ y ≅ (σ.value r).obj y :=
  ((hQ r).exists_factor (isTested_value σ y)).choose_spec.2.some

theorem exists_legMap {r : ℕ} {y y' : FundamentalGroupoid (R.system.Y r)} (p : y ⟶ y') :
    ∃ θ : legObj σ hQ y ⟶ legObj σ hQ y', Functor.whiskerLeft (Q.mult r) θ =
      (legObjIso σ hQ y).hom ≫ (σ.value r).map p ≫ (legObjIso σ hQ y').inv :=
  ((hQ r).bijective (D := asPr E) (isTested_leg (isLinearLeg_legObj σ hQ y))
    (isTested_leg (isLinearLeg_legObj σ hQ y'))).2 _

/-- The linear functors of families and their paths. -/
def orbitLeg (r : ℕ) : FundamentalGroupoid (R.system.Y r) ⥤ F.obj (D.obj r) ⥤ E.carrier where
  obj := legObj σ hQ
  map p := (exists_legMap σ hQ p).choose
  map_id y := hQ.hom_ext (isLinearLeg_legObj σ hQ _) (isLinearLeg_legObj σ hQ _) fun X ↦
    congr_app (show Functor.whiskerLeft (Q.mult r) _ = Functor.whiskerLeft (Q.mult r) (𝟙 _) by
      rw [(exists_legMap σ hQ (𝟙 y)).choose_spec]
      simp) X
  map_comp {x y z} p q :=
    hQ.hom_ext (isLinearLeg_legObj σ hQ _) (isLinearLeg_legObj σ hQ _) fun X ↦
    congr_app (show Functor.whiskerLeft (Q.mult r) _ = Functor.whiskerLeft (Q.mult r) (_ ≫ _) by
      rw [Functor.whiskerLeft_comp, (exists_legMap σ hQ (p ≫ q)).choose_spec,
        (exists_legMap σ hQ p).choose_spec, (exists_legMap σ hQ q).choose_spec]
      simp) X

/-- After the universal functors the linear functors are the values. -/
def orbitLegIso (r : ℕ) :
    orbitLeg σ hQ r ⋙ (Functor.whiskeringLeft _ _ E.carrier).obj (Q.mult r) ≅ σ.value r :=
  NatIso.ofComponents (legObjIso σ hQ) fun {y y'} p ↦ by
    show Functor.whiskerLeft (Q.mult r) (exists_legMap σ hQ p).choose ≫ _ = _
    rw [(exists_legMap σ hQ p).choose_spec]
    simp
    rfl

end PlaneProducts

end FactorizationHomology.Bridge

end
