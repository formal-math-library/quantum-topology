/-
Cocones with linear legs on disks give cocones on round models.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Reading
import Canon.Bridge.Proofs.FactorizationHomology.Products.Finite

/-!
# Reading cocones with linear legs

When the functors of several variables at the planes are universal, the cocones on disks over `M`
with cocontinuous linear legs give cocones on every round model of `M`, functorially in
isomorphisms and compatibly with composition with cocontinuous linear functors.

## Main definitions

* `PlaneProducts.IsUniversal`: the functors of several variables at the planes are universal.
* `PlaneProducts.cocone`, `PlaneProducts.coconeHom`: the cocone of a cocone on disks, and the
  morphism of an isomorphism.
* `PlaneProducts.coconePostcompIso`: compatibility with composition.
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w vC uC uY u v uE vE

theorem eq_conj_of_functor_eq {A : Type u} [Category.{v} A] {G : A ⥤ A} (hG : G = 𝟭 A) {a b : A}
    (f : a ⟶ b) {p q : A} (hp : p = a) (hq : q = b) {m : p ⟶ q}
    (hm : m = eqToHom hp ≫ f ≫ eqToHom hq.symm) (h₁ : p = G.obj a) (h₂ : q = G.obj b) :
    m ≫ eqToHom h₂ = eqToHom h₁ ≫ G.map f := by
  subst hG hp hq hm
  simp

theorem eq_eqToHom_of_functor_eq {A : Type u} [Category.{v} A] {G : A ⥤ A} {c : A}
    (hG : G = (Functor.const A).obj c) {a b : A} (f : a ⟶ b) {p q : A} (hpq : p = q) {m : p ⟶ q}
    (hm : m = eqToHom hpq) (h₁ : p = G.obj a) (h₂ : q = G.obj b) :
    m ≫ eqToHom h₂ = eqToHom h₁ ≫ G.map f := by
  subst hG hpq hm
  simp

/-- The two functors of one variable inside the tuples: `Canon.DiscTuple.update` and
`PrTensor.single`. -/
def updateSingleIso {A : Type u} [Category.{v} A] {r : ℕ} (X : Fin r → A) (i : Fin r) :
    DiscTuple.update X i ≅ PrTensor.single (C := fun _ : Fin r => A) X i :=
  NatIso.ofComponents
    (fun a => Pi.isoMk fun j => eqToIso (by
      by_cases h : i = j
      · subst h
        simp [DiscTuple.update, PrTensor.single, PrTensor.singleComponent]
      · simp [DiscTuple.update, PrTensor.single, PrTensor.singleComponent, h,
          Function.update_of_ne (Ne.symm h)]))
    fun {a b} f => by
      funext j
      by_cases h : i = j
      · subst h
        refine eq_conj_of_functor_eq (p := (DiscTuple.update X i).obj a i)
          (q := (DiscTuple.update X i).obj b i) (dif_pos rfl) f (Function.update_self ..)
          (Function.update_self ..) (dif_pos rfl) ?_ ?_
        all_goals simp [DiscTuple.update, PrTensor.singleComponent]
      · refine eq_eqToHom_of_functor_eq (p := (DiscTuple.update X i).obj a j)
          (q := (DiscTuple.update X i).obj b j) (dif_neg h) f
          (by simp [DiscTuple.update, Ne.symm h]) (dif_neg (Ne.symm h)) ?_ ?_
        all_goals simp [DiscTuple.update, PrTensor.singleComponent, h, Ne.symm h]

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {D : PlaneModel P} {A : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier]

namespace PlaneProducts

theorem postcomp_comm {X Y : Type*} [Category X] [Category Y] (Φ : X ⥤ Y) {a b c : X}
    (f : a ⟶ b) (g : b ⟶ c) :
    ((Φ.map f ≫ 𝟙 _) ≫ Φ.map g) ≫ 𝟙 _ = 𝟙 _ ≫ Φ.map (f ≫ g) := by
  simp

theorem postcomp_comm_inv {X Y : Type*} [Category X] [Category Y] (Φ : X ⥤ Y) {a b c : X}
    (f : a ⟶ b) (g : b ⟶ c) :
    Φ.map (f ≫ g) ≫ 𝟙 _ = 𝟙 _ ≫ (Φ.map f ≫ 𝟙 _) ≫ Φ.map g := by
  simp

variable (L : F.LinearStructure k) (Q : PlaneProducts F D A.carrier)

/-- The functors of several variables at the planes are universal among the functors cocontinuous
and linear in each variable. -/
def IsUniversal : Prop :=
  ∀ n, Bridge.IsUniversal (piTests fun _ : Fin n => idTests A)
    (idTests (asPr (L.value (D.obj n)))) (Q.mult n)

variable {L Q} {E : PresentableLinearCategory.{w, w, w + 1} k}

theorem IsUniversal.isCocontinuousLinear_update (hQ : Q.IsUniversal L) {r : ℕ}
    {Φ : F.obj (D.obj r) ⥤ E.carrier} (hΦ : L.IsLinearLeg Φ) (X : Fin r → A.carrier) (i : Fin r) :
    Canon.IsCocontinuousLinear k (DiscTuple.update X i ⋙ Q.mult r ⋙ Φ) := by
  let := L.preadditive (D.obj r)
  let := L.linear (D.obj r)
  have h := (hQ r).tested (D := asPr E)
    ((isTested_id_iff (P := asPr (L.value (D.obj r))) (D := asPr E) (F := Φ)).2
      ⟨hΦ.additive, hΦ.linear, hΦ.preservesColimits⟩)
  obtain ⟨h₁, h₂, h₃⟩ := (isTested_multi_iff.1 h) i X
  exact isCocontinuousLinear_of_iso
    (Functor.isoWhiskerRight (updateSingleIso X i).symm (Q.mult r ⋙ Φ)) ⟨h₁, h₂, h₃⟩

variable [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {M : C} (R : RoundModel.{vC, uC, uY} D M)

/-- The cocone on a round model of a cocone on disks with linear legs. -/
def cocone (hQ : Q.IsUniversal L) (hl : Q.Laws) (G : F.PathCocone M E.carrier)
    (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)) :
    DiscSystem.Cocone R.system A.carrier E.carrier k where
  value := Q.value R G
  ops := Q.ops R G
  preservesColimits _ X i := (hQ.isCocontinuousLinear_update (hG _ _) X i).preservesColimits
  additive _ X i := (hQ.isCocontinuousLinear_update (hG _ _) X i).additive
  linear _ X i := (hQ.isCocontinuousLinear_update (hG _ _) X i).linear
  laws := Q.laws_ops R G hl

/-- The isomorphisms of legs of an isomorphism of cocones, as one of functors of paths. -/
def legsIso {G G' : F.PathCocone M E.carrier} (m : G ≅ G') (X : {D : C // P D}) :
    G.legs X ≅ G'.legs X :=
  NatIso.ofComponents (fun f => PathCocone.appIso m X f.as) <| by
    rintro f g ⟨γ⟩
    exact m.hom.move_comm X γ

/-- The comparison of an isomorphism commutes with the morphism of a configuration. -/
theorem cellIso_natural {G G' : F.PathCocone M E.carrier} (m : G ≅ G') {s r : ℕ}
    (c : DiscConfiguration s r) (y : R.system.Y r) (x : F.obj (D.obj s))
    {z : F.obj (D.obj r)} (g : ((F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩).obj x ⟶ z) :
    ((G.cocone.cell (D.hom c) (R.map r y) (R.map s (R.system.pre c y))
        (R.map_pre c y).symm).hom.app x ≫ (G.cocone.leg _ (R.map r y)).map g) ≫
        (m.hom.hom.app (D.obj r) (R.map r y)).app z =
      (m.hom.hom.app (D.obj s) (R.map s (R.system.pre c y))).app x ≫
        (G'.cocone.cell (D.hom c) (R.map r y) (R.map s (R.system.pre c y))
          (R.map_pre c y).symm).hom.app x ≫ (G'.cocone.leg _ (R.map r y)).map g := by
  rw [Category.assoc, (m.hom.hom.app (D.obj r) (R.map r y)).naturality g, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ _) (NatTrans.congr_app (m.hom.hom.comm (D.hom c) (R.map r y)
    (R.map s (R.system.pre c y)) (R.map_pre c y).symm) x).symm

variable (hQ : Q.IsUniversal L) (hl : Q.Laws)

/-- The morphism of cocones of an isomorphism of cocones on disks. -/
def coconeHom {G G' : F.PathCocone M E.carrier} {hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)}
    {hG' : ∀ X f, L.IsLinearLeg (G'.cocone.leg X f)} (m : G ≅ G') :
    cocone R hQ hl G hG ⟶ cocone R hQ hl G' hG' where
  iso r := Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (FundamentalGroupoid.map (R.map r)) (legsIso m (D.obj r))) _
  relabel_comm {r} τ := by
    ext y X
    exact cellIso_natural R m (DiscConfiguration.relabel τ) y.as _ ((Q.relabel τ).hom.app X)
  fuse_comm r := by
    ext y X
    exact cellIso_natural R m (DiscConfiguration.pair r) y.as _ ((Q.fuse r).hom.app X)
  unit_comm r := by
    ext y X
    exact cellIso_natural R m (DiscConfiguration.drop r) y.as _ ((Q.unit r).hom.app X)

section Postcomp

variable {E' : PresentableLinearCategory.{w, w, w + 1} k} (G : F.PathCocone M E.carrier)
  (Φ : E ⟶ E')

omit [BraidedCategory A.carrier] [BalancedBraided A.carrier] in
/-- The values of a composed cocone are the composed values. -/
def valuePostcompIso (r : ℕ) :
    Q.value R (G.postcomp Φ.functor) r ≅
      Q.value R G r ⋙ (Functor.whiskeringRight _ _ _).obj Φ.functor :=
  NatIso.ofComponents (fun _ => Iso.refl _) <| by
    rintro y y' ⟨γ⟩
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Reading commutes with composition with a cocontinuous linear functor. -/
def coconePostcompIso (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)) :
    haveI := Φ.linear
    haveI := Φ.preservesColimits
    cocone R hQ hl (G.postcomp Φ.functor) (fun X f => (hG X f).comp_hom Φ) ≅
      (cocone R hQ hl G hG).postcomp Φ.functor where
  hom :=
    { iso := valuePostcompIso R G Φ
      relabel_comm := fun {r} τ => by
        ext y X
        exact postcomp_comm Φ.functor _ _
      fuse_comm := fun r => by
        ext y X
        exact postcomp_comm Φ.functor _ _
      unit_comm := fun r => by
        ext y X
        exact postcomp_comm Φ.functor _ _ }
  inv :=
    { iso := fun r => (valuePostcompIso R G Φ r).symm
      relabel_comm := fun {r} τ => by
        ext y X
        exact postcomp_comm_inv Φ.functor _ _
      fuse_comm := fun r => by
        ext y X
        exact postcomp_comm_inv Φ.functor _ _
      unit_comm := fun r => by
        ext y X
        exact postcomp_comm_inv Φ.functor _ _ }
  hom_inv_id := DiscSystem.Cocone.Hom.ext (funext fun r => Iso.self_symm_id _)
  inv_hom_id := DiscSystem.Cocone.Hom.ext (funext fun r => Iso.symm_self_id _)

end Postcomp

end PlaneProducts

end FactorizationHomology.Bridge

end
