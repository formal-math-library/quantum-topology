/-
The representations of powers map by equivalences to a diagram of universal values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Fibres
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Equivalence
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RepExtension.Bicolimit

/-!
# The map from representations of powers

Let a diagram of presentable linear categories over some unions of discs receive at each of them
a universal functor of as many copies of the comodules as it has discs, and let inclusions be, in
these variables, the tensor products over the fibres, coherently.  Then the disc algebra of
representations of powers maps to the diagram by equivalences.

## Main results

* `FactorizationHomology.Bridge.exists_transformation`: maps of diagrams from components.
* `FactorizationHomology.Bridge.exists_repDiscMap`: the map from the representations.
-/

universe w

open CategoryTheory Limits Bicategory PrTensor
open scoped Pseudofunctor.StrongTrans
open Canon (AlgebraicRep groupFunctorPi groupFunctorPiMap affineGroupPoints DiscOpens discRestrict
  PresentableLinearCategory)
open Canon.AlgebraicRep (restrict)

noncomputable section

namespace FactorizationHomology.Bridge

section Transformation

variable {k : Type w} [CommRing k] {ι : Type w} [SmallCategory ι]
  {G F : LocallyDiscrete ι ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}

/-- A map of diagrams from functors and isomorphisms satisfying the two laws. -/
theorem exists_transformation (app : ∀ i : ι, G.obj ⟨i⟩ ⟶ F.obj ⟨i⟩)
    (sq : ∀ {i j : ι} (f : i ⟶ j), push G f ⋙ (app j).functor ≅ (app i).functor ⋙ push F f)
    (sq_id : ∀ (i : ι) x, (sq (𝟙 i)).hom.app x ≫ (pushId F i).hom.app ((app i).functor.obj x) =
      (app i).functor.map ((pushId G i).hom.app x))
    (sq_comp : ∀ {i j l : ι} (f : i ⟶ j) (g : j ⟶ l) x,
      (sq (f ≫ g)).hom.app x ≫ (pushComp F f g).hom.app ((app i).functor.obj x) =
        (app l).functor.map ((pushComp G f g).hom.app x) ≫
          (sq g).hom.app ((push G f).obj x) ≫ (push F g).map ((sq f).hom.app x)) :
    ∃ β : G ⟶ F, ∀ i, componentFunctor β i = (app i).functor :=
  ⟨{ app := fun i => app i.as
     naturality := fun f => Canon.PresentableLinearCategory.isoMk (sq f.as)
     naturality_naturality := fun {i j f g} η => by
       obtain rfl := LocallyDiscrete.eq_of_hom η
       rw [show η = 𝟙 f from Subsingleton.elim _ _]
       simp
     naturality_id := fun i => Canon.PresentableLinearCategory.hom₂_ext fun x => by
       refine (sq_id i.as x).trans ?_
       exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm
     naturality_comp := fun f g => Canon.PresentableLinearCategory.hom₂_ext fun x => by
       refine (sq_comp f.as g.as x).trans ?_
       refine congrArg (_ ≫ ·) (Eq.symm ?_)
       refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ?_)
       exact (Category.id_comp _).trans (Category.comp_id _) }, fun _ => rfl⟩

end Transformation

/-- The functor of a morphism is cocontinuous and linear. -/
theorem isCocontinuousLinear_functor {k : Type w} [CommRing k]
    {C D : PresentableLinearCategory.{w, w, w + 1} k} (φ : C ⟶ D) :
    Canon.IsCocontinuousLinear k φ.functor :=
  ⟨φ.additive, φ.linear, φ.preservesColimits⟩

section Laws

variable {A B C A' B' C' : Type*} [Category A] [Category B] [Category C] [Category A']
  [Category B'] [Category C']

/-- The unit law of a square determined after a universal functor. -/
theorem square_id_component {P : A ⥤ A} {P' : A' ⥤ A'} {Γ : A ⥤ A'} (Φ : P ⋙ Γ ⟶ Γ ⋙ P')
    (u : P ⟶ 𝟭 A) (u' : P' ⟶ 𝟭 A') {y y₀ : A} {z z₀ : A'} {a : Γ.obj y ⟶ z}
    {a₀ : Γ.obj y₀ ⟶ z₀} [IsIso a] {t : P'.obj z ⟶ z₀} {s : P.obj y ⟶ y₀} {r : y₀ ⟶ y}
    {r' : z₀ ⟶ z} (hΦ : Φ.app y ≫ P'.map a ≫ t = Γ.map s ≫ a₀) (hs : s ≫ r = u.app y)
    (ht : t ≫ r' = u'.app z) (ha : Γ.map r ≫ a = a₀ ≫ r') :
    Φ.app y ≫ u'.app (Γ.obj y) = Γ.map (u.app y) := by
  rw [← cancel_mono a, Category.assoc]
  erw [← u'.naturality a]
  rw [← ht, ← hs, Functor.map_comp, Category.assoc, ha, reassoc_of% hΦ]

/-- The composition law of squares determined after universal functors. -/
theorem square_comp_component {P : A ⥤ B} {Q : B ⥤ C} {R : A ⥤ C} {P' : A' ⥤ B'} {Q' : B' ⥤ C'}
    {R' : A' ⥤ C'} {ΓA : A ⥤ A'} {ΓB : B ⥤ B'} {ΓC : C ⥤ C'} (Φ : P ⋙ ΓB ⟶ ΓA ⋙ P')
    (Ψ : Q ⋙ ΓC ⟶ ΓB ⋙ Q') (Ω : R ⋙ ΓC ⟶ ΓA ⋙ R') (c : R ⟶ P ⋙ Q) (c' : R' ⟶ P' ⋙ Q')
    {y : A} {z : A'} {y₁ : B} {z₁ : B'} {y₂ y₀ : C} {z₂ z₀ : C'} {a : ΓA.obj y ⟶ z}
    {a₁ : ΓB.obj y₁ ⟶ z₁} {a₂ : ΓC.obj y₂ ⟶ z₂} {a₀ : ΓC.obj y₀ ⟶ z₀} {s : P.obj y ⟶ y₁}
    {t : P'.obj z ⟶ z₁} {s₁ : Q.obj y₁ ⟶ y₂} {t₁ : Q'.obj z₁ ⟶ z₂} {s₀ : R.obj y ⟶ y₀}
    {t₀ : R'.obj z ⟶ z₀} {r : y₀ ⟶ y₂} {r' : z₀ ⟶ z₂} [IsIso a] [IsIso t] [IsIso t₁]
    (hΦ : Φ.app y ≫ P'.map a ≫ t = ΓB.map s ≫ a₁)
    (hΨ : Ψ.app y₁ ≫ Q'.map a₁ ≫ t₁ = ΓC.map s₁ ≫ a₂)
    (hΩ : Ω.app y ≫ R'.map a ≫ t₀ = ΓC.map s₀ ≫ a₀)
    (hs : s₀ ≫ r = c.app y ≫ Q.map s ≫ s₁) (ht : t₀ ≫ r' = c'.app z ≫ Q'.map t ≫ t₁)
    (ha : ΓC.map r ≫ a₂ = a₀ ≫ r') :
    Ω.app y ≫ c'.app (ΓA.obj y) =
      ΓC.map (c.app y) ≫ Ψ.app (P.obj y) ≫ Q'.map (Φ.app y) := by
  have hn := Ψ.naturality s
  simp only [Functor.comp_map] at hn
  rw [← cancel_mono (Q'.map (P'.map a ≫ t) ≫ t₁)]
  calc (Ω.app y ≫ c'.app (ΓA.obj y)) ≫ Q'.map (P'.map a ≫ t) ≫ t₁
      = Ω.app y ≫ R'.map a ≫ t₀ ≫ r' := by
        rw [ht, Functor.map_comp]
        simp only [Category.assoc]
        exact congrArg (Ω.app y ≫ ·) ((c'.naturality_assoc a _).symm)
    _ = ΓC.map (c.app y ≫ Q.map s ≫ s₁) ≫ a₂ := by
        rw [reassoc_of% hΩ, ← ha, ← hs, Functor.map_comp, Category.assoc]
    _ = (ΓC.map (c.app y) ≫ Ψ.app (P.obj y) ≫ Q'.map (Φ.app y)) ≫
          Q'.map (P'.map a ≫ t) ≫ t₁ := by
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← hΨ]
        simp only [Category.assoc]
        refine congrArg (ΓC.map (c.app y) ≫ ·) ?_
        refine ((reassoc_of% hn) (Q'.map a₁ ≫ t₁)).trans (congrArg (Ψ.app (P.obj y) ≫ ·) ?_)
        rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hΦ]

end Laws

/-- Identifications of functors into representations keep vectors. -/
theorem eqToHom_app_hom_apply {k : Type w} [CommRing k] {G : CommAlgCat.{w} k ⥤ GrpCat.{w}}
    {A : Type*} [Category A] {P P' : A ⥤ AlgebraicRep G} (h : P = P') (y : A)
    (v : (P.obj y).module) :
    ((eqToIso h).hom.app y).hom v =
      cast (congrArg (fun K : A ⥤ AlgebraicRep G => ((K.obj y).module : Type w)) h) v := by
  subst h
  rfl

/-- An isomorphism of functors, transported to composites on the right. -/
theorem exists_extend {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {E : A ⥤ B} {G : B ⥤ C} {μ : A ⥤ C} (a : E ⋙ G ≅ μ) (P : C ⥤ D) :
    ∃ b : E ⋙ G ⋙ P ≅ μ ⋙ P, ∀ x, b.hom.app x = P.map (a.hom.app x) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a P,
    fun _ => Category.id_comp _⟩

variable {k : Type w} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The comodules in finitely many variables. -/
abbrev Variables (n : ℕ) : Type (w + 1) :=
  Fin n → Comod.{w, w, w} k H

section Power

variable {l : ℕ} {I I' I'' : Type w} [Finite I] {e : Fin l → I}
  (he : Function.Bijective e) {V : Pr.{w, w, w+1} k}
  {P Q : AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) I) ⥤ V.carrier}

include he in
/-- Natural maps out of the representations of a power that agree after the universal functor
are equal. -/
theorem natTrans_ext_of_powerTensor (hP : Canon.IsCocontinuousLinear k P)
    (hQ : Canon.IsCocontinuousLinear k Q) {a b : P ⟶ Q}
    (h : ∀ x, a.app ((powerTensor k H e (List.finRange l)).obj x) =
      b.app ((powerTensor k H e (List.finRange l)).obj x)) : a = b :=
  ((isUniversal_powerTensor k H e (List.finRange l) he (List.nodup_finRange l)
    (List.mem_finRange (n := l))).bijective (isTested_id_iff.2 hP) (isTested_id_iff.2 hQ)).1
      (NatTrans.ext (funext h))

include he in
/-- Every isomorphism after the universal functor extends. -/
theorem exists_iso_of_powerTensor (hP : Canon.IsCocontinuousLinear k P)
    (hQ : Canon.IsCocontinuousLinear k Q)
    (θ : powerTensor k H e (List.finRange l) ⋙ P ≅ powerTensor k H e (List.finRange l) ⋙ Q) :
    ∃ θ' : P ≅ Q, ∀ x, θ'.hom.app ((powerTensor k H e (List.finRange l)).obj x) = θ.hom.app x := by
  obtain ⟨θ', hθ'⟩ := (isUniversal_powerTensor k H e (List.finRange l) he (List.nodup_finRange l)
    (List.mem_finRange (n := l))).exists_iso (isTested_id_iff.2 hP) (isTested_id_iff.2 hQ) θ
  exact ⟨θ', fun x => congr_app hθ' x⟩

end Power

variable {d : ℕ} {M : Type w} [TopologicalSpace M] {Q : DiscOpens d M → Prop}
  {hobj : ∀ U : DiscOpens d M,
    IsLocallyPresentable.{w} (AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) U.components))}
  {hmap : ∀ ⦃U V : DiscOpens d M⦄ (h : U ≤ V),
    PreservesColimitsOfSize.{w, w} (discRestrict (affineGroupPoints k H) d M h)}
  (F : LocallyDiscrete {U : DiscOpens d M // Q U} ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k)

/-- The value of the diagram, as a locally presentable linear category. -/
abbrev targetPr (U : {U : DiscOpens d M // Q U}) : Pr.{w, w, w+1} k :=
  haveI := (F.obj ⟨U⟩).isLocallyPresentable
  ⟨(F.obj ⟨U⟩).carrier⟩

variable (T : SubsetTensor k H) (card : {U : DiscOpens d M // Q U} → ℕ)
  (e : ∀ U, Fin (card U) ≃ U.1.components)
  (σ : ∀ {U V : {U : DiscOpens d M // Q U}}, (U ⟶ V) → Fin (card U) → Fin (card V))
  (hσ : ∀ {U V : {U : DiscOpens d M // Q U}} (f : U ⟶ V) a,
    DiscOpens.componentsMap (U := U.1) (V := V.1) (leOfHom f) (e U a) = e V (σ f a))
  (μ : ∀ U, Variables k H (card U) ⥤ (targetPr F U).carrier)
  (hμ : ∀ U, IsUniversal (piTests fun _ : Fin (card U) => idTests (comodPr k H))
    (idTests (targetPr F U)) (μ U))
  (θ : ∀ {U V : {U : DiscOpens d M // Q U}} (f : U ⟶ V),
    μ U ⋙ push F f ≅ T.fibreValue (σ f) ⋙ μ V)

include hσ hμ in
/-- **The map from the representations of powers.**  A diagram of universal values in which
inclusions are the tensor products over the fibres receives a map by equivalences from the
representations of powers. -/
theorem exists_repDiscMap
    (θ_id : ∀ (U : {U : DiscOpens d M // Q U}) (υ : T.fibreValue (σ (𝟙 U)) ≅ 𝟭 _),
      (∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) (T.fibrePure (σ (𝟙 U)) x v j) = v j) →
        ∀ x, (θ (𝟙 U)).hom.app x ≫ (μ U).map (υ.hom.app x) =
          (pushId F U).hom.app ((μ U).obj x))
    (θ_comp : ∀ {U V W : {U : DiscOpens d M // Q U}} (f : U ⟶ V) (g : V ⟶ W)
      (φ : T.fibreValue (σ (f ≫ g)) ≅ T.fibreValue (σ f) ⋙ T.fibreValue (σ g)),
      (∀ x v j, Comod.Hom.toLinearMap (φ.hom.app x j) (T.fibrePure (σ (f ≫ g)) x v j) =
        T.fibrePure (σ g) _ (T.fibrePure (σ f) x v) j) →
        ∀ x, (θ (f ≫ g)).hom.app x ≫ (μ W).map (φ.hom.app x) =
          (pushComp F f g).hom.app ((μ U).obj x) ≫ (push F g).map ((θ f).hom.app x) ≫
            (θ g).hom.app ((T.fibreValue (σ f)).obj x)) :
    ∃ β : repDiscPseudofunctorOn (affineGroupPoints k H) Q hobj hmap ⟶ F,
      ∀ U, (componentFunctor β U).IsEquivalence := by
  let S := repDiscPseudofunctorOn (affineGroupPoints k H) Q hobj hmap
  let G := affineGroupPoints k H
  have hfin : ∀ U : {U : DiscOpens d M // Q U}, Finite U.1.components := fun U =>
    Finite.of_equiv _ (e U)
  let E := fun U : {U : DiscOpens d M // Q U} => powerTensor k H (e U) (List.finRange (card U))
  have hE : ∀ U, IsUniversal (piTests fun _ : Fin (card U) => idTests (comodPr k H))
      (idTests (powerRep k H U.1.components)) (E U) := fun U =>
    isUniversal_powerTensor k H (e U) _ (e U).bijective (List.nodup_finRange _)
      (List.mem_finRange (n := card U))
  choose Γ hΓ hΓeq a using fun U => (hE U).exists_equivalence (hμ U)
  replace a := fun U => Classical.choice (a U)
  let app : ∀ U, S.obj ⟨U⟩ ⟶ F.obj ⟨U⟩ := fun U =>
    { functor := Γ U
      additive := (hΓ U).1
      linear := (hΓ U).2
      preservesColimits := (hΓ U).3 }
  have hpushS : ∀ {U V : {U : DiscOpens d M // Q U}} (f : U ⟶ V),
      Canon.IsCocontinuousLinear k (push S f ⋙ Γ V) := fun {U V} f =>
    isCocontinuousLinear_functor (S.map f.toLoc ≫ app V)
  have hpushF : ∀ {U V : {U : DiscOpens d M // Q U}} (f : U ⟶ V),
      Canon.IsCocontinuousLinear k (Γ U ⋙ push F f) := fun {U V} f =>
    isCocontinuousLinear_functor (app U ≫ F.map f.toLoc)
  choose s hs using fun (U V : {U : DiscOpens d M // Q U}) (f : U ⟶ V) =>
    exists_squareIso (c := DiscOpens.componentsMap (U := U.1) (V := V.1) (leOfHom f))
      (e := e U) (e' := e V) (T.isFibreTensor (σ f)) (hσ f) (List.nodup_finRange (card U))
      (List.mem_finRange (n := card U)) (List.nodup_finRange (card V))
      (List.mem_finRange (n := card V))
  choose b hb using fun (U V : {U : DiscOpens d M // Q U}) (f : U ⟶ V) =>
    exists_extend (a U) (push F f)
  choose c hc using fun (U V : {U : DiscOpens d M // Q U}) (f : U ⟶ V) =>
    exists_extend (s U V f) (Γ V)
  choose Φ hΦ using fun (U V : {U : DiscOpens d M // Q U}) (f : U ⟶ V) =>
    exists_iso_of_powerTensor (H := H) (e U).bijective (V := targetPr F V) (hpushS f) (hpushF f)
      (c U V f ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (a V) ≪≫ (θ f).symm ≪≫
        (b U V f).symm)
  have key : ∀ (U V : {U : DiscOpens d M // Q U}) (f : U ⟶ V) x,
      (Φ U V f).hom.app ((E U).obj x) ≫ (push F f).map ((a U).hom.app x) ≫ (θ f).hom.app x =
        (Γ V).map ((s U V f).hom.app x) ≫ (a V).hom.app ((T.fibreValue (σ f)).obj x) := by
    intro U V f x
    rw [hΦ, ← hc U V f x, ← hb U V f x]
    change ((c U V f).hom.app x ≫ 𝟙 _ ≫ (a V).hom.app ((T.fibreValue (σ f)).obj x) ≫
      (θ f).inv.app x ≫ (b U V f).inv.app x) ≫ (b U V f).hom.app x ≫ (θ f).hom.app x = _
    simp only [Category.assoc]
    erw [Category.id_comp, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hcomps : ∀ {U V W : {U : DiscOpens d M // Q U}} (f : U ⟶ V) (g : V ⟶ W),
      σ (f ≫ g) = σ g ∘ σ f := fun {U V W} f g => funext fun x => (e W).injective <| by
    rw [Function.comp_apply, ← hσ, ← hσ, ← hσ]
    exact congrFun (DiscOpens.componentsMap_comp (U := U.1) (V := V.1) (W := W.1) (leOfHom f)
      (leOfHom g)) _
  have hids : ∀ U : {U : DiscOpens d M // Q U}, σ (𝟙 U) = id := fun U =>
    funext fun x => (e U).injective <| by
      rw [← hσ]
      exact congrFun (DiscOpens.componentsMap_id U.1) _
  obtain ⟨β, hβ⟩ := exists_transformation (G := S) (F := F) app (fun {U V} f => Φ U V f)
    (fun U y => by
      refine (NatTrans.congr_app (natTrans_ext_of_powerTensor (H := H) (e U).bijective
        (V := targetPr F U) (hpushS (𝟙 U)) (hΓ U)
        (a := (Φ U U (𝟙 U)).hom ≫ Functor.whiskerLeft (Γ U) (pushId F U).hom)
        (b := Functor.whiskerRight (pushId S U).hom (Γ U)) fun x => ?_) y)
      obtain ⟨υ, hυ⟩ : ∃ υ : T.fibreValue (σ (𝟙 U)) ≅ 𝟭 _, ∀ x v j,
          Comod.Hom.toLinearMap (υ.hom.app x j) (T.fibrePure (σ (𝟙 U)) x v j) = v j :=
        (hids U).symm ▸ T.exists_fibreValue_id
      refine square_id_component (Φ U U (𝟙 U)).hom (pushId S U).hom (pushId F U).hom
        (r := (E U).map (υ.hom.app x)) (r' := (μ U).map (υ.hom.app x))
        (key U U (𝟙 U) x) ?_ (θ_id U υ hυ x) ((a U).hom.naturality (υ.hom.app x))
      refine Canon.AlgebraicRep.hom_ext (Canon.AlgebraicRep.linearMap_ext_pureTensor
        (X := powerFactor k H (e U) x) (List.nodup_finRange _) fun v => ?_)
      refine (congrArg ((E U).map (υ.hom.app x)).hom (hs U U (𝟙 U) x v)).trans
        ((powerTensor_map_pure k H (e U) _ (υ.hom.app x) _).trans ?_)
      refine (congrArg (powerPure k H (e U) (List.finRange (card U)) x)
        (funext fun j => hυ x v j)).trans ?_
      exact (eqToHom_app_hom_apply (Canon.discRestrict_refl G d M U.1) ((E U).obj x)
        (powerPure k H (e U) (List.finRange (card U)) x v)).symm)
    (fun {U V W} f g y => by
      refine (congrArg ((Φ U W (f ≫ g)).hom.app y ≫ ·) (Category.comp_id _)).symm.trans
        ((NatTrans.congr_app (natTrans_ext_of_powerTensor (H := H) (e U).bijective
        (V := targetPr F W) (hpushS (f ≫ g))
        (isCocontinuousLinear_functor ((app U ≫ F.map f.toLoc) ≫ F.map g.toLoc))
        (a := (Φ U W (f ≫ g)).hom ≫ Functor.whiskerLeft (Γ U) (pushComp F f g).hom ≫
          (Functor.associator _ _ _).inv)
        (b := Functor.whiskerRight (pushComp S f g).hom (Γ W) ≫
          (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (push S f) (Φ V W g).hom ≫
            (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (Φ U V f).hom (push F g))
        fun x => ?_) y).trans (congrArg (_ ≫ ·) ((Category.id_comp _).trans
          (congrArg (_ ≫ ·) (Category.id_comp _)))))
      obtain ⟨φ, hφ⟩ : ∃ φ : T.fibreValue (σ (f ≫ g)) ≅ T.fibreValue (σ f) ⋙ T.fibreValue (σ g),
          ∀ x v j, Comod.Hom.toLinearMap (φ.hom.app x j) (T.fibrePure (σ (f ≫ g)) x v j) =
            T.fibrePure (σ g) _ (T.fibrePure (σ f) x v) j :=
        (hcomps f g).symm ▸ T.exists_fibreValue_comp (σ f) (σ g)
      erw [Category.id_comp, Category.comp_id, Category.id_comp]
      refine square_comp_component (Φ U V f).hom (Φ V W g).hom (Φ U W (f ≫ g)).hom
        (pushComp S f g).hom (pushComp F f g).hom (r := (E W).map (φ.hom.app x))
        (r' := (μ W).map (φ.hom.app x)) (key U V f x)
        (key V W g ((T.fibreValue (σ f)).obj x)) (key U W (f ≫ g) x) ?_ (θ_comp f g φ hφ x)
        ((a W).hom.naturality (φ.hom.app x))
      refine Canon.AlgebraicRep.hom_ext (Canon.AlgebraicRep.linearMap_ext_pureTensor
        (X := powerFactor k H (e U) x) (List.nodup_finRange _) fun v => ?_)
      refine (congrArg ((E W).map (φ.hom.app x)).hom (hs U W (f ≫ g) x v)).trans
        ((powerTensor_map_pure k H (e W) _ (φ.hom.app x) _).trans ?_)
      refine (congrArg (powerPure k H (e W) (List.finRange (card W)) _)
        (funext fun j => hφ x v j)).trans (Eq.symm ?_)
      refine (congrArg (fun z => ((s V W g).hom.app _).hom (((s U V f).hom.app x).hom z))
        (eqToHom_app_hom_apply (Canon.discRestrict_trans G d M (U := U.1) (V := V.1) (W := W.1)
          (leOfHom f) (leOfHom g)) _ _)).trans ?_
      exact (congrArg ((s V W g).hom.app _).hom (hs U V f x v)).trans (hs V W g _ _))
  exact ⟨β, fun U => (hβ U).symm ▸ hΓeq U⟩

end FactorizationHomology.Bridge

end
