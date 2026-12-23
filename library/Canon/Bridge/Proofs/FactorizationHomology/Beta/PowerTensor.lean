/-
Comodules in several variables and the representations of a power of an affine group.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.Existence
import Canon.Bridge.Proofs.FactorizationHomology.Representations.External
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardValues
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.TrivialRepresentations

/-!
# The universal functor to the representations of a power

For a bijection `e : J → I` of a finite set of variables with the factors of a power of
`G = Spec H`, sending comodules `x j` to the tensor product of the representations of `G ^ I`
through the factors `e j` is a universal functor of several variables: the representations of the
power are the Deligne–Kelly product of copies of the comodules.

## Main definitions

* `FactorizationHomology.Bridge.powerTensor`: this functor.

## Main results

* `FactorizationHomology.Bridge.exists_natIso_of_pure`: isomorphisms that fix pure tensors are
  natural.
* `FactorizationHomology.Bridge.isUniversal_powerTensor`: the functor is universal.
* `FactorizationHomology.Bridge.IsUniversal.exists_equivalence`: two universal functors differ by
  an equivalence.
-/

universe w v u

open CategoryTheory Limits PrTensor
open Canon (AlgebraicRep groupFunctorPi groupFunctorPiMap affineGroupPoints)
open Canon.AlgebraicRep (restrict listTensor listTensorFunctor pureTensor powerEval)

noncomputable section

namespace FactorizationHomology.Bridge

section Uniqueness

variable {k : Type w} [CommRing k] {𝔸 : Type u} [Category.{v} 𝔸] {t : Tests k 𝔸}
  {P Q : Pr.{w, w, w+1} k}

/-- An equivalence which is cocontinuous and linear is universal. -/
theorem isUniversal_of_isCocontinuousLinear (e : P.carrier ≌ Q.carrier)
    (h : Canon.IsCocontinuousLinear k e.functor) :
    IsUniversal (idTests P) (idTests Q) e.functor := by
  obtain ⟨_, _, _⟩ := h
  have := e.inverse_additive
  have : e.inverse.Linear k := e.inverseLinear k
  have := e.symm.toAdjunction.leftAdjoint_preservesColimits.{w, w}
  refine IsUniversal.of_equivalence e fun D G => ?_
  simp only [isTested_id_iff]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨_, _, _⟩
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · obtain ⟨_, _, _⟩ := h
    exact isCocontinuousLinear_of_iso (e.invFunIdAssoc G)
      ⟨inferInstance, inferInstance, inferInstance⟩

/-- Two universal functors differ by a cocontinuous linear equivalence. -/
theorem IsUniversal.exists_equivalence {T : 𝔸 ⥤ P.carrier} {T' : 𝔸 ⥤ Q.carrier}
    (hT : IsUniversal t (idTests P) T) (hT' : IsUniversal t (idTests Q) T') :
    ∃ G : P.carrier ⥤ Q.carrier,
      Canon.IsCocontinuousLinear k G ∧ G.IsEquivalence ∧ Nonempty (T ⋙ G ≅ T') := by
  have id₁ : IsTested (idTests P) (𝟭 P.carrier) :=
    isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩
  have id₂ : IsTested (idTests Q) (𝟭 Q.carrier) :=
    isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨G, hG, ⟨a⟩⟩ := hT.exists_factor ((hT'.tested id₂).of_iso T'.rightUnitor)
  obtain ⟨G', hG', ⟨b⟩⟩ := hT'.exists_factor ((hT.tested id₁).of_iso T.rightUnitor)
  obtain ⟨_, _, _⟩ := isTested_id_iff.1 hG
  obtain ⟨_, _, _⟩ := isTested_id_iff.1 hG'
  obtain ⟨u, -⟩ := hT.exists_iso (G := G ⋙ G')
    (isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩) id₁
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a G' ≪≫ b ≪≫ T.rightUnitor.symm)
  obtain ⟨c, -⟩ := hT'.exists_iso (G := G' ⋙ G)
    (isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩) id₂
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight b G ≪≫ a ≪≫ T'.rightUnitor.symm)
  exact ⟨G, isTested_id_iff.1 hG,
    (CategoryTheory.Equivalence.mk G G' u.symm c).isEquivalence_functor, ⟨a⟩⟩

end Uniqueness

section Pure

variable {k : Type w} [CommRing k] {G : CommAlgCat.{w} k ⥤ GrpCat.{w}} {A : Type u}
  [Category.{v} A] {F F' : A ⥤ AlgebraicRep G}

/-- Isomorphisms that send a natural family of vectors which determines maps to another natural
family are natural. -/
theorem exists_natIso_of_pure {V : A → Type*} (p : ∀ x, V x → (F.obj x).module)
    (p' : ∀ x, V x → (F'.obj x).module)
    (hext : ∀ x (W : AlgebraicRep G) (a b : F.obj x ⟶ W),
      (∀ v, a.hom (p x v) = b.hom (p x v)) → a = b)
    (hmap : ∀ {x y} (u : x ⟶ y) (v : V x),
      ∃ v', (F.map u).hom (p x v) = p y v' ∧ (F'.map u).hom (p' x v) = p' y v')
    (h : ∀ x, ∃ e : F.obj x ≅ F'.obj x, ∀ v, e.hom.hom (p x v) = p' x v) :
    ∃ θ : F ≅ F', ∀ x v, (θ.hom.app x).hom (p x v) = p' x v := by
  choose e he using h
  refine ⟨NatIso.ofComponents e fun {x y} u => hext x _ _ _ fun v => ?_, he⟩
  obtain ⟨v', h₁, h₂⟩ := hmap u v
  change (e y).hom.hom ((F.map u).hom (p x v)) = (F'.map u).hom ((e x).hom.hom (p x v))
  rw [h₁, he, he, h₂]

end Pure

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- The representations of a finite power, as a locally presentable linear category. -/
abbrev powerRep (I : Type w) [Finite I] : Pr.{w, w, w+1} k :=
  haveI := Canon.AlgebraicRep.isLocallyPresentable_groupFunctorPi k H I
  ⟨AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) I)⟩

variable {J : Type} {I : Type w} (e : J → I) (l : List J)

/-- The representation of the power through one factor. -/
abbrev powerFactor (x : J → Comod.{w, w, w} k H) (j : J) :
    AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) I) :=
  (restrict (powerEval (affineGroupPoints k H) I (e j))).obj ((comodToRep k H).obj (x j))

/-- Comodules go to the tensor product of the representations through their factors. -/
def powerTensor :
    (J → Comod.{w, w, w} k H) ⥤ AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) I) :=
  Functor.pi' (fun j => Pi.eval _ j ⋙ comodToRep k H ⋙
    restrict (powerEval (affineGroupPoints k H) I (e j))) ⋙ listTensorFunctor _ l

/-- The pure tensor of vectors in the factors. -/
abbrev powerPure (x : J → Comod.{w, w, w} k H) (v : ∀ j, (x j).carrier) :
    ((powerTensor k H e l).obj x).module :=
  pureTensor (X := powerFactor k H e x) v l

theorem powerTensor_map_pure {x y : J → Comod.{w, w, w} k H} (u : x ⟶ y)
    (v : ∀ j, (x j).carrier) :
    ((powerTensor k H e l).map u).hom (powerPure k H e l x v) =
      powerPure k H e l y fun j => Comod.Hom.toLinearMap (u j) (v j) :=
  Canon.AlgebraicRep.listTensorMap_pureTensor _ _ _

/-- Maps out of a value are determined by the pure tensors. -/
theorem powerTensor_hom_ext [DecidableEq J] (hl : l.Nodup) (x : J → Comod.{w, w, w} k H)
    {W : AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) I)}
    {a b : (powerTensor k H e l).obj x ⟶ W}
    (h : ∀ v, a.hom (powerPure k H e l x v) = b.hom (powerPure k H e l x v)) : a = b :=
  Canon.AlgebraicRep.listTensor_hom_ext hl h

/-- The functor to the representations of the power is universal. -/
theorem isUniversal_powerTensor [Finite J] [DecidableEq J] [Finite I] (he : Function.Bijective e)
    (hl : l.Nodup) (hmem : ∀ j, j ∈ l) :
    IsUniversal (piTests fun _ : J => idTests (comodPr k H)) (idTests (powerRep k H I))
      (powerTensor k H e l) := by
  suffices key : ∀ (J : Type) [Finite J] [DecidableEq J] (I : Type w) [Finite I] (e : J → I),
      Function.Bijective e → ∀ l : List J, l.Nodup → (∀ j, j ∈ l) →
        IsUniversal (piTests fun _ : J => idTests (comodPr k H)) (idTests (powerRep k H I))
          (powerTensor k H e l) from key J I e he l hl hmem
  intro J _
  induction J using Finite.induction_empty_option with
  | @of_equiv α β σ ih =>
    intro _ I _ e he l hl hmem
    classical
    have h := ih I (e ∘ σ) (he.comp σ.bijective) (l.map σ.symm) (hl.map σ.symm.injective)
      fun a => List.mem_map.2 ⟨σ a, hmem _, σ.symm_apply_apply a⟩
    have h₁ : IsUniversal (piTests fun _ : β => idTests (comodPr k H))
        (piTests fun _ : α => idTests (comodPr k H))
        (Pi.equivalenceOfEquiv (fun _ : β => (comodPr k H).carrier) σ).symm.functor :=
      IsUniversal.of_equivalence _ fun D G => isTested_comap_iff σ fun _ => idTests (comodPr k H)
    obtain ⟨θ, -⟩ := exists_natIso_of_pure
      (F := powerTensor k H e l)
      (F' := (Pi.equivalenceOfEquiv (fun _ : β => (comodPr k H).carrier) σ).symm.functor ⋙
        powerTensor k H (e ∘ σ) (l.map σ.symm))
      (V := fun x => ∀ j, (x j).carrier) (fun x v => powerPure k H e l x v)
      (fun x v => powerPure k H (e ∘ σ) (l.map σ.symm) (fun a => x (σ a)) fun a => v (σ a))
      (fun x _ _ _ h => powerTensor_hom_ext k H e l hl x h)
      (fun {x y} u v => ⟨fun j => Comod.Hom.toLinearMap (u j) (v j),
        powerTensor_map_pure k H e l u v, powerTensor_map_pure k H _ _ _ _⟩)
      fun x => by
        obtain ⟨a, ha⟩ := Canon.AlgebraicRep.exists_iso_reindex (powerFactor k H e x) σ
          (l.map σ.symm)
        have hlist : (l.map σ.symm).map σ = l := by simp [List.map_map]
        refine ⟨(a ≪≫ eqToIso (congrArg (listTensor _) hlist)).symm, fun v => ?_⟩
        refine Canon.AlgebraicRep.inv_hom_of_eq (a ≪≫ eqToIso (congrArg (listTensor _) hlist)) ?_
        refine (congrArg (eqToIso (congrArg (listTensor _) hlist)).hom.hom (ha v)).trans ?_
        have aux : ∀ (l₁ l₂ : List β) (h : l₁ = l₂),
            (eqToIso (congrArg (listTensor (powerFactor k H e x)) h)).hom.hom
              (pureTensor v l₁) = pureTensor v l₂ := by
          rintro l₁ _ rfl
          rfl
        exact aux _ _ hlist
    exact (h₁.comp h).of_iso θ.symm
  | h_empty =>
    intro _ I _ e he l _ _
    have : IsEmpty I := ⟨fun i => (he.2 i).choose.elim⟩
    have : ∀ R, Subsingleton ((groupFunctorPi k (affineGroupPoints k H) I).obj R) := fun R =>
      inferInstanceAs (Subsingleton (I → _))
    have := isLocallyPresentable_moduleCat k
    let E := Canon.AlgebraicRep.equivalenceOfSubsingleton
      (groupFunctorPi k (affineGroupPoints k H) I)
    have hE : Canon.IsCocontinuousLinear k E.symm.functor := by
      have h₁ : E.functor.Additive := inferInstanceAs (Canon.AlgebraicRep.forgetAction _).Additive
      have h₂ : E.functor.Linear k := inferInstanceAs ((Canon.AlgebraicRep.forgetAction _).Linear k)
      exact ⟨E.inverse_additive, E.inverseLinear k,
        E.symm.toAdjunction.leftAdjoint_preservesColimits⟩
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun j => j.elim
    exact ((isUniversal_const_moduleCat PEmpty fun _ => comodPr k H).comp
      (isUniversal_of_isCocontinuousLinear (P := ⟨ModuleCat.{w} k⟩) (Q := powerRep k H I) E.symm
        hE)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans ((E.inverse.map_id _).trans (Category.id_comp _).symm))
  | @h_option α _ ih =>
    intro hdec I _ e he l hl hmem
    classical
    obtain rfl : hdec = fun a b => a.instDecidableEq b := Subsingleton.elim _ _
    have := Fintype.ofFinite α
    let I' : Type w := {i : I // i ≠ e none}
    have := Fintype.ofFinite I'
    let e' : α → I' := fun a => ⟨e (some a), fun h => Option.some_ne_none a (he.1 h)⟩
    have he' : Function.Bijective e' := by
      refine ⟨fun a b h => Option.some_injective _ (he.1 (congrArg Subtype.val h)), fun i => ?_⟩
      obtain ⟨_ | a, ha⟩ := he.2 i.1
      · exact (i.2 ha.symm).elim
      · exact ⟨a, Subtype.ext ha⟩
    let l' := (Finset.univ : Finset α).toList
    have hl' : l'.Nodup := Finset.nodup_toList _
    have hmem' : ∀ a, a ∈ l' := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
    let α₀ := powerEval (affineGroupPoints k H) I (e none)
    let β₀ := groupFunctorPiMap (affineGroupPoints k H) (Subtype.val : I' → I)
    have hprod : IsPointsProduct α₀ β₀ := fun R => by
      refine ⟨fun g g' h => funext fun i => ?_, fun p => ⟨fun i =>
        if h : i = e none then p.1 else p.2 ⟨i, h⟩, Prod.ext ?_ (funext fun i => ?_)⟩⟩
      · by_cases hi : i = e none
        · subst hi
          exact congrArg Prod.fst h
        · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
      · exact dif_pos rfl
      · exact dif_neg i.2
    have hlp := Canon.AlgebraicRep.isLocallyPresentable_of_universal
      (Canon.AlgebraicRep.isUniversalPoint_id k H)
    let A : Pr.{w, w, w+1} k := ⟨AlgebraicRep (affineGroupPoints k H)⟩
    have hext := isUniversal_uncurry (A := A) (B := powerRep k H I') (P := powerRep k H I)
      (S := externalProduct α₀ β₀) (isCocontinuousBilinear_externalProduct α₀ β₀) fun D =>
        have := hasColimitsOfSize_carrier D
        isEquivalence_postcomp_externalProduct hprod (Canon.AlgebraicRep.isUniversalPoint_id k H)
          (Canon.AlgebraicRep.isUniversalPoint_singleAlgHom k H I') D.carrier
    have hA : IsUniversal (idTests (comodPr k H)) (idTests A) (comodRepEquivalence k H).functor :=
      isUniversal_of_isCocontinuousLinear (P := comodPr k H) (Q := A) (comodRepEquivalence k H)
        ⟨inferInstanceAs (comodToRep k H).Additive, inferInstanceAs ((comodToRep k H).Linear k),
          preservesColimits_comodToRep k H⟩
    have hopt : IsUniversal (piTests fun _ : Option α => idTests (comodPr k H)) _
        (Pi.optionEquivalence fun _ : Option α => (comodPr k H).carrier).functor :=
      IsUniversal.of_equivalence _ fun D G => isTested_option_iff fun _ => idTests (comodPr k H)
    obtain ⟨θ, -⟩ := exists_natIso_of_pure (F := powerTensor k H e l)
      (F' := ((Pi.optionEquivalence fun _ : Option α => (comodPr k H).carrier).functor ⋙
        (comodRepEquivalence k H).functor.prod (powerTensor k H e' l')) ⋙
          Functor.uncurry.obj (externalProduct α₀ β₀))
      (V := fun x => ∀ j, (x j).carrier) (fun x v => powerPure k H e l x v)
      (fun x v => (v none ⊗ₜ[k] powerPure k H e' l' (fun a => x (some a)) fun a => v (some a) :
        TensorProduct k _ ((powerTensor k H e' l').obj fun a => x (some a)).module))
      (fun x _ _ _ h => powerTensor_hom_ext k H e l hl x h)
      (fun {x y} u v => ⟨fun j => Comod.Hom.toLinearMap (u j) (v j),
        powerTensor_map_pure k H e l u v, by
          refine Eq.trans ?_ (congrArg (fun z => (Comod.Hom.toLinearMap (u none) (v none) ⊗ₜ[k] z :
            TensorProduct k _ ((powerTensor k H e' l').obj fun a => y (some a)).module))
              (powerTensor_map_pure k H e' l' (fun a => u (some a)) fun a => v (some a)))
          rfl⟩)
      fun x => by
        let X := powerFactor k H e x
        obtain ⟨p, hp⟩ := Canon.AlgebraicRep.exists_iso_of_perm X
          (show l.Perm (none :: l'.map some) from
            (List.perm_ext_iff_of_nodup hl (List.nodup_cons.2 ⟨by simp,
              hl'.map (Option.some_injective _)⟩)).2 fun j => by
                cases j with
                | none => simp [hmem]
                | some a => simp [hmem, hmem'])
        obtain ⟨c, hc⟩ := Canon.AlgebraicRep.exists_iso_cons X none (l'.map some)
        obtain ⟨r, hr⟩ := Canon.AlgebraicRep.exists_iso_reindex X some l'
        obtain ⟨s, hs⟩ := Canon.AlgebraicRep.exists_iso_restrict β₀
          (powerFactor k H e' fun a => x (some a)) l'
        let q := listTensorIso (fun a => restrictCompIso β₀
          (powerEval (affineGroupPoints k H) I' (e' a))
          (γ := powerEval (affineGroupPoints k H) I (e (some a))) rfl
          ((comodToRep k H).obj (x (some a)))) l'
        refine ⟨p ≪≫ c ≪≫ Canon.AlgebraicRep.tensorIso (Iso.refl _)
          (s ≪≫ q ≪≫ r).symm, fun v => ?_⟩
        refine (congrArg (fun z => (Canon.AlgebraicRep.tensorIso (Iso.refl _)
          (s ≪≫ q ≪≫ r).symm).hom.hom (c.hom.hom z)) (hp v)).trans ?_
        refine (congrArg (Canon.AlgebraicRep.tensorIso (Iso.refl _)
          (s ≪≫ q ≪≫ r).symm).hom.hom (hc v)).trans ?_
        refine congrArg (fun z => (v none ⊗ₜ[k] z :
          TensorProduct k _ ((powerTensor k H e' l').obj fun a => x (some a)).module)) ?_
        refine Canon.AlgebraicRep.inv_hom_of_eq (s ≪≫ q ≪≫ r) ?_
        refine (congrArg (fun z => r.hom.hom (q.hom.hom z)) (hs fun a => v (some a))).trans ?_
        refine (congrArg r.hom.hom (Canon.AlgebraicRep.listTensorMap_pureTensor _ _ _)).trans ?_
        exact hr v
    exact ((hopt.comp (hA.prod (ih I' e' he' l' hl' hmem'))).comp hext).of_iso θ.symm

end FactorizationHomology.Bridge

end
