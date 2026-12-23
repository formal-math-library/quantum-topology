import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Transpose
import Mathlib.CategoryTheory.Retract

/-!
# Classes of retracts of identities

An endomorphism of an arrow in a homotopy category of arrows is a retract class when some arrow
of this class is a retract of the identity arrow. Maps of spaces, compositions along pair spans
and whiskerings by identities keep retract classes, and they are stable under conjugation.

## Main definitions

* `HigherFusion.IsIdRetractClass φ`
* `HigherFusion.KeepsIdRetracts F`

## Main results

* `HigherFusion.keepsIdRetracts_whiskerFst`, `HigherFusion.keepsIdRetracts_compRight`
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CartesianMonoidalCategory (lift)

noncomputable section

namespace HigherFusion

variable {m : ℕ} {A B D P : NUpleSimplicialSpace.{v} (m + 2)}

/-- An endomorphism in the homotopy category is the class of a retract of the identity arrow. -/
def IsIdRetractClass {a : A.Obj} (φ : hoCat.mk a ⟶ hoCat.mk a) : Prop :=
  ∃ e : (A.homSpace a a).Obj, hoCat.homMk e = φ ∧
    Nonempty (Retract (hoCat.mk e) (hoCat.mk (A.idHom a)))

/-- A functor of homotopy categories keeps classes of retracts of identities. -/
def KeepsIdRetracts (F : hoCat A ⥤ hoCat D) : Prop :=
  ∀ (p : hoCat A) (φ : p ⟶ p), IsIdRetractClass (a := p.as) φ →
    IsIdRetractClass (a := (F.obj p).as) (F.map φ)

/-- A retract of images under a fully faithful functor comes from a retract. -/
theorem nonempty_retract_of_map {K L : Type*} [Category K] [Category L] (T : K ⥤ L) [T.Full]
    [T.Faithful] {a b : K} {x y : L} (i : T.obj a ≅ x) (j : T.obj b ≅ y) (R : Retract x y) :
    Nonempty (Retract a b) :=
  ⟨⟨T.preimage (i.hom ≫ R.i ≫ j.inv), T.preimage (j.hom ≫ R.r ≫ i.inv),
    T.map_injective (by simp)⟩⟩

/-- An identity is the class of a retract of the identity arrow. -/
theorem isIdRetractClass_id (a : A.Obj) : IsIdRetractClass (𝟙 (hoCat.mk a)) :=
  ⟨A.idHom a, hoCat.homMk_idHom a, ⟨Retract.refl _⟩⟩

/-- Composites keep classes of retracts of identities. -/
theorem KeepsIdRetracts.comp {F : hoCat A ⥤ hoCat B} {G : hoCat B ⥤ hoCat D}
    (hF : KeepsIdRetracts F) (hG : KeepsIdRetracts G) : KeepsIdRetracts (F ⋙ G) :=
  fun p φ h => hG _ _ (hF p φ h)

/-- The functor of a map keeps classes of retracts of identities. -/
theorem keepsIdRetracts_map (f : A ⟶ D) : KeepsIdRetracts (hoCat.map f) := by
  rintro ⟨a⟩ φ ⟨e, rfl, ⟨R⟩⟩
  refine ⟨objMap (homSpaceMap f a a) e, (hoCat.map_map_homMk f e).symm, ⟨?_⟩⟩
  exact (R.map (hoCat.map (homSpaceMap f a a))).trans
    (Retract.ofIso (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom f a))))

/-- Conjugation by an isomorphism keeps classes of retracts of identities. -/
theorem IsIdRetractClass.conj (hA : IsCompleteNFoldSegal A) {a b : A.Obj}
    {φ : hoCat.mk a ⟶ hoCat.mk a} (h : IsIdRetractClass φ) (i : hoCat.mk a ≅ hoCat.mk b) :
    IsIdRetractClass (i.inv ≫ φ ≫ i.hom) := by
  obtain ⟨e, rfl, ⟨R⟩⟩ := h
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice i.hom
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice i.inv
  let F₁ := Prod.sectL (hoCat (A.homSpace a a)) (hoCat.mk k) ⋙ compFunctor hA a a b
  let F₂ := Prod.sectR (hoCat.mk k') (hoCat (A.homSpace a b)) ⋙ compFunctor hA b a b
  have hF : ∀ d : hoCat (A.homSpace a a),
      hoCat.homMk (F₂.obj (F₁.obj d)).as = i.inv ≫ hoCat.homMk d.as ≫ i.hom := fun d =>
    (homMk_compFunctor_obj hA (hoCat.mk k') (F₁.obj d)).trans (congrArg₂ (· ≫ ·) hk'
      ((homMk_compFunctor_obj hA d (hoCat.mk k)).trans (congrArg (hoCat.homMk d.as ≫ ·) hk)))
  have hid : hoCat.homMk (F₂.obj (F₁.obj (hoCat.mk (A.idHom a)))).as =
      hoCat.homMk (A.idHom b) := by
    refine (hF (hoCat.mk (A.idHom a))).trans (Eq.trans ?_ (hoCat.homMk_idHom b).symm)
    refine (congrArg (fun f => i.inv ≫ f ≫ i.hom) (hoCat.homMk_idHom a)).trans ?_
    exact (congrArg (i.inv ≫ ·) (Category.id_comp _)).trans i.inv_hom_id
  obtain ⟨j⟩ := nonempty_iso_of_homMk_eq hA hid
  exact ⟨(F₂.obj (F₁.obj (hoCat.mk e))).as, hF (hoCat.mk e),
    ⟨((R.map F₁).map F₂).trans (Retract.ofIso j)⟩⟩

variable {α : P ⟶ A} {β : P ⟶ B}

/-- Along a pair span a class is one of a retract of an identity when both its images are. -/
theorem isIdRetractClass_of_legs (h : IsPairSpan α β) {t : P.Obj}
    {ψ : hoCat.mk t ⟶ hoCat.mk t}
    (h₁ : IsIdRetractClass (a := objMap α t) ((hoCat.map α).map ψ))
    (h₂ : IsIdRetractClass (a := objMap β t) ((hoCat.map β).map ψ)) : IsIdRetractClass ψ := by
  obtain ⟨ea, ha, ⟨Ra⟩⟩ := h₁
  obtain ⟨eb, hb, ⟨Rb⟩⟩ := h₂
  have := h.isEquivalence
  have := (h.homSpace t t).isEquivalence
  let E := Functor.prod' (hoCat.map (homSpaceMap α t t)) (hoCat.map (homSpaceMap β t t))
  let e := E.objPreimage (hoCat.mk ea, hoCat.mk eb)
  let κ : E.obj e ≅ (hoCat.mk ea, hoCat.mk eb) := E.objObjPreimageIso _
  let ι : E.obj (hoCat.mk (P.idHom t)) ≅
      (hoCat.mk (A.idHom (objMap α t)), hoCat.mk (B.idHom (objMap β t))) :=
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom α t))).prod
      (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom β t)))
  let Rp : Retract ((hoCat.mk ea, hoCat.mk eb) :
      hoCat (A.homSpace (objMap α t) (objMap α t)) × hoCat (B.homSpace (objMap β t) (objMap β t)))
      (hoCat.mk (A.idHom (objMap α t)), hoCat.mk (B.idHom (objMap β t))) :=
    ⟨(Ra.i, Rb.i), (Ra.r, Rb.r), Prod.ext Ra.retract Rb.retract⟩
  let R := ((Retract.ofIso κ).trans Rp).trans (Retract.ofIso ι.symm)
  refine ⟨e.as, ?_, ⟨⟨E.preimage R.i, E.preimage R.r, E.map_injective ?_⟩⟩⟩
  · refine (Functor.prod' (hoCat.map α) (hoCat.map β)).map_injective (Prod.ext ?_ ?_)
    · exact (hoCat.map_map_homMk α e.as).trans
        ((homMk_eq_of_iso h.fst_complete ((CategoryTheory.Prod.fst _ _).mapIso κ)).trans ha)
    · exact (hoCat.map_map_homMk β e.as).trans
        ((homMk_eq_of_iso h.snd_complete ((CategoryTheory.Prod.snd _ _).mapIso κ)).trans hb)
  · exact (E.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (E.map_preimage R.i)
      (E.map_preimage R.r)).trans (R.retract.trans (E.map_id e).symm))

variable {γ : P ⟶ D}

/-- Composition along a pair span sends pairs of retract classes to retract classes. -/
theorem isIdRetractClass_spanComp_map (h : IsPairSpan α β) {a : A.Obj} {b : B.Obj}
    {φ : hoCat.mk a ⟶ hoCat.mk a} {ψ : hoCat.mk b ⟶ hoCat.mk b}
    (hφ : IsIdRetractClass φ) (hψ : IsIdRetractClass ψ) :
    IsIdRetractClass (a := ((spanComp h γ).obj (hoCat.mk a, hoCat.mk b)).as)
      ((spanComp h γ).map (Prod.mkHom φ ψ)) := by
  have := h.isEquivalence
  let E := (Functor.prod' (hoCat.map α) (hoCat.map β)).asEquivalence
  let p : hoCat A × hoCat B := (hoCat.mk a, hoCat.mk b)
  let κ := E.counitIso.app p
  have hk : E.functor.map (E.inverse.map (Prod.mkHom φ ψ : p ⟶ p)) =
      κ.hom ≫ (Prod.mkHom φ ψ : p ⟶ p) ≫ κ.inv :=
    E.fun_inv_map _ _ _
  refine keepsIdRetracts_map γ _ _ (isIdRetractClass_of_legs h (t := (E.inverse.obj p).as)
    (ψ := E.inverse.map (Prod.mkHom φ ψ : p ⟶ p)) ?_ ?_)
  · have e : (hoCat.map α).map (E.inverse.map (Prod.mkHom φ ψ : p ⟶ p)) =
        κ.hom.1 ≫ φ ≫ κ.inv.1 := congrArg (fun f => f.1) hk
    exact (congrArg IsIdRetractClass e).mpr
      (hφ.conj h.fst_complete ((CategoryTheory.Prod.fst _ _).mapIso κ).symm)
  · have e : (hoCat.map β).map (E.inverse.map (Prod.mkHom φ ψ : p ⟶ p)) =
        κ.hom.2 ≫ ψ ≫ κ.inv.2 := congrArg (fun f => f.2) hk
    exact (congrArg IsIdRetractClass e).mpr
      (hψ.conj h.snd_complete ((CategoryTheory.Prod.snd _ _).mapIso κ).symm)

/-- Composition with a fixed arrow first keeps classes of retracts of identities. -/
theorem keepsIdRetracts_sectR_spanComp (h : IsPairSpan α β) (k : hoCat A) :
    KeepsIdRetracts (Prod.sectR k (hoCat B) ⋙ spanComp h γ) :=
  fun _ _ hψ => isIdRetractClass_spanComp_map h (isIdRetractClass_id k.as) hψ

/-- Composition with a fixed arrow last keeps classes of retracts of identities. -/
theorem keepsIdRetracts_sectL_spanComp (h : IsPairSpan α β) (k : hoCat B) :
    KeepsIdRetracts (Prod.sectL (hoCat A) k ⋙ spanComp h γ) :=
  fun _ _ hφ => isIdRetractClass_spanComp_map h hφ (isIdRetractClass_id k.as)

section Arrows

variable {n : ℕ} {A B D Y : NUpleSimplicialSpace.{v} (n + 3)}

/-- Whiskering keeps classes of retracts of identities. -/
theorem keepsIdRetracts_whiskerFst (s : CompSpan A B D) {a a' : A.Obj} {b b' : B.Obj}
    {d d' : D.Obj} (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (k : hoCat (A.homSpace a a')) : KeepsIdRetracts (s.whiskerFst τ τ' k) :=
  keepsIdRetracts_sectR_spanComp _ k

/-- Composition with a fixed arrow last keeps classes of retracts of identities. -/
theorem keepsIdRetracts_compRight (hY : IsCompleteNFoldSegal Y) (a : Y.Obj) {b c : Y.Obj}
    (k : hoCat (Y.homSpace b c)) : KeepsIdRetracts (compRight hY a k) :=
  keepsIdRetracts_sectL_spanComp (isPairSpan_comp hY a b c) k

end Arrows

end HigherFusion
