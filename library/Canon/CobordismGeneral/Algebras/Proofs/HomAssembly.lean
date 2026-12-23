import Canon.CobordismGeneral.Algebras.Proofs.Completion
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.TensorCat.TC.Presentation

/-!
# Identities and composites of arrows through a completion

Let `i : X ⟶ Y` be a completion of 2-uple simplicial spaces that induces equivalences of the
homotopy categories of the spaces of arrows between chosen objects. Equivalences of these
categories for `X` with given categories that respect identities and composition witnesses give
equivalences for the images in `Y` that respect identities and composites up to equivalence.

## Main results

* `CobordismGeneral.Algebras.exists_homEquivalences`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace CobordismGeneral.Algebras

universe w v v'

variable {X Y : NUpleSimplicialSpace.{0} 2}

/-- Isomorphic objects of the homotopy category of a space of arrows of a completion lie in one
component. -/
theorem π₀_mk_eq_of_hoCat_iso (hY : IsCompleteNFoldSegal Y) {a b : Y.Obj}
    {f g : (Y.homSpace a b).Obj} (e : hoCat.mk f ≅ hoCat.mk g) :
    SSet.π₀.mk f = SSet.π₀.mk g :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hY a b) f g).1
    (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hY a b) e)

/-- Objects in one component of the space of objects of an `(n + 1)`-uple simplicial space are
isomorphic in its homotopy category. -/
theorem nonempty_hoCat_iso_of_π₀_mk_eq {n : ℕ} {Z : NUpleSimplicialSpace.{0} (n + 1)} {x y : Z.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  induction (SSet.π₀.mk_eq_mk_iff x y).1 h with
  | rel a b hab =>
    exact hoCat.nonempty_iso_of_edge hab.some
  | refl a => exact ⟨Iso.refl _⟩
  | symm a b hab ih => exact ⟨(ih ((SSet.π₀.mk_eq_mk_iff a b).2 hab)).some.symm⟩
  | trans a b c hab hbc ih ih' =>
    exact ⟨(ih ((SSet.π₀.mk_eq_mk_iff a b).2 hab)).some ≪≫
      (ih' ((SSet.π₀.mk_eq_mk_iff b c).2 hbc)).some⟩

/-- A composite relation between arrows in the image of a completion comes from a composition
witness of the source, up to isomorphism in the homotopy categories of the spaces of arrows. -/
theorem exists_witness_of_isCompositeArrow {i : X ⟶ Y} (hi : IsCompletion i) {a b c : X.Obj}
    {p : (X.homSpace a b).Obj} {q : (X.homSpace b c).Obj}
    {r : (Y.homSpace (objMap i a) (objMap i c)).Obj}
    (h : TensorCat.IsCompositeArrow Y (objMap (homSpaceMap i a b) p)
      (objMap (homSpaceMap i b c) q) r) :
    ∃ t : (X.compSpace a b c).Obj,
      Nonempty (hoCat.mk (objMap (X.compFirst a b c) t) ≅ hoCat.mk p) ∧
      Nonempty (hoCat.mk (objMap (X.compSecond a b c) t) ≅ hoCat.mk q) ∧
      Nonempty (hoCat.mk (objMap (homSpaceMap i a c) (objMap (X.compComposite a b c) t)) ≅
        hoCat.mk r) := by
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := h
  have hc := fun a b : Y.Obj => isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hi.2.1 a b)
  have hXs : IsSegalSpace X.zeroSlice := slice_first_eq_zeroSlice X ▸ hi.1.1 0 _
  obtain ⟨t, ht₁, ht₂⟩ := exists_compWitness hXs p q
  refine ⟨t, ?_, ?_, ?_⟩
  · exact nonempty_hoCat_iso_of_π₀_mk_eq ht₁
  · exact nonempty_hoCat_iso_of_π₀_mk_eq ht₂
  have c₁ : objMap (Y.compFirst _ _ _) (objMap (compSpaceMap i a b c) t) =
      objMap (homSpaceMap i a b) (objMap (X.compFirst a b c) t) :=
    congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compFirst i a b c)
  have c₂ : objMap (Y.compSecond _ _ _) (objMap (compSpaceMap i a b c) t) =
      objMap (homSpaceMap i b c) (objMap (X.compSecond a b c) t) :=
    congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compSecond i a b c)
  have c₃ : objMap (Y.compComposite _ _ _) (objMap (compSpaceMap i a b c) t) =
      objMap (homSpaceMap i a c) (objMap (X.compComposite a b c) t) :=
    congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compComposite i a b c)
  have e := π₀_mk_compComposite_eq (isCompleteSegalSpace_zeroSlice hi.2.1).1
    (objMap (compSpaceMap i a b c) t) s
    (((congrArg SSet.π₀.mk c₁).trans
      (congrArg (SSet.mapπ₀ ((homSpaceMap i a b).app (op (zeroIndex 1)))) ht₁)).trans
        ((hc _ _ _ _).1 hs₁).symm)
    (((congrArg SSet.π₀.mk c₂).trans
      (congrArg (SSet.mapπ₀ ((homSpaceMap i b c).app (op (zeroIndex 1)))) ht₂)).trans
        ((hc _ _ _ _).1 hs₂).symm)
  rw [← c₃]
  exact hoCat.nonempty_iso_of_isEquivalentObj
    ((hc _ _ _ _).2 (e.trans ((hc _ _ _ _).1 hs₃)))

/-- Equivalences of the homotopy categories of arrows of `X` with given categories, respecting
identities and composition witnesses, give such equivalences for the images in a completion `Y`,
respecting identity arrows and composites up to equivalence. -/
theorem exists_homEquivalences {i : X ⟶ Y} (hi : IsCompletion i) {ι : Type w} (x : ι → X.Obj)
    (H : ∀ a b, (hoCat.map (homSpaceMap i (x a) (x b))).IsEquivalence)
    {𝒞 : ι → ι → Type v} [∀ a b, Category.{v'} (𝒞 a b)]
    (Φ₀ : ∀ a b, hoCat (X.homSpace (x a) (x b)) ≌ 𝒞 a b)
    (I : ∀ a, 𝒞 a a) (T : ∀ a b c, 𝒞 a b → 𝒞 b c → 𝒞 a c)
    (hT : ∀ a b c (p p' : 𝒞 a b) (q q' : 𝒞 b c), (p ≅ p') → (q ≅ q') →
      Nonempty (T a b c p q ≅ T a b c p' q'))
    (hid : ∀ a, Nonempty ((Φ₀ a a).functor.obj (hoCat.mk (X.idHom (x a))) ≅ I a))
    (hcomp : ∀ a b c (t : (X.compSpace (x a) (x b) (x c)).Obj),
      Nonempty ((Φ₀ a c).functor.obj
          (hoCat.mk (objMap (X.compComposite (x a) (x b) (x c)) t)) ≅
        T a b c ((Φ₀ a b).functor.obj (hoCat.mk (objMap (X.compFirst (x a) (x b) (x c)) t)))
          ((Φ₀ b c).functor.obj (hoCat.mk (objMap (X.compSecond (x a) (x b) (x c)) t))))) :
    ∃ Φ : ∀ a b, hoCat (Y.homSpace (objMap i (x a)) (objMap i (x b))) ≌ 𝒞 a b,
      (∀ a e, IsEquivalentObj (Y.homSpace (objMap i (x a)) (objMap i (x a))) e.as
          (Y.idHom (objMap i (x a))) →
        Nonempty ((Φ a a).functor.obj e ≅ I a)) ∧
      ∀ a b c p q r, TensorCat.IsCompositeArrow Y p.as q.as r.as →
        Nonempty ((Φ a c).functor.obj r ≅
          T a b c ((Φ a b).functor.obj p) ((Φ b c).functor.obj q)) := by
  let F := fun a b => hoCat.map (homSpaceMap i (x a) (x b))
  let E := fun a b => @Functor.asEquivalence _ _ _ _ (F a b) (H a b)
  let Φ := fun a b => (E a b).symm.trans (Φ₀ a b)
  have back : ∀ a b e (e₀ : hoCat (X.homSpace (x a) (x b))), ((F a b).obj e₀ ≅ e) →
      Nonempty ((Φ a b).functor.obj e ≅ (Φ₀ a b).functor.obj e₀) := fun a b e e₀ φ =>
    ⟨(Φ₀ a b).functor.mapIso (((E a b).inverse.mapIso φ.symm) ≪≫ ((E a b).unitIso.app e₀).symm)⟩
  refine ⟨Φ, fun a e he => ?_, fun a b c p q r h => ?_⟩
  · obtain ⟨φ⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
    obtain ⟨ψ⟩ := back a a e (hoCat.mk (X.idHom (x a)))
      (eqToIso (congrArg hoCat.mk (objMap_homSpaceMap_idHom i (x a))) ≪≫ φ.symm)
    exact ⟨ψ ≪≫ (hid a).some⟩
  · let p₀ := ((E a b).inverse.obj p).as
    let q₀ := ((E b c).inverse.obj q).as
    have εp : (F a b).obj (hoCat.mk p₀) ≅ p := (E a b).counitIso.app p
    have εq : (F b c).obj (hoCat.mk q₀) ≅ q := (E b c).counitIso.app q
    obtain ⟨s, hs₁, hs₂, hs₃⟩ := h
    have hc := fun a b : Y.Obj => isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hi.2.1 a b)
    obtain ⟨t, ⟨t₁⟩, ⟨t₂⟩, ⟨t₃⟩⟩ := exists_witness_of_isCompositeArrow hi
      (p := p₀) (q := q₀) (r := r.as)
      ⟨s, (hc _ _ _ _).2 (((hc _ _ _ _).1 hs₁).trans (π₀_mk_eq_of_hoCat_iso hi.2.1 εp).symm),
        (hc _ _ _ _).2 (((hc _ _ _ _).1 hs₂).trans (π₀_mk_eq_of_hoCat_iso hi.2.1 εq).symm), hs₃⟩
    obtain ⟨a₁⟩ := back a b p (hoCat.mk (objMap (X.compFirst _ _ _) t))
      ((F a b).mapIso t₁ ≪≫ εp)
    obtain ⟨a₂⟩ := back b c q (hoCat.mk (objMap (X.compSecond _ _ _) t))
      ((F b c).mapIso t₂ ≪≫ εq)
    obtain ⟨a₃⟩ := back a c r (hoCat.mk (objMap (X.compComposite _ _ _) t)) t₃
    obtain ⟨a₄⟩ := hT a b c _ _ _ _ a₁ a₂
    exact ⟨a₃ ≪≫ (hcomp a b c t).some ≪≫ a₄.symm⟩

end CobordismGeneral.Algebras
