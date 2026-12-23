/-
The labels of cut cells from the components of their arrows.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowLifts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DiscLegs
import Canon.Lemmas.FusionFieldTheory.Converse.VectInvertible

/-!
# Cut cells in the component of a bimodule functor

Every point of the arrows between two contractible legs is, up to isomorphism, the label of a
bimodule functor `σ`.  If its arrow lies in the component of the image of the arrow of `s`, then
`σ` is `s` between two equivalences, the identifications of the two slices.  At an empty slice,
where the bimodule category is the regular one of vector spaces, the equivalence is the identity.

## Main results

* `FusionFieldTheory.Handles.exists_legsLabel_iso_of_π₀_eq`: **the label of a cut cell in the
  component of a bimodule functor.**
* `FusionFieldTheory.Handles.exists_legsLabel_iso_of_π₀_eq_vect`: the first slice empty.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat FusionFieldTheory.Dualizable

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

section General

variable {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D}
  {W : NUpleSimplicialSpace.{0} 2} (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ W)
  {F G : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
  (ha : a ≫ f = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hb : b ≫ g = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one N) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (kW : ∀ K, SSet.KanComplex (W.obj K)) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
  (kG : ∀ K, SSet.KanComplex (G.obj K)) (cG : ∀ K, IsWeakEquivalence (toUnit (G.obj K)))

include kW hΦ kF cF kG cG in
/-- **The label of a cut cell in the component of a bimodule functor.** A cut cell whose arrow
lies in the component of the image of the arrow of `s` has as label `s` between two
equivalences. -/
theorem exists_legsLabel_iso_of_π₀_eq (s : M ⟶ N) (o : (legsHom f g).Obj)
    (h : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) o) =
      SSet.π₀.mk ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (objMap (TCPresentation.homSpaceArrow (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D))
          (P.one M) (P.one N)) (P.two s)))) :
    ∃ (u : M ⟶ M) (u' : N ⟶ N),
      (∃ v : M ⟶ M, Nonempty (u ≫ v ≅ 𝟙 M) ∧ Nonempty (v ≫ u ≅ 𝟙 M)) ∧
      (∃ v : N ⟶ N, Nonempty (u' ≫ v ≅ 𝟙 N) ∧ Nonempty (v ≫ u' ≅ 𝟙 N)) ∧
      Nonempty ((legsLabel P Φ ha hb).obj (u ≫ s ≫ u') ≅ hoCat.mk o) := by
  let X := oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)
  have hX : IsCompleteNFoldSegal X := isCompleteNFoldSegal_oneHom P C D
  let l := (toLegsHom Φ ha hb).app (op (zeroIndex 1))
  have hl : IsWeakEquivalence l :=
    isWeakEquivalence_toLegsHom_app Φ ha hb (fun J => hX.2.1 J.unop) kW hΦ kF cF kG cG _
  obtain ⟨c₀, hc₀⟩ := hl.bijective_mapπ₀.2 (SSet.π₀.mk o)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c₀
  rw [SSet.mapπ₀_mk] at hc₀
  obtain ⟨σ, hσ⟩ := P.two_essSurj (c : (X.homSpace (P.one M) (P.one N)).Obj)
  have hY := isCompleteNFoldSegal_homSpace hX (P.one M) (P.one N)
  have hπ := (isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hσ
  have e : SSet.π₀.mk (l.app (op ⦋0⦌) (P.two σ)) = SSet.π₀.mk o :=
    (Bridge.π₀_mk_app_eq l hπ).trans hc₀
  -- the point is the label of `σ`
  have hiso : Nonempty ((legsLabel P Φ ha hb).obj σ ≅ hoCat.mk o) := by
    have : SSet.KanComplex ((legsHom f g).obj (op (zeroIndex 1))) :=
      kanComplex_legsHom_obj f g kW kF kG _
    obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq _ e
    exact nonempty_iso_of_path (SSet.yonedaEquiv.symm E.edge)
      (intervalVertex_zero_comp_edge E) (intervalVertex_one_comp_edge E)
  -- the arrows of `σ` and `s` are in one component
  let pr : (legsHom f g).obj (op (zeroIndex 1)) ⟶ (W.curry _⦋1⦌).obj (op (zeroIndex 1)) :=
    hoPullback.fst _ _
  let ψ := (TCPresentation.homSpaceArrow X (P.one M) (P.one N)).app (op (zeroIndex 1))
  let φ := ((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex 1))
  have hfun : toLegsHom Φ ha hb ≫ hoPullbackFunctor.fst _ _ =
      TCPresentation.homSpaceArrow X (P.one M) (P.one N) ≫ (curryMap Φ).app (op ⦋1⦌) := by
    dsimp only [toLegsHom]
    exact hoPullbackFunctor.map_fst ..
  have hfst : l ≫ pr = ψ ≫ φ := NatTrans.congr_app hfun (op (zeroIndex 1))
  have hl_app : pr.app (op ⦋0⦌) (l.app (op ⦋0⦌) (P.two σ)) =
      φ.app (op ⦋0⦌) (ψ.app (op ⦋0⦌) (P.two σ)) :=
    congrArg (fun t => t.app (op ⦋0⦌) (P.two σ)) hfst
  have harr : SSet.π₀.mk (φ.app (op ⦋0⦌) (ψ.app (op ⦋0⦌) (P.two σ))) =
      SSet.π₀.mk (φ.app (op ⦋0⦌) (ψ.app (op ⦋0⦌) (P.two s))) :=
    ((congrArg SSet.π₀.mk hl_app).symm.trans (Bridge.π₀_mk_app_eq pr e)).trans h
  have hw : IsWeakEquivalence (((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex 1))) := hΦ _
  have hclass : arrowClass hX (twoClass P s) = arrowClass hX (twoClass P σ) := by
    refine (arrowClass_homMk hX _).trans (Eq.trans ?_ (arrowClass_homMk hX _).symm)
    refine hw.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact harr.symm
  obtain ⟨u₀, v₀, huv⟩ := exists_iso_of_arrowClass_eq hX _ _ hclass
  obtain ⟨u, hu⟩ := exists_twoClass_eq P u₀.hom
  obtain ⟨u', hu'⟩ := exists_twoClass_eq P v₀.hom
  rw [← hu, ← hu', ← twoClass_comp, ← twoClass_comp] at huv
  obtain ⟨j⟩ := (twoClass_eq_iff P).1 huv
  exact ⟨u, u', (isIso_twoClass_iff P u).1 (hu ▸ inferInstance),
    (isIso_twoClass_iff P u').1 (hu' ▸ inferInstance),
    hiso.map fun i => (legsLabel P Φ ha hb).mapIso j.symm ≪≫ i⟩

end General

section Vect

open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)

variable {N : FinBimodCat k (vect k) (vect k)} {W : NUpleSimplicialSpace.{0} 2}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶ W)
  {F G : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
  (ha : a ≫ f = (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).objPoint
    (P.one (regular (vect k))) ≫ (curryMap Φ).app (op ⦋0⦌))
  (hb : b ≫ g = (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).objPoint (P.one N) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (kW : ∀ K, SSet.KanComplex (W.obj K)) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
  (kG : ∀ K, SSet.KanComplex (G.obj K)) (cG : ∀ K, IsWeakEquivalence (toUnit (G.obj K)))

include kW hΦ kF cF kG cG in
/-- Out of an empty slice, a cut cell in the component of `s` is `s` followed by the
identification of the other slice. -/
theorem exists_legsLabel_iso_of_π₀_eq_vect (s : regular (vect k) ⟶ N) (o : (legsHom f g).Obj)
    (h : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) o) =
      SSet.π₀.mk ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (objMap (TCPresentation.homSpaceArrow
          (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)))
          (P.one (regular (vect k))) (P.one N)) (P.two s)))) :
    ∃ u : N ⟶ N, (∃ v : N ⟶ N, Nonempty (u ≫ v ≅ 𝟙 N) ∧ Nonempty (v ≫ u ≅ 𝟙 N)) ∧
      Nonempty ((legsLabel P Φ ha hb).obj (s ≫ u) ≅ hoCat.mk o) := by
  obtain ⟨u₀, u, ⟨v₀, ⟨e₀⟩, -⟩, hu, ⟨i⟩⟩ :=
    exists_legsLabel_iso_of_π₀_eq P Φ ha hb kW hΦ kF cF kG cG s o h
  obtain ⟨j⟩ := nonempty_iso_id_of_comp_iso_id e₀
  exact ⟨u, hu, ⟨(legsLabel P Φ ha hb).mapIso
    ((Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso j.symm (s ≫ u)) ≪≫ i⟩⟩

end Vect

end FusionFieldTheory.Handles
