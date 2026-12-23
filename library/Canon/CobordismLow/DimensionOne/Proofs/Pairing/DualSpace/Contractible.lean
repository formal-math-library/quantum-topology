import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Natural
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Pointwise
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Positive
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.SameComponent

/-!
# The universal pairings over a point form a contractible space

A family of universal pairings over a dualizable point is homotopic to the constant family at any
of them: in the power by the exponent the constant family is universal, so the given family maps
to it over the positive object, and this map is invertible because it is so at every vertex.

## Main results

* `CobordismLow.DimensionOne.IsUniversalArrow.isIso_of_comp`: universal arrows are unique up to
  isomorphism.
* `CobordismLow.DimensionOne.isHomotopic_const_of_forall_isUniversalArrow`: the contraction.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open MonoidalClosed HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

section Arrows

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}

/-- A morphism between two universal arrows which is invertible on the first objects is
invertible. -/
theorem IsUniversalArrow.isIso_of_comp {T T' : hoCat (A.obj (2 : ℕ))} {U : hoCat (A.obj (1 : ℕ))}
    {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶ U}
    {g : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T' ⟶ U}
    (hf : IsUniversalArrow A f) (hg : IsUniversalArrow A g) (Φ : T' ⟶ T)
    [IsIso ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map Φ)]
    (w : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ ≫ f = g) : IsIso Φ := by
  obtain ⟨Ψ, ⟨h₀, h⟩, -⟩ :=
    hg T (asIso ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map Φ)).symm f
  exact ⟨Ψ, (hg T' (Iso.refl _) g).unique ⟨by simp [h₀], by simp [h, w]⟩ ⟨by simp, by simp⟩,
    (hf T (Iso.refl _) f).unique ⟨by simp [h₀], by simp [h, w]⟩ ⟨by simp, by simp⟩⟩

/-- A map of Γ-objects commutes with their functors of homotopy categories, on morphisms. -/
theorem hoCat_map_app_map (Z : A ⟶ A') {k l : SegalGamma} (f : k ⟶ l)
    {S T : hoCat (A.obj k)} (φ : S ⟶ T) :
    (hoCat.map (A'.map f)).map ((hoCat.map (Z.app k)).map φ) =
      eqToHom (Bridge.hoCat_map_app_obj Z f S).symm ≫
        (hoCat.map (Z.app l)).map ((hoCat.map (A.map f)).map φ) ≫
          eqToHom (Bridge.hoCat_map_app_obj Z f T) :=
  Functor.congr_hom (Bridge.hoCat_map_comp_app Z f).symm φ

/-- A map of Γ-objects carries a morphism between arrows from folds to units to one between
their images. -/
theorem map_fold_comp (Z : A ⟶ A') {T T' : hoCat (A.obj (2 : ℕ))}
    {O O' : hoCat (A.obj (0 : ℕ))}
    {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶
      (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).obj O}
    {g : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T' ⟶
      (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).obj O'}
    {f' g'} {Φ : T' ⟶ T} {ζ : O' ⟶ O}
    (hf : f' = eqToHom (Bridge.hoCat_map_app_obj Z _ T).symm ≫
      (hoCat.map (Z.app (1 : ℕ))).map f ≫ eqToHom (Bridge.hoCat_map_app_obj Z _ O))
    (hg : g' = eqToHom (Bridge.hoCat_map_app_obj Z _ T').symm ≫
      (hoCat.map (Z.app (1 : ℕ))).map g ≫ eqToHom (Bridge.hoCat_map_app_obj Z _ O'))
    (w : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ ≫ f =
      g ≫ (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).map ζ) :
    (hoCat.map (A'.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map
        ((hoCat.map (Z.app (2 : ℕ))).map Φ) ≫ f' =
      g' ≫ (hoCat.map (A'.map (SegalGamma.ofFun (m' := 1) ![]))).map
        ((hoCat.map (Z.app (0 : ℕ))).map ζ) := by
  subst hf hg
  rw [hoCat_map_app_map, hoCat_map_app_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, w, Functor.map_comp_assoc]

end Arrows

/-- The constant point at a vertex is the vertex of the constant map. -/
theorem constantFamilyMaps_app_vertex {K A : SSet.{0}} (a : A _⦋0⦌) :
    (Canon.constantFamilyMaps K A).app _ a = Canon.ihomVertex (SSet.const a : K ⟶ A) := by
  have h : SSet.yonedaEquiv ((SSet.const a : Δ[0] ⟶ A) ≫ Canon.constantFamilyMaps K A) =
      (Canon.constantFamilyMaps K A).app _ a := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [← h, Canon.ihomVertex, SSet.comp_const, Canon.constantFamilyMaps, ← curry_natural_left,
    whiskerLeft_snd, SSet.comp_const]

/-- A morphism of pairings in a power, between pairings universal at every vertex and invertible
on the positive objects, is invertible. -/
theorem isIso_of_forall_isUniversalArrow_postcomp {G : Diagram}
    (hG : Canon.IsInjectivelyFibrant G) (hA : IsSymmetricMonoidalComplete (levelsOf G))
    {K : SSet.{0}} {p q : (mapSpace dualBase (G ⋙ ihom K)) _⦋0⦌}
    (hp : ∀ k, IsUniversalArrow (levelsOf G)
      (pairingHom ((Canon.mapSpace.postcomp dualBase (evalPower G k)).app _ p)))
    (hq : ∀ k, IsUniversalArrow (levelsOf G)
      (pairingHom ((Canon.mapSpace.postcomp dualBase (evalPower G k)).app _ q)))
    (Φ : hoCat.mk (pairingPoints p) ⟶ hoCat.mk (pairingPoints q))
    (ζ : hoCat.mk (X := (levelsOf (G ⋙ ihom K)).obj (0 : ℕ)) (pairingUnit p) ⟶
      hoCat.mk (pairingUnit q))
    {h₀ : (hoCat.map ((levelsOf (G ⋙ ihom K)).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (pairingPoints p)) = _}
    (hΦ : (hoCat.map ((levelsOf (G ⋙ ihom K)).map (SegalGamma.segalMorphism 2 0))).map Φ =
      eqToHom h₀)
    (hw : (hoCat.map ((levelsOf (G ⋙ ihom K)).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ ≫
        pairingHom q =
      pairingHom p ≫
        (hoCat.map ((levelsOf (G ⋙ ihom K)).map (SegalGamma.ofFun (m' := 1) ![]))).map ζ) :
    IsIso Φ := by
  refine isIso_of_forall_evalPower hG hA Φ fun k => ?_
  let β := Functor.curry.map (evalPower G k)
  let Φk : hoCat.mk (X := (levelsOf G).obj (2 : ℕ))
        (pairingPoints ((Canon.mapSpace.postcomp dualBase (evalPower G k)).app _ p)) ⟶
      hoCat.mk (pairingPoints ((Canon.mapSpace.postcomp dualBase (evalPower G k)).app _ q)) :=
    (hoCat.map (β.app (2 : ℕ))).map Φ
  let ζk : hoCat.mk (X := (levelsOf G).obj (0 : ℕ))
        (pairingUnit ((Canon.mapSpace.postcomp dualBase (evalPower G k)).app _ p)) ⟶
      hoCat.mk (pairingUnit ((Canon.mapSpace.postcomp dualBase (evalPower G k)).app _ q)) :=
    (hoCat.map (β.app (0 : ℕ))).map ζ
  have := isIso_hoCat_zero hA.1 ζk
  have hpk : IsUniversalArrow (levelsOf G)
      (pairingHom ((Canon.mapSpace.postcomp dualBase (evalPower G k)).app _ p) ≫
        (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![]))).map ζk) := by
    refine IsUniversalArrow.of_iso ?_ (Iso.refl _) ((hoCat.map _).mapIso (asIso ζk))
      (f := pairingHom ((Canon.mapSpace.postcomp dualBase (evalPower G k)).app _ p)) (by simp)
    exact hp k
  have : IsIso ((hoCat.map ((levelsOf G).map (SegalGamma.segalMorphism 2 0))).map Φk) := by
    have e := hoCat_map_app_map β (SegalGamma.segalMorphism 2 0) Φ
    rw [hΦ, eqToHom_map, eqToHom_trans, eqToHom_trans] at e
    exact (congrArg (fun t => IsIso t) e).mpr inferInstance
  exact (hq k).isIso_of_comp hpk Φk
    (map_fold_comp β (map_pairingHom _ _) (map_pairingHom _ _) hw)

/-- A family of universal pairings over a dualizable point is homotopic to the constant family at
any of them. -/
theorem isHomotopic_const_of_forall_isUniversalArrow {G : Diagram}
    (hG : Canon.IsInjectivelyFibrant G) (hA : IsSymmetricMonoidalComplete (levelsOf G))
    {x : (Δ[0] : SSet.{0}) ⟶ mapSpace (corep (Index.mk 1 0)) G}
    (hd : IsDualizable hA.1
      ((Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app _ (SSet.yonedaEquiv x)))
    {K : SSet.{0}} (f : K ⟶ pullback (Canon.mapSpace.precomp positivePoint G) x)
    (p₀ : (pullback (Canon.mapSpace.precomp positivePoint G) x) _⦋0⦌)
    (hp₀ : IsUniversalArrow (levelsOf G)
      (pairingHom ((pullback.fst _ _ : _ ⟶ mapSpace dualBase G).app _ p₀)))
    (hf : ∀ k, IsUniversalArrow (levelsOf G)
      (pairingHom ((pullback.fst _ _ : _ ⟶ mapSpace dualBase G).app _ (f.app _ k)))) :
    Canon.IsHomotopic f (SSet.const p₀) := by
  let G' : Diagram := G ⋙ ihom K
  have hG' : Canon.IsInjectivelyFibrant G' := isInjectivelyFibrant_power K hG
  have hA' : IsSymmetricMonoidalComplete (levelsOf G') :=
    Local.isSymmetricMonoidalComplete_curry_power hG hA K
  obtain ⟨e, he⟩ := exists_powerOverIso (Z := G) K positivePoint x
  let π := pullback.fst (Canon.mapSpace.precomp positivePoint G) x
  let π' := pullback.fst (Canon.mapSpace.precomp positivePoint G')
    (x ≫ Canon.mapSpace.postcomp (corep (Index.mk 1 0)) (constPower G K))
  let P := e.inv.app _ (Canon.ihomVertex f)
  let Q := e.inv.app _ (Canon.ihomVertex (SSet.const p₀ : K ⟶ _))
  let p' := π'.app _ P
  let q' := π'.app _ Q
  let q₀ := π.app _ p₀
  have cancel : ∀ {X Y : SSet.{0}} (i : X ≅ Y) (v : X _⦋0⦌),
      i.inv.app (op ⦋0⦌) (i.hom.app _ v) = v := fun i v =>
    ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id _) v
  -- the two pairings in the power, read as maps
  have hval : ∀ u : K ⟶ pullback (Canon.mapSpace.precomp positivePoint G) x,
      (powerMapIso G K dualBase).hom.app _ (π'.app _ (e.inv.app _ (Canon.ihomVertex u))) =
        Canon.ihomVertex (u ≫ π) := fun u => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app he _) _).symm.trans ?_
    refine (congrArg (fun v => ((ihom K).map π).app _ v) ?_).trans (ihom_map_ihomVertex u π)
    exact cancel e.symm _
  have hev : ∀ (u : K ⟶ pullback (Canon.mapSpace.precomp positivePoint G) x) (k : K _⦋0⦌),
      (Canon.mapSpace.postcomp dualBase (evalPower G k)).app _
          (π'.app _ (e.inv.app _ (Canon.ihomVertex u))) = π.app _ (u.app _ k) := fun u k => by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (postcomp_evalPower G k dualBase) _) _).trans ?_
    exact (congrArg ((Canon.evalVertex k (mapSpace dualBase G)).app _) (hval u)).trans
      (Canon.evalVertex_ihomVertex _ _)
  have hq' : q' = (Canon.mapSpace.postcomp dualBase (constPower G K)).app _ q₀ := by
    refine (cancel (powerMapIso G K dualBase) _).symm.trans
      (Eq.trans (congrArg _ ?_) (cancel (powerMapIso G K dualBase) _))
    refine (hval _).trans (Eq.trans ?_ (Eq.trans (constantFamilyMaps_app_vertex q₀).symm ?_))
    · exact congrArg Canon.ihomVertex (SSet.const_comp _ _)
    · rw [← postcomp_constPower_powerMapIso G K dualBase]
      rfl
  have hd₀ : IsDualizable hA.1 ((G.map (pointArrow 0)).app _ (pairingPoints q₀)) :=
    (congrArg (IsDualizable hA.1) (objMap_pairingPoints_pullback p₀)).mpr hd
  have hQ : IsUniversalArrow (levelsOf G') (pairingHom q') := by
    rw [hq']
    exact isUniversalArrow_postcomp _ _ hA.1 hA'.1 hp₀ hd₀
  -- the comparison with the constant family
  obtain ⟨ζ⟩ := hA'.1.nonempty_hoCat_zero_hom (hoCat.mk (pairingUnit p'))
    (hoCat.mk (pairingUnit q'))
  have h₀ : (hoCat.map ((levelsOf G').map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (pairingPoints p')) =
      (hoCat.map ((levelsOf G').map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (pairingPoints q')) :=
    congrArg hoCat.mk
      ((objMap_pairingPoints_pullback P).trans (objMap_pairingPoints_pullback Q).symm)
  obtain ⟨Φ, ⟨hΦ, hw⟩, -⟩ := hQ (hoCat.mk (pairingPoints p')) (eqToIso h₀)
    (pairingHom p' ≫ (hoCat.map ((levelsOf G').map (SegalGamma.ofFun (m' := 1) ![]))).map ζ)
  have : IsIso Φ :=
    isIso_of_forall_isUniversalArrow_postcomp hG hA (fun k => by rw [hev f k]; exact hf k)
      (fun k => by rw [hev (SSet.const p₀) k, HigherCat.const_app_vertex]; exact hp₀) Φ ζ
      (h₀ := h₀) hΦ hw
  have hπ := π₀_mk_eq_of_iso hG' hA' (p := P) (q := Q) (@asIso _ _ _ _ Φ this) (h₀ := h₀) hΦ ζ hw
  have := congrArg (SSet.mapπ₀ e.hom) hπ
  have hi : ∀ v, e.hom.app (op ⦋0⦌) (e.inv.app _ v) = v := cancel e.symm
  exact (congrArg SSet.π₀.mk (hi _)).symm.trans (((SSet.mapπ₀_mk _ _).symm.trans
    (this.trans (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk (hi _)))

end CobordismLow.DimensionOne
