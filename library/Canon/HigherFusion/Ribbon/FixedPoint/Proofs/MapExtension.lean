import Canon.CobordismProgram.Powers.Proofs.ComponentDiagrams
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ParameterSections
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Subdiagram
import Canon.Lemmas.Links3.Proofs.SimplicialSet.InjectivelyFibrant

/-!
# Extension of maps from one contractible simplicial set of parameters to another

Let an element of a diagram `Q` on boxes be an element of `P` with a simplex of a contractible
simplicial set over its parameters, and let the same hold for a part `U` of `Q`.  Then the maps
between locally constant diagrams extend from `U` to `Q`.

## Main definition

* `Supplements.sectionsOver.lift`: the map to the sections that a map to the values gives.

## Main results

* `Supplements.exists_extension_of_homotopy`: the extension of homotopies.
* `Supplements.exists_constant_map`: maps of constant families are constant up to homotopy.
* `Supplements.exists_extension_of_contractible`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherFusion
open Published3 (IsInjectivelyFibrant)
open Canon.mapSpace (ofHom)
open Published3.Links.InjectivelyFibrant

noncomputable section

namespace Supplements

section Extend

variable {C : Type} [SmallCategory C] {Q : C ⥤ Type} (U : Subfunctor Q)
  {F F' : Q.Elements ⥤ SSet.{0}}

open Classical in
/-- **Extension of homotopies.**  A map on a part of the elements that is homotopic to the
restriction of a map to an injectively fibrant diagram is itself such a restriction. -/
theorem exists_extension_of_homotopy (hF' : IsInjectivelyFibrant F') (γ₀ : F ⟶ F')
    {α : CategoryOfElements.map U.ι ⋙ F ⟶ CategoryOfElements.map U.ι ⋙ F'}
    (H : (CategoryOfElements.map U.ι ⋙ F) ⋙ tensorRight Δ[1] ⟶ CategoryOfElements.map U.ι ⋙ F')
    (h₀ : ∀ x, SSet.ι₀ ≫ H.app x = (Functor.whiskerLeft (CategoryOfElements.map U.ι) γ₀).app x)
    (h₁ : ∀ x, SSet.ι₁ ≫ H.app x = α.app x) :
    ∃ γ : F ⟶ F', Functor.whiskerLeft (CategoryOfElements.map U.ι) γ = α := by
  let A (x : Q.Elements) : Prop := x.2 ∈ U.obj x.1
  let part (x : Q.Elements) (hx : A x) : U.toFunctor.Elements := ⟨x.1, ⟨x.2, hx⟩⟩
  have hA {x y : Q.Elements} (f : x ⟶ y) (hx : A x) : A y := by
    change y.2 ∈ _
    rw [← f.2]
    exact U.map f.1 hx
  let T (x : Q.Elements) : (F.obj x).Subcomplex :=
    { obj := fun m => {c | A x}
      map := fun θ c hc => hc }
  have hT {x y : Q.Elements} (f : x ⟶ y) : T x ≤ (T y).preimage (F.map f) := fun m c hc => hA f hc
  have hend (x : Q.Elements) (hx : A x) {m} (t : (F.obj x).obj m) (e : (Δ[1] : SSet.{0}).obj m)
      (he : e ∈ (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex).obj m) :
      (H.app (part x hx)).app m (t, e) = (γ₀.app x).app m t := by
    have h (i : Fin (m.unop.len + 1)) : SSet.stdSimplex.asOrderHom e i = 0 := by
      rw [SSet.mem_horn_iff] at he
      by_contra hi
      refine he (Set.eq_univ_iff_forall.2 fun j => ?_)
      obtain rfl | hj := eq_or_ne j 0
      · exact Or.inr rfl
      · exact Or.inl ⟨i, (Fin.eq_one_of_ne_zero _ hi).trans (Fin.eq_one_of_ne_zero _ hj).symm⟩
    have h' : (t, e) = (SSet.ι₀ : F.obj x ⟶ F.obj x ⊗ Δ[1]).app m t := Prod.ext rfl
      (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))))
    exact (congrArg ((H.app (part x hx)).app m) h').trans
      (congrArg (fun u => u.app m t) (h₀ (part x hx)))
  obtain ⟨k, hk⟩ := exists_cylinder_extension hF' (T := F) hT (E := Λ[1, 0])
    (fun x => .of_anodyneExtensions
      (SSet.anodyneExtensions_unionProd_ι (T x) _ (SSet.anodyneExtensions.horn_ι 0)))
    (fun x m t e => if hx : A x then (H.app (part x hx)).app m (t, e) else (γ₀.app x).app m t)
    (fun x m m' θ t e he => by
      by_cases hx : A x
      · refine (dif_pos hx).trans (Eq.trans ?_ (congrArg _ (dif_pos hx).symm))
        exact NatTrans.naturality_apply (H.app (part x hx)) θ
          (show ((F ⋙ tensorRight Δ[1]).obj x).obj m from (t, e))
      · refine (dif_neg hx).trans (Eq.trans ?_ (congrArg _ (dif_neg hx).symm))
        exact NatTrans.naturality_apply (γ₀.app x) θ t)
    (fun {x y} f m t e he => by
      by_cases hx : A x
      · refine (dif_pos (hA f hx)).trans (Eq.trans ?_ (congrArg _ (dif_pos hx).symm))
        exact congrArg (fun u => u.app m (t, e)) (H.naturality
          (show part x hx ⟶ part y (hA f hx) from ⟨f.1, Subtype.ext f.2⟩))
      · refine Eq.trans ?_ (congrArg _ (dif_neg hx).symm)
        have h := congrArg (fun u => u.app m t) (γ₀.naturality f)
        by_cases hy : A y
        · exact (dif_pos hy).trans ((hend y hy _ e (he.resolve_right hx)).trans h)
        · exact (dif_neg hy).trans h)
  refine ⟨{ app x := SSet.ι₁ ≫ k.app x
            naturality x y f := ?_ }, ?_⟩
  · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t =>
      congrArg (fun u => u.app m (SSet.ι₁.app m t)) (k.naturality f)
  · refine NatTrans.ext <| funext fun x => Eq.trans ?_ (h₁ x)
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => ?_
    exact (hk _ m _ _ (Or.inr x.2.2)).trans (dif_pos x.2.2)

end Extend

variable {P Q : PictureCellᵒᵖ ⥤ Type} {X : SSet.{0}} {a : Q ⟶ P} {b : Q ⟶ pictureParam.op ⋙ X}
  (h : ∀ J, Function.Bijective fun q : Q.obj J => (a.app J q, b.app J q))
  {F : Q.Elements ⥤ SSet.{0}} {B N : P.Elements ⥤ SSet.{0}}

/-- The map to the sections that a map to the values gives. -/
def sectionsOver.lift (g : CategoryOfElements.map a ⋙ B ⟶ F) : B ⟶ (sectionsOver h).obj F :=
  descend.lift (Functor.whiskerRight (Functor.whiskerRight (ofSimplex.unit h)
    (CategoryOfElements.π (simplicesOver P X))) B ≫ Functor.whiskerLeft (ofSimplex h) g)

/-- Its values are the map. -/
theorem sectionsOver.lift_counit (g : CategoryOfElements.map a ⋙ B ⟶ F) :
    Functor.whiskerLeft (CategoryOfElements.map a) (lift h g) ≫
      (sectionsOver.counit h).app F = g := by
  refine NatTrans.ext <| funext fun q => SSet.hom_ext fun m =>
    ConcreteCategory.hom_ext _ _ fun s => ?_
  let q' : Q.Elements := (ofSimplex h).obj ((withSimplex a b).obj q)
  let v : q' ⟶ q := (ofSimplex.counit h).app q
  let w : (CategoryOfElements.map a).obj q ⟶ (CategoryOfElements.map a).obj q' :=
    (CategoryOfElements.π (simplicesOver P X)).map
      ((ofSimplex.unit h).app ((withSimplex a b).obj q))
  have e : (𝟙 _ ≫ w) ≫ (CategoryOfElements.map a).map v = 𝟙 _ :=
    Subtype.ext ((Category.comp_id _).trans (Category.comp_id _))
  have e' := (congrArg (· ≫ B.map ((CategoryOfElements.map a).map v))
    (B.map_comp (𝟙 _) w)).symm.trans ((B.map_comp _ _).symm.trans
      ((congrArg B.map e).trans (B.map_id _)))
  exact (congrArg (fun t => t.app m ((B.map w).app m ((B.map (𝟙 _)).app m s)))
    (g.naturality v)).symm.trans (congrArg (fun t => (g.app q).app m (t.app m s)) e')

include h in
/-- Maps of constant families over a contractible simplicial set are constant up to homotopy. -/
theorem exists_constant_map (hX : IsWeakEquivalence (toUnit X))
    (ha : ∀ J, Function.Surjective (a.app J)) (hN : IsInjectivelyFibrant N)
    (hc : IsLocallyConstant N) (δ : CategoryOfElements.map a ⋙ B ⟶ CategoryOfElements.map a ⋙ N) :
    ∃ ψ : B ⟶ N, SSet.π₀.mk (ofHom (Functor.whiskerLeft (CategoryOfElements.map a) ψ)) =
      SSet.π₀.mk (ofHom δ) := by
  have hI : IsInjectivelyFibrant (CategoryOfElements.map a ⋙ N) := isInjectivelyFibrant_elements hN
  have hI' := isInjectivelyFibrant_sectionsOver h hI
  let e := sectionsOver.lift h (𝟙 (CategoryOfElements.map a ⋙ N))
  have he (x : P.Elements) : IsWeakEquivalence (e.app x) := by
    obtain ⟨J, x⟩ := x
    obtain ⟨q, rfl⟩ := ha J x
    refine .of_comp_right (isWeakEquivalence_sectionsOver_counit h hI hX
      (fun e he _ _ f hf => hc e he ((CategoryOfElements.map a).map f) hf) ⟨J, q⟩) ?_
    exact (congrArg (fun t => IsWeakEquivalence (t.app (Q.elementsMk J q)))
      (sectionsOver.lift_counit h (𝟙 (CategoryOfElements.map a ⋙ N)))).mpr (isWeakEquivalence_id _)
  obtain ⟨c, hc⟩ := (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise (g := e)
    (fun x => (Bridge.isWeakEquivalence_iff _).2 (he x)) ((isInjectivelyFibrant_iff _).2 hN)
    ((isInjectivelyFibrant_iff _).2 hI') B).bijective_mapπ₀.2
      (SSet.π₀.mk (ofHom (sectionsOver.lift h δ)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨ψ, rfl⟩ := Canon.mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, Canon.mapSpace.postcomp_ofHom] at hc
  refine ⟨ψ, ?_⟩
  have key := Canon.mapSpace.π₀_mk_ofHom_comp_right (Canon.mapSpace.π₀_mk_ofHom_whiskerLeft
    (CategoryOfElements.map a) ((isInjectivelyFibrant_iff _).2 hI') hc)
      ((sectionsOver.counit h).app _)
  rw [sectionsOver.lift_counit] at key
  refine Eq.trans (congrArg (fun t => SSet.π₀.mk (ofHom t)) ?_) key
  rw [Functor.whiskerLeft_comp, Category.assoc]
  exact (Category.comp_id _).symm.trans (congrArg (Functor.whiskerLeft _ ψ ≫ ·)
    (sectionsOver.lift_counit h (𝟙 (CategoryOfElements.map a ⋙ N))).symm)

/-- The sections of a locally constant diagram are locally constant. -/
theorem isLocallyConstant_sectionsOver (hX : IsWeakEquivalence (toUnit X))
    (ha : ∀ J, Function.Surjective (a.app J)) (hF : IsInjectivelyFibrant F)
    (hc : IsLocallyConstant F) : IsLocallyConstant ((sectionsOver h).obj F) := by
  rintro J K e he x y ⟨_, hy⟩ rfl
  obtain ⟨q, rfl⟩ := ha _ x
  obtain rfl : a.app _ (Q.map (BoxCell.toPicture.map e).op q) = y :=
    (NatTrans.naturality_apply a _ q).trans hy
  let f : Q.elementsMk _ q ⟶ Q.elementsMk _ (Q.map (BoxCell.toPicture.map e).op q) := ⟨_, rfl⟩
  have hS := ((sectionsOver.counit h).app F).naturality f
  have hq := isWeakEquivalence_sectionsOver_counit h hF hX hc
  refine IsWeakEquivalence.of_comp_right (f := ((sectionsOver h).obj F).map _)
    (hq (Q.elementsMk _ (Q.map (BoxCell.toPicture.map e).op q))) ?_
  exact (congrArg IsWeakEquivalence hS).mpr
    ((hq _).comp (hc e he f rfl))

variable {U : Subfunctor Q} {X' : SSet.{0}} {b' : U.toFunctor ⟶ pictureParam.op ⋙ X'}
  (h' : ∀ J, Function.Bijective fun q : U.toFunctor.obj J => ((U.ι ≫ a).app J q, b'.app J q))

include h h' in
/-- **Extension of maps from one contractible simplicial set to another.** -/
theorem exists_extension_of_contractible (hX : IsWeakEquivalence (toUnit X))
    (hX' : IsWeakEquivalence (toUnit X')) (ha : ∀ J, Function.Surjective ((U.ι ≫ a).app J))
    {F' : Q.Elements ⥤ SSet.{0}} (hF : IsInjectivelyFibrant F) (hF' : IsInjectivelyFibrant F')
    (hc : IsLocallyConstant F) (hc' : IsLocallyConstant F')
    (α : CategoryOfElements.map U.ι ⋙ F ⟶ CategoryOfElements.map U.ι ⋙ F') :
    ∃ γ : F ⟶ F', Functor.whiskerLeft (CategoryOfElements.map U.ι) γ = α := by
  have ha' (J) : Function.Surjective (a.app J) := fun x => (ha J x).imp' _ fun _ h => h
  let r := CategoryOfElements.map U.ι
  let c := (sectionsOver.counit h).app F
  let c' := (sectionsOver.counit h).app F'
  have hw := isWeakEquivalence_sectionsOver_counit h hF hX hc
  have hw' := isWeakEquivalence_sectionsOver_counit h hF' hX hc'
  have hN := isInjectivelyFibrant_sectionsOver h hF'
  have hZ := (isInjectivelyFibrant_iff F').2 hF'
  have hZU := (isInjectivelyFibrant_iff (r ⋙ F')).2 (isInjectivelyFibrant_elements hF')
  obtain ⟨δ, hδ⟩ : ∃ δ : r ⋙ CategoryOfElements.map a ⋙ (sectionsOver h).obj F ⟶
      r ⋙ CategoryOfElements.map a ⋙ (sectionsOver h).obj F',
      SSet.π₀.mk (ofHom (δ ≫ Functor.whiskerLeft r c')) =
        SSet.π₀.mk (ofHom (Functor.whiskerLeft r c ≫ α)) := by
    obtain ⟨d, hd⟩ := (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (g := Functor.whiskerLeft r c') (fun x => (Bridge.isWeakEquivalence_iff _).2 (hw' _))
      ((isInjectivelyFibrant_iff _).2 (isInjectivelyFibrant_elements (α := U.ι)
        (isInjectivelyFibrant_elements (α := a) hN))) hZU
      (r ⋙ CategoryOfElements.map a ⋙ (sectionsOver h).obj F)).bijective_mapπ₀.2
        (SSet.π₀.mk (ofHom (Functor.whiskerLeft r c ≫ α)))
    obtain ⟨φ, rfl⟩ := d.mk_surjective
    obtain ⟨δ, rfl⟩ := Canon.mapSpace.ofHom_surjective φ
    rw [SSet.mapπ₀_mk, Canon.mapSpace.postcomp_ofHom] at hd
    exact ⟨δ, hd⟩
  obtain ⟨ψ, hψ⟩ := exists_constant_map h' (B := (sectionsOver h).obj F) hX' ha hN
    (isLocallyConstant_sectionsOver h hX ha' hF' hc') δ
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : F ⟶ F', SSet.π₀.mk (ofHom (c ≫ γ₀)) =
      SSet.π₀.mk (ofHom (Functor.whiskerLeft (CategoryOfElements.map a) ψ ≫ c')) := by
    obtain ⟨d, hd⟩ := (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise (f := c)
      (fun x => (Bridge.isWeakEquivalence_iff _).2 (hw _)) hZ).bijective_mapπ₀.2
        (SSet.π₀.mk (ofHom (Functor.whiskerLeft (CategoryOfElements.map a) ψ ≫ c')))
    obtain ⟨φ, rfl⟩ := d.mk_surjective
    obtain ⟨γ₀, rfl⟩ := Canon.mapSpace.ofHom_surjective φ
    rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hd
    exact ⟨γ₀, hd⟩
  have key : SSet.π₀.mk (ofHom (Functor.whiskerLeft r γ₀)) = SSet.π₀.mk (ofHom α) := by
    refine (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise (f := Functor.whiskerLeft r c)
      (fun x => (Bridge.isWeakEquivalence_iff _).2 (hw _)) hZU).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom]
    have h₁ := Canon.mapSpace.π₀_mk_ofHom_whiskerLeft r hZ hγ₀
    have h₂ := Canon.mapSpace.π₀_mk_ofHom_comp_right hψ (Functor.whiskerLeft r c')
    exact h₁.trans (h₂.trans hδ)
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hZU key
  exact exists_extension_of_homotopy U hF' γ₀ H h₀ h₁

end Supplements
