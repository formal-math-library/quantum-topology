import Canon.AlgebraicTopology.Quasicategory.Limit
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.Quasicategory.ShapeIso

/-!
# Products in nerves of categories

A sum of points is the nerve of a discrete category, and a product in a category gives a limit
cone over the discrete diagram in its nerve, with the same apex and projections.

## Main results

* `SSet.DiscreteNerve.sigmaPointIso`: a sum of points is the nerve of a discrete category.
* `SSet.DiscreteNerve.exists_limitCone_discreteDiagram`: products in a category are products in
  its nerve.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite
open HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic

namespace SSet

namespace DiscreteNerve

/-- The discrete simplicial set on a type is the nerve of its discrete category. -/
noncomputable def sigmaPointIso (ι : Type u) :
    ∐ (fun _ : ι => (Δ[0] : SSet.{u})) ≅ nerve (Discrete ι) where
  hom := Sigma.desc fun i => SSet.yonedaEquiv.symm (nerveEquiv.symm ⟨i⟩)
  inv :=
    { app := fun k => ↾fun s => (Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) (s.obj 0).as).app k
        (stdSimplex.const 0 0 k)
      naturality := fun k l f => by
        ext s
        have h : ((((nerve (Discrete ι)).map f) s).obj 0).as = (s.obj 0).as :=
          (Discrete.eq_of_hom (s.map' 0 _ (Nat.zero_le _) (Nat.lt_succ_iff.1 (f.unop.toOrderHom 0).isLt))).symm
        refine (congrArg (fun a => (Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) a).app l
          (stdSimplex.const 0 0 l)) h).trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply
          (Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) (s.obj 0).as) f (stdSimplex.const 0 0 k))
        exact congrArg _ (pt_eq _ _) }
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun i => SSet.yonedaEquiv.injective ?_
    let g : ι → ((Δ[0] : SSet.{u}) ⟶ nerve (Discrete ι)) :=
      fun i => SSet.yonedaEquiv.symm (nerveEquiv.symm (⟨i⟩ : Discrete ι))
    rw [Category.comp_id, ← Category.assoc,
      show Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i ≫ Sigma.desc g = g i from Sigma.ι_desc g i]
    exact congrArg ((Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i).app (op ⦋0⦌)) (pt_eq _ _)
  inv_hom_id := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
    let g : ι → ((Δ[0] : SSet.{u}) ⟶ nerve (Discrete ι)) :=
      fun i => SSet.yonedaEquiv.symm (nerveEquiv.symm (⟨i⟩ : Discrete ι))
    change (Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) (s.obj 0).as ≫ Sigma.desc g).app k
      (stdSimplex.const 0 0 k) = s
    rw [Sigma.ι_desc]
    refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
    exact Discrete.ext (Discrete.eq_of_hom (s.map' 0 i (Nat.zero_le _) (Nat.lt_succ_iff.1 i.isLt)))

/-- The leg of a cone in a nerve at a vertex, as the edge of a vertex of the arrows. -/
theorem edgeOfArrowVertex_evalAt_coneLegs {E : Type u} [SmallCategory E] {K : SSet.{u}}
    {p : K ⟶ nerve E} (d : (coneSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    edgeOfArrowVertex ((evalAt _ k).app _ (coneLegs d)) = (legEdgeAt d k).edge := by
  have h : SSet.yonedaEquiv.symm ((evalAt _ k).app _ (coneLegs d)) =
      lift (const k) (𝟙 Δ[0]) ≫ uncurry (SSet.yonedaEquiv.symm (coneLegs d)) := by
    rw [yonedaEquiv_symm_app_eq, uncurry_eq]
    rfl
  refine (congrArg (fun g => SSet.yonedaEquiv
    (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ uncurry g)) h).trans ?_
  refine (congrArg (fun g => SSet.yonedaEquiv
    (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ g))
      (uncurry_natural_left _ _)).trans ?_
  refine congrArg (fun x => (simplexLegs d).app (op ⦋1⦌) (HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.ι₁, (x, t₁))) ?_
  exact const_app_one k _

/-- A limit cone of a category gives a limit cone of its nerve with the same apex and legs. -/
theorem exists_vertex_of_cone {J E : Type u} [SmallCategory J] [SmallCategory E] {P : J ⥤ E}
    (s : Cone P) (hs : IsLimit s) :
    ∃ d : (coneSpace (nerveMap P)) _⦋0⦌, IsLimitCone d ∧
      coneApex d = nerveEquiv.symm s.pt ∧
        ∀ j : J, (legEdgeAt d (nerveEquiv.symm j)).edge = ComposableArrows.mk₁ (s.π.app j) := by
  let d := (coneSpace (nerveMap P)).δ 0 (cylEdge s (𝟙 s.pt))
  have ha : coneApex d = nerveEquiv.symm s.pt :=
    (apex_δ_cylEdge s (𝟙 s.pt) 0).trans (ComposableArrows.ext₀ rfl)
  have hl : ∀ j : J,
      (legEdgeAt d (nerveEquiv.symm j)).edge = ComposableArrows.mk₁ (s.π.app j) := by
    intro j
    refine (congrArg (fun G => G.app _ ((HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.ι₁, ((nerve J).σ 0 (nerveEquiv.symm j), t₁)) :
      ((Δ[1] : SSet.{u}) ⊗ (nerve J ⊗ Δ[0])) _⦋1⦌)) (legs_δ_cylEdge s (𝟙 s.pt) 0)).trans ?_
    change (cylMap s (𝟙 s.pt)).app _ (HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic.ι₁, ((nerve J).σ 0 (nerveEquiv.symm j),
      (SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ t₁)) = _
    rw [map_δ₀_t₁, cylMap_leg₁]
  refine ⟨d, isLimitCone_of_isLimit d (isLimit_of_arrow_eq hs ?_ fun j => ?_), ha, hl⟩
  · exact congrArg nerveEquiv ha
  · exact congrArg (fun G : ComposableArrows E 1 => Arrow.mk (G.map' 0 1))
      ((edge_eq_mk₁ (legEdgeAt d (nerveEquiv.symm j))).symm.trans (hl j))

/-- A vertex of a sum of points is one of the points. -/
theorem exists_eq_app_const {ι : Type u} (k : (∐ fun _ : ι => (Δ[0] : SSet.{u})) _⦋0⦌) :
    ∃ i, k = (Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i).app _
      (stdSimplex.const 0 0 _) :=
  by
  refine ⟨(((sigmaPointIso ι).hom.app _ k).obj 0).as, ?_⟩
  change k = ((sigmaPointIso ι).hom ≫ (sigmaPointIso ι).inv).app (op ⦋0⦌) k
  rw [Iso.hom_inv_id]
  rfl

/-- A product in a category gives a product in its nerve, with the same apex and projections. -/
theorem exists_limitCone_discreteDiagram {E : Type u} [SmallCategory E] {ι : Type u} {a : E}
    {b : ι → E} (π : ∀ i, a ⟶ b i) (h : IsLimit (Fan.mk a π)) :
    ∃ c : (coneSpace (discreteDiagram fun i => nerveEquiv.symm (b i))) _⦋0⦌,
      IsLimitCone c ∧ coneApex c = nerveEquiv.symm a ∧
        ∀ i, edgeOfArrowVertex (O := nerve E) ((evalAt _ ((Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i).app _
          (stdSimplex.obj₀Equiv.symm 0))).app _ (coneLegs c)) = ComposableArrows.mk₁ (π i) := by
  let P : Discrete ι ⥤ E := Discrete.functor b
  let e := sigmaPointIso ι
  let g : ι → ((Δ[0] : SSet.{u}) ⟶ nerve (Discrete ι)) :=
    fun i => SSet.yonedaEquiv.symm (nerveEquiv.symm (⟨i⟩ : Discrete ι))
  have hι : ∀ i, Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i ≫ e.hom = g i := Sigma.ι_desc g
  let x : ι → (nerve E) _⦋0⦌ := fun i => nerveEquiv.symm (b i)
  let G : ι → ((Δ[0] : SSet.{u}) ⟶ nerve E) := fun i => SSet.yonedaEquiv.symm (x i)
  have hx : e.hom ≫ nerveMap P = discreteDiagram x := by
    refine Sigma.hom_ext _ _ fun i => SSet.yonedaEquiv.injective ?_
    rw [← Category.assoc, hι]
    exact Eq.trans (ComposableArrows.ext₀ rfl)
      (congrArg SSet.yonedaEquiv (Sigma.ι_desc G i).symm)
  obtain ⟨d, hd, ha, hl⟩ := exists_vertex_of_cone _ h
  obtain ⟨c, hc⟩ : ∃ c : (coneSpace (e.hom ≫ nerveMap P)) _⦋0⦌,
      IsLimitCone c ∧ coneApex c = nerveEquiv.symm a ∧
        ∀ i, edgeOfArrowVertex (O := nerve E) ((evalAt _ ((Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i).app _
          (stdSimplex.obj₀Equiv.symm 0))).app _ (coneLegs c)) = ComposableArrows.mk₁ (π i) := by
    have h₁ := ShapeIso.isIso_pre_app e (SimplicialCategory.sHom Δ[1] (nerve E))
    have h₀ := ShapeIso.isIso_pre_app e (SimplicialCategory.sHom Δ[0] (nerve E))
    have : IsIso (ShapeIso.coneSpaceMap e.hom (nerveMap P)) := by
      unfold ShapeIso.coneSpaceMap
      apply pullback.map_isIso
    refine ⟨(ShapeIso.coneSpaceMap e.hom (nerveMap P)).app _ d,
      (isHomTerminal_iff_of_iso (asIso (ShapeIso.coneSpaceMap e.hom (nerveMap P))) d).2 hd,
      ?_, fun i => ?_⟩
    · exact (congrArg (fun φ : coneSpace (nerveMap P) ⟶ nerve E => φ.app _ d)
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).trans ha
    · have hlegs : coneLegs ((ShapeIso.coneSpaceMap e.hom (nerveMap P)).app _ d) =
          ((pre e.hom).app _).app _ (coneLegs d) :=
        congrArg (fun φ : coneSpace (nerveMap P) ⟶
          (ihom _).obj (SimplicialCategory.sHom Δ[1] (nerve E)) => φ.app (op ⦋0⦌) d)
          (pullback.lift_fst _ _ _)
      have hk : e.hom.app _ ((Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i).app _
          (stdSimplex.obj₀Equiv.symm 0)) = nerveEquiv.symm (⟨i⟩ : Discrete ι) :=
        (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete ι) =>
          φ.app _ (stdSimplex.obj₀Equiv.symm 0)) (hι i)).trans (ComposableArrows.ext₀ rfl)
      have hev : ∀ k, (evalAt (SimplicialCategory.sHom Δ[1] (nerve E)) k).app (op ⦋0⦌)
          (((pre e.hom).app _).app (op ⦋0⦌) (coneLegs d)) =
          (evalAt (SimplicialCategory.sHom Δ[1] (nerve E)) (e.hom.app _ k)).app (op ⦋0⦌)
            (coneLegs d) := fun k =>
        congrArg (fun φ : (ihom (nerve (Discrete ι))).obj
            (SimplicialCategory.sHom Δ[1] (nerve E)) ⟶ SimplicialCategory.sHom Δ[1] (nerve E) =>
          φ.app (op ⦋0⦌) (coneLegs d)) (pre_app_comp_evalAt e.hom _ k)
      refine (congrArg edgeOfArrowVertex ((congrArg _ hlegs).trans (hev _))).trans ?_
      rw [hk]
      exact (edgeOfArrowVertex_evalAt_coneLegs.{u} (E := E) (p := nerveMap.{u, u} P) d _).trans
        (hl _)
  generalize hq : e.hom ≫ nerveMap P = q at c
  cases hq.symm.trans hx
  exact ⟨c, hc⟩

end DiscreteNerve

end SSet
