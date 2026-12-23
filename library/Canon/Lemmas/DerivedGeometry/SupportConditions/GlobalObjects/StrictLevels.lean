import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.SquareLevelPoints

/-!
# The strict levels of a point over a discrete algebra

The levels of a point `z` over a discrete algebra `A` move to points over their algebras of
components and from there to points over the models of these.  At the one-point set the first
move is undone by an edge to `z` over an isomorphism of algebras, and these isomorphisms are
natural in `A`.

## Main definitions and results

* `DerivedGeometry.SupportConditions.StrictLevels`: the levels with their strict points.
* `DerivedGeometry.SupportConditions.exists_edge_of_transportsTo`: the edge back to `z`.
* `DerivedGeometry.SupportConditions.reflection_naturality`: naturality in the algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint IsLevelDiagram)
open DerivedGeometry.Prestack (Sends)

noncomputable section

namespace DerivedGeometry.DiscretePoint

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- The maps of the sides of a commutative square commute. -/
theorem hom_comp_eq_of_comm [Quasicategory P] {x y z t : DiscretePoint p} {a : Edge x.pt y.pt}
    {b : Edge y.pt t.pt} {c : Edge x.pt z.pt} {d : Edge z.pt t.pt}
    (h : homMk (V := (truncation 2).obj P) a.toTruncated ≫ homMk b.toTruncated =
      homMk c.toTruncated ≫ homMk d.toTruncated) :
    hom a ≫ hom b = hom c ≫ hom d := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj P) a.toTruncated ≫ homMk b.toTruncated)
  exact (hom_eq_of_comp_eq he.symm).trans (hom_eq_of_comp_eq (h.symm.trans he.symm)).symm

/-- The map of an edge depends only on its image. -/
theorem hom_eq_of_app_edge {x y : DiscretePoint p} (e : Edge x.pt y.pt)
    {a b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (ha : a = discreteVertex x.R)
    (hb : b = discreteVertex y.R) (e' : Edge a b) (h : p.app _ e.edge = e'.edge) :
    hom e = hom (p := 𝟙 _) (x := ⟨a, x.R, ha⟩) (y := ⟨b, y.R, hb⟩) e' := by
  obtain rfl : a = p.app _ x.pt := ha.trans x.over.symm
  obtain rfl : b = p.app _ y.pt := hb.trans y.over.symm
  obtain rfl : e' = e.map p := Edge.ext h.symm
  rfl

end DerivedGeometry.DiscretePoint

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

/-- The levels of a point `z` over the discrete algebra `A`, the points they give over their
algebras of components and over the models of these, and the edge back to `z`. -/
structure StrictLevels
    (Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (W : Prestack k) [Quasicategory W.points] (A : CommAlgCat.{u} k) (z : W.points _⦋0⦌) where
  /-- the levels -/
  L : nerve SmallIndex.{u} ⟶ W.points
  L_one : L.app (op ⦋0⦌) onePoint = z
  isLevel : IsLevelDiagram L
  tuple : ∀ T : SmallIndex.{u}, ∃ c : ((W.pointPowers z).obj
      (op (AsSmall.down.obj T).1)) _⦋0⦌, IsStronglyInitial c ∧
    ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ c =
      L.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
    ∀ θ : singleton ⟶ T, ∃ ω : Edge (identityPoint z)
        ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ c),
      (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge
  truncated : ∀ t, animatedAlgebras.IsTruncated 0 ((L ≫ W.proj).app _ t)
  /-- the points over the algebras of components -/
  pts : nerve SmallIndex.{u} ⟶ W.points
  pts_proj : pts ≫ W.proj = nerveMap (componentAlgebras (L ≫ W.proj) ⋙
    ULiftHom.up.{u, u + 1, u + 1}) ≫ discretePoints k
  /-- the algebra at the one-point set -/
  iso : (componentAlgebras (L ≫ W.proj)).obj singleton ≅ A
  /-- the edge back -/
  edge : Edge (pts.app (op ⦋0⦌) onePoint) z
  edge_over : W.proj.app _ edge.edge = (discreteEdge iso.hom).edge
  transport : ∃ (η : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ animatedAlgebras k)
    (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ W.points) (u₀ : ι₀ ≫ H = L) (u₁ : ι₁ ≫ H = pts),
    IsInvertibleTransformation η ∧ H ≫ W.proj = η ∧ TransportsTo W.proj η L pts ∧
      homMk ((component H u₀ u₁ onePoint).ofEq L_one rfl).toTruncated ≫ homMk edge.toTruncated =
        𝟙 _
  /-- the points over the models -/
  modelPts : nerve SmallIndex.{u} ⟶ W.points
  comparison : TransportsTo W.proj (nerveMap (componentAlgebras (L ≫ W.proj) ⋙
    ULiftHom.up.{u, u + 1, u + 1}) ▷ Δ[1] ≫ Φ') pts modelPts
  /-- the edge to the models at the one-point set -/
  modelEdge : Edge (pts.app (op ⦋0⦌) onePoint) (modelPts.app (op ⦋0⦌) onePoint)
  modelEdge_over : W.proj.app _ modelEdge.edge = SSet.yonedaEquiv
    (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp
      ((componentAlgebras (L ≫ W.proj)).obj singleton)))) (𝟙 Δ[1]) ≫ Φ')
  /-- the comparison has a lift with that component -/
  modelEdge_lift : ∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ W.points) (u₀ : ι₀ ≫ H = pts)
    (u₁ : ι₁ ≫ H = modelPts), H ≫ W.proj = nerveMap (componentAlgebras (L ≫ W.proj) ⋙
      ULiftHom.up.{u, u + 1, u + 1}) ▷ Δ[1] ≫ Φ' ∧ component H u₀ u₁ onePoint = modelEdge

variable {W : Prestack k}

omit [CharZero k] in
/-- A point over the algebras of components is over a discrete algebra at each object. -/
theorem proj_app_eq_discreteVertex {J : Type (u + 1)} [SmallCategory J]
    {F : J ⥤ CommAlgCat.{u} k} {x : nerve J ⟶ W.points}
    (hx : x ≫ W.proj = nerveMap (F ⋙ ULiftHom.up.{u, u + 1, u + 1}) ≫ discretePoints k) (j : J) :
    W.proj.app (op ⦋0⦌) (x.app _ (nerveEquiv.symm j)) = discreteVertex (F.obj j) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hx (op ⦋0⦌)) (nerveEquiv.symm j)).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
      (ComposableArrows.ext₀ (G := nerveEquiv.symm (F.obj j)) rfl))

variable (Φ : (discreteObjects k : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
  (hΦ₀ : ι₀ ≫ Φ = (discreteObjects k).ι)
  (hΦ₁ : ι₁ ≫ Φ = (discreteObjects k).ι ≫ animatedAlgebras.piZero k ≫
    animatedAlgebras.ofAlgebraFunctor k)

variable (k) in
/-- The discrete algebras among the animated algebras with discrete values. -/
abbrev discreteInclusion : nerve (CommAlgCat.{u} k) ⟶ (discreteObjects k : SSet.{u + 1}) :=
  liftDiscrete (animatedAlgebras.ofAlgebraFunctor k) fun z =>
    (congrArg (fun z => animatedAlgebras.IsTruncated 0
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) z)) (nerveEquiv.symm_apply_apply z)).mp
      (isTruncated_discreteVertex (nerveEquiv z))

omit [CharZero k] in
/-- A vertex with discrete value `A` is that of `A`. -/
theorem eq_discreteInclusion {a : (discreteObjects k : SSet.{u + 1}) _⦋0⦌}
    {A : CommAlgCat.{u} k} (h : (discreteObjects k).ι.app (op ⦋0⦌) a = discreteVertex A) :
    a = (discreteInclusion k).app (op ⦋0⦌) (nerveEquiv.symm A) :=
  Subtype.ext h

include hΦ₀ hΦ₁ in
omit [CharZero k] in
/-- **The reflection is natural**: a map of discrete algebras and the map of components of an
edge over it commute with the maps of the comparison. -/
theorem reflection_naturality {y y' : W.points _⦋0⦌} {A B R R' : CommAlgCat.{u} k}
    {φ : A ⟶ B} {σ : R ⟶ R'} (e : Edge y y')
    (he : W.proj.app (op ⦋1⦌) e.edge = (discreteEdge φ).edge) (hσ : Sends e σ)
    (hR : ((discreteObjects k).ι ≫ animatedAlgebras.piZero k ≫
      animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        ((discreteInclusion k).app (op ⦋0⦌) (nerveEquiv.symm A)) = discreteVertex R)
    (hR' : ((discreteObjects k).ι ≫ animatedAlgebras.piZero k ≫
      animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        ((discreteInclusion k).app (op ⦋0⦌) (nerveEquiv.symm B)) = discreteVertex R') :
    φ ≫ DiscretePoint.hom (p := 𝟙 _) (x := ⟨_, B, rfl⟩) (y := ⟨_, R', hR'⟩)
        (component Φ hΦ₀ hΦ₁ ((discreteInclusion k).app (op ⦋0⦌) (nerveEquiv.symm B))) =
      DiscretePoint.hom (p := 𝟙 _) (x := ⟨_, A, rfl⟩) (y := ⟨_, R, hR⟩)
        (component Φ hΦ₀ hΦ₁ ((discreteInclusion k).app (op ⦋0⦌) (nerveEquiv.symm A))) ≫ σ := by
  have := animatedAlgebras.quasicategory k
  let ê := (nerve.edgeMk φ).map (discreteInclusion k)
  refine (congrArg (· ≫ _) ?_).trans ((DiscretePoint.hom_comp_eq_of_comm (p := 𝟙 _)
    (x := ⟨_, A, rfl⟩) (y := ⟨_, B, rfl⟩) (z := ⟨_, R, hR⟩) (t := ⟨_, R', hR'⟩)
    (homMk_component_square Φ hΦ₀ hΦ₁ ê).symm).trans (congrArg (_ ≫ ·) ?_))
  · exact (DiscretePoint.hom_eq_of_edge (p := 𝟙 _) (x := ⟨_, A, rfl⟩) (y := ⟨_, B, rfl⟩)
      (e := ê.map (discreteObjects k).ι) rfl).symm
  · refine DiscretePoint.hom_eq_of_edge (p := 𝟙 _) (x := ⟨_, R, hR⟩) (y := ⟨_, R', hR'⟩) ?_
    refine congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) ?_
    exact (congrArg ((animatedAlgebras.piZero k).app (op ⦋1⦌)) he.symm).trans hσ

omit [CharZero k] in
/-- The component of a reindexed homotopy. -/
theorem yonedaEquiv_component_whiskerRight {K K' B : SSet.{u + 1}} (S : K ⟶ K')
    (Γ : K' ⊗ Δ[1] ⟶ B) (j : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ S ▷ Δ[1] ≫ Γ) =
      SSet.yonedaEquiv (lift (SSet.const (S.app _ j)) (𝟙 Δ[1]) ≫ Γ) := by
  rw [← Category.assoc, lift_whiskerRight, const_comp]

omit [CharZero k] in
/-- A reindexed invertible transformation is invertible. -/
theorem isInvertibleTransformation_whiskerRight {K K' B : SSet.{u + 1}} [Quasicategory B]
    (S : K ⟶ K') {Γ : K' ⊗ Δ[1] ⟶ B} (hΓ : IsInvertibleTransformation Γ) :
    IsInvertibleTransformation (S ▷ Δ[1] ≫ Γ) := fun j =>
  (isInvertibleEdge_iff_edge _).2 ((congrArg (fun e => B.IsInvertibleEdge e)
    (yonedaEquiv_component_whiskerRight S Γ j)).mpr
      ((isInvertibleEdge_iff_edge _).1 (hΓ (S.app _ j))))

include hΦ₀ hΦ₁ in
omit [CharZero k] in
/-- **The edge back to the point.** -/
theorem exists_edge_of_transportsTo [Quasicategory W.points]
    (hΦ : IsInvertibleTransformation Φ) {L x : nerve SmallIndex.{u} ⟶ W.points}
    {z : W.points _⦋0⦌} (hL : L.app _ onePoint = z) {A : CommAlgCat.{u} k}
    (hz : W.proj.app _ z = discreteVertex A)
    (htr : ∀ t, animatedAlgebras.IsTruncated 0 ((L ≫ W.proj).app _ t))
    (hx : x ≫ W.proj = nerveMap (componentAlgebras (L ≫ W.proj) ⋙
      ULiftHom.up.{u, u + 1, u + 1}) ≫ discretePoints k)
    (ht : TransportsTo W.proj (liftDiscrete (L ≫ W.proj) htr ▷ Δ[1] ≫ Φ) L x) :
    ∃ (iso : (componentAlgebras (L ≫ W.proj)).obj singleton ≅ A)
      (e : Edge (x.app _ onePoint) z)
      (hR : ((discreteObjects k).ι ≫ animatedAlgebras.piZero k ≫
        animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          ((discreteInclusion k).app (op ⦋0⦌) (nerveEquiv.symm A)) =
          discreteVertex ((componentAlgebras (L ≫ W.proj)).obj singleton)),
      W.proj.app _ e.edge = (discreteEdge iso.hom).edge ∧
      iso.inv = DiscretePoint.hom (p := 𝟙 _) (x := ⟨_, A, rfl⟩) (y := ⟨_, _, hR⟩)
        (component Φ hΦ₀ hΦ₁ ((discreteInclusion k).app (op ⦋0⦌) (nerveEquiv.symm A))) ∧
      ∃ (η : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ animatedAlgebras k)
        (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ W.points) (u₀ : ι₀ ≫ H = L) (u₁ : ι₁ ≫ H = x),
        IsInvertibleTransformation η ∧ H ≫ W.proj = η ∧ TransportsTo W.proj η L x ∧
          homMk ((component H u₀ u₁ onePoint).ofEq hL rfl).toTruncated ≫ homMk e.toTruncated =
            𝟙 _ := by
  have := animatedAlgebras.quasicategory k
  let a := (liftDiscrete (L ≫ W.proj) htr).app (op ⦋0⦌) onePoint
  let c := (discreteInclusion k).app (op ⦋0⦌) (nerveEquiv.symm A)
  have haA : a = c := eq_discreteInclusion ((congrArg (W.proj.app (op ⦋0⦌)) hL).trans hz)
  obtain ⟨H, u₀, u₁, hH⟩ := ht.exists_lift W.property
  have hη := isInvertibleTransformation_whiskerRight (liftDiscrete (L ≫ W.proj) htr) hΦ
  let m : Edge z (x.app _ onePoint) := (component H u₀ u₁ onePoint).ofEq hL rfl
  have hm : W.proj.app (op ⦋1⦌) m.edge = (component Φ hΦ₀ hΦ₁ c).edge := by
    refine ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hH)))).trans ?_
    exact (yonedaEquiv_component_whiskerRight _ _ _).trans
      (congrArg (fun a => SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ Φ)) haA)
  let Z : DiscretePoint W.proj := ⟨z, A, hz⟩
  let X₁ : DiscretePoint W.proj :=
    ⟨x.app _ onePoint, _, proj_app_eq_discreteVertex hx singleton⟩
  have hc₀ : (discreteObjects k).ι.app (op ⦋0⦌) c = discreteVertex A := rfl
  have hR : ((discreteObjects k).ι ≫ animatedAlgebras.piZero k ≫
      animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c = discreteVertex X₁.R :=
    ((component Φ hΦ₀ hΦ₁ c).tgt_eq.symm.trans ((congrArg ((animatedAlgebras k).δ 0) hm.symm).trans
      ((δ_naturality_apply W.proj 0 m.edge).symm.trans (congrArg (W.proj.app _) m.tgt_eq)))).trans
      X₁.over
  have hhom := DiscretePoint.hom_eq_of_app_edge (x := Z) (y := X₁) m hc₀ hR
    (component Φ hΦ₀ hΦ₁ c) hm
  have hinv : IsInvertibleEdge m := by
    refine (isInvertibleEdge_iff_edge _).2 (leftFibrations.isInvertibleEdge_of_map W.property ?_)
    exact (congrArg (fun e => (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge e) hm).mpr
      ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (hΦ c))
  obtain ⟨I⟩ := hinv.nonempty_invStruct
  obtain ⟨e, he, hec⟩ := DiscretePoint.exists_edge_over_homMk (x := X₁) (y := Z) W.property I.inv
  refine ⟨⟨DiscretePoint.hom (x := X₁) (y := Z) I.inv, DiscretePoint.hom (x := Z) (y := X₁) m,
    (DiscretePoint.hom_comp (x := X₁) (y := Z) (z := X₁) I.invHomId).trans
      (DiscretePoint.hom_id X₁),
    (DiscretePoint.hom_comp (x := Z) (y := X₁) (z := Z) I.homInvId).trans
      (DiscretePoint.hom_id Z)⟩, e, hR, he, hhom, _, H, u₀, u₁, hη, hH, ht, ?_⟩
  exact (congrArg (_ ≫ ·) hec).trans (((TwoCells.nonempty_compStruct_iff _ _ _).1
    ⟨I.homInvId⟩).trans (SSet.Truncated.HomotopyCategory.homMk_id _))

end DerivedGeometry.SupportConditions
