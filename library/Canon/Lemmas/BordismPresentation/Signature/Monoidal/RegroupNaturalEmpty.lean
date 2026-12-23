/-
The removals of empty summands commute with all 2-morphisms.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.NaturalSquare
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.RegroupSquares
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumTransport
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Faces

/-!
# Naturality of the squares of empty summands

A square over companions commutes with 2-morphisms whose representatives are related by a piece
map which transports the weights, when their classes of bordisms correspond.  The identity of the
identity of the empty object has a representative without points, so the removals of an empty
summand commute with all 2-morphisms.

## Main results

* `GluingData.natural_of_piece`: the square of two related 2-morphisms.
* `GluingData.left_natural`, `GluingData.right_natural`.
-/

open scoped ContDiff
open Set Function CategoryTheory Bicategory
open scoped CategoryTheory.Prod
open Oriented.CobBicat (IsCellMap isCellMap_of_isOver squareDiffeo Related natural_of_related
  CoreDiffeo)

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- A representative over a mapping cylinder between surfaces without points, with bounding
surfaces and bounding 3-manifolds without points, has no points at all. -/
theorem isEmpty_of_isMappingCylinder {A B : Obj} {f g : CSig.Hom A B} (x : TwoHom f g)
    {ψ : f.bordism.carrier → g.bordism.carrier}
    (hψ : (Class.mk x.bordism).IsMappingCylinder ψ) [IsEmpty f.bordism.carrier]
    [IsEmpty A.bounding.carrier] [IsEmpty B.bounding.carrier] [IsEmpty f.bounding.carrier]
    [IsEmpty g.bounding.carrier] : IsEmpty x.bordism.carrier ∧ IsEmpty x.bounding.carrier := by
  obtain ⟨e, -⟩ := exists_homeomorph_of_isMappingCylinder x hψ
  have hb : IsEmpty x.bordism.carrier := ⟨fun w => isEmptyElim (e.symm w).2⟩
  refine ⟨hb, ⟨fun w => ?_⟩⟩
  obtain ⟨z, -⟩ := x.componentwise.1 w
  rcases IsClosedUpBordism.eq_cases x.isClosedUp z with ⟨p, -⟩ | ⟨p, -⟩ | ⟨p, -⟩ | ⟨p, -⟩ | ⟨p, -⟩
  all_goals first
    | exact isEmptyElim p
    | exact isEmptyElim (α := A.bounding.carrier) p.2
    | exact isEmptyElim (α := B.bounding.carrier) p.2

/-- An inverse of maps which transport the weights transports them. -/
theorem Transports.of_inverse {A B A' B' : Obj} {f g : CSig.Hom A B} {f' g' : CSig.Hom A' B'}
    {x : TwoHom f g} {z : TwoHom f' g'} {j : x.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} (h : Transports x z j i)
    {j' : z.bordism.carrier → x.bordism.carrier} {i' : z.bounding.carrier → x.bounding.carrier}
    (hi' : Continuous i') (hii : ∀ w, i' (i w) = w)
    (hjj' : ∀ w, j (j' w) = w) : Transports z x j' i' := by
  refine ⟨hi', fun p => ?_, fun U U₁ hU h₁ s => ?_⟩
  · have e := h.2.1 (j' p)
    rw [hjj'] at e
    exact ((congrArg i' e).trans (hii _)).symm
  · have hU₁ : IsClosed (U₁ : Set z.bounding.carrier) :=
      (show (U₁ : Set z.bounding.carrier) = i' ⁻¹' (U : Set x.bounding.carrier) from Set.ext h₁) ▸
        hU.preimage hi'
    exact (h.2.2 U₁ U hU₁ (fun w => by rw [h₁, hii]) s).symm

open scoped Manifold in
/-- The removal of a summand without points on the left is a piece map. -/
theorem IsPieceMap.emptySum {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}
    {S' T' : BordismB M' N'} (W₀ : TwoBordism S T) [IsEmpty W₀.carrier] [IsEmpty S.carrier]
    [IsEmpty T.carrier] (W : TwoBordism S' T') {μ : S.carrier ⊕ S'.carrier → S'.carrier}
    {ν : T.carrier ⊕ T'.carrier → T'.carrier} (hμ : ∀ s, μ (Sum.inr s) = s)
    (hν : ∀ t, ν (Sum.inr t) = t) :
    IsPieceMap (W₀.sum W) W μ ν (Sum.elim isEmptyElim id) where
  continuous := continuous_of_discreteTopology.sumElim continuous_id
  injective := by rintro (v | v) (w | w) h <;> first | exact isEmptyElim v | exact isEmptyElim w |
    exact congrArg Sum.inr h
  interior w _ := by
    let e := Diffeomorph.emptySum ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier W₀.carrier ∞
    rw [show (Sum.elim isEmptyElim id : W₀.carrier ⊕ W.carrier → W.carrier) = e from
      funext fun v => by rcases v with v | v; exacts [isEmptyElim v, rfl]]
    exact ⟨e.isLocalDiffeomorph w, Manifold.Orientation.preserves_emptySum _ _ w⟩
  source s := by rcases s with s | s; exacts [isEmptyElim s, (hμ s).symm ▸ mem_connectedComponent]
  target t := by rcases t with t | t; exacts [isEmptyElim t, (hν t).symm ▸ mem_connectedComponent]
  cover v := ⟨Sum.inr v, mem_connectedComponent⟩

open scoped Manifold in
/-- The removal of a summand without points on the right is a piece map. -/
theorem IsPieceMap.sumEmpty {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}
    {S' T' : BordismB M' N'} (W : TwoBordism S' T') (W₀ : TwoBordism S T) [IsEmpty W₀.carrier]
    [IsEmpty S.carrier] [IsEmpty T.carrier] {μ : S'.carrier ⊕ S.carrier → S'.carrier}
    {ν : T'.carrier ⊕ T.carrier → T'.carrier} (hμ : ∀ s, μ (Sum.inl s) = s)
    (hν : ∀ t, ν (Sum.inl t) = t) :
    IsPieceMap (W.sum W₀) W μ ν (Sum.elim id isEmptyElim) where
  continuous := continuous_id.sumElim continuous_of_discreteTopology
  injective := by rintro (v | v) (w | w) h <;> first | exact isEmptyElim v | exact isEmptyElim w |
    exact congrArg Sum.inl h
  interior w _ := by
    let e := Diffeomorph.sumEmpty ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier ∞ (M' := W₀.carrier)
    rw [show (Sum.elim id isEmptyElim : W.carrier ⊕ W₀.carrier → W.carrier) = e from
      funext fun v => by rcases v with v | v; exacts [rfl, isEmptyElim v]]
    exact ⟨e.isLocalDiffeomorph w, Manifold.Orientation.preserves_sumEmpty _ _ w⟩
  source s := by rcases s with s | s; exacts [(hμ s).symm ▸ mem_connectedComponent, isEmptyElim s]
  target t := by rcases t with t | t; exacts [(hν t).symm ▸ mem_connectedComponent, isEmptyElim t]
  cover v := ⟨Sum.inl v, mem_connectedComponent⟩

namespace GluingData

variable (G : GluingData) {hO : OperationLaws G.operations} {T : CompanionData G.operations}
  (hP : IsClosedCompanion G.operations T fun _ _ _ _ a => IsStructuralCell a)
  {a b a' b' : SigCat hO}

/-- The square of two maps over diffeomorphisms of objects commutes with 2-morphisms whose
representatives are related by a piece map over the two maps which transports the weights, when
their classes of bordisms correspond. -/
theorem natural_of_piece (hL : IsLocal) (hN : IsNeutral) {f f₂ : a ⟶ b} {g g₂ : a' ⟶ b'}
    (φ : TightMap a.as a'.as) (ψ : TightMap b.as b'.as) {p : CoreDiffeo (baseHom f) (baseHom g)}
    {q : CoreDiffeo (baseHom f₂) (baseHom g₂)}
    (hp : BordismB.IsOver (baseTight φ).1 (baseTight ψ).1 p)
    (hq : BordismB.IsOver (baseTight φ).1 (baseTight ψ).1 q)
    (hp' : IsFillable (A := a.as) (B := b.as) (A' := a'.as) (B' := b'.as) f g φ.bound ψ.bound p)
    (hq' : IsFillable (A := a.as) (B := b.as) (A' := a'.as) (B' := b'.as) f₂ g₂ φ.bound ψ.bound q)
    (h₁ : IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) φ ψ p)
    (h₂ : IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) φ ψ q)
    {x : TwoHom (A := a.as) (B := b.as) f f₂} {x' : TwoHom (A := a'.as) (B := b'.as) g g₂}
    {η : f ⟶ f₂} {θ : g ⟶ g₂} (hx : TwoClass.mk x = η) (hx' : TwoClass.mk x' = θ)
    {k : x.bordism.carrier → x'.bordism.carrier} {l : x.bounding.carrier → x'.bounding.carrier}
    (hk : Transports x x' k l) (hkp : IsPieceMap x.bordism x'.bordism p q k)
    (hrel : Related (baseTight φ) (baseTight ψ) p q (baseCell η) (baseCell θ)) :
    η ▷ companionHom T ψ ≫ (overCell hP h₂).hom =
      (overCell hP h₁).hom ≫ companionHom T φ ◁ θ := by
  have hext : ∀ {u : a ⟶ b} {v : a' ⟶ b'} {r : CoreDiffeo (baseHom u) (baseHom v)}
      (hr : IsCellMap (baseTight φ) (baseTight ψ) r),
      IsFillable (A := a.as) (B := b.as) (A' := a'.as) (B' := b'.as) u v φ.bound ψ.bound r →
      ExtendsOverBounding (f := (G.compData u (T.data ψ).toHom).toHom)
        (g := (G.compData (T.data φ).toHom v).toHom) (cellDiffeo hr) := fun hr h =>
    G.extendsOverBounding_cellDiffeo T φ ψ hr h
  have e : ∀ {u : a ⟶ b} {v : a' ⟶ b'} {r : CoreDiffeo (baseHom u) (baseHom v)}
      (h : IsOverMap T (fun _ _ _ _ a => IsStructuralCell a) φ ψ r),
      ((overCell hP h).hom : TwoClass _ _) =
        G.operations.cyl (G.compData u (T.data ψ).toHom).toHom
          (G.compData (T.data φ).toHom v).toHom (cellDiffeo h.choose) := fun h =>
    congrArg (G.operations.lift _ _) (cell_hom_eq_ofDiffeo h.choose)
  have hbase : baseCell (η ▷ companionHom T ψ ≫ (overCell hP h₂).hom) =
      baseCell ((overCell hP h₁).hom ≫ companionHom T φ ◁ θ) := by
    rw [baseCell_comp, baseCell_comp, baseCell_whiskerRight, baseCell_whiskerLeft,
      baseCell_overCell, baseCell_overCell]
    exact natural_of_related hp hq hrel
  subst hx hx'
  show G.operations.vcomp (G.operations.hcomp (TwoClass.mk x) (G.operations.idCell _)) _ =
    G.operations.vcomp _ (G.operations.hcomp (G.operations.idCell _) (TwoClass.mk x'))
  rw [e h₁, e h₂]
  refine G.natural_square hL hN (T.isProductOver_data φ) φ.bound.continuous φ.bound.surjective
    (T.isProductOver_data ψ) _ (hext _ hp') _ (hext _ hq') hk hkp
    (cellDiffeo_glueL_mem _) (cellDiffeo_glueL_mem _) ?_
  rw [← e h₁, ← e h₂]
  exact hbase

variable (hS : SumLaws G.operations) (hL : IsLocal) (hN : IsNeutral)

/-- The identity of the identity of the empty object has a representative without points. -/
theorem exists_rep_idCell_empty :
    ∃ x : TwoHom (G.idData Obj.empty).toHom (G.idData Obj.empty).toHom,
      TwoClass.mk x = G.operations.idCell (G.idData Obj.empty).toHom ∧
        x.bounding.HasZeroSignature ∧ IsEmpty x.bordism.carrier ∧
          IsEmpty x.bounding.carrier := by
  obtain ⟨x, hx, hx0, hc⟩ := G.exists_rep_idCell (G.idData Obj.empty).toHom
  have := isEmpty_bounding_of_isProductOver_empty (G.isProductOver_idData Obj.empty)
  have := TightMap.isEmpty_bounding_empty
  have : IsEmpty (G.idData Obj.empty).toHom.bordism.carrier := BordismB.isEmpty_cylinder_empty 1
  exact ⟨x, hx, hx0, isEmpty_of_isMappingCylinder x hc⟩

include hL hN

/-- **The removal of an empty summand on the left commutes with 2-morphisms.** -/
theorem left_natural {a a' : SigCat hO} {f f' : a ⟶ a'} (η : f ⟶ f') :
    (emptyLeft hP hS).map₂ η ▷
        companionHom (a := (emptyLeft hP hS).obj a') (b := a') T (TightMap.emptySum a'.as) ≫
        (overCell hP (G.isOverMap_left hP hS f')).hom =
      (overCell hP (G.isOverMap_left hP hS f)).hom ≫
        companionHom (a := (emptyLeft hP hS).obj a) (b := a) T (TightMap.emptySum a.as) ◁ η := by
  obtain ⟨x₀, hx₀, h0, hb, hw⟩ := G.exists_rep_idCell_empty
  obtain ⟨x, rfl⟩ := Quot.exists_rep η
  refine G.natural_of_piece hP hL hN (x := x₀.sum x) (x' := x) _ _ (isOver_emptySumBordism _)
    (isOver_emptySumBordism _) (isFillable_emptySum (G.isProductOver_idData _) f)
    (isFillable_emptySum (G.isProductOver_idData _) f') _ _ ?_ rfl
    (k := Sum.elim isEmptyElim id) (l := Sum.elim isEmptyElim id) ?_ ?_ ?_
  · exact (classSum_mk (hL.determine _ _) x₀ x).symm.trans
      (congrArg (classSum · (TwoClass.mk x)) hx₀)
  · exact (transports_inr x₀ x h0).of_inverse
      (continuous_of_discreteTopology.sumElim continuous_id) (fun _ => rfl)
      fun w => by rcases w with w | w; exacts [isEmptyElim w, rfl]
  · have : IsEmpty (G.idData Obj.empty).toHom.bordism.carrier :=
      BordismB.isEmpty_cylinder_empty 1
    exact IsPieceMap.emptySum x₀.bordism x.bordism (fun _ => rfl) fun _ => rfl
  · obtain ⟨e, he⟩ := TwoBordism.exists_isOver_emptySum x.bordism
    refine ⟨_, x.bordism, e, ?_, rfl, he⟩
    exact ((Class.sum_mk _ _).symm.trans (congrArg (Class.sum · (Class.mk x.bordism))
      (G.operations.bordismClass_idCell _).symm)).trans
        (bordismClass_classSum (G.operations.idCell _) (TwoClass.mk x)).symm

/-- **The removal of an empty summand on the right commutes with 2-morphisms.** -/
theorem right_natural {a a' : SigCat hO} {f f' : a ⟶ a'} (η : f ⟶ f') :
    (emptyRight hP hS).map₂ η ▷
        companionHom (a := (emptyRight hP hS).obj a') (b := a') T (TightMap.sumEmpty a'.as) ≫
        (overCell hP (G.isOverMap_right hP hS f')).hom =
      (overCell hP (G.isOverMap_right hP hS f)).hom ≫
        companionHom (a := (emptyRight hP hS).obj a) (b := a) T (TightMap.sumEmpty a.as) ◁ η := by
  obtain ⟨x₀, hx₀, h0, hb, hw⟩ := G.exists_rep_idCell_empty
  obtain ⟨x, rfl⟩ := Quot.exists_rep η
  refine G.natural_of_piece hP hL hN (x := x.sum x₀) (x' := x) _ _ (isOver_sumEmptyBordism _)
    (isOver_sumEmptyBordism _) (isFillable_sumEmpty (G.isProductOver_idData _) f)
    (isFillable_sumEmpty (G.isProductOver_idData _) f') _ _ ?_ rfl
    (k := Sum.elim id isEmptyElim) (l := Sum.elim id isEmptyElim) ?_ ?_ ?_
  · exact (classSum_mk (hL.determine _ _) x x₀).symm.trans
      (congrArg (classSum (TwoClass.mk x) ·) hx₀)
  · exact (transports_inl x x₀ h0).of_inverse
      (continuous_id.sumElim continuous_of_discreteTopology) (fun _ => rfl)
      fun w => by rcases w with w | w; exacts [rfl, isEmptyElim w]
  · have : IsEmpty (G.idData Obj.empty).toHom.bordism.carrier :=
      BordismB.isEmpty_cylinder_empty 1
    exact IsPieceMap.sumEmpty x.bordism x₀.bordism (fun _ => rfl) fun _ => rfl
  · obtain ⟨e, he⟩ := TwoBordism.exists_isOver_sumEmpty x.bordism
    refine ⟨_, x.bordism, e, ?_, rfl, he⟩
    exact ((Class.sum_mk _ _).symm.trans (congrArg (Class.sum (Class.mk x.bordism) ·)
      (G.operations.bordismClass_idCell _).symm)).trans
        (bordismClass_classSum (TwoClass.mk x) (G.operations.idCell _)).symm

end GluingData

end BordismPresentation.Signature

end
