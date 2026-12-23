import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Admissible
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ComponentMaps
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelPushouts
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelTransformation

/-!
# The levels of a smooth point have an admissible nerve of rings

A level diagram whose values are images of initial tuples has the algebras of components of the
levels of its point.  For a smooth point these are smooth along injections, and so their nerve is
admissible when the algebra of the point is of finite type.

## Main results

* `DerivedGeometry.SupportConditions.exists_edge_image`: the edges of the levels.
* `DerivedGeometry.SupportConditions.nonempty_pointLevels_iso`: the algebras of the levels.
* `DerivedGeometry.SupportConditions.smooth_componentAlgebras_map`: smoothness along injections.
* `DerivedGeometry.SupportConditions.exists_isAdmissible_componentAlgebras`: admissibility.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat (IsStronglyInitial altSlice)
open InfinityCat.NerveEdge
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (Index SmallIndex singleton onePoint IsLevelDiagram)
open FintypeCat (point vertex of)

noncomputable section

namespace DerivedGeometry.SupportConditions

section

variable {k : Type u} [CommRing k]

/-- Isomorphic functors glue along points together. -/
theorem GluesAlongPoints.of_iso {V V' : Index ⥤ CommAlgCat.{u} k} (e : V ≅ V')
    (hV : GluesAlongPoints V) : GluesAlongPoints V' :=
  fun a b i j w hcover hi hj hmeet => (hV a b i j w hcover hi hj hmeet).of_iso (e.app _) (e.app _)
    (e.app _) (e.app _) (e.hom.naturality a) (e.hom.naturality b) (e.hom.naturality i)
    (e.hom.naturality j)

/-- Isomorphic functors have smooth maps together. -/
theorem smooth_map_of_iso {J : Type*} [Category J] {V V' : J ⥤ CommAlgCat.{u} k} (e : V ≅ V')
    {S T : J} (φ : S ⟶ T) (h : (V.map φ).hom.toRingHom.Smooth) :
    (V'.map φ).hom.toRingHom.Smooth := by
  have key : V'.map φ = (e.app S).inv ≫ V.map φ ≫ (e.app T).hom :=
    ((e.app S).eq_inv_comp).2 (e.hom.naturality φ).symm
  rw [key]
  exact RingHom.Smooth.respectsIso.1 _ (CommAlgCat.algEquivOfIso (e.app T)).toRingEquiv
    (RingHom.Smooth.respectsIso.2 _ (CommAlgCat.algEquivOfIso (e.app S)).symm.toRingEquiv h)

/-- An edge over a smooth map of animated algebras sends a smooth map of algebras. -/
theorem _root_.DerivedGeometry.Prestack.Sends.smooth {W : Prestack k} {y z : W.points _⦋0⦌}
    {a : Edge y z} {P Q : CommAlgCat.{u} k} {f : P ⟶ Q} (hf : Prestack.Sends a f)
    (h : animatedAlgebras.IsSmooth (W.proj.app (op ⦋1⦌) a.edge)) : f.hom.toRingHom.Smooth := by
  have key : ∀ c : ComposableArrows (CommAlgCat.{u} k) 1, c = ComposableArrows.mk₁ f →
      (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom.Smooth →
        f.hom.toRingHom.Smooth := by
    rintro c rfl h
    exact h
  exact key _ hf h.2

end

variable {k : Type u} [Field k] {W : Prestack k} [Quasicategory W.points] {z : W.points _⦋0⦌}
  {L : nerve SmallIndex.{u} ⟶ W.points}
  (hL : IsLevelDiagram L)
  (htuple : ∀ T : SmallIndex.{u}, ∃ c : ((W.pointPowers z).obj
      (op (AsSmall.down.obj T).1)) _⦋0⦌, IsStronglyInitial c ∧
    ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ c =
      L.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
    ∀ θ : singleton ⟶ T, ∃ ω : Edge (identityPoint z)
        ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ c),
      (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge)

omit [Quasicategory W.points] in
include htuple in
/-- The initial tuples of the levels, on the nonempty finite sets. -/
theorem exists_tuples : ∃ c : ∀ T : Index, ((W.pointPowers z).obj (op T.1)) _⦋0⦌,
    (∀ T, IsStronglyInitial (c T)) ∧ ∀ T : SmallIndex.{u},
      ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ (c (AsSmall.down.obj T)) =
        L.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
      ∀ θ : singleton ⟶ T, ∃ ω : Edge (identityPoint z)
          ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _
            (c (AsSmall.down.obj T))),
        (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge := by
  choose c hc hcL hω using fun T : Index => htuple (AsSmall.up.obj T)
  exact ⟨c, hc, fun T => ⟨hcL (AsSmall.down.obj T), hω (AsSmall.down.obj T)⟩⟩

include hL in
/-- **The edges of the levels** are, up to homotopy, images of edges of initial tuples. -/
theorem exists_edge_image {S T : SmallIndex.{u}} (φ : S ⟶ T)
    {c : ∀ T : Index, ((W.pointPowers z).obj (op T.1)) _⦋0⦌} (hc : ∀ T, IsStronglyInitial (c T))
    (hcL : ∀ T : SmallIndex.{u},
      ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ (c (AsSmall.down.obj T)) =
        L.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
      ∀ θ : singleton ⟶ T, ∃ ω : Edge (identityPoint z)
          ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _
            (c (AsSmall.down.obj T))),
        (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge) :
    ∃ (l : Edge (c (AsSmall.down.obj S)) (((W.pointPowers z).map
        (AsSmall.down.map φ).hom.op).app _ (c (AsSmall.down.obj T))))
      (b : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm S)) (L.app (op ⦋0⦌) (nerveEquiv.symm T))),
      b.edge = ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ l.edge ∧
      homMk b.toTruncated = homMk ((nerve.edgeMk φ).map L).toTruncated := by
  let f := altSlice.forget (const z : Δ[0] ⟶ W.points)
  let ψ := (AsSmall.down.map φ).hom
  obtain ⟨l⟩ := (hc (AsSmall.down.obj S)).nonempty_edge
    (((W.pointPowers z).map ψ.op).app _ (c (AsSmall.down.obj T)))
  have hend : ((tuplePower.image f).app (op (AsSmall.down.obj S).1)).app _
      (((W.pointPowers z).map ψ.op).app _ (c (AsSmall.down.obj T))) =
        L.app (op ⦋0⦌) (nerveEquiv.symm T) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((tuplePower.image f).naturality ψ.op)
      (op ⦋0⦌)) _).trans (hcL T).1
  let b : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm S)) (L.app (op ⦋0⦌) (nerveEquiv.symm T)) :=
    (l.map ((tuplePower.image f).app (op (AsSmall.down.obj S).1))).ofEq (hcL S).1 hend
  refine ⟨l, b, rfl, hL.homMk_ext S _ b ((nerve.edgeMk φ).map L) fun θ => ?_⟩
  obtain ⟨ω, hω⟩ := (hcL S).2 θ
  obtain ⟨ω', hω'⟩ := (hcL T).2 (θ ≫ φ)
  let t := (AsSmall.down.map θ).hom PUnit.unit
  let m : Edge ((tuplePower.member f t).app _ (c (AsSmall.down.obj S)))
      ((tuplePower.member f ((AsSmall.down.map (θ ≫ φ)).hom PUnit.unit)).app _
        (c (AsSmall.down.obj T))) := (l.map (tuplePower.member f t)).ofEq rfl rfl
  obtain ⟨τ⟩ := (InfinityCat.HomInitial.isStronglyInitial_identity
    (X := W.points) z).nonempty_compStruct ω m ω'
  have hz : f.app (op ⦋0⦌) (identityPoint z) = L.app (op ⦋0⦌) onePoint :=
    (forgetEdge ω).src_eq.symm.trans
      ((congrArg (W.points.δ 1) hω).trans ((nerve.edgeMk θ).map L).src_eq)
  have hm : ((tuplePower.member f t ≫ f).app (op ⦋1⦌)) l.edge = b.edge := by
    rw [tuplePower.member_comp f t]
    rfl
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff θ φ (θ ≫ φ)).2 rfl
  refine Eq.trans ?_ ((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨σ.map L⟩).symm
  exact (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨(τ.map f).ofEq hω hm hω'⟩

include hL in
/-- **The algebras of components of the levels** are the levels of the point. -/
theorem nonempty_pointLevels_iso
    {c : ∀ T : Index, ((W.pointPowers z).obj (op T.1)) _⦋0⦌} (hc : ∀ T, IsStronglyInitial (c T))
    (hcL : ∀ T : SmallIndex.{u},
      ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ (c (AsSmall.down.obj T)) =
        L.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
      ∀ θ : singleton ⟶ T, ∃ ω : Edge (identityPoint z)
          ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _
            (c (AsSmall.down.obj T))),
        (forgetEdge ω).edge = ((nerve.edgeMk θ).map L).edge) :
    Nonempty (W.pointLevels hc ≅ AsSmall.up ⋙ componentAlgebras (L ≫ W.proj)) := by
  have hobj : ∀ T : Index, (W.pointLevels hc).obj T =
      (componentAlgebras (L ≫ W.proj)).obj (AsSmall.up.obj T) := fun T =>
    (congrArg (fun y => obj ((animatedAlgebras.piZero k).app _ (W.proj.app _ y)))
      (hcL (AsSmall.up.obj T)).1).trans (componentAlgebras_obj (L ≫ W.proj) (AsSmall.up.obj T)).symm
  refine ⟨NatIso.ofComponents (fun T => eqToIso (hobj T)) fun {S T} φ => ?_⟩
  obtain ⟨l, b, hb, hbL⟩ := exists_edge_image hL (AsSmall.up.map φ) hc hcL
  have hs : Prestack.Sends b ((componentAlgebras (L ≫ W.proj)).map (AsSmall.up.map φ)) :=
    (sends_componentAlgebras_map L (AsSmall.up.map φ)).of_homMk_eq hbL.symm
  rw [show (W.pointLevels hc).map φ =
    tuplePower.levelMap W.proj (animatedAlgebras.piZero k) φ l from
      tuplePower.levelFunctor_map_eq _ _ hc φ l]
  refine comp_eqToHom_of_mk₁_eq (hobj S) (hobj T) (Eq.trans ?_ hs)
  exact ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).trans
    (congrArg ((W.proj ≫ animatedAlgebras.piZero k).app (op ⦋1⦌)) hb.symm)

include hL htuple in
/-- **The algebras of the levels of a smooth point are smooth along injections.** -/
theorem smooth_componentAlgebras_map (hz : Prestack.IsSmoothPoint W z) {S T : SmallIndex.{u}}
    (φ : S ⟶ T) (hφ : Function.Injective (AsSmall.down.map φ).hom) :
    ((componentAlgebras (L ≫ W.proj)).map φ).hom.toRingHom.Smooth := by
  obtain ⟨c, hc, hcL⟩ := exists_tuples htuple
  obtain ⟨l, b, hb, hbL⟩ := exists_edge_image hL φ hc hcL
  have := (AsSmall.down.obj S).2
  have h := Prestack.isSmooth_image_of_injective hz (AsSmall.down.map φ).hom hφ (hc _) (hc _) l
  exact ((sends_componentAlgebras_map L φ).of_homMk_eq hbL.symm).smooth
    ((congrArg (fun E => animatedAlgebras.IsSmooth (W.proj.app (op ⦋1⦌) E)) hb).mpr h)

include hL htuple in
/-- **The algebras of the levels of a smooth point** are smooth. -/
theorem smooth_componentAlgebras_obj (hz : Prestack.IsSmoothPoint W z)
    (h₁ : Algebra.Smooth k ((componentAlgebras (L ≫ W.proj)).obj singleton)) (T : SmallIndex.{u}) :
    Algebra.Smooth k ((componentAlgebras (L ≫ W.proj)).obj T) := by
  obtain ⟨t⟩ := (AsSmall.down.obj T).2
  let θ : singleton ⟶ T :=
    AsSmall.up.map (ObjectProperty.homMk (FintypeCat.homMk fun _ : PUnit.{1} => t))
  have h := smooth_componentAlgebras_map hL htuple hz θ fun _ _ _ => rfl
  have h' := (RingHom.smooth_algebraMap.2 h₁).comp h
  exact RingHom.smooth_algebraMap.1
    ((congrArg RingHom.Smooth ((componentAlgebras (L ≫ W.proj)).map θ).hom.comp_algebraMap).mp h')

include hL htuple in
/-- **The nerve of the levels of a smooth point of finite type is admissible.** -/
theorem exists_isAdmissible_componentAlgebras [CharZero k] (hz : Prestack.IsSmoothPoint W z)
    (h₁ : Algebra.FiniteType k ((componentAlgebras (L ≫ W.proj)).obj singleton)) :
    ∃ e, IsAdmissible (levelNerve (AsSmall.up ⋙ componentAlgebras (L ≫ W.proj))) e := by
  let V := AsSmall.up ⋙ componentAlgebras (L ≫ W.proj)
  obtain ⟨c, hc, hcL⟩ := exists_tuples htuple
  obtain ⟨i⟩ := nonempty_pointLevels_iso hL hc hcL
  have hsm : ((levelNerve V).map (vertex (1 : of (Fin 2)))).hom.Smooth := by
    rw [show vertex (1 : of (Fin 2)) = tuplePower.secondVertex.hom from rfl, levelNerve_map]
    exact RingHom.Smooth.respectsIso.2 _
      (levelNerveIso V tuplePower.oneIndex).commRingCatIsoToRingEquiv
      (RingHom.Smooth.respectsIso.1 _
        (levelNerveIso V tuplePower.twoIndices).symm.commRingCatIsoToRingEquiv
        (smooth_map_of_iso i _ (Prestack.smooth_pointLevels hc hz)))
  have hf : (algebraMap k (levelObj V point)).FiniteType :=
    RingHom.finiteType_algebraMap.2
      (h₁.equiv (CommAlgCat.algEquivOfIso (levelObjIso V point ⟨PUnit.unit⟩)).symm)
  refine (isGroupoidNerve_levelNerve
    (GluesAlongPoints.of_iso i (Prestack.gluesAlongPoints_pointLevels hc))
    hsm.flat).exists_isAdmissible_of_smooth (algebraMap k (levelObj V point)) hf ?_ hsm
  ext r
  exact (levelNerve_map_algebraMap V (vertex (0 : of (Fin 2))) r).trans
    (levelNerve_map_algebraMap V (vertex (1 : of (Fin 2))) r).symm

end DerivedGeometry.SupportConditions
