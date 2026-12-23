/-
The level nerve of a smooth point is an admissible groupoid.
-/
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.IdentityPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelNerve
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.AdmissibleOfFiniteType
import Mathlib.RingTheory.Smooth.Flat

/-!
# The level nerve of a smooth point

The fibre powers of the affine of a smooth point of a prestack over nonempty finite sets are
corepresented, and the algebras of components of the corepresenting algebras form the nerve of
a smooth affine groupoid; it is admissible if the point is of finite type over a field of
characteristic zero.

## Main results

* `DerivedGeometry.Prestack.exists_isStronglyInitial_tuple`: the levels are affine.
* `DerivedGeometry.Prestack.isGroupoidNerve_pointLevels`,
  `DerivedGeometry.Prestack.exists_isAdmissible_pointLevels`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat (IsStronglyInitial altSlice squareEdge squareComp)
open InfinityCat.NerveEdge
open FintypeCat (point vertex of)

noncomputable section

namespace InfinityCat

variable {X : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C] (G : X ⟶ nerve C)

/-- A map to the nerve of a category sends the edges between strongly initial vertices to
isomorphisms. -/
theorem IsStronglyInitial.isIso_hom_map {x y : X _⦋0⦌} (hx : IsStronglyInitial x)
    (hy : IsStronglyInitial y) (e : Edge x y) : IsIso (hom (e.map G)) := by
  obtain ⟨e'⟩ := hy.nonempty_edge x
  refine ⟨hom (e'.map G), ?_, ?_⟩
  · rw [hx.hom_map_comp G e e' (Edge.id x), Edge.map_id, NerveEdge.hom_id]
  · rw [hy.hom_map_comp G e' e (Edge.id y), Edge.map_id, NerveEdge.hom_id]

end InfinityCat

namespace DerivedGeometry

namespace tuplePower

variable {U Y : SSet.{u}} (f : U ⟶ Y)

/-- A pair of members over two indices. -/
theorem isPullback_two {S : FintypeCat.{0}} {s s' : S} (h : s ≠ s')
    (hS : ∀ a, a = s ∨ a = s') : IsPullback (member f s) (member f s') f f := by
  classical
  let s₁ : others s := ⟨s', h.symm⟩
  have : Subsingleton (others s) := ⟨fun a b => Subtype.ext <| by
    rw [(hS a.1).resolve_left a.2, (hS b.1).resolve_left b.2]⟩
  have := isIso_member (f := f) s₁
  refine (isPullback_member f s).of_iso (Iso.refl _) (Iso.refl _) (asIso (member f s₁))
    (Iso.refl _) (by simp) ?_ (by simp) ?_
  · rfl
  · simpa using (member_comp f s₁).symm

end tuplePower

section Level

variable {k : Type u} [CommRing k]

/-- A smooth map of algebras followed and preceded by isomorphisms is smooth. -/
theorem smooth_comp_isIso {A A' B B' : CommAlgCat.{u} k} (e : A ⟶ A') (g : A' ⟶ B') (e' : B' ⟶ B)
    [IsIso e] [IsIso e'] (hg : g.hom.toRingHom.Smooth) :
    (e ≫ g ≫ e').hom.toRingHom.Smooth := by
  have := RingHom.Smooth.respectsIso.1 _ ((forget₂ (CommAlgCat.{u} k) CommRingCat).mapIso
    (asIso e')).commRingCatIsoToRingEquiv hg
  exact RingHom.Smooth.respectsIso.2 _ ((forget₂ (CommAlgCat.{u} k) CommRingCat).mapIso
    (asIso e)).commRingCatIsoToRingEquiv this

namespace tuplePower

/-- The two indices. -/
abbrev twoIndices : Index := ⟨of (Fin 2), ⟨(0 : Fin 2)⟩⟩

/-- The single index. -/
abbrev oneIndex : Index := ⟨point, ⟨PUnit.unit⟩⟩

/-- The vertex at the second of two indices. -/
abbrev secondVertex : oneIndex ⟶ twoIndices := ObjectProperty.homMk (vertex (1 : of (Fin 2)))

section

variable {C : Type (u + 1)} [Category.{u} C] {A U Y : SSet.{u + 1}} {f : U ⟶ Y} (q : Y ⟶ A)
  (F : A ⟶ nerve C) {c : ∀ S : Index, ((tuplePower f).obj (op S.1)) _⦋0⦌}
  (hc : ∀ S, IsStronglyInitial (c S))

include hc in
/-- The member of the initial tuple at one index is initial. -/
theorem isStronglyInitial_member_point :
    IsStronglyInitial ((member f (S := point) PUnit.unit).app _ (c oneIndex)) := by
  have : Subsingleton point := ⟨fun _ _ => rfl⟩
  have := isIso_member (f := f) (S := point) PUnit.unit
  exact (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
    (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _)
      (c oneIndex)).2 (hc _)

/-- The values read on one member. -/
theorem exists_levelFunctor_map_member {S T : Index} (φ : S ⟶ T)
    (l : Edge (c S) (((tuplePower f).map φ.hom.op).app _ (c T))) (s : S.1) :
    ∃ (e₁ : _ = _) (e₂ : _ = _), (levelFunctor q F hc).map φ =
      eqToHom e₁ ≫ hom ((l.map (member f s)).map ((f ≫ q) ≫ F)) ≫ eqToHom e₂ :=
  ⟨_, _, (levelFunctor_map_eq q F hc φ l).trans (hom_congr _ _
    (congrArg (fun g => F.app _ (q.app _ (g.app _ (c S)))) (member_comp f s).symm)
    (congrArg (fun g => F.app _ (q.app _ (g.app _ (((tuplePower f).map φ.hom.op).app _ (c T)))))
      (member_comp f s).symm)
    (congrArg (fun g => F.app _ (q.app _ (g.app _ l.edge))) (member_comp f s).symm))⟩

include hc in
/-- The value at one index is the value at an initial member. -/
theorem nonempty_iso_levelFunctor_point {u₀ : U _⦋0⦌} (hu₀ : IsStronglyInitial u₀) :
    Nonempty ((levelFunctor q F hc).obj oneIndex ≅ obj (F.app _ (q.app _ (f.app _ u₀)))) := by
  have hu := isStronglyInitial_member_point hc
  obtain ⟨e⟩ := hu.nonempty_edge u₀
  have he : IsIso (hom (e.map ((f ≫ q) ≫ F))) := hu.isIso_hom_map ((f ≫ q) ≫ F) hu₀ e
  exact ⟨eqToIso (congrArg (fun g : (tuplePower f).obj (op point) ⟶ Y => obj (F.app _ (q.app _ (g.app _ (c oneIndex)))))
    (member_comp f (S := point) PUnit.unit).symm) ≪≫ @asIso _ _ _ _ (hom (e.map ((f ≫ q) ≫ F))) he⟩

end

section

variable {A U Y : SSet.{u + 1}} {f : U ⟶ Y} (q : Y ⟶ A) (F : A ⟶ nerve (CommAlgCat.{u} k))
  {c : ∀ S : Index, ((tuplePower f).obj (op S.1)) _⦋0⦌} (hc : ∀ S, IsStronglyInitial (c S))

/-- The value at the second vertex is smooth if an initial member has a smooth map to the second
member of an initial pair. -/
theorem smooth_levelFunctor_secondVertex {u₀ : U _⦋0⦌} (hu₀ : IsStronglyInitial u₀)
    {t : ((tuplePower f).obj (op (of (Fin 2)))) _⦋0⦌} (ht : IsStronglyInitial t)
    (a : Edge u₀ ((member f (S := of (Fin 2)) (1 : Fin 2)).app _ t))
    (ha : (hom (a.map ((f ≫ q) ≫ F))).hom.toRingHom.Smooth) :
    ((levelFunctor q F hc).map secondVertex).hom.toRingHom.Smooth := by
  let G := (f ≫ q) ≫ F
  let m := member f (S := point) PUnit.unit
  have hu := isStronglyInitial_member_point hc
  obtain ⟨l⟩ := (hc oneIndex).nonempty_edge
    (((tuplePower f).map secondVertex.hom.op).app _ (c twoIndices))
  obtain ⟨b⟩ := (hc twoIndices).nonempty_edge t
  obtain ⟨k'⟩ := hu.nonempty_edge u₀
  obtain ⟨n⟩ := hu.nonempty_edge ((member f (S := of (Fin 2)) (1 : Fin 2)).app _ t)
  let b' := b.map (member f (S := of (Fin 2)) (1 : Fin 2))
  have hb : IsIso (hom (b'.map G)) :=
    (hc twoIndices).isIso_hom_map (member f (S := of (Fin 2)) (1 : Fin 2) ≫ G) ht b
  have := hu.isIso_hom_map G hu₀ k'
  have key : hom ((l.map m).map G) =
      hom (k'.map G) ≫ hom (a.map G) ≫ inv (hom (b'.map G)) := by
    refine ((IsIso.eq_comp_inv (hom (b'.map G))).2 ?_).trans (Category.assoc _ _ _)
    exact (hu.hom_map_comp G (l.map m) b' n).trans (hu.hom_map_comp G k' a n).symm
  obtain ⟨e₁, e₂, hl⟩ := exists_levelFunctor_map_member q F hc secondVertex l PUnit.unit
  rw [hl, key]
  exact @smooth_comp_isIso _ _ _ _ _ _ _ _ _ inferInstance inferInstance
    (@smooth_comp_isIso _ _ _ _ _ _ _ _ _ (hu.isIso_hom_map G hu₀ k') (@IsIso.inv_isIso _ _ _ _ _ hb) ha)

end

end tuplePower

end Level

namespace Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k) {y₀ : Y.points _⦋0⦌}

/-- The fibre powers of the affine of `y₀`. -/
abbrev pointPowers (y₀ : Y.points _⦋0⦌) : FintypeCat.{0}ᵒᵖ ⥤ SSet.{u + 1} :=
  tuplePower (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))

/-- **The levels of a smooth point are affine.** -/
theorem exists_isStronglyInitial_tuple (hy : IsSmoothPoint Y y₀)
    (S : tuplePower.Index) : ∃ c : ((Y.pointPowers y₀).obj (op S.1)) _⦋0⦌, IsStronglyInitial c := by
  have := Y.quasicategory_points
  have := S.2
  refine tuplePower.exists_isStronglyInitial (InfinityCat.altSlice.leftFibrations_forget _)
    (InfinityCat.HomInitial.isStronglyInitial_identity y₀) (fun y => ?_) S.1
  obtain ⟨w, hw, -⟩ := hy.exists_initial y
  exact ⟨_, (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
    (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (isPullback_fibreProduct _ _).isoPullback.hom) w).2 hw⟩

/-- The algebras of components of the levels. -/
abbrev pointLevels {c : ∀ S : tuplePower.Index, ((Y.pointPowers y₀).obj (op S.1)) _⦋0⦌}
    (hc : ∀ S, IsStronglyInitial (c S)) : tuplePower.Index ⥤ CommAlgCat.{u} k :=
  tuplePower.levelFunctor Y.proj (animatedAlgebras.piZero k) hc

open tuplePower (oneIndex twoIndices secondVertex)

variable {Y} {c : ∀ S : tuplePower.Index, ((Y.pointPowers y₀).obj (op S.1)) _⦋0⦌}
  (hc : ∀ S, IsStronglyInitial (c S))

/-- Gluing along a point gives pushouts of the algebras of components of the levels. -/
theorem gluesAlongPoints_pointLevels :
    SupportConditions.GluesAlongPoints (Y.pointLevels hc) := by
  intro R S S' T _ a b i j w hcover hi hj hmeet
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  have := Y.quasicategory_points
  exact tuplePower.isPushout_levelFunctor Y.proj (animatedAlgebras.piZero k) hc adj
    (InfinityCat.altSlice.leftFibrations_forget _) Y.property a b i j w hcover hi hj hmeet

/-- An edge from the identity to a point with smooth map has smooth components. -/
theorem smooth_hom_of_edge (Y : Prestack k) {y₀ : Y.points _⦋0⦌}
    {z z' : (altSlice (const y₀ : Δ[0] ⟶ Y.points)) _⦋0⦌} (a : Edge (identityPoint y₀) z)
    (hz : z = z') (h : (animatedAlgebras.piZeroMap
      (Y.proj.app _ (slicePointEdge z').edge)).Smooth) :
    (hom (a.map ((altSlice.forget (const y₀ : Δ[0] ⟶ Y.points) ≫ Y.proj) ≫
      animatedAlgebras.piZero k))).hom.toRingHom.Smooth := by
  subst hz
  have hP : (hom ((slicePointEdge z).map (Y.proj ≫ animatedAlgebras.piZero k))).hom.toRingHom.Smooth
      := smooth_comp_isIso (eqToHom _) _ (eqToHom _) h
  rw [slicePointEdge_hom (Y.proj ≫ animatedAlgebras.piZero k) a] at hP
  have := smooth_comp_isIso
    (eqToHom (congrArg (fun z => obj ((Y.proj ≫ animatedAlgebras.piZero k).app _ z))
      (SSet.yonedaEquiv_const y₀))) _ (𝟙 _) hP
  rw [Category.comp_id, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at this
  exact this

/-- The second projection of two copies of a smooth point is smooth on components. -/
theorem smooth_pointLevels (hy : IsSmoothPoint Y y₀) :
    ((Y.pointLevels hc).map secondVertex).hom.toRingHom.Smooth := by
  have := Y.quasicategory_points
  let f := altSlice.forget (const y₀ : Δ[0] ⟶ Y.points)
  have sq : IsPullback (tuplePower.member f (S := of (Fin 2)) (0 : Fin 2))
      (tuplePower.member f (S := of (Fin 2)) (1 : Fin 2)) f f :=
    tuplePower.isPullback_two f (Fin.zero_ne_one : (0 : Fin 2) ≠ 1) fun (a : Fin 2) => by
      fin_cases a <;> simp
  obtain ⟨w, hw, hsm⟩ := hy.exists_initial y₀
  let ι := (isPullback_fibreProduct f f).isoIsPullback _ _ sq
  let t : ((tuplePower f).obj (op (of (Fin 2)))) _⦋0⦌ := ι.hom.app _ w
  have ht : IsStronglyInitial t := (InfinityCat.isStronglyInitial_app_iff_of_trivialFibration
    (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u + 1}).rlp ι.hom) w).2 hw
  obtain ⟨a⟩ := (InfinityCat.HomInitial.isStronglyInitial_identity y₀).nonempty_edge
    ((tuplePower.member f (S := of (Fin 2)) (1 : Fin 2)).app _ t)
  refine tuplePower.smooth_levelFunctor_secondVertex Y.proj (animatedAlgebras.piZero k) hc
    (InfinityCat.HomInitial.isStronglyInitial_identity y₀) ht a ?_
  exact smooth_hom_of_edge Y a (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((isPullback_fibreProduct f f).isoIsPullback_hom_snd _ _ sq) _) w) hsm.2

/-- The second vertex is smooth in the level nerve. -/
theorem smooth_levelNerve (hy : IsSmoothPoint Y y₀) :
    ((SupportConditions.levelNerve (Y.pointLevels hc)).map
      (vertex (1 : of (Fin 2)))).hom.Smooth := by
  rw [show vertex (1 : of (Fin 2)) = secondVertex.hom from rfl, SupportConditions.levelNerve_map]
  exact RingHom.Smooth.respectsIso.2 _
    (SupportConditions.levelNerveIso (Y.pointLevels hc) oneIndex).commRingCatIsoToRingEquiv
    (RingHom.Smooth.respectsIso.1 _
      (SupportConditions.levelNerveIso (Y.pointLevels hc) twoIndices).symm.commRingCatIsoToRingEquiv
      (smooth_pointLevels hc hy))

/-- **The level nerve of a smooth point is the nerve of an affine groupoid.** -/
theorem isGroupoidNerve_pointLevels (hy : IsSmoothPoint Y y₀) :
    SupportConditions.IsGroupoidNerve (SupportConditions.levelNerve (Y.pointLevels hc)) :=
  SupportConditions.isGroupoidNerve_levelNerve (gluesAlongPoints_pointLevels hc)
    (smooth_levelNerve hc hy).flat

end Prestack

namespace Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {y₀ : Y.points _⦋0⦌}
  {c : ∀ S : tuplePower.Index, ((Y.pointPowers y₀).obj (op S.1)) _⦋0⦌}
  (hc : ∀ S, IsStronglyInitial (c S))

/-- **The level nerve of a smooth point of finite type is admissible.** -/
theorem exists_isAdmissible_pointLevels (hy : IsSmoothPoint Y y₀)
    (hfin : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) Y.proj y₀)) :
    ∃ d, SupportConditions.IsAdmissible
      (SupportConditions.levelNerve (Y.pointLevels hc)) d := by
  let V := Y.pointLevels hc
  have := Y.quasicategory_points
  obtain ⟨e⟩ := tuplePower.nonempty_iso_levelFunctor_point Y.proj (animatedAlgebras.piZero k) hc
    (InfinityCat.HomInitial.isStronglyInitial_identity y₀)
  let i : SupportConditions.levelObj V point ≅
      pointRing (animatedAlgebras.piZero k) Y.proj y₀ :=
    SupportConditions.levelObjIso V point ⟨PUnit.unit⟩ ≪≫ e ≪≫
      eqToIso (congrArg (fun y => obj ((animatedAlgebras.piZero k).app _ (Y.proj.app _ y)))
        (SSet.yonedaEquiv_const y₀))
  have hf : (algebraMap k (SupportConditions.levelObj V point)).FiniteType :=
    RingHom.finiteType_algebraMap.2 (hfin.equiv (CommAlgCat.algEquivOfIso i).symm)
  refine (isGroupoidNerve_pointLevels hc hy).exists_isAdmissible_of_smooth
    (algebraMap k (SupportConditions.levelObj V point)) hf ?_ (smooth_levelNerve hc hy)
  ext r
  exact (SupportConditions.levelNerve_map_algebraMap V (vertex (0 : of (Fin 2))) r).trans
    (SupportConditions.levelNerve_map_algebraMap V (vertex (1 : of (Fin 2))) r).symm

end Prestack

end DerivedGeometry
