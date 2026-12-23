/-
2-morphisms of the fully dualizable part seen among those of the ambient space.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.FusionFieldTheory.Proofs.Extension.ComponentHoms
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ScalarExistence
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.FrameChange

/-!
# 2-morphisms of the fully dualizable part

A 2-morphism of the ambient space in the component of one of the fully dualizable part is, with
its ends, one of the part, and the 3-morphisms between two 2-morphisms of the part are those of
the part.  A 2-morphism out of the identity of a unit that is absorbed by the scalar `0` is zero
in the part.

## Main results

* `HigherFusion.FusEmbedding.exists_twoHom_lift`: lifts with their ends.
* `HigherFusion.FusEmbedding.full_twoHomMap`, `HigherFusion.FusEmbedding.faithful_twoHomMap`.
* `HigherFusion.FusEmbedding.exists_isZeroCell`: null cells at a unit are zero in the part.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open HigherCat.Bridge (π₀_mk_app_eq)
open FusionFieldTheory (isComponentInclusion_homSpaceMapOfEq mem_range_homSpaceMapOfEq)
open CobordismLow.DimensionTwo.DualPart (injective_mapπ₀_of_componentInclusion)

noncomputable section

namespace HigherFusion

/-- The selection of the two ends of an arrow. -/
abbrev arrowVertex (r : Fin 2) : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0) :=
  fun i => Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) (fun j => j.elim0) i

/-- The ends of the arrow under a point of a space of arrows are its two objects, up to paths. -/
theorem π₀_mk_map_arrowVertex (Z : NUpleSimplicialSpace.{0} 1) (p : Fin 2 → Z.Obj)
    (s : (Z.homSpace (p 0) (p 1)).Obj) (r : Fin 2) :
    SSet.π₀.mk ((Z.map (arrowVertex r).op).app (op ⦋0⦌)
        (objMap (homSpaceArrow Z (p 0) (p 1)) s)) = SSet.π₀.mk (p r) := by
  let v : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun i => Fin.cases (𝟙 ⦋0⦌) (fun j => j.elim0) i
  let d : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0) :=
    (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ r, 𝟙 (zeroIndex 0)) :
      ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0))
  have hv : v ≫ d = arrowVertex r := funext fun i => by
    fin_cases i
    exact Category.id_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)
  have hback : (Z.map v.op).app (op ⦋0⦌)
      ((Z.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) (p r)) = p r := by
    refine (congrArg (fun t => t.app (op ⦋0⦌) (p r))
      (Z.map_comp (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op v.op)).symm.trans ?_
    rw [← op_comp, hom_zeroIndex_ext (v ≫ toZero _) (𝟙 _), op_id, Z.map_id]
    rfl
  rw [← hv, op_comp, Z.map_comp]
  refine Eq.trans (π₀_mk_app_eq (Z.map v.op) ?_) (congrArg SSet.π₀.mk hback)
  obtain rfl | rfl : r = 0 ∨ r = 1 := Fin.exists_fin_two.1 ⟨r, rfl⟩
  · exact π₀_mk_source_homSpaceFst Z _ _ (zeroIndex 0) s
  · exact π₀_mk_target_homSpaceFst Z _ _ (zeroIndex 0) s

/-- Along a componentwise inclusion the ends of an arrow between images are images. -/
theorem mem_range_map_arrowVertex {W Z : NUpleSimplicialSpace.{0} 1} (χ : W ⟶ Z)
    (hχ : ∀ K, CobordismLow.DualLink.IsComponentInclusion (χ.app K))
    (hZ : IsCompleteNFoldSegal Z) (p q : W.Obj)
    (s : (Z.homSpace (objMap χ p) (objMap χ q)).Obj) (r : Fin 2) :
    (Z.map (arrowVertex r).op).app (op ⦋0⦌)
        (objMap (homSpaceArrow Z (objMap χ p) (objMap χ q)) s) ∈
      Set.range ((χ.app (op (zeroIndex 1))).app (op ⦋0⦌)) := by
  have : SSet.KanComplex (Z.obj (op (zeroIndex 1))) := hZ.2.1 _
  refine ((hχ _).mem_range_of_π₀_eq (π₀_mk_map_arrowVertex Z ![objMap χ p, objMap χ q] s r)).2 ?_
  match r with
  | 0 => exact ⟨p, rfl⟩
  | 1 => exact ⟨q, rfl⟩

/-- A 3-morphism between images whose cell is an image is an image. -/
theorem mem_range_homSpaceMap_twoHomMap {X Y : NUpleSimplicialSpace.{0} 3} (F : X ⟶ Y)
    (hF : ∀ K, CobordismLow.DualLink.IsComponentInclusion (F.app K))
    {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap F x = x') (hy : objMap F y = y')
    {f g : (oneHom X x y).Obj} {f' g' : (oneHom Y x' y').Obj}
    (hf : objMap (homSpaceMapOfEq F hx hy) f = f') (hg : objMap (homSpaceMapOfEq F hx hy) g = g')
    (p q : (twoHom X f g).Obj)
    (s : ((twoHom Y f' g').homSpace (objMap (twoHomMap F hx hy hf hg) p)
      (objMap (twoHomMap F hx hy hf hg) q)).Obj)
    (h : (Y.homSpaceFst x' y' _).app (op ⦋0⦌)
      (((oneHom Y x' y').homSpaceFst f' g' ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌)
        (objMap (homSpaceArrow (n := 0) (twoHom Y f' g') (objMap (twoHomMap F hx hy hf hg) p)
          (objMap (twoHomMap F hx hy hf hg) q)) s)) ∈ Set.range ((F.app _).app (op ⦋0⦌))) :
    ∃ s₀, objMap (homSpaceMap (twoHomMap F hx hy hf hg) p q) s₀ = s := by
  have hψ := isComponentInclusion_homSpaceMapOfEq hF hx hy
  obtain ⟨s₀, hs₀⟩ := mem_range_homSpaceMapOfEq (isComponentInclusion_homSpaceMapOfEq hψ hf hg)
    (x := p) (y := q) rfl rfl (op (zeroIndex 0)) s (mem_range_homSpaceMapOfEq hψ hf hg _ _
      (mem_range_homSpaceMapOfEq hF hx hy _ _ h))
  exact ⟨s₀, (congrArg (fun G => objMap G s₀) (homSpaceMapOfEq_rfl _ p q).symm).trans hs₀⟩

/-- An end of a 3-morphism over an arrow of a space of 2-morphisms that is there an image is an
image. -/
theorem mem_range_map_topFace {X Y : NUpleSimplicialSpace.{0} 3} (F : X ⟶ Y)
    {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap F x = x') (hy : objMap F y = y')
    {f g : (oneHom X x y).Obj} {f' g' : (oneHom Y x' y').Obj}
    (hf : objMap (homSpaceMapOfEq F hx hy) f = f') (hg : objMap (homSpaceMapOfEq F hx hy) g = g')
    (r : Fin 2) (e : ((twoHom Y f' g').obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌)
    (he : ((twoHom Y f' g').map (arrowVertex r).op).app (op ⦋0⦌) e ∈
      Set.range (((twoHomMap F hx hy hf hg).app (op (zeroIndex 1))).app (op ⦋0⦌))) :
    (Y.map (DualizablePart.topFace r).op).app (op ⦋0⦌)
        ((Y.homSpaceFst x' y' _).app (op ⦋0⦌)
          (((oneHom Y x' y').homSpaceFst f' g' _).app (op ⦋0⦌) e)) ∈
      Set.range ((F.app _).app (op ⦋0⦌)) := by
  obtain ⟨w, hw⟩ := he
  refine ⟨(X.homSpaceFst x y _).app (op ⦋0⦌)
      (((oneHom X x y).homSpaceFst f g (zeroIndex 1)).app (op ⦋0⦌) w),
    (homSpaceArrow_app_homSpaceMapOfEq F hx hy (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
      (((oneHom X x y).homSpaceFst f g (zeroIndex 1)).app (op ⦋0⦌) w)).symm.trans ?_⟩
  rw [← homSpaceFst_map, ← homSpaceFst_map, ← hw]
  exact congrArg ((Y.homSpaceFst x' y' _).app (op ⦋0⦌))
    (homSpaceArrow_app_homSpaceMapOfEq (homSpaceMapOfEq F hx hy) hf hg (op (zeroIndex 1)) w).symm

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A 2-morphism in the component of one of the part is one of the part between ends in it. -/
theorem exists_twoHom_lift {x y : (C.obj (1 : ℕ)).Obj} {f g : (oneHom (C.obj (1 : ℕ)) x y).Obj}
    (θ : (twoHom (C.obj (1 : ℕ)) f g).Obj) (u : (((E.part.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hu : SSet.π₀.mk (objMap (doubleArrowMap (C.obj (1 : ℕ)) f g) θ) =
      SSet.π₀.mk (objMap ((curryMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))).app (op ⦋1⦌))
        u)) :
    ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (ha : objMap (E.partι.app (1 : ℕ)) a = x)
      (hb : objMap (E.partι.app (1 : ℕ)) b = y) (f₀ g₀ : (oneHom (E.part.obj (1 : ℕ)) a b).Obj)
      (hf : objMap (homSpaceMapOfEq (E.partι.app (1 : ℕ)) ha hb) f₀ = f)
      (hg : objMap (homSpaceMapOfEq (E.partι.app (1 : ℕ)) ha hb) g₀ = g)
      (θ₀ : (twoHom (E.part.obj (1 : ℕ)) f₀ g₀).Obj),
      objMap (twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg) θ₀ = θ ∧
        SSet.π₀.mk (objMap (doubleArrowMap (E.part.obj (1 : ℕ)) f₀ g₀) θ₀) = SSet.π₀.mk u := by
  have hι := isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ)
  let K₁ := (consFunctor 1).obj (⦋1⦌, zeroIndex 1)
  let t : ((oneHom (C.obj (1 : ℕ)) x y).curry _⦋1⦌).Obj :=
    objMap (homSpaceArrow (oneHom (C.obj (1 : ℕ)) x y) f g) θ
  have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, K₁)))) :=
    (E.isPart.1.2 _).2.1 _
  have hu' : ((C.obj (1 : ℕ)).homSpaceFst x y K₁).app (op ⦋0⦌) t ∈ Set.range
      (((E.partι.app (1 : ℕ)).app (op ((consFunctor 2).obj (⦋1⦌, K₁)))).app (op ⦋0⦌)) :=
    ((hι _).mem_range_of_π₀_eq hu).2 ⟨u, rfl⟩
  obtain ⟨⟨a, ha : objMap (E.partι.app (1 : ℕ)) a = x⟩,
    ⟨b, hb : objMap (E.partι.app (1 : ℕ)) b = y⟩⟩ := mem_range_ends hι x y _ _ hu'
  let ψ := homSpaceMapOfEq (E.partι.app (1 : ℕ)) ha hb
  have hψ := isComponentInclusion_homSpaceMapOfEq hι ha hb
  have hθ := mem_range_homSpaceMapOfEq hι ha hb _ _ hu'
  obtain ⟨⟨f₀, hf : objMap ψ f₀ = f⟩, ⟨g₀, hg : objMap ψ g₀ = g⟩⟩ :=
    mem_range_ends hψ f g (zeroIndex 1) θ hθ
  obtain ⟨θ₀, hθ₀⟩ := mem_range_homSpaceMapOfEq hψ hf hg (op (zeroIndex 1)) θ hθ
  refine ⟨a, b, ha, hb, f₀, g₀, hf, hg, θ₀, hθ₀,
    injective_mapπ₀_of_componentInclusion (hι (op ((consFunctor 2).obj (⦋1⦌, K₁)))) ?_⟩
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans (Eq.trans ?_ hu) (SSet.mapπ₀_mk _ _).symm)
  refine congrArg SSet.π₀.mk ((homSpaceArrow_app_homSpaceMapOfEq (E.partι.app (1 : ℕ)) ha hb
    (op K₁) (objMap (homSpaceArrow _ f₀ g₀) θ₀)).symm.trans ?_)
  exact congrArg (((homSpaceArrow (C.obj (1 : ℕ)) x y).app _).app (op ⦋0⦌))
    ((homSpaceArrow_app_homSpaceMapOfEq ψ hf hg (op (zeroIndex 1)) θ₀).symm.trans
      (congrArg (objMap (homSpaceArrow (oneHom (C.obj (1 : ℕ)) x y) f g)) hθ₀))

section Frame

variable {a b : (E.part.obj (1 : ℕ)).Obj} {x y : (C.obj (1 : ℕ)).Obj}
  {ha : objMap (E.partι.app (1 : ℕ)) a = x} {hb : objMap (E.partι.app (1 : ℕ)) b = y}
  {f₀ g₀ : (oneHom (E.part.obj (1 : ℕ)) a b).Obj} {f g : (oneHom (C.obj (1 : ℕ)) x y).Obj}
  (hf : objMap (homSpaceMapOfEq (E.partι.app (1 : ℕ)) ha hb) f₀ = f)
  (hg : objMap (homSpaceMapOfEq (E.partι.app (1 : ℕ)) ha hb) g₀ = g)

/-- The 2-morphisms of the part include componentwise. -/
theorem isComponentInclusion_twoHomMap (K) : CobordismLow.DualLink.IsComponentInclusion
    ((twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg).app K) :=
  isComponentInclusion_homSpaceMapOfEq (isComponentInclusion_homSpaceMapOfEq
    (isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ)) ha hb) hf hg K

/-- Distinct 3-morphisms of the part stay distinct. -/
theorem faithful_twoHomMap :
    (hoCat.map (twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg)).Faithful := by
  have hD : IsCompleteNFoldSegal (twoHom (E.part.obj (1 : ℕ)) f₀ g₀) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (E.part_complete.2 _) a b) f₀ g₀
  have hX : IsCompleteNFoldSegal (twoHom (C.obj (1 : ℕ)) f g) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (E.isPart.1.2 _) x y) f g
  refine ⟨fun {p q s t} h => ?_⟩
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  obtain ⟨s, rfl⟩ := FusionFieldTheory.exists_homMk_eq hD s
  obtain ⟨t, rfl⟩ := FusionFieldTheory.exists_homMk_eq hD t
  let χ := twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg
  have h' := (FusionFieldTheory.homMk_eq_iff hX).1
    (((hoCat.map_map_homMk χ s).symm.trans h).trans (hoCat.map_map_homMk χ t))
  refine (FusionFieldTheory.homMk_eq_iff hD).2 ?_
  have hs := isCompleteNFoldSegal_homSpace hX
    (objMap (twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg) p)
    (objMap (twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg) q)
  have := hs.2.1 (zeroIndex 0)
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hD p q) _ _).2
    (injective_mapπ₀_of_componentInclusion
      (isComponentInclusion_homSpaceMapOfEq (E.isComponentInclusion_twoHomMap hf hg)
        (x := p) (y := q) rfl rfl _) ?_)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact (congrArg (fun F => SSet.π₀.mk (objMap F s) = SSet.π₀.mk (objMap F t))
    (homSpaceMapOfEq_rfl χ p q)).mpr ((isEquivalentObj_iff_of_isCompleteNFoldSegal hs _ _).1 h')

/-- The 3-morphisms between 2-morphisms of the part are those of the part. -/
theorem full_twoHomMap :
    (hoCat.map (twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg)).Full := by
  have hX : IsCompleteNFoldSegal (twoHom (C.obj (1 : ℕ)) f g) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (E.isPart.1.2 _) x y) f g
  let χ := twoHomMap (E.partι.app (1 : ℕ)) ha hb hf hg
  let Z := twoHom (C.obj (1 : ℕ)) f g
  have hι := isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ)
  refine ⟨fun {p q} s => ?_⟩
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  obtain ⟨s, rfl⟩ := FusionFieldTheory.exists_homMk_eq hX (x := objMap χ p) (y := objMap χ q) s
  let L := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)
  let e : (Z.obj (op L)) _⦋0⦌ := objMap (homSpaceArrow Z (objMap χ p) (objMap χ q)) s
  let z : ((C.obj (1 : ℕ)).obj (op DualizablePart.topIndex)) _⦋0⦌ :=
    ((C.obj (1 : ℕ)).homSpaceFst x y _).app (op ⦋0⦌)
      (((oneHom (C.obj (1 : ℕ)) x y).homSpaceFst f g L).app (op ⦋0⦌) e)
  have hz : ∀ r : Fin 2, ((C.obj (1 : ℕ)).map (DualizablePart.topFace r).op).app (op ⦋0⦌) z ∈
      Set.range (((E.partι.app (1 : ℕ)).app _).app (op ⦋0⦌)) := by
    intro r
    exact mem_range_map_topFace (E.partι.app (1 : ℕ)) ha hb hf hg r e
      (mem_range_map_arrowVertex χ (E.isComponentInclusion_twoHomMap hf hg) hX p q s r)
  obtain ⟨s₀, hs₀⟩ := mem_range_homSpaceMap_twoHomMap (E.partι.app (1 : ℕ)) hι ha hb hf hg p q s
    (mem_range_of_isFullyDualizablePart E.isPart z hz)
  exact ⟨hoCat.homMk s₀, (hoCat.map_map_homMk χ s₀).trans (congrArg hoCat.homMk hs₀)⟩

end Frame

/-- A 2-morphism in the component of one of the part, out of the identity of a unit of the part
and null for the scalar `0`, is zero in the part. -/
theorem exists_isZeroCell {a : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a)
    {c : hoCat (closedTwoZero (E.part.obj (0 : ℕ)))}
    {φ : (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c ⟶
      (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c}
    (hφ : E.IsUnitScalar 0 φ)
    {g : (oneHom (C.obj (1 : ℕ)) (objMap (E.partι.app (1 : ℕ)) a)
      (objMap (E.partι.app (1 : ℕ)) a)).Obj}
    (θ : (twoHom (C.obj (1 : ℕ))
      ((C.obj (1 : ℕ)).idHom (objMap (E.partι.app (1 : ℕ)) a)) g).Obj)
    (H : IsNullCell ((hoCat.map (closedTwoMap (E.partι.app (0 : ℕ)) (E.partι.app (1 : ℕ))
      (E.partι.naturality _))).map φ) (hoCat.mk θ))
    (u : (((E.part.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hu : SSet.π₀.mk (objMap (doubleArrowMap (C.obj (1 : ℕ)) _ g) θ) =
      SSet.π₀.mk (objMap ((curryMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))).app (op ⦋1⦌))
        u)) :
    ∃ (a' b' : (E.part.obj (1 : ℕ)).Obj) (f₀ g₀ : (oneHom (E.part.obj (1 : ℕ)) a' b').Obj)
      (θ₀ : (twoHom (E.part.obj (1 : ℕ)) f₀ g₀).Obj),
      SSet.π₀.mk (objMap (doubleArrowMap (E.part.obj (1 : ℕ)) f₀ g₀) θ₀) = SSet.π₀.mk u ∧
        IsZeroCell θ₀ := by
  have hι := isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ)
  obtain ⟨a', b', ha', hb', f₀, g₀, hf, hg, θ₀, hθ₀, hu₀⟩ := E.exists_twoHom_lift θ u hu
  obtain rfl : a' = a := (hι _).injective _ ha'
  obtain rfl : b' = a' := (hι _).injective _ hb'
  obtain rfl : f₀ = (E.part.obj (1 : ℕ)).idHom b' :=
    (isComponentInclusion_homSpaceMapOfEq hι ha' hb' _).injective _
      (hf.trans (objMap_homSpaceMapOfEq_idHom _ ha').symm)
  have := E.faithful_twoHomMap hf hg
  let T := hoCat.map (twoHomMap (E.partι.app (1 : ℕ)) ha' hb' hf hg)
  obtain ⟨η, hη⟩ := exists_isUnitMultiple E.part_complete φ (𝟙 (hoCat.mk θ₀))
    ((hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).mapIso
      (nonempty_iso_closedTwoZero (E.part_complete.2 (0 : ℕ)).1
        E.part_complete.1.isWeakEquivalence_toUnit_obj_zero _ c).some)
  have hH : IsUnitMultiple ((hoCat.map (closedTwoMap (E.partι.app (0 : ℕ)) (E.partι.app (1 : ℕ))
      (E.partι.naturality _))).map φ) (𝟙 (T.obj (hoCat.mk θ₀))) (𝟙 _) := by
    rw [show T.obj (hoCat.mk θ₀) = hoCat.mk θ from congrArg hoCat.mk hθ₀]
    exact H
  have hη' := hη.twoHomMap E.partι ha' hb' hf hg
  rw [CategoryTheory.Functor.map_id] at hη'
  obtain rfl : η = 𝟙 _ := T.map_injective
    ((hη'.unique E.isPart.1 hH).trans (T.map_id _).symm)
  exact ⟨_, _, _, g₀, θ₀, hu₀, IsNullCell.isZero E ha hφ hη⟩

end FusEmbedding

end HigherFusion

end
