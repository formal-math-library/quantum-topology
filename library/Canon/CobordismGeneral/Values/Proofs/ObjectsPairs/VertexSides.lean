import Canon.CobordismGeneral.Values.Proofs.Cap.SidesBottom
import Canon.CobordismGeneral.Values.Proofs.CapShapes.RightSide
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.Instance

/-!
# The sides of a cap given by one vertex

A family at the cut edge times the cube which is empty at the ends gives a map of the sides of the
cap.  When its reindexings left of the middle of the row lie in the lower half, and the one along
the edge is a family of the upper half, the left part lies in the lower half and the right side is
given by that family.  The bottom of the left part has no label, so theories on the lower half give
left sides of universal caps.  An edge of such families gives homotopic restrictions of theories.

## Main results

* `CobordismGeneral.Values.isLowerLeft_vertexSides`, `isUpperRight_vertexSides`
* `CobordismGeneral.Values.rightSide_vertexSides`: the right side.
* `CobordismGeneral.Values.π₀_mk_cubeSide_lowerSide_mem_leftSideClasses`: the left sides are idle.
* `CobordismGeneral.Values.isHomotopic_precomp_vertexSides`: edges give homotopies.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherCat CobordismLow
open CobordismLow.Local (part part_mono face pairCorner cornerLeft cornerLeft_le cornerSides
  cornerSides_le cornerBoundary_le)
open CobordismLow.Opens (fieldBord fieldBord_map_apply valueSub)
open CobordismLow.Slices (elementMap edgeVertices)
open CobordismLow.DimensionTwo.DualPart (pairFace)
open CobordismGeneral.Slices (forgetLast slicedType regularMap)
open CobordismGeneral.Generation (cubeWith cubeWith_mono cubePairIndex cubeCornerBoundary
  prefixVertices lastFace)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- A map which sends the label nowhere leaves no point, so the image lies in every value
condition. -/
theorem map_mem_valueSub_of_forall_none {N : ℕ} {D : FieldType N} (P : D.Value → Prop)
    {e d : Local.Index N} (f : e ⟶ d) {l : SimplexCategoryᵒᵖ}
    (hf : ∀ γ, (Bridge.toCanonGamma.map f.1).toFun γ = none) (σ : ((fieldBord D).obj e).obj l) :
    (valueSub D P).Mem (((fieldBord D).map f).app l σ) := by
  rw [fieldBord_map_apply]
  intro p
  obtain ⟨β, -, γ, hγ, -⟩ := mem_iUnion.1 p.2
  exact absurd (hγ.symm.trans (hf γ)) (Option.some_ne_none β)

/-- The value of a map on a smaller part. -/
theorem homOfLE_comp_app {N : ℕ} {F G : Local.Diagram N} {s t : Local.Sub F} (h : s ≤ t)
    (f : t.toDiagram ⟶ G) {d : Local.Index N} {l : SimplexCategoryᵒᵖ}
    (z : (s.toDiagram.obj d).obj l) :
    ((Local.Sub.homOfLE h ≫ f).app d).app l z = (f.app d).app l ⟨z.1, h z.1 z.2⟩ :=
  rfl

variable {n : ℕ}
  {x : ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).obj
    (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌}
  (hx : IsEmptyAtEnds (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _))

/-- The value of the sides on a face of the left part. -/
theorem homOfLE_comp_vertexSides_app {d : Local.Index (n + 2)} {m : SimplexCategoryᵒᵖ}
    (z : ((part (cubeWith n pairCorner cornerLeft)).toDiagram.obj d).obj m) :
    ((Local.Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫
      vertexSides hx).app d).app m z = (cubeSidesValue (SSet.const x)
        (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d)).app m
          (CobordismLow.Slices.pointVertex m) := by
  rw [vertexSides, homOfLE_comp_app]
  exact (homOfLE_comp_app (part_mono (cubeWith_mono n cornerSides_le)) (cubeSidesAt hx) _).trans
    (cubeSidesAt_app hx _)

/-- The left part has the values of the map. -/
theorem val_lowerSide_app {g : (part (cubeWith n pairCorner cornerSides)).toDiagram ⟶
    forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))} (hlower : IsLowerLeft g)
    {d : Local.Index (n + 2)} {m : SimplexCategoryᵒᵖ}
    (z : ((part (cubeWith n pairCorner cornerLeft)).toDiagram.obj d).obj m) :
    (((lowerSide hlower).app d).app m z).1 =
      ((Local.Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ g).app d).app m z :=
  rfl

/-- **The left part lies in the lower half**, when the reindexings left of the middle do. -/
theorem isLowerLeft_vertexSides
    (hlow : ∀ {d : Local.Index (n + 2)} (f : Local.Index.mk 1 (cubeCutIndex n) ⟶ d),
      (∀ t, (cutMaps f (Fin.last n) t : ℕ) ≤ 1) → (halfSub n (-1)).Mem
        (((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).map f).app (op ⦋0⦌) x)) :
    IsLowerLeft (vertexSides hx) := by
  intro d m z
  set y : Local.Index.mk 1 (cubePairIndex n) ⟶ d := z.1
  rw [homOfLE_comp_vertexSides_app]
  have hnone : ∀ f : Local.Index.mk 1 (cubeCutIndex n) ⟶ d, (0 : Fin 1) ∉ (face f).2 →
      (halfSub n (-1)).Mem
        (((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).map f).app (op ⦋0⦌) x) :=
    fun f hf ↦ map_mem_valueSub_of_forall_none _ ((forgetLast (n + 1)).map f)
      (fun γ ↦ toFun_eq_none_of_notMem hf γ) x
  have hunlabel : (0 : Fin 1) ∉ (face (cubeClip n ≫ unlabel _ ≫ y)).2 := fun h ↦
    notMem_face_unlabel_comp _ (mem_face_cubeClip_comp h)
  unfold cubeSidesValue
  split
  case isTrue htop =>
    by_cases hend : IsEndFace n (face y)
    · rw [hx d y hend, SSet.const_comp]
      exact Local.Sub.mem_map (halfSub n (-1)) _ (hnone _ hunlabel)
    rw [SSet.const_comp]
    refine Local.Sub.mem_map (halfSub n (-1)) _ ?_
    by_cases hl : (0 : Fin 1) ∈ (face (cubeClip n ≫ y)).2
    · exact hlow _ (cutMaps_row_le z.2 htop hend (mem_face_cubeClip_comp hl))
    · exact hnone _ hl
  case isFalse =>
    rw [SSet.const_comp]
    exact Local.Sub.mem_map (halfSub n (-1)) _ (hnone _ hunlabel)

variable {y : ((halfSub n 1).toDiagram.obj (cubeCell n)) _⦋0⦌}
  (hy : ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).map (cubeClip n ≫
      Local.faceHom (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1)))).app
      (op ⦋0⦌) x =
    ((fieldBord (slicedType (n + 1))).map
      (initRead (r := 1) (prefixIndex_edgeIndex_castSucc n))).app (op ⦋0⦌) y.1)

include hy in
/-- On the cube of the sides the map is given by the family along the edge. -/
theorem cubeEdgeFace_vertexSides :
    cubeEdgeFace n ≫ vertexSides hx =
      Functor.whiskerLeft (forgetLast (n + 1)) (elementMap y ≫ (halfSub n 1).ι) := by
  rw [vertexSides, Slices.elementMap_comp]
  exact cubeEdgeFace_cubeSidesAt hx hy

include hy in
/-- **The right short edge times the cube lies in the upper half.** -/
theorem isUpperRight_vertexSides : IsUpperRight (vertexSides hx) := by
  intro d m z
  rw [cubeEdgeFace_vertexSides hx hy]
  exact (((elementMap y).app ((forgetLast (n + 1)).obj d)).app m z).2

/-- **The right side is the family along the edge.** -/
theorem rightSide_vertexSides :
    rightSide (isUpperRight_vertexSides hx hy) =
      Functor.whiskerLeft (forgetLast (n + 1)) (elementMap y) := by
  have : Mono (Functor.whiskerLeft (forgetLast (n + 1)) (halfSub n 1).ι) :=
    Canon.mono_whiskerLeft (F := forgetLast (n + 1)) (halfSub n 1).ι inferInstance
  refine (cancel_mono (Functor.whiskerLeft (forgetLast (n + 1)) (halfSub n 1).ι)).1 ?_
  rw [← Functor.whiskerLeft_comp, ← cubeEdgeFace_vertexSides hx hy]
  exact liftForget_ι _ _ _

/-- **The bottom of the left part has no label.** -/
theorem exists_lowerSide_bottom (hlower : IsLowerLeft (vertexSides hx)) :
    ∃ g₀ : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ), ∀ h, ∃ w,
      ((lowerSide hlower).app ((lastTwo n).obj
          (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)))).app (op ⦋0⦌)
        ⟨prefixHom n (pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)), h⟩ =
      ((lastTwo n ⋙ halfDiagram n (-1)).map ((g₀, 𝟙 _) :
        Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) ⟶
          Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌) w := by
  let z := pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
  let out : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
  let into : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.ofFun (m' := 1) ![]
  refine ⟨into, fun h ↦ ?_⟩
  let z' : Local.Index.mk 1 Local.pairIndex ⟶
    Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) := (out, z.2)
  let g : Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) ⟶
    Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0) := (into, 𝟙 _)
  have ez : unlabel Local.pairIndex ≫ z = z' ≫ g := by
    refine Prod.ext ((Semiadditive.valuesEquiv _ _).injective (funext fun β ↦ ?_))
      ((Category.id_comp _).trans (Category.comp_id _).symm)
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  let f := cubeClip n ≫ prefixHom n z'
  have hmem : (halfSub n (-1)).Mem
      (((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).map f).app (op ⦋0⦌) x) := by
    refine map_mem_valueSub_of_forall_none _ ((forgetLast (n + 1)).map f) (fun γ ↦ ?_) x
    rcases h₀ : (Bridge.toCanonGamma.map f.1).toFun γ with - | k
    · exact h₀
    · refine absurd k.isLt (Nat.not_lt.2 (le_of_eq_of_le ?_ k.1.zero_le))
      exact congrArg (fun c ↦ (Bridge.toCanonGamma.obj c).card) (lastTwo_obj_fst n _)
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have hn : ¬ IsTopFace n (Local.face (prefixHom n z)) := fun ht ↦ by
    have h0 : (0 : Fin 3) ∈ (lastFace n (Local.face (prefixHom n z))).1 1 := by
      rw [lastFace_face_prefixHom]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 1))
    exact absurd (ht 0 h0) (by decide)
  refine (val_lowerSide_app hlower _).trans ((homOfLE_comp_vertexSides_app hx _).trans ?_)
  rw [cubeSidesValue, if_neg hn, SSet.const_comp, unlabel_comp_prefixHom, ez, prefixHom_comp,
    ← Category.assoc]
  refine (HigherCat.const_app_vertex _ _).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (Functor.map_comp (forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))) f
      ((lastTwo n).map g)) (op ⦋0⦌)) x

/-- **Theories on the lower half have the left sides of universal caps.** -/
theorem π₀_mk_cubeSide_lowerSide_mem_leftSideClasses (hlower : IsLowerLeft (vertexSides hx))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)} (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    (z : (mapSpace (halfDiagram n (-1)) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) n ≫
        lowerSide hlower) (Local.model C)).app (op ⦋0⦌) z) ∈ leftSideClasses hC := by
  obtain ⟨g₀, hg₀⟩ := exists_lowerSide_bottom hx hlower
  have h := π₀_mk_mem_preimage_leftSideClasses_of_bottom hC hA
    (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) (lowerSide hlower) z g₀ hg₀
  rwa [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    ← mapSpace.precomp_comp] at h

/-- **An edge of families empty at the ends gives homotopic restrictions of theories.** -/
theorem isHomotopic_precomp_vertexSides
    (σ : ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).obj
      (Local.Index.mk 1 (cubeCutIndex n))) _⦋1⦌)
    (hσ : IsEmptyAtEnds (SSet.yonedaEquiv.symm σ))
    {x' : ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).obj
      (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌}
    (hx' : IsEmptyAtEnds (SSet.const x' : (Δ[0] : SSet.{0}) ⟶ _))
    (h₁ : ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).obj _).δ 1 σ = x)
    (h₀ : ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).obj _).δ 0 σ = x')
    (G : Local.Diagram (n + 2)) :
    Canon.IsHomotopic (mapSpace.precomp (vertexSides hx ≫ regularMap (n + 1)) G)
      (mapSpace.precomp (vertexSides hx' ≫ regularMap (n + 1)) G) := by
  have key : ∀ {A B X Y : Local.Diagram (n + 2)} (i : A ⟶ B) {a b : B ⟶ X} (r : X ⟶ Y),
      Canon.IsHomotopic (mapSpace.precomp a G) (mapSpace.precomp b G) →
      Canon.IsHomotopic (mapSpace.precomp ((i ≫ a) ≫ r) G)
        (mapSpace.precomp ((i ≫ b) ≫ r) G) := fun i _ _ r h ↦ by
    simp only [mapSpace.precomp_comp]
    exact (h.postcomp _).precomp _
  exact key _ _ (isHomotopic_precomp_cubeSidesAt σ hσ hx hx' h₁ h₀ G)

end CobordismGeneral.Values
