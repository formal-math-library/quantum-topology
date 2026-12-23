import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoherentCut
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitUniversal
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsOrbits
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.TiltPath

/-!
# Lifting a cut of a round disc to the orbits of minima

The path along which the tilt of a round disc shrinks to zero lifts to the orbits of minima: it is
the path of tilted caps paired with one point of the bundle, and at its end it is the cap of a
framed point of the orbit of the untilted disc.  The bundle space is connected, so the theories
with a universal cap do not see which point is paired.

## Main results

* `CobordismProgram.Oriented.π₀_mk_precomp_vertexPairs_eq`: pairing with joined vertices.
* `CobordismProgram.Oriented.π₀_mk_eq_of_subsingleton_homotopyGroups`: the bundle is connected.
* `CobordismProgram.Oriented.map_untiltedOrbits_comp_movedCaps`: the end of the lifted path.
* `CobordismProgram.Oriented.isCounitCut_evalFamily_iff_universalTheories`: a theory is a counit
  at a cut lifted to a corner in the component of the cap exactly when its cap is universal.
* `CobordismProgram.Oriented.exists_cutLift`: every cut with such a corner lifts.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Bundle
open Canon Canon.Bordism HigherCat HigherBord CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Local (Index part pairCorner)
open CobordismLow.Slices (directionSimplices)
open CobordismLow.Sites (cornerCap)

noncomputable section

namespace CobordismProgram.Oriented

section Vertices

variable {G P Y : SSet.{0}} [GrpObj G] [ModObj G P] [ModObj G Y]

/-- An equivariant map, on the underlying spaces. -/
def valueMap (a : (equivariantHom G P Y).toSSet _⦋0⦌) : P ⟶ Y where
  app n := ↾fun p ↦ a.1.app n (n.unop.const ⦋0⦌ 0).op p
  naturality n m θ := by
    ext p
    have hk : (m.unop.const ⦋0⦌ 0).op = (n.unop.const ⦋0⦌ 0).op ≫ θ :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    show a.1.app m (m.unop.const ⦋0⦌ 0).op (P.map θ p) = _
    rw [hk]
    exact ihom_app_map a.1 _ θ p

/-- Equivariant maps have joined values at joined vertices. -/
theorem π₀_mk_valueAt_eq {p p' : P _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk p')
    (a : (equivariantHom G P Y).toSSet _⦋0⦌) :
    SSet.π₀.mk ((valueAt p).app (op ⦋0⦌) a) = SSet.π₀.mk ((valueAt p').app (op ⦋0⦌) a) := by
  have hv : ∀ x : P _⦋0⦌, (valueAt x).app (op ⦋0⦌) a = (valueMap a).app (op ⦋0⦌) x := fun x ↦ by
    show a.1.app (op ⦋0⦌) (𝟙 _) (P.map ((op ⦋0⦌).unop.const ⦋0⦌ 0).op x) =
      a.1.app (op ⦋0⦌) ((op ⦋0⦌).unop.const ⦋0⦌ 0).op x
    rw [show ((op ⦋0⦌).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]
  have := congrArg (SSet.mapπ₀ (valueMap a)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  rwa [hv, hv]

end Vertices

/-- Pairing with joined vertices gives theories in the same component. -/
theorem π₀_mk_precomp_vertexPairs_eq {D : Type} [SmallCategory D] {G : SSet.{0}} [GrpObj G]
    {F : D ⥤ SSet.{0}} [∀ d, ModObj G (F.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
    {S : SSet.{0}} [ModObj G S] {C : D ⥤ SSet.{0}} {p p' : S _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk p') (w : (coherentNat (PairOrbit.diagram G F S) C) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.precomp (vertexPairs G F p) C).app _ w) =
      SSet.π₀.mk ((coherentNat.precomp (vertexPairs G F p') C).app _ w) := by
  let _ := coherentNat.modObj G F C
  rw [precomp_vertexPairs, precomp_vertexPairs, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  exact π₀_mk_valueAt_eq h _

/-- The vertices of the simplices of a weakly contractible space are joined. -/
theorem π₀_mk_eq_of_subsingleton_homotopyGroups {Q : Type} [TopologicalSpace Q]
    (hne : Nonempty Q) (hQ : ∀ (k : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi k Q q))
    (q q' : (extComplex Q) _⦋0⦌) : SSet.π₀.mk q = SSet.π₀.mk q' := by
  obtain ⟨a, ha⟩ := ((Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_const_extSing hne hQ q')).bijective_mapπ₀.2 (SSet.π₀.mk q)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk] at ha
  refine ha.symm.trans (congrArg SSet.π₀.mk ?_)
  exact const_app_vertex q' a

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells rotFrameModObj isModHom_noCriticalToMinimum
  isModHom_capBoundaryCells isModHom_minimumCapCells framedModObj isModHom_id_framedSpace
  isModHom_framedFst isModHom_framedSnd

section Edges

open CobordismLow.DimensionTwo.DualPart (cellIndex)

/-- Boxes are read backwards as boxes. -/
theorem backIndex_map_boxIndexHom : backIndex.map boxIndexHom = boxIndexHom := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) <;>
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

/-- Triangles are read backwards as triangles. -/
theorem backIndex_map_topIndexHom : backIndex.map topIndexHom = topIndexHom := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x ↦ by fin_cases x <;> rfl))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))

/-- The index of edges is that of the arrows in one direction. -/
theorem isIso_edgeIndexHom : IsIso edgeIndexHom := by
  refine ⟨(𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 ⦋0⦌), Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext ?_)),
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext ?_))⟩ <;>
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- In the corner the upper side of the square is the long edge of the triangle. -/
theorem boxFace_comp_upperArrow : boxFace ≫ upperArrow = topFace ≫ longArrow :=
  CobordismLow.Slices.index_hom_ext rfl fun i x ↦ by fin_cases i <;> (revert x; decide)

/-- The upper side of the square comes from the face at the lower height. -/
theorem boxIndexHom_comp_upperArrow :
    boxIndexHom ≫ upperArrow =
      backIndex.map (topHom (some 0, ⟨(1, none), Or.inl rfl⟩)) ≫ edgeIndexHom := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- **A cut in the corner starts at the face of the disc**: if a corner has a disc as square and a
cut as triangle, forgetting the middle of the cut gives the face of the disc. -/
theorem map_cutToArrow_eq (y : (part pairCorner).toDiagram ⟶ minimumSub.toDiagram)
    (D : (minimumSub.toDiagram.obj cellTop) _⦋0⦌)
    (σ : (minimumSub.toDiagram.obj (lowIndex.obj cutIndex)) _⦋0⦌)
    (hD : (minimumSub.toDiagram.map boxIndexHom).app _ D =
      (y.app _).app _ ⟨boxFace, boxFace_mem⟩)
    (hσ : (minimumSub.toDiagram.map topIndexHom).app _ σ =
      (y.app _).app _ ⟨topFace, topFace_mem⟩) :
    (minimumSub.toDiagram.map (lowIndex.map cutToArrow)).app _ σ =
      (minimumSub.toDiagram.map
        (backIndex.map (topHom (some 0, ⟨(1, none), Or.inl rfl⟩)))).app _ D := by
  have := isIso_edgeIndexHom
  have e : ((part pairCorner).toDiagram.map upperArrow).app (op ⦋0⦌) ⟨boxFace, boxFace_mem⟩ =
      ((part pairCorner).toDiagram.map longArrow).app (op ⦋0⦌) ⟨topFace, topFace_mem⟩ :=
    Subtype.ext boxFace_comp_upperArrow
  have hy : (minimumSub.toDiagram.map upperArrow).app _
        ((y.app _).app _ ⟨boxFace, boxFace_mem⟩) =
      (minimumSub.toDiagram.map longArrow).app _ ((y.app _).app _ ⟨topFace, topFace_mem⟩) :=
    ((app_map_apply y upperArrow _).symm.trans
      (congrArg ((y.app _).app (op ⦋0⦌)) e)).trans (app_map_apply y longArrow _)
  rw [← hD, ← hσ, map_map_of_eq minimumSub.toDiagram boxIndexHom_comp_upperArrow,
    map_map_of_eq minimumSub.toDiagram topIndexHom_comp_longArrow] at hy
  have key : ∀ z, (minimumSub.toDiagram.map (inv edgeIndexHom)).app (op ⦋0⦌)
      ((minimumSub.toDiagram.map edgeIndexHom).app (op ⦋0⦌) z) = z := fun z ↦ by
    rw [← NatTrans.comp_app_apply, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    rfl
  have h' := congrArg ((minimumSub.toDiagram.map (inv edgeIndexHom)).app _) hy
  exact ((key _).symm.trans (h'.trans (key _))).symm

end Edges

section Counit

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] {K : SSet.{0}}

/-- **Counits at a lifted cut are universal caps**: at a disc and a cut in the reversed orbits
which are the square and the triangle of a corner in the component of the cap, paired with a
point, a theory is a counit exactly when it has a universal cap at any other point. -/
theorem isCounitCut_evalFamily_iff_universalTheories (hC : IsSymmetricMonoidalComplete C)
    (s : directionSimplices _⦋0⦌) (hne : Nonempty Q)
    (hQ : ∀ (k : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi k Q q))
    (q q₀ : (extComplex Q) _⦋0⦌)
    (dt : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ reversedMinima Q)
    (l : K _⦋0⦌) (T : ((reversedMinima Q).obj (lowIndex.obj cutIndex)) _⦋0⦌)
    (hT : ((reversedMinima Q).map (lowIndex.map cutToArrow)).app _ T =
      ((familyFace dt 0).app ⟨(1, none), Or.inl rfl⟩).app _ l)
    (y : (part pairCorner).toDiagram ⟶ minimumSub.toDiagram)
    (hy : ∀ G, Canon.IsHomotopic (Canon.mapSpace.precomp y G)
      (Canon.mapSpace.precomp (cornerCap s) G))
    (hbox : ((reversedMinima Q).map boxIndexHom).app _ ((dt.app discIndex).app _ l) =
      ((y ≫ vertexPairs (extComplex SO₂) minimumSub.toDiagram q).app _).app _
        ⟨boxFace, boxFace_mem⟩)
    (htop : ((reversedMinima Q).map topIndexHom).app _ T =
      ((y ≫ vertexPairs (extComplex SO₂) minimumSub.toDiagram q).app _).app _
        ⟨topFace, topFace_mem⟩)
    (Z : (coherentNat (reversedMinima Q) (Functor.uncurry.obj C)) _⦋0⦌) :
    IsCounitCut dt C ((evalFamily dt (Functor.uncurry.obj C)).app _ Z) l T ↔
      SSet.π₀.mk Z ∈ universalTheories hC s q₀ := by
  refine (isCounitSquare_modelPoint_iff_isCounitCut dt C Z l T hC hT).symm.trans ?_
  rw [hbox, htop]
  refine ((mk_mem_universalCapClasses_back_iff hC s y hy
    (vertexPairs (extComplex SO₂) minimumSub.toDiagram q) Z).symm.trans ?_)
  simp only [universalTheories, Set.mem_preimage, SSet.mapπ₀_mk]
  rw [π₀_mk_precomp_vertexPairs_eq (π₀_mk_eq_of_subsingleton_homotopyGroups hne hQ q q₀)]
  exact Iff.of_eq (congrArg (· ∈ universalCapClasses _ s) (SSet.mapπ₀_mk _ _).symm)

end Counit

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] {pr : Q → X}
  (φ : C(Q, OrthonormalFrameB 2 E))
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)
  (hpr : IsPrincipalBundle SO₂ pr) (hproj : ∀ q, (φ q).proj = pr q)

/-- The disc at the end of the path shrinking the tilt, among the discs without tilt. -/
abbrev tiltEnd (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    (Δ[0] : SSet.{0}) ⟶ (untiltedDiscs E : SSet.{0}) :=
  SSet.const ((untilt E).app _ k)

/-- The end of the path is the disc at the end. -/
theorem tiltEnd_homOfLE (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    tiltEnd k ≫ SSet.Subcomplex.homOfLE (untiltedDiscs_le E) =
      SSet.const (X := (Δ[0] : SSet.{0}))
        (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ tiltPath k := by
  rw [SSet.const_comp, SSet.const_comp, tiltPath_one, NatTrans.comp_app_apply]

variable {φ}

/-- **The lifted path ends at the cap of the untilted disc.** -/
theorem map_untiltedOrbits_comp_movedCaps {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {q : (extComplex Q) _⦋0⦌} {v : StableTuple 2} {c : Fin 2 → ℝ}
    (hd : ∀ s, IsDiscData k.1.1 s (φ ((show C(ExtSimplex 0, Q) from q) s)) v c)
    (hv : IsOrthonormalPair v) (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) :
    (Functor.const (Ends × UnitalArrowShape)).map
        (tiltEnd k ≫ untiltedOrbits φ hφ hpr hproj) ≫
        movedCaps (snd (extComplex Q) (frameParams 2)) (forgetFrameMinimum Q) =
      (Functor.const (Ends × UnitalArrowShape)).map (SSet.const (X := (Δ[0] : SSet.{0}))
        (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ tiltDiscs hv hc q := by
  let u : (frameParams 2) _⦋0⦌ := ⟨(ContinuousMap.const _ v : C(ExtSimplex 0, StableTuple 2)),
    fun _ ↦ hv.linearIndependent, hv.choose, fun _ j r h ↦ hv.choose_spec.1 j r h⟩
  have hz : IsFramedLift φ ((untilt E).app _ k) ((q, u) : (framedSpace Q) _⦋0⦌) := fun s ↦ by
    have h := isDiscData_tiltPath hd (k := k)
      (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) s
    rw [tiltPath_one] at h
    have e : ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    rw [e, Functor.map_id_apply] at h
    have h0 : tiltFactor (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) s = 0 := by
      have := tiltFactor_one (L := op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) s
      rwa [const_app_vertex] at this
    rw [h0, zero_smul] at h
    exact h
  rw [tiltDiscs_one_eq_orbitCapDiscs hv hc q (snd (extComplex Q) (frameParams 2))
    (fst (extComplex Q) (frameParams 2)) ((q, u) : (framedSpace Q) _⦋0⦌) rfl fun _ ↦ rfl]
  rw [SSet.const_comp, untiltedOrbits_app φ hφ hpr hproj hz]
  rfl

/-- At the start of the interval the tilts are not scaled. -/
theorem tiltFactor_obj₀Equiv_zero (s : ExtSimplex 0) :
    tiltFactor (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) s = 1 := by
  rw [tiltFactor, map_apply_eq_zero _ s fun i ↦ ?_, Real.smoothTransition.zero, sub_zero]
  exact zero_ne_one

/-- The tilted cap at the start of the path is the disc. -/
theorem tiltTop_zero {q : (extComplex Q) _⦋0⦌} {v : StableTuple 2} {c : Fin 2 → ℝ}
    (hv : IsOrthonormalPair v) (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) :
    tiltTop hv hc q (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) =
      ((vertexPairs (extComplex SO₂) minimumSub.toDiagram q).app cellTop).app _
        (discAtTop (L := op ⦋0⦌) (u := ContinuousMap.const _ v) (c := ContinuousMap.const _ c)
          (fun _ ↦ hv.linearIndependent) (fun _ j r ↦ hv.choose_spec.1 j r) fun _ ↦ hc) := by
  rw [tiltTop]
  refine congrArg (((vertexPairs (extComplex SO₂) minimumSub.toDiagram q).app cellTop).app _)
    (congrArg ((minimumSub.toDiagram.map cellTopIso.inv).app _) (Subtype.ext ?_))
  show tiltSimplex hv hc (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) =
    discLabelled (a := ⦋0⦌) (u := ContinuousMap.const _ v) (c := ContinuousMap.const _ c)
      (fun _ ↦ hv.linearIndependent) (fun _ j r ↦ hv.choose_spec.1 j r) fun _ ↦ hc
  refine discLabelled_congr _ _ _ _ _ _ (fun _ ↦ rfl) fun s ↦ ?_
  show tiltFactor _ _ • c = c
  rw [tiltFactor_obj₀Equiv_zero, one_smul]

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

include hproj hpr in
/-- **Every cut of a round disc lifts to the orbits of minima**, given for each disc data and cut
a corner in the component of the cap with that disc and that cut. -/
theorem exists_cutLift (hC : IsSymmetricMonoidalComplete C) (s : directionSimplices _⦋0⦌)
    (hne : Nonempty Q) (hQ : ∀ (k : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi k Q q))
    (q₀ : (extComplex Q) _⦋0⦌) (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ ↦ ⦋2⦌)) _⦋0⦌)
    {q : (extComplex Q) _⦋0⦌} {v : StableTuple 2} {c : Fin 2 → ℝ}
    (hd : ∀ s, IsDiscData k.1.1 s (φ ((show C(ExtSimplex 0, Q) from q) s)) v c)
    (hv : IsOrthonormalPair v) (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1)
    (y : (part pairCorner).toDiagram ⟶ minimumSub.toDiagram)
    (σ : (minimumSub.toDiagram.obj (lowIndex.obj cutIndex)) _⦋0⦌)
    (hy : ∀ G, Canon.IsHomotopic (Canon.mapSpace.precomp y G)
      (Canon.mapSpace.precomp (cornerCap s) G))
    (hbox : (minimumSub.toDiagram.map boxIndexHom).app _
        (discAtTop (L := op ⦋0⦌) (u := ContinuousMap.const _ v) (c := ContinuousMap.const _ c)
          (fun _ ↦ hv.linearIndependent) (fun _ j r ↦ hv.choose_spec.1 j r) fun _ ↦ hc) =
      (y.app _).app _ ⟨boxFace, boxFace_mem⟩)
    (htop : (minimumSub.toDiagram.map topIndexHom).app _ σ =
      (y.app _).app _ ⟨topFace, topFace_mem⟩)
    (hT : ((noncompactToClasses E).app (lowIndex.obj cutIndex)).app _ T =
      ((rotMinimumToClasses φ hφ).app (lowIndex.obj cutIndex)).app _
        (((vertexPairs (extComplex SO₂) minimumSub.toDiagram q).app _).app _ σ)) :
    ∃ (L₀ L : SSet.{0}) (e : L₀ ⟶ L) (γ : L ⟶ (roundDiscs E : SSet.{0}))
      (dt : (Functor.const (Ends × UnitalArrowShape)).obj L ⟶ unitalCellIndex ⋙ reversedMinima Q)
      (k₀ : L₀ ⟶ (untiltedDiscs E : SSet.{0})) (l : L _⦋0⦌)
      (T' : ((reversedMinima Q).obj (lowIndex.obj cutIndex)) _⦋0⦌),
      HigherCat.IsWeakEquivalence e ∧
        IsFamilyMap γ (Functor.whiskerLeft backIndex (rotMinimumToClasses φ hφ)) dt
          (pushFamily (roundDiscFaces E) (noncompactToClasses E)) ∧
        k₀ ≫ SSet.Subcomplex.homOfLE (untiltedDiscs_le E) = e ≫ γ ∧
        (Functor.const (Ends × UnitalArrowShape)).map (k₀ ≫ untiltedOrbits φ hφ hpr hproj) ≫
            movedCaps (snd (extComplex Q) (frameParams 2)) (forgetFrameMinimum Q) =
          (Functor.const _).map e ≫ dt ∧
        γ.app _ l = k ∧
        ((noncompactToClasses E).app (lowIndex.obj cutIndex)).app _ T =
          ((rotMinimumToClasses φ hφ).app (backIndex.obj (lowIndex.obj cutIndex))).app _ T' ∧
        ((reversedMinima Q).map (lowIndex.map cutToArrow)).app _ T' =
          ((familyFace dt 0).app ⟨(1, none), Or.inl rfl⟩).app _ l ∧
        ∀ Z, IsCounitCut dt C ((evalFamily dt (Functor.uncurry.obj C)).app _ Z) l T' ↔
          SSet.π₀.mk Z ∈ universalTheories hC s q₀ := by
  let l : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let T' : ((reversedMinima Q).obj (lowIndex.obj cutIndex)) _⦋0⦌ :=
    ((vertexPairs (extComplex SO₂) minimumSub.toDiagram q).app _).app _ σ
  let O := PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q)
  let vp := vertexPairs (extComplex SO₂) minimumSub.toDiagram q
  let D := discAtTop (L := op ⦋0⦌) (u := ContinuousMap.const _ v) (c := ContinuousMap.const _ c)
    (fun _ ↦ hv.linearIndependent) (fun _ j r ↦ hv.choose_spec.1 j r) fun _ ↦ hc
  have hnat : ∀ {a b : Index 2} (u : a ⟶ b) (x : (minimumSub.toDiagram.obj a) _⦋0⦌),
      (O.map u).app _ ((vp.app a).app _ x) =
        (vp.app b).app _ ((minimumSub.toDiagram.map u).app _ x) :=
    fun _ _ ↦ rfl
  have hdisc : ∀ w, ((tiltDiscs hv hc q).app w).app (op ⦋0⦌) l =
      (O.map (backIndex.map (topHom w))).app _ ((vp.app cellTop).app _ D) := fun w ↦
    (tiltDiscs_app hv hc q w l).trans
      (congrArg ((O.map (backIndex.map (topHom w))).app (op ⦋0⦌)) (tiltTop_zero hv hc))
  have hface : ((reversedMinima Q).map (lowIndex.map cutToArrow)).app _ T' =
      ((familyFace (tiltDiscs hv hc q) 0).app ⟨(1, none), Or.inl rfl⟩).app _ l := by
    rw [familyFace_app]
    exact (congrArg (fun u ↦ (O.map u).app (op ⦋0⦌) T')
      (revIndex_map_lowIndex_map cutToArrow)).trans ((hnat (lowIndex.map cutToArrow) σ).trans
        ((congrArg ((vp.app _).app (op ⦋0⦌)) (map_cutToArrow_eq y D σ hbox htop)).trans
          ((hnat (backIndex.map (topHom (some 0, ⟨(1, none), Or.inl rfl⟩))) D).symm.trans
            (hdisc (some 0, ⟨(1, none), Or.inl rfl⟩)).symm)))
  refine ⟨Δ[0], Δ[1], SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1), tiltPath k,
    tiltDiscs hv hc q, tiltEnd k, l, T', ?_, isFamilyMap_tiltPath hd hφ hv hc, tiltEnd_homOfLE k,
    map_untiltedOrbits_comp_movedCaps hφ hpr hproj hd hv hc, tiltPath_zero k, hT, hface,
    fun Z ↦ isCounitCut_evalFamily_iff_universalTheories hC s hne hQ q q₀ (tiltDiscs hv hc q) l T'
      hface y hy ?_ ?_ Z⟩
  · exact HigherCat.isWeakEquivalence_stdSimplex_one_vertex _
  · have e : backIndex.map (topHom discIndex) = 𝟙 cellTop := by
      refine Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) <;>
        exact SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
    refine (congrArg (((reversedMinima Q).map boxIndexHom).app (op ⦋0⦌)) ((hdisc discIndex).trans
      ((hnat (backIndex.map (topHom discIndex)) D).trans (congrArg ((vp.app _).app (op ⦋0⦌))
        ((congrArg (fun u ↦ (minimumSub.toDiagram.map u).app (op ⦋0⦌) D) e).trans
          (congrArg (fun g ↦ g.app (op ⦋0⦌) D) (minimumSub.toDiagram.map_id cellTop))))))).trans ?_
    refine (congrArg (fun u ↦ (O.map u).app (op ⦋0⦌) ((vp.app cellTop).app (op ⦋0⦌) D))
      backIndex_map_boxIndexHom).trans ?_
    exact (hnat boxIndexHom D).trans (congrArg ((vp.app _).app (op ⦋0⦌)) hbox)
  · refine (congrArg (fun u ↦ (O.map u).app (op ⦋0⦌) T') backIndex_map_topIndexHom).trans ?_
    exact (hnat topIndexHom σ).trans (congrArg ((vp.app _).app (op ⦋0⦌)) htop)

end CobordismProgram.Oriented

end
