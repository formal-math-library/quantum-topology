import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapDiscs
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCells
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FamilyMaps
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsTilt
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.StructureTransfer

/-!
# From a round disc to its cap along the tilt

Scaling the tilt of a round disc to zero is a path of round discs.  Read backwards, its discs are
the tilted caps of one pair of vectors paired with one point over their frame, and at the end of
the path this family of tilted caps is the family of the cap at that vertex.

## Main definitions

* `CobordismProgram.Oriented.tiltCaps`: the tilted caps along the interval.
* `CobordismProgram.Oriented.tiltDiscs`: their family of discs in the orbits, with one point.
* `CobordismProgram.Oriented.tiltPath`: the path of a round disc.

## Main results

* `CobordismProgram.Oriented.tiltDiscs_one_eq_orbitCapDiscs`: the end is the family of the cap.
* `CobordismProgram.Oriented.isDiscData_tiltPath`: the data along the path.
* `CobordismProgram.Oriented.isFamilyMap_tiltPath`: the path carries the tilted caps to its discs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Bundle Canon Canon.Bordism HigherCat
open HigherBord CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (Index unitIndex Sub corep)
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral.Values (revIndex revMap_of_ne)
open CartesianMonoidalCategory (lift snd)

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells rotFrameModObj isModHom_noCriticalToMinimum
  isModHom_capBoundaryCells isModHom_minimumCapCells

/-- Maps of diagrams read backwards which agree at a value agree at its images. -/
theorem app_map_of_eq {A U O : Index 2 ⥤ SSet.{0}} (f : A ⟶ backIndex ⋙ U) (r : O ⟶ U)
    {a b : Index 2} (u : a ⟶ b) {L : SimplexCategoryᵒᵖ} (x : (A.obj a).obj L)
    (y : (O.obj (backIndex.obj a)).obj L) (h : (f.app a).app L x = (r.app _).app L y) :
    (f.app b).app L ((A.map u).app L x) =
      (r.app _).app L ((O.map (backIndex.map u)).app L y) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality u) L) x).trans
    ((congrArg ((U.map (backIndex.map u)).app L) h).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (r.naturality (backIndex.map u)) L) y).symm)

section Unital

variable {a : SimplexCategory} {u : C(Canon.TopologicalSimplex a.len, StableTuple 2)}
  {c : C(Canon.TopologicalSimplex a.len, Fin 2 → ℝ)} {N : ℕ}
  (hu : ∀ s, LinearIndependent ℝ (u s)) (hN : ∀ s j r, N ≤ r → u s j r = 0)
  (hc : ∀ s, c s 0 ^ 2 + c s 1 ^ 2 ≤ 1)

/-- **A tilted cap has nothing over an end of the direction of 1-morphisms.** -/
theorem discLabelled_map_congr {e : Index 2} (w w' : Index.mk 1 unitIndex ⟶ e) (v : Fin 2)
    (h : w.2 = w'.2) (hv : ∀ j, (w.2.unop 0).toOrderHom j = v) :
    ((fieldBord labelType).map w).app (op a) (discLabelled hu hN hc) =
      ((fieldBord labelType).map w').app (op a) (discLabelled hu hN hc) := by
  have empty : ∀ f : Index.mk 1 unitIndex ⟶ e, (∀ j, (f.2.unop 0).toOrderHom j = v) →
      ∀ β p, p ∉ ((discLabelled hu hN hc).family.reindex (Bridge.toCanonGamma.map f.1).toFun
        (fun i ↦ (f.2.unop i).toOrderHom) (𝟙 _)).part β := fun f hf β p ⟨hbox, γ, _, hp⟩ ↦ by
    obtain ⟨z, hz, hze⟩ := (mem_total_discLabelled hu hN hc _).1
      (mem_iUnion.2 ⟨γ, hp⟩ : (p.1, Canon.TopologicalSimplex.map (𝟙 _) p.2) ∈
        (discLabelled hu hN hc).family.total)
    obtain ⟨hlo, hhi⟩ := abs_lt.1 (abs_dotForm_lt_two (hc (Canon.TopologicalSimplex.map (𝟙 _) p.2))
      ((dotForm_self z).trans_lt hz))
    rw [reflectTimes_discPoint] at hze
    have h0 : p.1.2 0 = Sites.dotForm (c (Canon.TopologicalSimplex.map (𝟙 _) p.2)) z :=
      (congrArg (fun q : Bordism.Ambient 2 ↦ q.2 0) hze).symm
    obtain ⟨h1, h2⟩ := hbox 0
    simp [IntervalGrid.reindex, IntervalFamily.reindex, discLabelled,
      Patches.IsPlaced.labelled, Patches.IsPlaced.family, MovingGrid.grid, Sites.standardGrid,
      Sites.Exchange.boxGrid, hf, timeParam, h0] at h1 h2 hlo hhi
    split_ifs at h1 h2 <;> linarith
  refine (Opens.fieldBord_map_apply w _).trans (Eq.trans ?_ (Opens.fieldBord_map_apply w' _).symm)
  refine StructuredFamily.eq_of_value_eq ?_ fun p hp _ ↦ ?_
  · refine BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩)
    · show (discLabelled hu hN hc).family.intervals.reindex (fun i ↦ (w.2.unop i).toOrderHom) _ = _
      rw [h]
      rfl
    · exact absurd hp (empty w hv β p)
    · exact absurd hp (empty w' (h ▸ hv) β p)
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact absurd hβ (empty w hv β p)

end Unital

section Caps

variable {v : StableTuple 2} {c : Fin 2 → ℝ} (hv : IsOrthonormalPair v)
  (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1)

/-- The tilts along a simplex of the interval, over the topological simplex. -/
def stdTilts {L : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{0}).obj L) :
    C(Canon.TopologicalSimplex L.unop.len, Fin 2 → ℝ) :=
  ⟨fun s ↦ tiltFactor τ (stdToExt s) • c,
    ((continuous_of_isSmooth (isSmooth_tiltFactor τ)).comp continuous_stdToExt).smul
      continuous_const⟩

include hc in
/-- The scaled tilts are small. -/
theorem stdTilts_le {L : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{0}).obj L)
    (s : Canon.TopologicalSimplex L.unop.len) :
    stdTilts (c := c) τ s 0 ^ 2 + stdTilts (c := c) τ s 1 ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := tiltFactor_mem τ (stdToExt s)
  show (tiltFactor τ (stdToExt s) * c 0) ^ 2 + (tiltFactor τ (stdToExt s) * c 1) ^ 2 ≤ 1
  rw [mul_pow, mul_pow, ← mul_add]
  exact mul_le_one₀ (pow_le_one₀ h0 h1) (by positivity) hc

/-- The tilted cap of a simplex of the interval. -/
abbrev tiltSimplex {L : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{0}).obj L) :
    StructuredFamily (fieldStructure labelType) 1 (fun _ : Fin 2 ↦ 1) L.unop :=
  discLabelled (u := ContinuousMap.const _ v) (c := stdTilts (c := c) τ)
    (fun _ ↦ hv.linearIndependent) (fun _ j r ↦ hv.choose_spec.1 j r) (stdTilts_le hc τ)

/-- The factor of a restricted simplex is the restricted factor. -/
theorem tiltFactor_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (τ : (Δ[1] : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len) :
    tiltFactor ((Δ[1] : SSet.{0}).map f τ) s =
      tiltFactor τ (ExtSimplex.map f.unop.toOrderHom s) := by
  show 1 - Real.smoothTransition _ = 1 - Real.smoothTransition _
  rw [← ExtSimplex.map_comp]
  rfl

/-- **The tilted caps along the interval**, among the surfaces with minima only. -/
def tiltCaps : (Δ[1] : SSet.{0}) ⟶ minimumSub.toDiagram.obj (Index.mk 1 unitIndex) where
  app L := ↾fun τ ↦ ⟨tiltSimplex hv hc τ, mem_minimumSub_discLabelled _ _ _⟩
  naturality L L' f := by
    ext τ
    refine Subtype.ext ?_
    change tiltSimplex hv hc ((Δ[1] : SSet.{0}).map f τ) =
      (tiltSimplex hv hc τ).reindex some (fun _ ↦ OrderHom.id) f.unop
    refine Eq.trans ?_ (discLabelled_comp_map _ _ _ f.unop)
    refine discLabelled_congr _ _ _ _ _ _ (fun _ ↦ rfl) fun s ↦ ?_
    show tiltFactor _ (stdToExt s) • c = tiltFactor τ (stdToExt _) • c
    rw [stdToExt_map, tiltFactor_map]

variable {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]
  (q₀ : (extComplex Q) _⦋0⦌)

/-- The tilted caps with one point, in the orbits read backwards. -/
def tiltOrbits : paramSets (Δ[1] : SSet.{0}) (⊤ : Subfunctor cellMaps) ⟶
    backIndex ⋙ PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q) :=
  Functor.whiskerRight revCellIso.hom (tensorRight _) ≫
    Functor.whiskerLeft backIndex (Local.cellMap (tiltCaps hv hc) ≫
      vertexPairs (extComplex SO₂) minimumSub.toDiagram q₀)

/-- The tilted caps have unital sides. -/
theorem hasUnitalSides_tiltOrbits : HasUnitalSides (tiltOrbits hv hc q₀) := by
  intro e w w' i hw hi
  ext L τ
  refine congrArg (fun z ↦ ((vertexPairs (extComplex SO₂) minimumSub.toDiagram q₀).app
    (backIndex.obj e)).app L z) (Subtype.ext ?_)
  refine discLabelled_map_congr (fun _ ↦ hv.linearIndependent) (fun _ j r ↦ hv.choose_spec.1 j r)
    (stdTilts_le hc τ) _ _ i ?_ fun j ↦ ?_
  · exact congrArg (fun a ↦ cellTopIso.inv.2 ≫ a)
      (congrArg (fun a : cellTop.2 ⟶ e.2 ↦ (CobordismGeneral.Values.revMap 1 a.unop).op) hw)
  · show (cellTopIso.inv.2.unop 0).toOrderHom
      ((CobordismGeneral.Values.revMap 1 w.2.unop 0).toOrderHom j) = i
    rw [revMap_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
    refine (congrArg (cellTopIso.inv.2.unop 0).toOrderHom (hi j)).trans ?_
    rfl

/-- **The tilted caps as a family of discs over the interval.** -/
def tiltDiscs : (Functor.const (Ends × UnitalArrowShape)).obj (Δ[1] : SSet.{0}) ⟶
    unitalCellIndex ⋙ backIndex ⋙
      PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q) :=
  cellFamily (hasUnitalSides_tiltOrbits hv hc q₀)

/-- The tilted cap with the point at the top of the shape. -/
def tiltTop {L : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{0}).obj L) :
    ((PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q)).obj cellTop).obj L :=
  ((vertexPairs (extComplex SO₂) minimumSub.toDiagram q₀).app cellTop).app L
    ((minimumSub.toDiagram.map cellTopIso.inv).app L ((tiltCaps hv hc).app L τ))

/-- The faces of the tilted caps are those of the top. -/
theorem tiltDiscs_app (w : Ends × UnitalArrowShape) {L : SimplexCategoryᵒᵖ}
    (τ : (Δ[1] : SSet.{0}).obj L) :
    ((tiltDiscs hv hc q₀).app w).app L τ =
      ((PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q)).map
        (backIndex.map (topHom w))).app L (tiltTop hv hc q₀ τ) := by
  show (PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q) _).app L
      ((minimumSub.toDiagram.map (cellTopIso.inv ≫ backIndex.map (topHom w))).app L _, _) =
    (PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q) _).app L
      ((minimumSub.toDiagram.map (backIndex.map (topHom w))).app L
        ((minimumSub.toDiagram.map cellTopIso.inv).app L _), _)
  refine congrArg (fun z ↦ (PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q)
    _).app L (z, (extComplex Q).map (L.unop.const ⦋0⦌ 0).op q₀)) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (minimumSub.toDiagram.map_comp cellTopIso.inv (backIndex.map (topHom w))) L)
      ((tiltCaps hv hc).app L τ)

/-- The factor vanishes at the end of the interval. -/
theorem tiltFactor_one {L : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) :
    tiltFactor ((SSet.const (X := (Δ[0] : SSet.{0}))
      (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)).app L x) s = 0 := by
  rw [tiltFactor, map_apply_eq_one _ s fun i ↦ ?_, Real.smoothTransition.one, sub_self]
  rfl

/-- The identity of the surfaces with minima only commutes with rotations. -/
theorem isModHom_id_minimum (d : Index 2) :
    IsModHom (extComplex SO₂) ((𝟙 minimumSub.toDiagram : _ ⟶ _).app d) :=
  isModHom_id

attribute [local instance] isModHom_id_minimum

variable {P : SSet.{0}} [ModObj (extComplex SO₂) P] [IsModHom (extComplex SO₂) (𝟙 P)]
  (h : P ⟶ frameParams 2) [IsModHom (extComplex SO₂) h]
  (ρ : P ⟶ extComplex Q) [IsModHom (extComplex SO₂) ρ]

/-- **At the end of the interval the tilted caps are the cap at the vertex**, for a vertex of a
space of frames and points placing the vectors and the point. -/
theorem tiltDiscs_one_eq_orbitCapDiscs (p : P _⦋0⦌) (hρ : ρ.app _ p = q₀)
    (hp : ∀ s, (show C(ExtSimplex 0, StableTuple 2) from (h.app _ p).1) s = v) :
    (Functor.const (Ends × UnitalArrowShape)).map
        (SSet.const (X := (Δ[0] : SSet.{0}))
          (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ tiltDiscs hv hc q₀ =
      (Functor.const (Ends × UnitalArrowShape)).map (SSet.const (X := (Δ[0] : SSet.{0}))
          (Quot.mk (orbitRel (extComplex SO₂) P (op ⦋0⦌)) p :
            (orbitSSet (extComplex SO₂) P) _⦋0⦌)) ≫
        pushFamily (orbitCapDiscs h) (Functor.whiskerLeft backIndex
          (PairOrbit.map (G := extComplex SO₂) (𝟙 minimumSub.toDiagram) ρ)) := by
  ext w L x
  have hcap : (tiltCaps hv hc).app L ((SSet.const (X := (Δ[0] : SSet.{0}))
      (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)).app L x) =
    (minimumCapCells.app _).app L (𝟙 _, h.app L (P.map (L.unop.const ⦋0⦌ 0).op p)) := by
    refine Subtype.ext (Eq.trans ?_ (Local.cellMap_app_id capCells L _).symm)
    show tiltSimplex hv hc _ = capSimplex _
    refine (discLabelled_eq_capLabelled _ _ _ fun s ↦ ?_).trans
      (capLabelled_congr _ _ _ _ fun s ↦ ?_)
    · show tiltFactor _ _ • c = 0
      rw [tiltFactor_one, zero_smul]
    · show v = stdFrames _ s
      rw [NatTrans.naturality_apply h]
      exact (hp _).symm
  show (PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q) _).app L
      ((minimumSub.toDiagram.map _).app L ((tiltCaps hv hc).app L _),
        (extComplex Q).map (L.unop.const ⦋0⦌ 0).op q₀) =
    (PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q) _).app L
      ((minimumCapCells.app (backIndex.obj (unitalCellIndex.obj w))).app L
        (cellTopIso.inv ≫ backIndex.map (topHom w), h.app L (P.map (L.unop.const ⦋0⦌ 0).op p)),
        ρ.app L (P.map (L.unop.const ⦋0⦌ 0).op p))
  rw [NatTrans.naturality_apply ρ, hρ]
  refine congrArg (fun z ↦ (PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q)
    _).app L (z, _)) ((congrArg ((minimumSub.toDiagram.map _).app L) hcap).trans (Subtype.ext ?_))
  show ((fieldBord labelType).map _).app L (((fieldBord labelType).map (𝟙 _)).app L _) =
    ((fieldBord labelType).map _).app L _
  rw [CategoryTheory.Functor.map_id]
  rfl

end Caps

section Path

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  (k : (roundDiscs E : SSet.{0}) _⦋0⦌)

/-- A constant map at a vertex takes its value there. -/
theorem const_app_vertex {Y Z : SSet.{0}} (z : Z _⦋0⦌) (y : Y _⦋0⦌) :
    (SSet.const (X := Y) z).app (op ⦋0⦌) y = z := by
  show Z.map ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op z = z
  rw [show ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    congrArg Quiver.Hom.op (Subsingleton.elim _ _)]
  exact Functor.map_id_apply Z _ z

/-- **The path along which the tilt of a round disc shrinks to zero.** -/
def tiltPath : (Δ[1] : SSet.{0}) ⟶ (roundDiscs E : SSet.{0}) :=
  lift (SSet.const k) (𝟙 _) ≫ tiltHomotopy E

/-- The path starts at the disc. -/
theorem tiltPath_zero : (tiltPath k).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = k := by
  have h := congrArg (fun f : (roundDiscs E : SSet.{0}) ⟶ _ ↦ f.app (op ⦋0⦌) k)
    (tiltHomotopy_zero (E := E))
  refine Eq.trans ?_ h
  refine congrArg ((tiltHomotopy E).app _) (Prod.ext ?_ ?_)
  · exact const_app_vertex k (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)
  · exact (const_app_vertex _ k).symm

/-- The path ends at the disc without its tilt. -/
theorem tiltPath_one : (tiltPath k).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) =
    (untilt E ≫ SSet.Subcomplex.homOfLE (untiltedDiscs_le E)).app _ k := by
  rw [untilt_homOfLE]
  refine congrArg ((tiltHomotopy E).app _) (Prod.ext ?_ ?_)
  · exact const_app_vertex k (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)
  · exact (const_app_vertex _ k).symm

variable {k} {Q : Type} [TopologicalSpace Q] {φ : C(Q, OrthonormalFrameB 2 E)}
  {q₀ : (extComplex Q) _⦋0⦌} {v : StableTuple 2} {c : Fin 2 → ℝ}
  (hd : ∀ s, IsDiscData k.1.1 s (φ ((show C(ExtSimplex 0, Q) from q₀) s)) v c)

include hd in
/-- **The data along the path**: the same frame and vectors, the scaled tilts. -/
theorem isDiscData_tiltPath {L : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) :
    IsDiscData ((tiltPath k).app L τ).1.1 s
      (φ ((show C(ExtSimplex L.unop.len, Q) from
        (extComplex Q).map (L.unop.const ⦋0⦌ 0).op q₀) s)) v (tiltFactor τ s • c) := by
  refine (exists_tilted _ τ).choose_spec s _ v c ?_
  exact (hd _).spatial

variable [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)

include hd in
/-- **The path carries the tilted caps to its discs.** -/
theorem isFamilyMap_tiltPath (hv : IsOrthonormalPair v) (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) :
    IsFamilyMap (tiltPath k) (Functor.whiskerLeft backIndex (rotMinimumToClasses φ hφ))
      (tiltDiscs hv hc q₀) (pushFamily (roundDiscFaces E)
        (strNcToUpper (Homeomorph.refl (OrthonormalFrameB 2 E)) fun _ _ ↦ rfl)) := by
  have key : ∀ L (τ : (Δ[1] : SSet.{0}).obj L),
      ((strNcToUpper (Homeomorph.refl (OrthonormalFrameB 2 E)) fun _ _ ↦ rfl).app cellTop).app L
          ((tiltPath k).app L τ).1 =
        ((rotMinimumToClasses φ hφ).app cellTop).app L (tiltTop hv hc q₀ τ) := fun L τ ↦
    strNcToUpper_app_eq_discAtTop φ hφ (u := ContinuousMap.const _ v) (c := stdTilts (c := c) τ)
      (fun _ ↦ hv.linearIndependent) (fun _ j r ↦ hv.choose_spec.1 j r) (stdTilts_le hc τ)
      ((tiltPath k).app L τ) ((extComplex Q).map (L.unop.const ⦋0⦌ 0).op q₀)
      fun s ↦ isDiscData_tiltPath hd τ (stdToExt s)
  ext w L τ
  refine (app_map_of_eq _ (rotMinimumToClasses φ hφ) (topHom w) _ _ (key L τ)).trans ?_
  exact congrArg (((rotMinimumToClasses φ hφ).app _).app L)
    (tiltDiscs_app hv hc q₀ w τ).symm

end Path

end CobordismProgram.Oriented

end
