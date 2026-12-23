import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.TwoGonProper
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Two lines that meet in two points are geometrically connected
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  MvPolynomial

noncomputable section

namespace ComplementaryLemmas

/-- A scheme covered by geometrically connected schemes with a common section is geometrically
connected. -/
theorem geometricallyConnected_of_cover {S : Scheme.{u}} {ι : Type v} [Nonempty ι] {Z : ι → Over S}
    {X : Over S} (z : ∀ i, Z i ⟶ X) (hz : ∀ x : X.left, ∃ i y, (z i).left y = x)
    (hZ : ∀ i, GeometricallyConnected (Z i).hom) (p : Over.mk (𝟙 S) ⟶ X)
    (q : ∀ i, Over.mk (𝟙 S) ⟶ Z i) (hq : ∀ i, q i ≫ z i = p) : GeometricallyConnected X.hom := by
  refine ⟨fun L _ s Y fst snd h => ?_⟩
  let φ (i : ι) : pullback (Z i).hom s ⟶ Y :=
    h.lift (pullback.fst _ _ ≫ (z i).left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w, pullback.condition])
  have hφ (i : ι) : IsPullback (φ i) (pullback.fst _ _) fst (z i).left := by
    refine IsPullback.of_right (h₁₂ := snd) (h₂₂ := X.hom) (v₁₃ := s) ?_ (h.lift_fst _ _ _) h.flip
    rw [h.lift_snd, Over.w]
    exact (IsPullback.of_hasPullback _ _).flip
  have hp {W : Over S} (r : Over.mk (𝟙 S) ⟶ W) : (s ≫ r.left) ≫ W.hom = 𝟙 _ ≫ s := by
    rw [Category.assoc, Over.w, Category.id_comp]
    exact Category.comp_id s
  let o : Spec (.of L) := (default : PrimeSpectrum L)
  let x₀ : Y := h.lift (s ≫ p.left) (𝟙 _) (hp p) o
  have hx (i : ι) : x₀ ∈ Set.range (φ i) := by
    refine ⟨pullback.lift (s ≫ (q i).left) (𝟙 _) (hp (q i)) o, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    refine congrArg (fun f : Spec (.of L) ⟶ Y => f o) (h.hom_ext ?_ ?_)
    · rw [Category.assoc, h.lift_fst, pullback.lift_fst_assoc, h.lift_fst, Category.assoc, ← hq i]
      rfl
    · rw [Category.assoc, h.lift_snd, pullback.lift_snd, h.lift_snd]
  have hu : ⋃ i, Set.range (φ i) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨i, w, hw⟩ := hz (fst y)
    obtain ⟨v, -, hv⟩ := Scheme.exists_preimage_of_isPullback (hφ i).flip w y hw
    exact Set.mem_iUnion.2 ⟨i, v, hv⟩
  have : PreconnectedSpace Y := ⟨by
    rw [← hu]
    exact isPreconnected_iUnion ⟨x₀, Set.mem_iInter.2 hx⟩ fun i =>
      have := (hZ i).geometrically_connectedSpace s _ _ (IsPullback.of_hasPullback (Z i).hom s)
      isPreconnected_range (φ i).continuous⟩
  exact ⟨⟨x₀⟩⟩

/-- Geometrically irreducible morphisms are geometrically connected. -/
theorem geometricallyConnected_of_irreducible {X S : Scheme.{u}} (f : X ⟶ S)
    [GeometricallyIrreducible f] : GeometricallyConnected f :=
  ⟨fun _ _ s _ fst snd h =>
    have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) s fst snd h
    inferInstance⟩

namespace TwoGon

variable (K : Type u) [CommRing K] (m : ℕ)

/-- The affine line over `K`. -/
def line : Over (Spec (.of K)) := Over.mk (𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K))

/-- The coordinate of the affine line. -/
def lineCoord : Γ((line K).left, ⊤) := AffineSpace.coord (Spec (.of K)) PUnit.unit

variable {K m} {T : Over (Spec (.of K))}

/-- The point of the affine line with a given coordinate. -/
def linePoint (a : Γ(T.left, ⊤)) : T ⟶ line K :=
  Over.homMk (AffineSpace.homOfVector T.hom fun _ => a) (AffineSpace.homOfVector_over _ _)

theorem appTop_linePoint (a : Γ(T.left, ⊤)) :
    (linePoint (K := K) a).left.appTop (lineCoord K) = a :=
  AffineSpace.homOfVector_appTop_coord _ _ _

variable (K m) in
/-- The two lines of the node. -/
def lineToNode : Bool → (line K ⟶ node K m)
  | false => firstLine (lineCoord K)
  | true => secondLine (lineCoord K)

theorem linePoint_comp_lineToNode_false (a : Γ(T.left, ⊤)) :
    linePoint a ≫ lineToNode K m false = firstLine a := by
  rw [lineToNode, comp_firstLine, appTop_linePoint]

theorem linePoint_comp_lineToNode_true (a : Γ(T.left, ⊤)) :
    linePoint a ≫ lineToNode K m true = secondLine a := by
  rw [lineToNode, comp_secondLine, appTop_linePoint]

/-- The two lines cover the node. -/
theorem exists_lineToNode_eq (x : (node K m).left) : ∃ b y, (lineToNode K m b).left y = x := by
  let f : Over.mk ((node K m).left.fromSpecResidueField x ≫ (node K m).hom) ⟶ node K m :=
    Over.homMk ((node K m).left.fromSpecResidueField x) rfl
  let o : Spec ((node K m).left.residueField x) := IsLocalRing.closedPoint _
  have ho : f.left o = x := Scheme.fromSpecResidueField_apply x o
  have : IsDomain Γ((Over.mk ((node K m).left.fromSpecResidueField x ≫ (node K m).hom)).left, ⊤) :=
    (Scheme.ΓSpecIso ((node K m).left.residueField x)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain
      ((node K m).left.residueField x)
  have key (b : Bool) (g : Over.mk ((node K m).left.fromSpecResidueField x ≫ (node K m).hom) ⟶
      line K) (h : f = g ≫ lineToNode K m b) : ∃ b y, (lineToNode K m b).left y = x :=
    ⟨b, g.left o, Eq.trans (by rw [h]; rfl) ho⟩
  rcases eq_firstLine_or_eq_secondLine f with h | h
  · exact key false _ (h.trans (linePoint_comp_lineToNode_false _).symm)
  · exact key true _ (h.trans (linePoint_comp_lineToNode_true _).symm)

instance : GeometricallyConnected (node K m).hom := by
  refine geometricallyConnected_of_cover (lineToNode K m) exists_lineToNode_eq (fun _ => ?_)
    (firstLine 0) (fun _ => linePoint 0) fun b => ?_
  · exact geometricallyConnected_of_irreducible (𝔸(PUnit.{u + 1}; Spec (.of K)) ↘ Spec (.of K))
  · cases b
    · exact linePoint_comp_lineToNode_false 0
    · exact linePoint_comp_lineToNode_true 0

instance : GeometricallyConnected (curve K m).hom := by
  refine geometricallyConnected_of_cover (chart K m) (isOverCover_chart K m).exists_eq
    (fun _ => inferInstance) (firstLine 1 ≫ chart K m false)
    (fun b => bif b then secondLine 1 else firstLine 1) fun b => ?_
  cases b
  · rfl
  · have := firstLine_comp_chart (K := K) (m := m) (T := Over.mk (𝟙 (Spec (.of K)))) 1 false
    rw [inv_one, Units.val_one] at this
    exact this.symm

end TwoGon

end ComplementaryLemmas
