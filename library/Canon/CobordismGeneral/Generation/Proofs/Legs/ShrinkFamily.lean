import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisClasses
import Canon.CobordismGeneral.Generation.Proofs.Legs.BlowBounded
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarFrames
import Canon.CobordismGeneral.Generation.Proofs.Legs.SqueezedScale
import Canon.CobordismGeneral.Generation.Proofs.Star.Chart
import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates

/-!
# The families of the stages of a shrink

A chart of a star family gives at every stage of a shrink across its axis labelled families: the
patches of the blown positions with the scaled times, each point with the colour and the label of
its scaled point and the frame carried along the shrink.  The union of the patches is one patch of
the whole family.

## Main definitions

* `CobordismGeneral.Generation.BirthChart.colourSet`: the points of one colour.
* `CobordismGeneral.Generation.BirthChart.shrinkFrame`, `shrinkTag`, `shrinkPatches`: the patches.
* `CobordismGeneral.Generation.BirthChart.shrinkFamily`: the labelled families.

## Main results

* `CobordismGeneral.Generation.BirthChart.isPlaced_shrinkPatches`.
* `CobordismGeneral.Generation.BirthChart.isPatchOf_shrinkFamily`, `value_shrinkFamily`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (gridOf IsPatchOf coordinateFrame coordinateValue)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.Generation.BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ)

/-- The coordinates of the points of one colour. -/
def colourSet (β : Fin m) : Set (Coord (j + 2) × Canon.TopologicalSimplex a.len) :=
  {q | q ∈ C.dom ∧ inclPoint C.size (C.map q, q.2) ∈ σ.family.part β}

/-- Two colours share no coordinates. -/
theorem pairwise_disjoint_colourSet : Pairwise (Function.onFun Disjoint C.colourSet) :=
  fun _ _ h ↦ disjoint_left.2 fun _ hq hq' ↦ disjoint_left.1 (σ.family.disjoint h) hq.2 hq'.2

/-- Every point of the chart has a colour. -/
theorem dom_subset_iUnion_colourSet : C.dom ⊆ ⋃ β, C.colourSet β := fun q hq ↦ by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.isPatch.mem_inter hq).2
  exact mem_iUnion.2 ⟨β, hq, hβ⟩

/-- The coordinates of one colour form an open set. -/
theorem isOpen_colourSet (β : Fin m) : IsOpen (C.colourSet β) := by
  set others : Set (Point (j + 2) a.len) := ⋃ γ ∈ {γ | γ ≠ β}, closure (σ.family.part γ)
  have hO : IsOpen othersᶜ :=
    ((Set.toFinite _).isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl
  have e : C.colourSet β = C.dom ∩ (fun q ↦ inclPoint C.size (C.map q, q.2)) ⁻¹' othersᶜ := by
    ext q
    refine ⟨fun hq ↦ ⟨hq.1, fun hm ↦ ?_⟩, fun ⟨hq, hm⟩ ↦ ⟨hq, ?_⟩⟩
    · obtain ⟨γ, hγ, hc⟩ := mem_iUnion₂.1 hm
      exact disjoint_left.1 (σ.family.disjoint (Ne.symm hγ)) hq.2
        ((σ.family.isBordismFamily γ).isClosed _ hc
          ((σ.family.isBordismFamily β).mem_box _ hq.2))
    · obtain ⟨γ, hγ⟩ := mem_iUnion.1 (C.isPatch.mem_inter hq).2
      obtain rfl : γ = β := by_contra fun hne ↦ hm (mem_biUnion (x := γ) hne (subset_closure hγ))
      exact hγ
  rw [e]
  exact ((continuous_inclPoint C.size).comp_continuousOn
    (C.isPatch.smooth.continuousOn.prodMk continuousOn_snd)).isOpen_inter_preimage C.isPatch.isOpen
      hO

/-- The positions of a chart are bounded. -/
theorem isBounded_map_fst : Bornology.IsBounded ((fun q ↦ (C.map q).1) '' C.dom) := by
  refine Bornology.forall_isBounded_image_eval_iff.1 fun c ↦ ?_
  refine (Bornology.forall_isBounded_image_eval_iff.2
    σ.family.isBordismFamily_total.bounded (c : ℕ)).subset ?_
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, (C.isPatch.mem_inter hq).2, rfl⟩, ?_⟩
  have hc : (c : ℕ) < C.size := c.2
  simp [inclPoint_eq, inclLinear, hc]

variable {R : Type} [TopologicalSpace R] (S : BlowStage (Canon.TopologicalSimplex a.len) R)
  (D : MovingGrid (Canon.TopologicalSimplex a.len) k)

/-- The frames of the stages: those of the family at the scaled points, carried along the
shrink. -/
def shrinkFrame (z : Coord (j + 2) × R) : Fin (j + 2) → Coord (j + 2) :=
  blowFrame p (Fin.last j).castSucc C.map (coordinateFrame σ C.map)
    (z.1, S.base z.2, S.scale z.2)

/-- The labels of the stages: those of the family at the scaled points. -/
def shrinkTag (_ : Fin m) (z : Coord (j + 2) × R) : Fin (j + 2) → Coord (j + 2) :=
  (coordinateValue σ C.map (axisScale p (S.scale z.2) z.1, S.base z.2)).2

/-- The patches of the stages over intervals. -/
abbrev shrinkPatches : Patches R (j + 2) m :=
  blowPatches p C.map C.func S D C.dom C.colourSet (C.shrinkFrame S)

/-- The frames of the stages are continuous. -/
theorem continuousOn_shrinkFrame :
    ContinuousOn (C.shrinkFrame S) (blowSpan p C.map C.func S D C.dom) :=
  (continuousOn_blowFrame p (Fin.last j).castSucc C.isPatch.isOpen C.isPatch.smooth C.time_axis
    C.isPatch.injective_fibreDeriv C.isPatch.continuousOn_frame).comp
    (f := fun z : Coord (j + 2) × R ↦ (z.1, S.base z.2, S.scale z.2)) (by fun_prop)
    fun _ hz ↦ hz.1

/-- The labels of the stages are continuous. -/
theorem continuousOn_shrinkTag (β : Fin m) :
    ContinuousOn (C.shrinkTag S β) ((C.shrinkPatches S D).dom β) :=
  (continuous_snd.comp_continuousOn C.isPatch.continuousOn_coordinateValue).comp
    continuous_scaledPoint.continuousOn fun _ hz ↦ hz.2.1

variable [T2Space R] {S D}

/-- **The patches of the stages are placed.** -/
theorem isPlaced_shrinkPatches
    (hD : IsAxisSqueeze p (gridOf σ.family.intervals) D C.dom C.func)
    (hfac : ∀ w, S.scale w = 1 ∨
      IsScaleFactor p D (fun q ↦ (C.map q).2) C.func (S.factor w) (S.base w)) :
    (C.shrinkPatches S D).IsPlaced (D.comap S.base) :=
  haveI : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  isPlaced_blowPatches C.isAxisPatch C.isPatch.smooth hD C.isPatch.injOn
    C.isPatch.injective_fibreDeriv hfac C.isOpen_colourSet C.pairwise_disjoint_colourSet
    C.dom_subset_iUnion_colourSet (C.continuousOn_shrinkFrame S D)
    (fun _ hz ↦ linearIndependent_blowFrame p (Fin.last j).castSucc C.isPatch.isOpen
      C.isPatch.smooth C.time_axis C.isPatch.injective_fibreDeriv hz.1
      (C.isPatch.linearIndependent_coordinateFrame hz.1.2))
    (C.isAxisPatch.isBounded_blowParam hD C.isPatch.smooth C.isBounded_map_fst S)

variable (hS : (C.shrinkPatches S D).IsPlaced (D.comap S.base)) {b : SimplexCategory}
  (g : C(Canon.TopologicalSimplex b.len, R))

/-- **The families of the stages.** -/
def shrinkFamily : StructuredFamily (fieldStructure (labelType (j + 2))) m k b :=
  Sites.labelled hS (C.continuousOn_shrinkTag S D) g

/-- The points of the family of a stage are those over the squeezed intervals. -/
theorem mem_shrinkFamily_iff (x : Point (j + 2) b.len) :
    x ∈ (C.shrinkFamily hS g).family.total ↔ ∃ u, (u, g x.2) ∈ blowSpan p C.map C.func S D C.dom ∧
      inclLinear (j + 2) (blowCoords j C.size) (blowParam p C.map C.func S (u, g x.2)) = x.1 := by
  refine (hS.mem_total_family_iff g x).trans ⟨fun ⟨_, u, hu, he⟩ ↦ ⟨u, hu.1, he⟩, ?_⟩
  rintro ⟨u, hu, he⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.dom_subset_iUnion_colourSet hu.1.2)
  exact ⟨β, u, ⟨hu, hβ⟩, he⟩

/-- **One patch has all points of the family of a stage.** -/
theorem isPatchOf_shrinkFamily : IsPatchOf (C.shrinkFamily hS g).family.total univ
    {q | (q.1, g q.2) ∈ blowSpan p C.map C.func S D C.dom}
    (fun q ↦ blowParam p C.map C.func S (q.1, g q.2)) where
  isOpen := (isOpen_blowSpan C.isAxisPatch C.isPatch.smooth D).preimage
    (f := fun q : Coord (j + 2) × Canon.TopologicalSimplex b.len ↦ (q.1, g q.2)) (by fun_prop)
  smooth := ((isSmoothAlongFibres_blowParam (S := S) C.isAxisPatch C.isPatch.smooth).pullback
    g.continuous).mono fun _ hq ↦ hq.1
  injOn q hq q' hq' e := by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨q₁', q₂'⟩ := q'
    obtain rfl : q₂ = q₂' := e₂
    exact Prod.ext (injOn_blowParam C.isAxisPatch C.isPatch.smooth C.isPatch.injOn
      C.isPatch.injective_fibreDeriv hq.1 hq'.1 e₁) rfl
  injective_fibreDeriv q hq :=
    injective_fibreDeriv_blowParam C.isAxisPatch C.isPatch.smooth C.isPatch.injective_fibreDeriv
      (z := (q.1, g q.2)) hq.1
  image_eq := Set.ext fun x ↦ by
    rw [univ_inter, C.mem_shrinkFamily_iff hS g x]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q.1, ?_, ?_⟩ <;> simp only [inclPoint_eq]
      exact hq
    · rintro ⟨u, hu, he⟩
      refine ⟨(u, x.2), hu, ?_⟩
      simp only [inclPoint_eq]
      exact Prod.ext he rfl

/-- **The value of the family of a stage**: the pushed frame and the label of the scaled point. -/
theorem value_shrinkFamily (x : (C.shrinkFamily hS g).family.total) {u : Coord (j + 2)}
    (hu : (u, g x.1.2) ∈ blowSpan p C.map C.func S D C.dom)
    (he : inclLinear (j + 2) (blowCoords j C.size) (blowParam p C.map C.func S (u, g x.1.2)) =
      x.1.1) :
    value (C.shrinkFamily hS g) x =
      ((fun i ↦ inclLinear (j + 2) (blowCoords j C.size)
          (fibreDeriv (blowParam p C.map C.func S) (u, g x.1.2)
            (C.shrinkFrame S (u, g x.1.2) i))),
        (coordinateValue σ C.map (axisScale p (S.scale (g x.1.2)) u, S.base (g x.1.2))).2) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.dom_subset_iUnion_colourSet hu.1.2)
  exact Sites.value_labelled hS (C.continuousOn_shrinkTag S D) g x (i := β) ⟨hu, hβ⟩ he

end CobordismGeneral.Generation.BirthChart
