import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapHalves
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapSides
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ColourCover

/-!
# The sides of the corner in coloured curves

The cut circle with the colours of the cap, empty over the outer intervals, gives a map of the
sides of the corner into coloured curves: the two halves of the circle on the short edges, nothing
on the other sides.  On the left part the colours lie in the lower set.

## Main definitions

* `CobordismLow.Slices.circleSides`, `lowerSides`: the maps of the sides and of their left part.

## Main results

* `CobordismLow.Slices.lowerSides_comp_recolour`: the lower one is the restriction of the other.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.Local (Index pairIndex vertexMap cornerSides cornerLeft part part_mono)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismLow.Slices

/-- Two maps with the same vertices give the same member of a family without points over the
box. -/
theorem fieldBord_map_eq {n : ℕ} {D : FieldType n} {d d' : Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord D).obj d).obj L) {f f' : d ⟶ d'} (h₂ : f.2 = f'.2)
    (h : ∀ p ∈ (σ : StructuredFamily (fieldStructure D) _ _ L.unop).family.total,
      timeParam p ∉ ((σ : StructuredFamily (fieldStructure D) _ _ L.unop).family.intervals.reindex
        (fun i ↦ (f.2.unop i).toOrderHom) (𝟙 L.unop)).box) :
    ((fieldBord D).map f).app L σ = ((fieldBord D).map f').app L σ := by
  rw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply, ← h₂]
  refine reindex_eq_of_forall_notMem
    (σ : StructuredFamily (fieldStructure D) _ _ L.unop) _ _ _ _ fun p hp ↦ h p ?_
  simpa only [Canon.TopologicalSimplex.map_id, ContinuousMap.id_apply] using hp

/-- A map keeping no label leaves no point. -/
theorem notMem_map_of_forall_none {n : ℕ} {D : FieldType n} {d d' : Index n}
    {L : SimplexCategoryᵒᵖ} (f : d ⟶ d')
    (hf : ∀ γ, (Bridge.toCanonGamma.map f.1).toFun γ = none)
    (σ : ((fieldBord D).obj d).obj L) (p : Point n L.unop.len) :
    p ∉ (((fieldBord D).map f).app L σ :
      StructuredFamily (fieldStructure D) _ (fun i ↦ (d'.2.unop i).len) L.unop).family.total := by
  rw [Opens.fieldBord_map_apply]
  intro hp
  obtain ⟨β, -, γ, hγ, -⟩ := mem_iUnion.1 hp
  exact Option.some_ne_none β (hγ.symm.trans (hf γ))

/-- After forgetting the label no label is kept. -/
theorem toFun_dropLabel_comp {d : Index 2} {k : Fin 2 → SimplexCategory} (z : Index.mk 1 k ⟶ d)
    (γ) :
    (Bridge.toCanonGamma.map (dropLabel k ≫ z).1).toFun γ = none := by
  obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (Sites.colour_comp (dropLabel k) z).trans rfl

/-- The cut circle with the colours of the cap, under the cut edge. -/
def circleEdge : ((colouredFields Directions).obj (Index.mk 1 cutEdgeIndex)) _⦋0⦌ :=
  ((fieldBord (colouredFrameType Directions)).map circleRead).app (op ⦋0⦌)
    (circleVertex capColour)

/-- Its points lie on the circle. -/
theorem mem_circlePart_circleEdge {p : Point 1 0}
    (hp : p ∈ (circleEdge : StructuredFamily (fieldStructure (colouredFrameType Directions)) 1
      (fun i : Fin 1 ↦ (cutEdgeIndex i.castSucc).len) ⦋0⦌).family.total) :
    p ∈ circlePart 0 := by
  rw [circleEdge, Opens.fieldBord_map_apply] at hp
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨-, γ, -, hz, hsq⟩ := hβ
  exact ⟨hz, hsq⟩

/-- **The circle is empty over the outer intervals.** -/
theorem map_constEnd_circleEdge (e : Fin 2) :
    ((colouredFields Directions).map (constEnd e)).app _ circleEdge =
      ((colouredFields Directions).map (dropLabel cutEdgeIndex ≫ constEnd e)).app _ circleEdge := by
  refine fieldBord_map_eq (D := colouredFrameType Directions) (d := forgetLast.obj
    (Index.mk 1 cutEdgeIndex)) (f := forgetLast.map (constEnd e))
    (f' := forgetLast.map (dropLabel cutEdgeIndex ≫ constEnd e)) circleEdge ?_ fun p hp hb ↦ ?_
  · rfl
  · obtain ⟨-, ht⟩ := abs_le_one_of_mem_circlePart (mem_circlePart_circleEdge hp)
    obtain ⟨ht₀, ht₁⟩ := abs_le.1 ht
    obtain ⟨hl, hh⟩ := hb 0
    change 5 / 2 * ((min (min (2 * e.val) 2) 2 : ℕ) : ℝ) - 3 < p.1.2 0 at hl
    change p.1.2 0 < 5 / 2 * ((min (min (2 * e.val) 2) 2 : ℕ) : ℝ) - 2 at hh
    fin_cases e <;> norm_num at hl hh <;> linarith

/-- **The sides of the corner in coloured curves.** -/
def circleSides : (part cornerSides).toDiagram ⟶ colouredFields Directions :=
  Local.Sub.homOfLE (part_mono Local.cornerSides_le) ≫
    plainSides circleEdge map_constEnd_circleEdge

variable {U : Set Directions} {W : Local.Diagram 2}

/-- Reading colours in the whole space is injective. -/
theorem recolour_partColours_injective (d : Index 2) (L : SimplexCategoryᵒᵖ) :
    Function.Injective
      (((Functor.whiskerLeft forgetLast (recolour (partColours U))).app d).app L) :=
  have := mono_recolour (c := partColours U) Subtype.val_injective
  (mono_iff_injective _).1 inferInstance

/-- A map into coloured curves with colours in a set, as one into those coloured by the set. -/
def liftColour (f : W ⟶ colouredFields Directions)
    (h : ∀ d L (z : (W.obj d).obj L) p,
      (value (D := colouredFrameType Directions) ((f.app d).app L z) p).2 ∈ U) :
    W ⟶ colouredFields U where
  app d :=
    { app := fun L ↦ ↾fun z ↦ restrictColour (U := U) ((f.app d).app L z) (h d L z)
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        recolour_partColours_injective d L' ((recolour_restrictColour _ (h d L' _)).trans
          ((NatTrans.naturality_apply (f.app d) g z).trans
            ((congrArg (((colouredFields Directions).obj d).map g)
              (recolour_restrictColour _ (h d L z)).symm).trans
              (NatTrans.naturality_apply
                ((Functor.whiskerLeft forgetLast (recolour (partColours U))).app d) g _).symm))) }
  naturality d d' g := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    recolour_partColours_injective d' L ((recolour_restrictColour _ (h d' L _)).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality g) L) z).trans
        ((congrArg (((colouredFields Directions).map g).app L)
          (recolour_restrictColour _ (h d L z)).symm).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            ((Functor.whiskerLeft forgetLast (recolour (partColours U))).naturality g) L) _).symm)))

/-- It is the map, read in the whole space. -/
theorem liftColour_comp_recolour (f : W ⟶ colouredFields Directions)
    (h : ∀ d L (z : (W.obj d).obj L) p,
      (value (D := colouredFrameType Directions) ((f.app d).app L z) p).2 ∈ U) :
    liftColour f h ≫ Functor.whiskerLeft forgetLast (recolour (partColours U)) = f :=
  NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    recolour_restrictColour _ (h d L z))

/-- On top of the left part the circle has no point of time one. -/
theorem not_box_one {d : Index 2} {z : Index.mk 1 pairIndex ⟶ d} (hz : Local.face z ∈ cornerLeft)
    (htop : OnTop z) (hl : (0 : Fin 1) ∈ (Local.face z).2)
    (hlo : 5 / 2 * ((min (min ((vertexMap z 0 0).val - 1) 2) 2 : ℕ) : ℝ) - 3 < 1)
    (hhi : 1 < 5 / 2 * ((min (min ((vertexMap z 0 (Fin.last _)).val - 1) 2) 2 : ℕ) : ℝ) - 2) :
    False := by
  obtain ⟨⟨⟨hw, -⟩, h13⟩, h23⟩ := hz
  have h1 : (1 : Fin 3) ∈ (Local.face z).1 1 := by
    obtain ⟨j, hj⟩ := Local.face_nonempty z 1
    exact htop.mem hj ▸ hj
  have hab := (vertexMap z 0).monotone (Fin.zero_le (Fin.last _))
  have hu : vertexMap z 0 0 ∈ (Local.face z).1 0 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hv : vertexMap z 0 (Fin.last _) ∈ (Local.face z).1 0 :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  generalize vertexMap z 0 0 = u at hlo hu hab
  generalize vertexMap z 0 (Fin.last _) = v at hhi hv hab
  change Fin 4 at u v
  fin_cases v <;> fin_cases u <;> norm_num at hlo <;> norm_num at hhi
  all_goals first
    | exact absurd hab (by decide)
    | exact (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))) (hw.1.1 hu)
    | exact h13 ⟨hl, Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv),
        Finset.singleton_subset_iff.2 h1⟩
    | exact h23 ⟨hl, Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv),
        Finset.singleton_subset_iff.2 h1⟩

/-- Over the left part the circle has colours in the lower set. -/
theorem circleSides_mem_lowerDirections {d : Index 2} {L : SimplexCategoryᵒᵖ}
    (z : ((part cornerLeft).toDiagram.obj d).obj L) :
    ∀ p, (value (D := colouredFrameType Directions)
      (((Local.Sub.homOfLE (part_mono Local.cornerLeft_le) ≫ circleSides).app d).app L z) p).2 ∈
        lowerDirections := by
  let P : ((colouredFields Directions).obj d).obj L → Prop := fun σ ↦
    ∀ p, (value (D := colouredFrameType Directions) σ p).2 ∈ lowerDirections
  show P _
  rw [show ((Local.Sub.homOfLE (part_mono Local.cornerLeft_le) ≫ circleSides).app d).app L z =
    _ from sidesAt_app circleEdge (plainExtension circleEdge)
      (map_topTriangle_plainExtension circleEdge) map_constEnd_circleEdge
      (⟨z.1, Local.cornerSides_le (Local.cornerLeft_le z.2)⟩ :
        ((part Local.cornerBoundary).toDiagram.obj d).obj L)]
  unfold sidesValue
  split
  case isFalse =>
    exact fun p ↦ absurd p.2 (notMem_map_of_forall_none (forgetLast.map (dropLabel pairIndex ≫ _))
      (toFun_dropLabel_comp _) _ p.1)
  case isTrue htop =>
    show P (((fieldBord (colouredFrameType Directions)).map
      (forgetLast.map (clipTop ≫ (z.1 : Index.mk 1 pairIndex ⟶ d)))).app L
        (((colouredFields Directions).obj (Index.mk 1 cutEdgeIndex)).map
          (SimplexCategory.const L.unop ⦋0⦌ 0).op circleEdge))
    rw [Opens.fieldBord_map_apply]
    rintro ⟨p, hp⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    obtain ⟨hb, γ, hγ, hq⟩ := hβ
    obtain ⟨-, γ', -, hq'⟩ := hq
    obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hl : (0 : Fin 1) ∈ (Local.face (z.1 : Index.mk 1 pairIndex ⟶ d)).2 :=
      (Sites.isSome_colour_iff _).1 (Option.isSome_iff_exists.2 ⟨β, hγ⟩)
    have hc := mem_circlePart_circleEdge (circleEdge.1.mem_total_of_mem_part hq')
    obtain ⟨hlo, hhi⟩ := hb 0
    show (![p.1.2 0, p.1.1 0] : Fin 2 → ℝ) 0 < 0 ∨ (![p.1.2 0, p.1.1 0] : Fin 2 → ℝ) 1 ≠ 0
    by_cases hx : p.1.1 0 = 0
    swap
    · exact Or.inr hx
    refine Or.inl (show p.1.2 0 < 0 from ?_)
    have hsq : p.1.1 0 ^ 2 + p.1.2 0 ^ 2 = 1 := hc.2
    have hneg : p.1.2 0 = -1 ∨ p.1.2 0 = 1 := by
      rw [hx] at hsq
      exact (sq_eq_one_iff.1 (by linarith)).symm
    rcases hneg with h | h
    · linarith
    exfalso
    change 5 / 2 * ((min (min ((vertexMap (z.1 : Index.mk 1 pairIndex ⟶ d) 0 0).val - 1) 2) 2 : ℕ) :
      ℝ) - 3 < p.1.2 0 at hlo
    change p.1.2 0 < 5 / 2 * ((min (min ((vertexMap (z.1 : Index.mk 1 pairIndex ⟶ d) 0
      (Fin.last _)).val - 1) 2) 2 : ℕ) : ℝ) - 2 at hhi
    exact not_box_one z.2 htop hl (h ▸ hlo) (h ▸ hhi)

/-- **The left part of the sides in coloured curves with colours in the lower set.** -/
def lowerSides : (part cornerLeft).toDiagram ⟶ colouredFields lowerDirections :=
  liftColour (Local.Sub.homOfLE (part_mono Local.cornerLeft_le) ≫ circleSides)
    fun _ _ z ↦ circleSides_mem_lowerDirections z

/-- **The lower one is the restriction of the other.** -/
theorem lowerSides_comp_recolour :
    lowerSides ≫ Functor.whiskerLeft forgetLast (recolour (partColours lowerDirections)) =
      Local.Sub.homOfLE (part_mono Local.cornerLeft_le) ≫ circleSides :=
  liftColour_comp_recolour _ _

end CobordismLow.Slices
