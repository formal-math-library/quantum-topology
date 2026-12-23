import Canon.CobordismGeneral.Values.Proofs.Pairs.Homotopy
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.EdgeFibre
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPoints
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CirclePairing
import Canon.CobordismProgram.Wall.Proofs.Base.Halves
import Canon.CobordismProgram.Wall.Proofs.Base.Two.Ends

/-!
# The ends of edges in the upper half as maps into both halves

In dimension one an object has no point on the wall, so the ends of every edge of the upper half
lie in both halves.  Hence an edge gives a cap over the overlap, and the pairs
form depends only on the component of the edge.

## Main definitions

* `CobordismProgram.Walls.endsLift x`: the ends of an edge, in both halves.

## Main results

* `CobordismProgram.Walls.mem_inBothHalves_point`: objects of the upper half are in both halves.
* `CobordismProgram.Walls.isPairsForm_endsLift_of_π₀_eq`: the pairs form along a component.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism CobordismLow
open CobordismLow.DimensionOne (Index endsPart endFaces pointEmb faceHom face)
open CobordismLow.Local (Sub insertParam)
open CobordismLow.Slices (elementMap elementHomotopy ι_elementHomotopy)
open CobordismGeneral.Values (IsPairsForm)
open MonoidalCategory (tensorRight)

noncomputable section

namespace CobordismProgram.Walls

/-- The sliced walls of both halves in dimension one. -/
abbrev bothSlices : Sub (Opens.fieldBord (CobordismGeneral.Slices.slicedType 1)) :=
  slicedWallSubOn (InBothHalves (k := 0))

/-- The sliced walls of the upper half in dimension one. -/
abbrev upperSlices : Sub (Opens.fieldBord (CobordismGeneral.Slices.slicedType 1)) :=
  slicedWallSubOn (InWallHalf (k := 0) 1)

/-- Both halves in the upper one. -/
abbrev bothToUpper : bothSlices.toDiagram ⟶ upperSlices.toDiagram :=
  Sub.homOfLE (slicedWallSubOn_inBothHalves_le 0)

/-- **Objects of the upper half are off the wall**, as a member crosses it off the intervals. -/
theorem mem_inBothHalves_point {m : ℕ} {L : SimplexCategoryᵒᵖ}
    (x : (upperSlices.toDiagram.obj (Index.mk m 0)).obj L) : bothSlices.Mem x.1 := by
  obtain ⟨ht, hi, hc⟩ := x.2
  exact ⟨ht, hi, fun q ↦
    ⟨hc q, Or.inl (wallCoord_ne_zero_of_object (k := fun _ ↦ 0) rfl x.1 ht q)⟩⟩

/-- **The ends of an edge lie in both halves.** -/
theorem mem_inBothHalves_ends {d : Index} {L : SimplexCategoryᵒᵖ}
    (f : (endsPart.toDiagram.obj d).obj L)
    (x : (upperSlices.toDiagram.obj (Index.mk 1 1)).obj L) :
    bothSlices.Mem ((upperSlices.toDiagram.map (show Index.mk 1 1 ⟶ d from f.1)).app L x).1 := by
  have key : ∀ {d' : Index} (u : Index.mk 1 1 ⟶ d'),
      bothSlices.Mem ((upperSlices.toDiagram.map u).app L x).1 → ∀ g : d' ⟶ d, u ≫ g = f.1 →
        bothSlices.Mem ((upperSlices.toDiagram.map (show Index.mk 1 1 ⟶ d from f.1)).app L x).1 :=
    fun u h g e ↦ by
      rw [show (show Index.mk 1 1 ⟶ d from f.1) = u ≫ g from e.symm]
      rw [Functor.map_comp, NatTrans.comp_app_apply]
      exact bothSlices.mem_app g h
  have hvertex : ∀ j : Fin 2, (face (d := d) f.1).1 ⊆ {j} →
      bothSlices.Mem ((upperSlices.toDiagram.map (show Index.mk 1 1 ⟶ d from f.1)).app L x).1 :=
    fun j hj ↦ by
      obtain ⟨g, hg⟩ := DimensionOne.exists_faceHom_comp (d := d) (pointEmb j)
        (Function.Embedding.refl (Fin 1)) (f := f.1)
        ⟨fun a ha ↦ Finset.mem_map.2
            ⟨0, Finset.mem_univ _, (Finset.mem_singleton.1 (hj ha)).symm⟩,
          fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
      exact key _ (mem_inBothHalves_point _) g hg
  rcases DimensionOne.mem_endFaces.1 f.2 with h | h | h
  · let l : Fin 0 ↪ Fin 1 := ⟨Fin.elim0, fun a ↦ a.elim0⟩
    obtain ⟨g, hg⟩ := DimensionOne.exists_faceHom_comp (d := d) (RelEmbedding.refl _) l (f := f.1)
      ⟨fun a _ ↦ Finset.mem_map.2 ⟨a, Finset.mem_univ _, rfl⟩,
        fun β hβ ↦ absurd (Subsingleton.elim β 0 ▸ hβ) h⟩
    refine key _ ?_ g hg
    obtain ⟨ht, hi, -⟩ := ((upperSlices.toDiagram.map (faceHom (RelEmbedding.refl _) l)).app L x).2
    refine ⟨ht, hi, fun q ↦ ?_⟩
    obtain ⟨β, -⟩ := Set.mem_iUnion.1 q.2
    exact Fin.elim0 β
  · exact hvertex 0 h
  · exact hvertex 1 h

/-- The ends of an edge, in both halves. -/
def endsLift (x : (upperSlices.toDiagram.obj (Index.mk 1 1)) _⦋0⦌) :
    endsPart.toDiagram ⟶ bothSlices.toDiagram :=
  Sub.lift (endsPart.ι ≫ elementMap x ≫ upperSlices.ι) bothSlices fun {_ l} z ↦
    mem_inBothHalves_ends z
      ((upperSlices.toDiagram.obj (Index.mk 1 1)).map
        (SimplexCategory.const l.unop ⦋0⦌ 0).op x)

/-- The ends of an edge are its ends. -/
theorem endsLift_comp (x : (upperSlices.toDiagram.obj (Index.mk 1 1)) _⦋0⦌) :
    endsLift x ≫ bothToUpper = endsPart.ι ≫ elementMap x :=
  (cancel_mono upperSlices.ι).1 rfl

/-- The pairs form does not depend on how the ends are read. -/
theorem IsPairsForm.congr_cap {O B N T Z : Local.Diagram 1} {v v' : O ⟶ N} {i : O ⟶ B}
    {a : N ⟶ T} [Mono a] {c c' : B ⟶ T} {w : v ≫ a = i ≫ c}
    {U : Set (SSet.π₀ (Canon.mapSpace B Z))}
    (h : IsPairsForm w U) (hc : c = c') (w' : v' ≫ a = i ≫ c') : IsPairsForm w' U := by
  subst hc
  obtain rfl : v = v' := (cancel_mono a).1 (w.trans w'.symm)
  exact h

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- **The pairs form of all caps depends only on the component of the edge.** -/
theorem isPairsForm_endsLift_of_π₀_eq (hD : IsSymmetricMonoidalComplete D)
    {x y : (upperSlices.toDiagram.obj (Index.mk 1 1)) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (hx : IsPairsForm (Z := Local.model D) (endsLift_comp x) Set.univ) :
    IsPairsForm (Z := Local.model D) (endsLift_comp y) Set.univ := by
  suffices IsPairsForm (Z := Local.model D) (endsLift_comp x) Set.univ ↔
      IsPairsForm (Z := Local.model D) (endsLift_comp y) Set.univ from this.1 hx
  clear hx
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'
  | rel a b e =>
    obtain ⟨e⟩ := e
    let H := elementHomotopy e.edge
    let G := Sub.lift (Functor.whiskerRight endsPart.ι (tensorRight (Δ[1] : SSet.{0})) ≫ H ≫
      upperSlices.ι) bothSlices fun {_ l} z ↦ mem_inBothHalves_ends z.1
        ((SSet.yonedaEquiv.symm e.edge).app l z.2)
    have hG : G ≫ bothToUpper = Functor.whiskerRight endsPart.ι (tensorRight Δ[1]) ≫ H :=
      (cancel_mono upperSlices.ι).1 rfl
    let s (j : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm j
    have hw (j : Fin 2) : (insertParam endsPart.toDiagram (s j) ≫ G) ≫ bothToUpper =
        endsPart.ι ≫ insertParam _ (s j) ≫ H := by
      rw [Category.assoc, hG, ← Category.assoc, ← Category.assoc,
        Local.insertParam_naturality endsPart.ι (s j)]
    have h₀ : insertParam _ (s 0) ≫ H = elementMap a :=
      NatTrans.ext (funext fun d ↦ (ι_elementHomotopy e).1 d)
    have h₁ : insertParam _ (s 1) ≫ H = elementMap b :=
      NatTrans.ext (funext fun d ↦ (ι_elementHomotopy e).2 d)
    constructor <;> intro hP
    · exact IsPairsForm.congr_cap ((IsPairsForm.congr_cap hP h₀.symm (hw 0)).of_path hD H G hG
        (s 0) (s 1) (hw 1)) h₁ _
    · exact IsPairsForm.congr_cap ((IsPairsForm.congr_cap hP h₁.symm (hw 1)).of_path hD H G hG
        (s 1) (s 0) (hw 0)) h₀ _

end CobordismProgram.Walls
