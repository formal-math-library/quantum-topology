/-
The coloured surfaces of the levels cut at the ends of a slab, and their surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ConstantSection
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Cut
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutTangents
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlideColours
import Canon.Lemmas.FusionFieldTheory.Closed.AvoidingCells
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyMap
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeTransport

/-!
# The cut coloured levels

The planar surface of a level, cut at the two ends of a slab, is coloured by the colours with two
loops at the slab. Its part before the slab sees the tuple alone, the part along the slab the two
loops alone, and the part after the slab and the four slices none of them. On the slab the two
loops slide off to constant ones along a path which is still at the end of the slab. All this only uses that the
points of the surface lie over the plane of the handlebody, so it holds for every planar surface
cut at the slab. So the lines of the cut levels, and their images under natural surfaces, have
four values, long faces exactly those of the coloured levels, parts depending on the same data, and on the slab paths to the parts
without loops.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.exists_slabCut`: the cut level.
* `FusionFieldTheory.Handles.Tower.IsSlideFrom`: the slide at the start of the slab, which sees
  only the slice there.
* `FusionFieldTheory.Handles.Tower.IsSlabCut.exists_colouredCuts`: **the cut colours.**
* `FusionFieldTheory.Handles.Tower.IsSlabCut.exists_cutLines`: **their lines, and the slides.**
* `FusionFieldTheory.Handles.Tower.IsSlabCut.exists_cutPoints`: **their surfaces.**
-/

open Bundle Set CategoryTheory MonoidalCategory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge
open Surface.StandardModel (centre radius)
open scoped Manifold

noncomputable section

namespace FusionFieldTheory.Handles

/-- The point of the plane of `x` and `y` under a point of a level. -/
def planePoint (y : TotalInf 2 0) : ℂ := ⟨y.2.1 1, y.2.1 0⟩

/-- The point of the plane is continuous. -/
theorem continuous_planePoint : Continuous planePoint := by
  have h : ∀ i, Continuous fun y : TotalInf 2 0 => y.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h 1).prodMk (h 0))

namespace Tower.LevelChains

/-- The edge of a cut level along the slab. -/
abbrev middleEdge : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe (1 : Fin 4) 2 (by decide)

end Tower.LevelChains

namespace Tower

open CosliceTwo Stabilise
open LevelChains (middleEdge)

/-- The colour with two loops of a cut surface, on its points. -/
def cutColour {g : ℕ} {B : Type} [TopologicalSpace B] {b₀ : B} (a : ℝ) (L : Fin g → Path b₀ b₀)
    (i : Fin g) (p m : Path b₀ b₀) (y : TotalInf 2 0) : B :=
  pairColour a L i p m (planePoint y)

/-- The slide of the two loops on the points of a path of plane surfaces, at the time of the
point. -/
def slideTime {g : ℕ} {B : Type} [TopologicalSpace B] {b₀ : B} (a : ℝ) (i : Fin g)
    (p m : Path b₀ b₀) (y : TotalInf 2 1) : B :=
  slideColour a i p m (y.2.2.1 1, planePoint (TotalInf.map (fun _ => 0) y))

variable {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
  {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} {M : SlabMargins σ lam c η}
  {B : Type} [TopologicalSpace B] {b₀ : B} {a : ℝ}

/-- The slice of a cut surface at the start of its slab. -/
abbrev firstSlice (q : (lengthCells (planar E) ⦋3⦌) _⦋0⦌) :
    (lengthCells (planar E) ⦋0⦌) _⦋0⦌ :=
  (((planar E).obj (1 : ℕ)).map
    (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op).app (op ⦋0⦌)
      ((((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom middleEdge)).op).app
        (op ⦋0⦌) q)

/-- A path of cells of lines at a slice is **the slide from the slice** when it is the path of the
slide of the two loops on the constant path at the slice. It then depends on the slice alone. -/
def IsSlideFrom (a : ℝ) (i : Fin g) (p m : Path b₀ b₀) (R : (lengthCells (planar E) ⦋0⦌) _⦋0⦌)
    (γ : Δ[1] ⟶ lengthCells (colouredPlanar E B) ⦋0⦌) : Prop :=
  ∃ hc, γ = SSet.yonedaEquiv.symm
    ((StableStrTuple.spatial (fun _ : Fin 2 => 0) R).colour (slideTime a i p m) hc)

/-- There is one slide from a slice. -/
theorem IsSlideFrom.unique {i : Fin g} {p m : Path b₀ b₀}
    {R : (lengthCells (planar E) ⦋0⦌) _⦋0⦌} {γ γ' : Δ[1] ⟶ lengthCells (colouredPlanar E B) ⦋0⦌}
    (h : IsSlideFrom a i p m R γ) (h' : IsSlideFrom a i p m R γ') : γ = γ' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- **A surface cut at a slab.** The planar surface `P` has the refinement `q` of radius `r` at
the two ends of the slab `i`, whose points avoid the intervals of the direction of the loops, and
its points lie over the plane of the handlebody, between the intervals of the second direction. -/
structure IsSlabCut (i : Fin g) (r : ℝ)
    (P : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
    (q : (lengthCells (planar E) ⦋3⦌) _⦋0⦌) : Prop where
  pos : 0 < r
  intervals : ∃ (hr : 0 < r) (hab : centre g i - halfWidth g ≤ centre g i + halfWidth g)
    (h₀ : ∀ s, (P.1.1 1).b 0 s ≤ centre g i - halfWidth g - r)
    (h₁ : ∀ s, centre g i + halfWidth g + r ≤ (P.1.1 1).a (Fin.last _) s),
    q.1.1 = cutIntervals P.1.1 hr hab h₀ h₁
  graph : q.1.2 = P.1.2
  long : (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom cutEdge)).op).app (op ⦋0⦌)
    q = P
  avoids : AvoidsIntervals (k := 1) (m := 1) q
  inDomain : MapsTo planePoint (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (P.1.2 0))
    (planarDomain g)
  between : ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (P.1.2 0),
    (P.1.1 1).b 0 y.2.2 ≤ y.2.1 1 ∧ y.2.1 1 ≤ (P.1.1 1).a (Fin.last _) y.2.2

/-- **The cut level.** The planar surface of a level is a surface cut at every slab. -/
theorem LevelChains.exists_slabCut (T : LevelChains φ φ' hΦ M) (l : Fin (g + 1)) (i : Fin g) :
    ∃ q, IsSlabCut i T.ε (T.p l) q := by
  have hc : ∀ β, ContinuousOn (fun _ : TotalInf 2 0 => PUnit.unit.{1})
      (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 β)) := fun _ => continuousOn_const
  obtain ⟨hab, h₀, h₁, q, hI, hG, hlong⟩ := T.exists_cutPlanar l i
    (q := StableStrTuple.colour (T.p l) _ hc) (StableStrTuple.forgetColour_colour _ _ hc)
  have hG' : (StableStrTuple.forgetColour q).1.2 = (T.p l).1.2 := funext fun β =>
    (congrArg (GraphInf.forgetColour '' ·) (congrFun hG β)).trans
      (congrFun (congrArg (fun t => t.1.2) (StableStrTuple.forgetColour_colour _ _ hc)) β)
  refine ⟨StableStrTuple.forgetColour q, T.pos, ⟨T.pos, hab, h₀, h₁, hI⟩, hG',
    (StableStrTuple.forgetColour_reindex _ q).symm.trans ((congrArg _ hlong).trans
      (StableStrTuple.forgetColour_colour _ _ hc)), ?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine avoidsIntervals_cutRefinement (m := 0) (p := T.p l) ?_ (congrFun hI 0) hG'
    intro y hy j hj k
    obtain ⟨z, rfl⟩ := (T.support l).le hy
    obtain ⟨hb, ha⟩ := T.between l z j
    have hlen : (loopIndex 2 (n := 0) (zeroIndex 0) j).len = 1 := by fin_cases j <;> rfl
    rcases (show (k : ℕ) = 0 ∨ (k : ℕ) = (loopIndex 2 (n := 0) (zeroIndex 0) j).len by
      have h : (k : ℕ) < (loopIndex 2 (n := 0) (zeroIndex 0) j).len + 1 := k.2
      omega) with hk | hk
    · obtain rfl : k = 0 := Fin.ext hk
      exact Or.inr hb.le
    · obtain rfl : k = Fin.last _ := Fin.ext hk
      exact Or.inl ha.le
  · obtain ⟨z, rfl⟩ := (T.support l).le hy
    exact (handleShadow g (T.inHandlebody l z)).2
  · obtain ⟨z, rfl⟩ := (T.support l).le hy
    exact ⟨(T.between l z 1).1.le, (T.between l z 1).2.le⟩

/-- The colour of a level is the colour of the handlebody on its surface. -/
theorem LevelChains.cutColour_surfacePoints (T : LevelChains φ φ' hΦ M) (ha : 0 < a)
    (har : a < radius g) (L : Fin g → Path b₀ b₀) (i : Fin g) (p m : Path b₀ b₀) (l : Fin (g + 1))
    (z : (T.S l).carrier) :
    cutColour a L i p m (surfacePoints (T.coords l) z) =
      (pairHandleColour ha har L i p m).comp (T.inHandlebody l) z :=
  rfl

namespace IsSlabCut

variable {i : Fin g} {r : ℝ}
  {P : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {q : (lengthCells (planar E) ⦋3⦌) _⦋0⦌} (h : IsSlabCut i r P q)
include h

/-- The colour of a cut surface is continuous on its points. -/
theorem continuousOn_cutColour (ha : 0 < a) (har : a < radius g) (L : Fin g → Path b₀ b₀)
    (p m : Path b₀ b₀) (β : Fin 1) :
    ContinuousOn (cutColour a L i p m)
      (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (P.1.2 β)) := by
  obtain rfl : β = 0 := Subsingleton.elim _ _
  exact (continuousOn_pairColour ha har L i p m).comp continuous_planePoint.continuousOn
    fun y hy => planarDomain_subset_slitPlane har (h.inDomain hy)

/-- The colour of a cut surface is continuous on the points of its refinement. -/
theorem continuousOn_cut (ha : 0 < a) (har : a < radius g) (L : Fin g → Path b₀ b₀)
    (p m : Path b₀ b₀) (β : Fin 1) :
    ContinuousOn (cutColour a L i p m)
      (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q.1.2 β)) := by
  rw [h.graph]
  exact h.continuousOn_cutColour ha har L p m β

/-- **The slide along the slab.** On the part of the cut level along the slab a path of colours,
still at the end of the slab, leads from the colour with two loops to
that without. -/
theorem exists_slideEdge (ha : 0 < a) (har : a < radius g) (hε : a + r ≤ halfWidth g)
    (p m : Path b₀ b₀) :
    ∃ γ : Δ[1] ⟶ lengthCells (colouredPlanar E B) ⦋1⦌,
      HasUnitFaceFamily 1 (n := 1) (colouredPlanar E B) (lineLevel ⦋1⦌) γ ∧
      (∀ L (hc : ∀ β, ContinuousOn (cutColour a L i p m)
          (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q.1.2 β))),
        intervalVertex 0 ≫ γ = SSet.const ((((colouredPlanar E B).obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom middleEdge)).op).app (op ⦋0⦌)
            (StableStrTuple.colour q (cutColour a L i p m) hc))) ∧
      (∀ L (hc : ∀ β, ContinuousOn (cutColour a L i (Path.refl b₀) (Path.refl b₀))
          (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q.1.2 β))),
        intervalVertex 1 ≫ γ = SSet.const ((((colouredPlanar E B).obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom middleEdge)).op).app (op ⦋0⦌)
            (StableStrTuple.colour q (cutColour a L i (Path.refl b₀) (Path.refl b₀)) hc))) ∧
      (∃ y, γ ≫ ((colouredPlanar E B).obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).op =
          SSet.const y) ∧
      IsSlideFrom a i p m (firstSlice q) (γ ≫ ((colouredPlanar E B).obj (1 : ℕ)).map
        (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op) ∧
      ∃ r, γ ≫ ((planarForget E B).app (1 : ℕ)).app _ = SSet.const r := by
  have hr : 0 < radius g := Surface.StandardModel.radius_pos i
  have hw2 : halfWidth g = radius g / 2 := rfl
  have hpos := h.pos
  obtain ⟨_, hab, h₀, h₁, hI⟩ := h.intervals
  let R := (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom middleEdge)).op).app
    (op ⦋0⦌) q
  have hmem : ∀ β, ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (R.1.2 β),
      (planePoint y).im ≠ 0 ∧ centre g i - halfWidth g - r < (planePoint y).re ∧
        y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q.1.2 β) := by
    rintro β _ ⟨z, ⟨hz, hbox⟩, rfl⟩
    obtain ⟨hlo, hhi⟩ := hbox 1
    rw [hI] at hlo hhi
    have hlo' : centre g i - halfWidth g - r < (planePoint z.1.1).re := hlo
    have hhi' : (planePoint z.1.1).re < centre g i + halfWidth g + r := hhi
    refine ⟨planarDomain_subset_slitPlane (a := halfWidth g + r) (by linarith)
      (h.inDomain (?_ : z.1.1 ∈ _)) i
      (abs_le.2 ⟨by linarith, by linarith⟩), hlo', z, hz, rfl⟩
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h.graph ▸ ⟨z, hz, rfl⟩
  let K : ℝ × TotalInf 2 0 → B := fun u => slideColour a i p m (u.1, planePoint u.2)
  have hK : ∀ β, ContinuousOn K (univ ×ˢ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (R.1.2 β)) :=
    fun β => (continuousOn_slideColour a i p m).comp (continuous_fst.prodMk
      (continuous_planePoint.comp continuous_snd)).continuousOn fun u hu => (hmem β _ hu.2).1
  obtain ⟨τ, hτ, hends, hfaces, hface⟩ := StableStrTuple.exists_homotopyEdge R K hK
  let τ' : (lengthCells (colouredPlanar E B) ⦋1⦌) _⦋1⦌ := τ
  have hτav : AvoidsIntervals (k := 1) (m := 1) τ' := by
    intro y hy k hk j
    have hy' : y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
        ((StableStrTuple.spatial (fun _ : Fin 2 => 0) R).1.2 0) :=
      (congrArg (fun t => GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (t.1.2 0)) hτ).le
        ((GraphInf.support_image_forgetColour _).ge hy)
    have hI' : τ.1.1 = (StableStrTuple.spatial (fun _ : Fin 2 => 0) R).1.1 :=
      congrArg (fun t => t.1.1) hτ
    obtain ⟨z, hz, rfl⟩ := hy'
    change _ ≤ (τ.1.1 k).a j _ ∨ (τ.1.1 k).b j _ ≤ _
    rw [hI']
    exact h.avoids _ (hmem 0 _ ⟨_, hz, rfl⟩).2.2 k hk _
  have hvertex : ∀ b : Fin 2, intervalVertex b ≫ SSet.yonedaEquiv.symm τ' =
      SSet.const (τ.spatial fun _ : Fin 1 => b) := fun b =>
    SSet.yonedaEquiv.injective (Eq.trans
      ((congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _))
      (SSet.yonedaEquiv_const _).symm)
  refine ⟨SSet.yonedaEquiv.symm τ', hτav.hasUnitFaceFamily, fun L hc => ?_, fun L hc => ?_, ?_,
    ?_, R, ?_⟩
  · have he : ∀ β, EqOn (fun x => K (((0 : Fin 2) : ℕ), x)) (cutColour a L i p m)
        (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (R.1.2 β)) := fun β y hy => by
      change slideColour a i p m ((((0 : Fin 2) : ℕ) : ℝ), planePoint y) = _
      rw [Fin.val_zero, Nat.cast_zero]
      exact slideColour_zero ha har (L := L) (w := planePoint y) (by linarith [(hmem β y hy).2.1])
    have hcr := StableStrTuple.continuousOn_support_reindex q hc
      fun k => (loopIndexMap 1 (n := 1) (lineHom middleEdge) k).toOrderHom
    refine (hvertex 0).trans (congrArg SSet.const
      ((hends 0 fun β => (hcr β).congr (he β)).trans ?_))
    exact (StableStrTuple.colour_congr _ _ hcr he).trans
      (StableStrTuple.reindex_colour _ q _ hc).symm
  · have he : ∀ β, EqOn (fun x => K (((1 : Fin 2) : ℕ), x))
        (cutColour a L i (Path.refl b₀) (Path.refl b₀))
        (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (R.1.2 β)) := fun β y hy => by
      change slideColour a i p m ((((1 : Fin 2) : ℕ) : ℝ), planePoint y) = _
      rw [Fin.val_one, Nat.cast_one]
      exact slideColour_one har (L := L) (w := planePoint y) (by linarith [(hmem β y hy).2.1])
    have hcr := StableStrTuple.continuousOn_support_reindex q hc
      fun k => (loopIndexMap 1 (n := 1) (lineHom middleEdge) k).toOrderHom
    refine (hvertex 1).trans (congrArg SSet.const
      ((hends 1 fun β => (hcr β).congr (he β)).trans ?_))
    exact (StableStrTuple.colour_congr _ _ hcr he).trans
      (StableStrTuple.reindex_colour _ q _ hc).symm
  · let e := loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    have hstill : ∀ β, ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
        ((StableStrTuple.reindex (fun k => (e k).toOrderHom) R).1.2 β),
        ∀ t, K (t, y) = b₀ := by
      rintro β _ ⟨z, ⟨-, hbox⟩, rfl⟩ t
      obtain ⟨hlo, -⟩ := hbox 1
      change (((q.1.1 1).reindex _).reindex _).a _ _ < _ at hlo
      rw [hI] at hlo
      have hlo' : centre g i + halfWidth g - r < (planePoint z.1.1).re := hlo
      exact slideColour_of_ge ha (w := planePoint z.1.1) (by linarith)
    have hc₀ : ∀ β, ContinuousOn (fun x => K (0, x)) (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
        ((StableStrTuple.reindex (fun k => (e k).toOrderHom) R).1.2 β)) := fun β =>
      continuousOn_const.congr fun y hy => hstill β y hy 0
    refine ⟨(StableStrTuple.reindex (fun k => (e k).toOrderHom) R).colour (fun x => K (0, x)) hc₀,
      ?_⟩
    rw [SSet.yonedaEquiv_symm_comp]
    exact (congrArg SSet.yonedaEquiv.symm (hface _ hc₀ fun β y hy t => (hstill β y hy t).trans
      (hstill β y hy 0).symm)).trans (FusionFieldTheory.yonedaEquiv_symm_σ _)
  · obtain ⟨hg, he⟩ := hfaces fun k =>
      (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) k).toOrderHom
    rw [SSet.yonedaEquiv_symm_comp]
    exact ⟨hg, congrArg SSet.yonedaEquiv.symm he⟩
  · rw [SSet.yonedaEquiv_symm_comp]
    exact (congrArg SSet.yonedaEquiv.symm hτ).trans (FusionFieldTheory.yonedaEquiv_symm_σ _)

/-- **The cut colours.** The colours with two loops on the cut level have the coloured level as
long face. The part before the slab sees the tuple alone, that along the slab the loops alone,
and the part after the slab and the slices see neither. -/
theorem exists_colouredCuts (ha : 0 < a) (har : a < radius g) (hε : a + r ≤ halfWidth g) :
    ∃ qc : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ →
        (lengthCells (colouredPlanar E B) ⦋3⦌) _⦋0⦌,
      (∀ L p m, qc L p m =
        StableStrTuple.colour q (cutColour a L i p m) (h.continuousOn_cut ha har L p m)) ∧
      (∀ L p m, closedCells.HasUnitFaces 1 (n := 1) (colouredPlanar E B) (lineLevel ⦋3⦌)
        (qc L p m)) ∧
      (∀ L p m,
        (((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom cutEdge)).op).app
            (op ⦋0⦌) (qc L p m) =
          StableStrTuple.colour P (cutColour a L i p m)
            (h.continuousOn_cutColour ha har L p m)) ∧
      (∃ r, ∀ L p m, (((planarForget E B).app (1 : ℕ)).app
        (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) (qc L p m) = r) ∧
      (∀ L p m, ∃ γ : Δ[1] ⟶ lengthCells (colouredPlanar E B) ⦋1⦌,
        HasUnitFaceFamily 1 (n := 1) (colouredPlanar E B) (lineLevel ⦋1⦌) γ ∧
        intervalVertex 0 ≫ γ = SSet.const ((((colouredPlanar E B).obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom middleEdge)).op).app (op ⦋0⦌) (qc L p m)) ∧
        intervalVertex 1 ≫ γ = SSet.const ((((colouredPlanar E B).obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom middleEdge)).op).app (op ⦋0⦌)
            (qc L (Path.refl b₀) (Path.refl b₀))) ∧
        (∃ y, γ ≫ ((colouredPlanar E B).obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).op = SSet.const y) ∧
        IsSlideFrom a i p m (firstSlice q) (γ ≫ ((colouredPlanar E B).obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op) ∧
        ∃ r, γ ≫ ((planarForget E B).app (1 : ℕ)).app _ = SSet.const r) ∧
      (∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (L : Fin g → Path b₀ b₀) (p m : Path b₀ b₀),
        (∀ v, d.toOrderHom v = d.toOrderHom 0) → ∃ t,
        (((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app
            (op ⦋0⦌) (qc L p m) =
          (((PBordStrGamma.oneColour b₀ (EuclideanSpace ℝ (Fin 2)) E 2 2).app (1 : ℕ)).app
            (op (loopIndex 1 (n := 1) (lineLevel e)))).app (op ⦋0⦌) t) ∧
      ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (L L' : Fin g → Path b₀ b₀) (p p' m m' : Path b₀ b₀),
        (d.toOrderHom (Fin.last _) ≤ 1 ∧ L = L' ∨ 1 ≤ d.toOrderHom 0 ∧ p = p' ∧ m = m' ∨
          2 ≤ d.toOrderHom 0 ∨ ∀ v, d.toOrderHom v = d.toOrderHom 0) →
        (((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app
            (op ⦋0⦌) (qc L p m) =
          (((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app
            (op ⦋0⦌) (qc L' p' m') := by
  obtain ⟨_, hab, h₀, h₁, hI⟩ := h.intervals
  have hC : ∀ (L : Fin g → Path b₀ b₀) p m β, ContinuousOn (cutColour a L i p m)
      (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q.1.2 β)) :=
    fun L p m => h.continuousOn_cut ha har L p m
  have hr : 0 < radius g := Surface.StandardModel.radius_pos i
  have hw2 : halfWidth g = radius g / 2 := rfl
  have hpos := h.pos
  -- the points of a part lie in its strip
  have hloc : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (β : Fin 1) (y : TotalInf 2 0),
      y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
        (((((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌)
          q).1.2 β) →
      ∃ A₀ B₀ A₁ B₁ : ℝ,
        ![A₀, centre g i - halfWidth g - r, centre g i + halfWidth g - r, A₁]
          (d.toOrderHom 0) < (planePoint y).re ∧
        (planePoint y).re < ![B₀, centre g i - halfWidth g + r,
          centre g i + halfWidth g + r, B₁] (d.toOrderHom (Fin.last _)) ∧
        B₀ ≤ (planePoint y).re ∧ (planePoint y).re ≤ A₁ ∧
        centre g i + halfWidth g + r ≤ A₁ := by
    rintro e d β _ ⟨z, ⟨hz, hbox⟩, rfl⟩
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [h.graph] at hz
    obtain ⟨hlo, hhi⟩ := hbox 1
    rw [hI] at hlo hhi
    obtain ⟨hb₀, hb₁⟩ := h.between _ ⟨z, hz, rfl⟩
    exact ⟨_, _, _, _, hlo, hhi, hb₀, hb₁, h₁ _⟩
  have slit : ∀ (K : Fin g → Path b₀ b₀) (u w : Path b₀ b₀) {x : ℂ},
      centre g i - halfWidth g - r < x.re → x.re ≤ centre g i - a →
      pairColour a K i u w x = b₀ := fun K u w x h h' =>
    (pairColour_of_le h').trans (planarColour_eq_of_near har K (by linarith) h')
  refine ⟨fun L p m => StableStrTuple.colour q (cutColour a L i p m) (hC L p m),
    fun _ _ _ => rfl,
    fun L p m => hasUnitFaces_of_avoids (k := 1) (m := 1) fun y hy => h.avoids y ?_,
    fun L p m => ?_, ⟨q, fun L p m => StableStrTuple.forgetColour_colour q _ (hC L p m)⟩,
    fun L p m => ?_, fun {e} d L p m hd =>
      ⟨(((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) q,
        (StableStrTuple.reindex_colour _ q _ (hC L p m)).trans
          (StableStrTuple.colour_congr _ _ (fun _ => continuousOn_const) fun β y hy => ?_)⟩,
    fun {e} d L L' p p' m m' hd => ?_⟩
  · exact (GraphInf.support_image_colour _ _).le hy
  · refine (StableStrTuple.reindex_colour _ q _ (hC L p m)).trans ?_
    have key : ∀ (R : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
        (_ : R = P) hr,
        StableStrTuple.colour R (cutColour a L i p m) hr = StableStrTuple.colour P _
          (h.continuousOn_cutColour ha har L p m) := by
      rintro R rfl hr
      rfl
    exact key _ h.long _
  · obtain ⟨γ, hγ, h₀', h₁', hy⟩ := h.exists_slideEdge ha har hε p m
    exact ⟨γ, hγ, h₀' L (hC L p m), h₁' L (hC L _ _), hy⟩
  · -- at a slice
    obtain ⟨A₀, B₀, A₁, B₁, hlo, hhi, hB₀, hA₁, hA₁'⟩ := hloc d β y hy
    revert hlo hhi
    rw [hd (Fin.last _)]
    generalize d.toOrderHom 0 = v
    intro hlo hhi
    fin_cases v
    · exact absurd hhi (not_lt.2 hB₀)
    · simp at hlo hhi
      exact slit L p m hlo (by linarith)
    · simp at hlo hhi
      exact pairColour_of_ge ha (by linarith)
    · exact absurd hlo (not_lt.2 hA₁)
  refine (StableStrTuple.reindex_colour _ q _ (hC L p m)).trans (Eq.trans
    (StableStrTuple.colour_congr _ _ _ fun β y hy => ?_)
    (StableStrTuple.reindex_colour _ q _ (hC L' p' m')).symm)
  obtain ⟨A₀, B₀, A₁, B₁, hlo, hhi, hB₀, hA₁, hA₁'⟩ := hloc d β y hy
  change pairColour a L i p m (planePoint y) = pairColour a L' i p' m' (planePoint y)
  -- before the slab, and from the slab on
  have left : (planePoint y).re < centre g i - halfWidth g + r → L = L' →
      pairColour a L i p m (planePoint y) = pairColour a L' i p' m' (planePoint y) := by
    rintro hx rfl
    rw [pairColour_of_le (by linarith), pairColour_of_le (by linarith)]
  have right : centre g i + halfWidth g - r < (planePoint y).re →
      pairColour a L i p m (planePoint y) = pairColour a L' i p' m' (planePoint y) := by
    intro hx
    rw [pairColour_of_ge ha (by linarith), pairColour_of_ge ha (by linarith)]
  have middle : centre g i - halfWidth g - r < (planePoint y).re → p = p' → m = m' →
      pairColour a L i p m (planePoint y) = pairColour a L' i p' m' (planePoint y) := by
    rintro hx rfl rfl
    rcases le_or_gt (planePoint y).re (centre g i - a) with h | h
    · exact (slit L _ _ hx h).trans (slit L' _ _ hx h).symm
    · exact pairColour_congr ha har h.le
  rcases hd with ⟨hd, hL⟩ | ⟨hd, hp, hm⟩ | hd | hd
  · refine left ?_ hL
    revert hd hhi
    generalize d.toOrderHom (Fin.last _) = v
    intro hhi hd
    fin_cases v
    · exact absurd hhi (not_lt.2 hB₀)
    · exact hhi
    all_goals exact absurd hd (by decide)
  · refine middle ?_ hp hm
    revert hlo hd
    generalize d.toOrderHom 0 = v
    intro hlo hd
    fin_cases v
    · exact absurd hd (by decide)
    all_goals (simp at hlo; linarith)
  · refine right ?_
    revert hlo hd
    generalize d.toOrderHom 0 = v
    intro hlo hd
    fin_cases v
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    all_goals (simp at hlo; linarith)
  · rw [hd (Fin.last _)] at hhi
    revert hlo hhi
    generalize d.toOrderHom 0 = v
    intro hlo hhi
    fin_cases v
    · exact absurd hhi (not_lt.2 hB₀)
    · simp at hlo hhi
      exact (slit L p m hlo (by linarith)).trans (slit L' p' m' hlo (by linarith)).symm
    · simp at hlo hhi
      exact right hlo
    · exact absurd hlo (not_lt.2 hA₁)

/-- **The lines of the cut colours.** The cut colours give lines over four values with the line
of the coloured level as long face, with parts depending on the same data as theirs, and with
paths along the slab, still at its end and constant without colours, to the parts without
loops. Their slices are lines of one colour, and without colours they are one line. -/
theorem exists_cutLines (ha : 0 < a) (har : a < radius g) (hε : a + r ≤ halfWidth g)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (α : colouredPlanar E B ⟶ A) :
    ∃ ξ : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ →
        ((lineDiagram (gammaUnit A)).obj (op ⦋3⦌)) _⦋0⦌,
      (∀ L p m, ∃ hu, ξ L p m = lineCell A (((α.app (1 : ℕ)).app
        (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌)
          (StableStrTuple.colour q (cutColour a L i p m) (h.continuousOn_cut ha har L p m))) hu) ∧
      (∀ L p m, ∃ hl, ((lineDiagram (gammaUnit A)).map cutEdge.op).app (op ⦋0⦌) (ξ L p m) =
        lineCell A (((α.app (1 : ℕ)).app (op (loopIndex 2 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌)
          (StableStrTuple.colour P (cutColour a L i p m)
            (h.continuousOn_cutColour ha har L p m))) hl) ∧
      (∀ L p m, ∃ x : Δ[1] ⟶ (lineDiagram (gammaUnit A)).obj (op ⦋1⦌),
        intervalVertex 0 ≫ x =
          SSet.const (((lineDiagram (gammaUnit A)).map middleEdge.op).app (op ⦋0⦌) (ξ L p m)) ∧
        intervalVertex 1 ≫ x =
          SSet.const (((lineDiagram (gammaUnit A)).map middleEdge.op).app (op ⦋0⦌)
            (ξ L (Path.refl b₀) (Path.refl b₀))) ∧
        (∃ y, x ≫ (lineDiagram (gammaUnit A)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
          SSet.const y) ∧
        (∃ γ₁ hγ₁, IsSlideFrom a i p m (firstSlice q) γ₁ ∧
          x ≫ (lineDiagram (gammaUnit A)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
            cellLines (γ₁ ≫ (α.app (1 : ℕ)).app _) hγ₁) ∧
        ∀ {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (β : A ⟶ A')
          (β₀ : planar E ⟶ A'), α ≫ β = planarForget E B ≫ β₀ →
          ∃ v, x ≫ (lineDiagramMap (u := gammaUnit A) (u' := gammaUnit A')
            (β.app ((0 : ℕ) : SegalGamma)) (β.app ((1 : ℕ) : SegalGamma))
            (β.naturality _)).app (op ⦋1⦌) = SSet.const v) ∧
      (∀ {σ₀ : planar E ⟶ A},
        PBordStrGamma.oneColour b₀ (EuclideanSpace ℝ (Fin 2)) E 2 2 ≫ α = σ₀ →
        ∀ (v : ⦋0⦌ ⟶ ⦋3⦌) L p m, ∃ η,
          ((lineDiagram (gammaUnit A)).map v.op).app (op ⦋0⦌) (ξ L p m) =
          ((lineDiagramMap (u := gammaUnit (planar E)) (u' := gammaUnit A)
            (σ₀.app ((0 : ℕ) : SegalGamma)) (σ₀.app ((1 : ℕ) : SegalGamma))
            (σ₀.naturality _)).app (op ⦋0⦌)).app (op ⦋0⦌) η) ∧
      (∀ {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (β : A ⟶ A')
          (β₀ : planar E ⟶ A'), α ≫ β = planarForget E B ≫ β₀ →
        ∃ v, ∀ L p m, ((lineDiagramMap (u := gammaUnit A) (u' := gammaUnit A')
          (β.app ((0 : ℕ) : SegalGamma)) (β.app ((1 : ℕ) : SegalGamma))
          (β.naturality _)).app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m) = v) ∧
      ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (L L' : Fin g → Path b₀ b₀) (p p' m m' : Path b₀ b₀),
        (d.toOrderHom (Fin.last _) ≤ 1 ∧ L = L' ∨ 1 ≤ d.toOrderHom 0 ∧ p = p' ∧ m = m' ∨
          2 ≤ d.toOrderHom 0 ∨ ∀ v, d.toOrderHom v = d.toOrderHom 0) →
        ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ L p m) =
          ((lineDiagram (gammaUnit A)).map d.op).app (op ⦋0⦌) (ξ L' p' m') := by
  obtain ⟨qc, hdef, hq, hlong, ⟨r₃, hr₃⟩, hslide, hslice, hparts⟩ :=
    h.exists_colouredCuts (b₀ := b₀) ha har hε (B := B)
  let q' : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ → (lengthCells A ⦋3⦌) _⦋0⦌ :=
    fun L p m => ((α.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌)
      (qc L p m)
  have hmap : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) L p m,
      (((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) (q' L p m)) =
        ((α.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel e)))).app (op ⦋0⦌)
          ((((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app
            (op ⦋0⦌) (qc L p m)) := fun d L p m =>
    (congrArg (fun t => t.app (op ⦋0⦌) (qc L p m))
      ((α.app (1 : ℕ)).naturality (loopIndexMap 1 (n := 1) (lineHom d)).op)).symm
  have hu : ∀ L p m, closedCells.HasUnitFaces 1 (n := 1) A (lineLevel ⦋3⦌) (q' L p m) :=
    fun L p m => closedCells.HasUnitFaces.app (k := 1) (n := 1) α (hq L p m)
  have hu' : ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) L p m, closedCells.HasUnitFaces 1 (n := 1) A
      (lineLevel e)
      (((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) (q' L p m)) :=
    fun d L p m => (hu L p m).map_loopIndexMap _
  have hlc : ∀ {e : SimplexCategory} (x y : (lengthCells A e) _⦋0⦌) hx hy, x = y →
      lineCell A x hx = lineCell A y hy := by
    rintro e x y hx hy rfl
    rfl
  refine ⟨fun L p m => lineCell A (q' L p m) (hu L p m),
    fun L p m => ⟨hdef L p m ▸ hu L p m, hlc _ _ _ _ (congrArg _ (hdef L p m))⟩, fun L p m => ?_, fun L p m => ?_,
    fun {σ₀} hσ v L p m => ?_, fun {A'} β β₀ hβ => ?_, fun {e} d L L' p p' m m' hd => ?_⟩
  · have hx := (hmap cutEdge L p m).trans (congrArg _ (hlong L p m))
    exact ⟨hx ▸ hu' cutEdge L p m,
      (map_lineCell cutEdge _ _ (hu' cutEdge L p m)).trans (hlc _ _ _ _ hx)⟩
  · obtain ⟨γ, hγ, h₀, h₁, ⟨y, hy⟩, hfirst, r, hr⟩ := hslide L p m
    have hyA : (γ ≫ (α.app (1 : ℕ)).app _) ≫ (A.obj (1 : ℕ)).map
        (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).op =
          SSet.const (((α.app (1 : ℕ)).app _).app (op ⦋0⦌) y) :=
      (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) ((α.app (1 : ℕ)).naturality _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ (α.app (1 : ℕ)).app _)
          hy).trans (SSet.const_comp _ _))))
    have hf := HasUnitFaceFamily.structureMap (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (hγ.map α)
    have hy' : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel ⦋0⦌)
        (((α.app (1 : ℕ)).app _).app (op ⦋0⦌) y) := by
      refine (hasUnitFaceFamily_const_iff 1 A _ _).1 ?_
      have := hf.comp (intervalVertex 0)
      rwa [show intervalVertex 0 ≫ (γ ≫ (α.app (1 : ℕ)).app _) ≫ (A.obj (1 : ℕ)).map
        (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).op = SSet.const _ from
          (congrArg (intervalVertex 0 ≫ ·) hyA).trans (SSet.comp_const _ _)] at this
    have hf₁ := HasUnitFaceFamily.structureMap (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      (hγ.map α)
    have hnat : (γ ≫ (α.app (1 : ℕ)).app _) ≫ (A.obj (1 : ℕ)).map
        (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op =
          (γ ≫ ((colouredPlanar E B).obj (1 : ℕ)).map
            (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op) ≫
              (α.app (1 : ℕ)).app _ :=
      (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) ((α.app (1 : ℕ)).naturality _).symm).trans
        (Category.assoc _ _ _).symm)
    have hcl : ∀ {γ' γ'' : Δ[1] ⟶ lengthCells A ⦋0⦌} h' h'', γ' = γ'' →
        cellLines γ' h' = cellLines γ'' h'' := by
      rintro γ' γ'' h' h'' rfl
      rfl
    refine ⟨cellLines _ (hγ.map α), ?_, ?_, ⟨lineCell A _ hy', ?_⟩,
      ⟨_, hnat ▸ hf₁, hfirst, (cellLines_map _ _ hf₁).trans (hcl _ _ hnat)⟩,
      fun {A'} β β₀ hβ => ?_⟩
    · exact (comp_cellLines_eq_const _ _ ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ (α.app (1 : ℕ)).app _) h₀).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const (hmap middleEdge L p m).symm))))
          (hu' middleEdge L p m)).trans (congrArg SSet.const (map_lineCell middleEdge _ _ _).symm)
    · exact (comp_cellLines_eq_const _ _ ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ (α.app (1 : ℕ)).app _) h₁).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const (hmap middleEdge L _ _).symm))))
          (hu' middleEdge L _ _)).trans (congrArg SSet.const (map_lineCell middleEdge _ _ _).symm)
    · exact (cellLines_map _ _ hf).trans ((Category.id_comp _).symm.trans
        (comp_cellLines_eq_const (𝟙 _) _ ((Category.id_comp _).trans hyA) hy'))
    · let r' := (((β₀.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))).app (op ⦋0⦌)) r
      have hc : (γ ≫ (α.app (1 : ℕ)).app _) ≫ (β.app (1 : ℕ)).app _ = SSet.const r' :=
        (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (congrArg
          (fun t : colouredPlanar E B ⟶ A' =>
          (t.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))) hβ)).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ (β₀.app (1 : ℕ)).app _)
              hr).trans (SSet.const_comp _ _))))
      have hf' := (hγ.map α).map β
      have hr' : closedCells.HasUnitFaces 1 (n := 1) A' (lineLevel ⦋1⦌) r' := by
        refine (hasUnitFaceFamily_const_iff 1 A' _ _).1 ?_
        have := hf'.comp (intervalVertex 0)
        rwa [show intervalVertex 0 ≫ (γ ≫ (α.app (1 : ℕ)).app _) ≫ (β.app (1 : ℕ)).app _ =
          SSet.const r' from (congrArg (intervalVertex 0 ≫ ·) hc).trans (SSet.comp_const _ _)]
          at this
      exact ⟨lineCell A' r' hr', (cellLines_comp_relHomMap β _ rfl hf').trans
        ((Category.id_comp _).symm.trans
          (comp_cellLines_eq_const (𝟙 _) _ ((Category.id_comp _).trans hc) hr'))⟩
  · obtain ⟨t, ht⟩ := hslice v L p m fun w => congrArg v.toOrderHom
      (Subsingleton.elim (α := Fin 1) w 0)
    have hu₁ := (hq L p m).map_loopIndexMap (lineHom v)
    have ht' : closedCells.HasUnitFaces 1 (n := 1) (planar E) (lineLevel ⦋0⦌) t := by
      have h := closedCells.HasUnitFaces.app (k := 1) (n := 1) (planarForget E B) hu₁
      rw [ht] at h
      exact (congrArg (fun r => closedCells.HasUnitFaces 1 (n := 1) (planar E) (lineLevel ⦋0⦌) r)
        (congrArg (fun s : planar E ⟶ planar E => ((s.app (1 : ℕ)).app _).app (op ⦋0⦌) t)
          (PBordStrGamma.oneColour_comp_forgetColour b₀ (EuclideanSpace ℝ (Fin 2)) E 2 2))).mp h
    subst hσ
    refine ⟨lineCell (planar E) t ht', (map_lineCell v _ _ (hu' v L p m)).trans
      (relHomMap_app_lineCell _ t ht' ?_ _).symm⟩
    exact ((hmap v L p m).trans (congrArg _ ht)).symm
  · let r' := ((β₀.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) r₃
    have he : ∀ L p m, ((β.app (1 : ℕ)).app
        (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) (q' L p m) = r' := fun L p m =>
      (congrArg (fun t : colouredPlanar E B ⟶ A' => ((t.app (1 : ℕ)).app
        (op (loopIndex 1 (n := 1) (lineLevel ⦋3⦌)))).app (op ⦋0⦌) (qc L p m)) hβ).trans
          (congrArg _ (hr₃ L p m))
    have hr' : closedCells.HasUnitFaces 1 (n := 1) A' (lineLevel ⦋3⦌) r' := by
      have h := closedCells.HasUnitFaces.app (k := 1) (n := 1) β
        (hu (fun _ => Path.refl b₀) (Path.refl b₀) (Path.refl b₀))
      rwa [he] at h
    exact ⟨lineCell A' r' hr', fun L p m => relHomMap_app_lineCell β _ _ (he L p m) hr'⟩
  · exact (map_lineCell d _ _ (hu' d L p m)).trans ((hlc _ _ _ _ ((hmap d L p m).trans
      ((congrArg _ (hparts d L L' p p' m m' hd)).trans (hmap d L' p' m').symm))).trans
        (map_lineCell d _ _ (hu' d L' p' m')).symm)

/-- **The surfaces of the cut colours.** Natural surfaces of lines exact on closed cells send the
cut colours to surfaces over four values with the surface of the coloured level as long face. The
part before the slab sees the tuple alone, that along the slab the loops alone, and the part after
the slab and the slices see neither. -/
theorem exists_cutPoints (ha : 0 < a) (har : a < radius g) (hε : a + r ≤ halfWidth g)
    (hP : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) P) {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (α : colouredPlanar E B ⟶ A) {S : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (f : lineDiagram (gammaUnit A) ⟶ S)
    (j : (closedCells 2 (n := 0) A).obj (op (zeroIndex 0)) ⟶ S.obj (op ⦋1⦌))
    (hj : ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) A).obj (op (zeroIndex 0)))
      (x : W ⟶ (relHom (gammaUnit A)).obj (op (lineLevel ⦋1⦌)))
      (e : W ⟶ ((A.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        ((A.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
      (he : x ≫ lineEnds (gammaUnit A) = e ≫ ((relUnit (gammaUnit A)).app
        (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit A)).app (op (lineLevel ⦋0⦌)))),
      c ≫ toRelTwo (gammaUnit A) = hoPullback.lift he → c ≫ j = x ≫ f.app (op ⦋1⦌)) :
    ∃ D : (Fin g → Path b₀ b₀) → Path b₀ b₀ → Path b₀ b₀ → (S.obj (op ⦋3⦌)) _⦋0⦌,
      (∀ L p m, (S.map cutEdge.op).app (op ⦋0⦌) (D L p m) =
        j.app (op ⦋0⦌) (((closedCellsMap 2 α).app (op (zeroIndex 0))).app (op ⦋0⦌)
          (colouredCell hP (cutColour a L i p m)
            (h.continuousOn_cutColour ha har L p m)))) ∧
      ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌) (L L' : Fin g → Path b₀ b₀) (p p' m m' : Path b₀ b₀),
        (d.toOrderHom (Fin.last _) ≤ 1 ∧ L = L' ∨ 1 ≤ d.toOrderHom 0 ∧ p = p' ∧ m = m' ∨
          2 ≤ d.toOrderHom 0 ∨ ∀ v, d.toOrderHom v = d.toOrderHom 0) →
        (S.map d.op).app (op ⦋0⦌) (D L p m) = (S.map d.op).app (op ⦋0⦌) (D L' p' m') := by
  obtain ⟨ξ, -, hlong, -, -, -, hparts⟩ := h.exists_cutLines (b₀ := b₀) ha har hε α
  refine ⟨fun L p m => (f.app (op ⦋3⦌)).app (op ⦋0⦌) (ξ L p m), fun L p m => ?_,
    fun {e} d L L' p p' m m' hd => ?_⟩
  · have hw := (hasUnitFaces_colouredPlanar hP (cutColour a L i p m)
      (h.continuousOn_cutColour ha har L p m)).app α
    obtain ⟨_, hl⟩ := hlong L p m
    refine (congrArg (fun t => t.app (op ⦋0⦌) (ξ L p m)) (f.naturality cutEdge.op)).symm.trans
      ((congrArg ((f.app (op ⦋1⦌)).app (op ⦋0⦌)) hl).trans ?_)
    exact ((congrArg (j.app (op ⦋0⦌)) (closedCellsMap_app_ofCell 2 α _ _ _)).trans
        (app_ofCell_eq f j hj _ hw _)).symm
  · exact (congrArg (fun t => t.app (op ⦋0⦌) (ξ L p m)) (f.naturality d.op)).symm.trans
      ((congrArg ((f.app (op e)).app (op ⦋0⦌)) (hparts d L L' p p' m m' hd)).trans
        (congrArg (fun t => t.app (op ⦋0⦌) (ξ L' p' m')) (f.naturality d.op)))

end IsSlabCut

end Tower

end FusionFieldTheory.Handles
