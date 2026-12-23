import Canon.CobordismSingularities.DomainWall
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingPoints

/-!
# The smoothings at the wall of a domain wall form one component over every frame

The link of a wall is two points at rest, so a smoothing over a frame is two distinct places in
finitely many coordinates off the slots of bordisms.  As in every datum of length one the
half-interval times the smoothed link has, at one frame, one component.

## Main results

* `CobordismSingularities.WallConnected.mem_linkVectors_iff`: the points and vectors of the link.
* `CobordismSingularities.WallConnected.exists_eq_wallMove`: a smoothing over a frame is two places.
* `CobordismSingularities.WallConnected.mk_cone_eq_of_forget_eq`: their cones are in one component.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

namespace WallConnected

variable {d l r : ℕ}

/-- The place and velocity of a point of the link of a wall. -/
noncomputable def wallPlace (β : Fin 2) : PointVector := (shiftInf ((β : ℕ) : ℝ) 0, 0)

/-- The two places differ. -/
theorem wallPlace_injective : Function.Injective wallPlace := fun _ _ h =>
  Fin.ext (Nat.cast_injective (R := ℝ) (congrArg (fun p : PointVector => p.1 0) h :))

/-- The shift of the origin by zero is the origin. -/
theorem shiftInf_zero_zero : shiftInf (0 : ℝ) 0 = 0 := funext fun i => by cases i <;> rfl

/-- The values of the link of a wall. -/
theorem mem_link_iff {e : PointVector}
    {p : ℝ × ((wallDatum d).toStructured.bundle (Fin.succ 0)).Total}
    {y : ((wallDatum d).toStructured.bundle 0).Total} :
    (((e, p), y) : (PointVector × (ℝ × ((wallDatum d).toStructured.bundle (Fin.succ 0)).Total)) ×
      ((wallDatum d).toStructured.bundle 0).Total) ∈ (wallDatum d).toStructured.link 0 0 ↔
      ∃ β, e = wallPlace β ∧ y = ⟨WithTopology.toTopology ⊥ (wallPointSide β),
        wallFrame d (wallPointSide β) (linkDirection (d + 1) 0 p.1 p.2.snd)⟩ := by
  constructor
  · rintro ⟨z, hz, he, hv, h2⟩
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨h1, -, h3, h4⟩ := mem_wallPoints.1 hβ
    refine ⟨β, ?_, ?_⟩
    · exact Eq.trans he.symm (Prod.ext h1 (h3.trans shiftInf_zero_zero))
    · refine h2.symm.trans (h4.trans ?_)
      rw [hv]
      rfl
  · rintro ⟨β, rfl, rfl⟩
    obtain ⟨⟨t, q⟩, ht, -⟩ := exists_linkTime (d + 1) 0
    obtain rfl : q = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    refine ⟨(((shiftInf ((β : ℕ) : ℝ) 0, (t, ExtSimplex.vertex 0)),
      (shiftInf 0 0, linkDirection (d + 1) 0 p.1 p.2.snd)), _),
        Set.mem_iUnion.2 ⟨β, mem_wallPoints.2 ⟨rfl, ht, rfl, rfl⟩⟩, ?_, rfl, rfl⟩
    exact Prod.ext rfl shiftInf_zero_zero

/-- The points and vectors of the link of a wall: the two places, at rest. -/
theorem mem_linkVectors_iff {x : ((wallDatum d).toStructured.bundle (Fin.succ 0)).Base}
    {e : PointVector} :
    (x, e) ∈ (wallDatum d).toStructured.toStructuredShape.linkVectors 0 0 ↔
      ∃ β, e = wallPlace β := by
  constructor
  · rintro ⟨⟨⟨e', p⟩, y⟩, hq, he⟩
    obtain ⟨β, hβ, -⟩ := mem_link_iff.1 hq
    exact ⟨β, (congrArg Prod.snd he).symm.trans hβ⟩
  · rintro ⟨β, rfl⟩
    exact ⟨((wallPlace β, ((0 : ℝ), ⟨x, 0⟩)), _), mem_link_iff.2 ⟨β, rfl, rfl⟩, rfl⟩

/-- The graph of a motion of the two points of the link of a wall. -/
def wallMove (γ : Fin 2 → (Fin (l + 1) → ℝ) → Fin r → ℝ) : SmoothingGraph 0 l := fun _ =>
  {w | ∃ β, w.1.2 = wallPlace β ∧ w.2 = (extendZero r (γ β w.1.1.1), 0)}

/-- A smoothed frame of the datum of walls over a point is a frame with two distinct places in
finitely many coordinates off the slots of bordisms. -/
theorem exists_eq_wallMove (p : (wallDatum d).toStructured.smoothFrames _⦋0⦌) :
    ∃ (r : ℕ) (P : Fin 2 → Fin r → ℝ), Function.Injective P ∧
      (∀ β q, extendZero r (P β) (bodySlot 0 q) = 0) ∧ p.1.2 = wallMove fun β _ => P β := by
  obtain ⟨σ, hS, -, hinj, hfree, hsm⟩ := p.2.1 0
  obtain ⟨U, -, hvU, r, r', Ψ, -, hΨ⟩ := hsm (ExtSimplex.vertex 0)
  have hD : ∀ β, ((ExtSimplex.vertex 0, wallPlace β) : ExtSimplex 0 × PointVector) ∈
      (wallDatum d).toStructured.smoothingDomain p.1.1 0 :=
    fun β => mem_linkVectors_iff.2 ⟨β, rfl⟩
  have hz : ∀ N, extendZero N (0 : Fin N → ℝ) = 0 := fun N => funext fun i => by
    simp [extendZero]
  have hσ : ∀ β, ∃ v : Fin r' → ℝ,
      σ (ExtSimplex.vertex 0, wallPlace β) = (extendZero r' v, 0) := fun β => by
    obtain ⟨e, u, h1, h2⟩ := hΨ _ (hD β) hvU
    have hu : u = 0 := extendZero_injective r ((congrArg Prod.snd h1 :).symm.trans (hz r).symm)
    refine ⟨Ψ (ExtSimplex.vertex 0) e, h2.trans (Prod.ext rfl ?_)⟩
    rw [hu, map_zero, hz]
  choose P hP using hσ
  refine ⟨r', P, fun β β' h => wallPlace_injective (congrArg Prod.snd (hinj (hD β) (hD β')
    (Prod.ext rfl ((hP β).trans (h ▸ (hP β').symm)))) :), fun β q => ?_, ?_⟩
  · have := (hfree _ (hD β) q).1
    rwa [hP] at this
  · funext j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [hS]
    ext ⟨⟨s, e⟩, o⟩
    obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    constructor
    · rintro ⟨⟨s', e'⟩, hp, he⟩
      obtain ⟨β, hβ⟩ := mem_linkVectors_iff.1 hp
      dsimp only at hβ
      subst hβ
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      obtain ⟨h11, h12⟩ := Prod.ext_iff.1 h1
      dsimp only at h11 h12 h2
      subst h11
      exact ⟨β, h12.symm, h2.symm.trans (hP β)⟩
    · rintro ⟨β, h1, h2⟩
      dsimp only at h1 h2
      subst h1
      exact ⟨_, hD β, Prod.ext rfl ((hP β).trans h2.symm)⟩

/-- At the wall of a domain wall the component of the cone depends only on the frame. -/
theorem mk_cone_eq_of_forget_eq {p q : (wallDatum d).toStructured.smoothFrames _⦋0⦌}
    (h : (wallDatum d).toStructured.forgetSmoothing.app (op ⦋0⦌) p =
      (wallDatum d).toStructured.forgetSmoothing.app (op ⦋0⦌) q) :
    SSet.π₀.mk ((wallDatum d).toStructured.cone p) =
      SSet.π₀.mk ((wallDatum d).toStructured.cone q) :=
  (wallDatum d).toStructured.mk_cone_eq_of_forget_eq h

end WallConnected

end CobordismSingularities
