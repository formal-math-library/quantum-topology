import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.CircleSlice
import Canon.Lemmas.Bordism.Higher.FrameCovector
import Canon.Lemmas.IntegralTransform.Surface.Families
import Canon.Lemmas.Surface.FrameParity.LoopSign

/-!
# Odd loops of framed bordisms of dimension three

In a 3-framed bordism with one interval in the second of its three directions, the last two box
coordinates are independent everywhere, and read in the framing they make a frame of three-space at
every point.  A loop of the bordism is odd when the frames along it do not close in the unit
quaternions.  Families of bordisms are trivial, so a family has an odd loop as soon as one member
has one: whether a framed bordism has an odd loop depends only on its path component.

## Main definitions

* `HigherBord.StrSimplex.cutFrame`: the frame made of the last two box coordinates.
* `HigherBord.StableStrTuple.HasOddLoop`: an entry of a tuple of framed bordisms has an odd loop.

## Main results

* `HigherBord.hasOddLoop_iff_of_π₀_eq`: it is an invariant of path components.
-/

open CategoryTheory Simplicial Opposite Bundle Matrix Skein.FrameSign
open IntegralTransform.Surface

noncomputable section

namespace HigherBord

namespace StrSimplex

variable {r r' l : ℕ} {k : Fin 3 → ℕ}
  (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l)
  (τ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r' 3 3 k l)

/-- The frame of three-space made of the last two box coordinates, read in the framing. -/
def cutFrame (hk : k 1 = 0) : C(σ.M, Frame) :=
  ⟨fun x => flagFrame (σ.frameCovec 1 x) (σ.frameCovec 2 x), by
    rw [← continuousOn_univ]
    refine continuousOn_flagFrame_comp (σ.continuous_frameCovec 1).continuousOn
      (σ.continuous_frameCovec 2).continuousOn fun x _ => ?_
    obtain ⟨h₁, h₂⟩ := σ.subset_box x.1 x.2 1
    rw [show Fin.last (k 1) = 0 from Fin.ext (by simp [hk])] at h₂
    exact cross_frameCovec_ne_zero h₁.le h₂.le⟩

/-- A framed family has an odd loop: along some loop the frame of the last two box coordinates
makes a loop that does not close in the unit quaternions. -/
def HasOddLoop (hk : k 1 = 0) : Prop :=
  ∃ c : C(Circle, σ.M), loopSign ((σ.cutFrame hk).comp c) = -1

variable {σ τ}

/-- Two framed families with the same graph have odd loops at the same time. -/
theorem HasOddLoop.congr {hk : k 1 = 0} (h : σ.HasOddLoop hk) (hg : σ.graphInf = τ.graphInf) :
    τ.HasOddLoop hk := by
  obtain ⟨c, hc⟩ := h
  have hM : ∀ x : σ.M, restrictInf r' x.1.toInf ∈ τ.M ∧
      (restrictInf r' x.1.toInf).toInf = x.1.toInf := fun x => by
    have hx : x.1.toInf ∈ Total.toInf '' τ.M := by
      rw [← image_graphInf, ← hg, image_graphInf]
      exact ⟨x.1, x.2, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hx
    rw [← hyx, restrictInf_toInf]
    exact ⟨hy, rfl⟩
  let φ : C(σ.M, τ.M) := ⟨fun x => ⟨restrictInf r' x.1.toInf, (hM x).1⟩,
    (continuous_restrictInf.comp (continuous_toInf.comp continuous_subtype_val)).subtype_mk _⟩
  have hφ : ∀ i x, σ.frameCovec i x = τ.frameCovec i (φ x) := fun i x =>
    eq_frameCovec_of_graphInf fun z hz hzx =>
      frameCovec_dotProduct_of_mem_graphInf (hg ▸ hz) (hzx.trans (hM x).2)
  refine ⟨φ.comp c, ?_⟩
  rw [← hc]
  congr 1
  ext1 z
  show flagFrame _ _ = flagFrame _ _
  rw [hφ, hφ]
  rfl

variable (σ) in
/-- **Odd loops are carried along families**: a family has an odd loop when its member over a
vertex, or over any point of the simplex, has one. -/
theorem hasOddLoop_spatial_iff (hk : k 1 = 0) (v : Fin (0 + 1) → Fin (l + 1)) :
    (σ.spatial v).HasOddLoop hk ↔ σ.HasOddLoop hk := by
  let j : C((σ.spatial v).M, σ.M) := ⟨fun x => ⟨Total.map v x.1, x.2⟩,
    ((Total.continuous_map v).comp continuous_subtype_val).subtype_mk _⟩
  have hj : (σ.spatial v).cutFrame hk = (σ.cutFrame hk).comp j := rfl
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨j.comp c, hc⟩
  · rintro ⟨c, hc⟩
    obtain ⟨c', hcc, hc'⟩ := σ.toPBordSimplex.exists_map_fibre c
      (ExtSimplex.map v (ExtSimplex.vertex 0))
    have hmap : ∀ z, Total.map v (((c' z).1.1, (c' z).1.2.1, ExtSimplex.vertex 0) : Total r 3 0) =
        (c' z).1 := fun z => Prod.ext rfl (Prod.ext rfl (hc' z).symm)
    let c₁ : C(Circle, (σ.spatial v).M) :=
      ⟨fun z => ⟨((c' z).1.1, (c' z).1.2.1, ExtSimplex.vertex 0), by
        show Total.map v _ ∈ σ.M
        rw [hmap]
        exact (c' z).2⟩, by
        have h : Continuous fun z => (c' z).1 := continuous_subtype_val.comp c'.continuous
        exact ((continuous_fst.comp h).prodMk ((continuous_fst.comp (continuous_snd.comp h)).prodMk
          continuous_const)).subtype_mk _⟩
    have h1 : j.comp c₁ = c' := ContinuousMap.ext fun z => Subtype.ext (hmap z)
    refine ⟨c₁, ?_⟩
    rw [hj, ContinuousMap.comp_assoc, h1, ← hc]
    exact loopSign_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hcc.symm)

end StrSimplex

namespace StableStrTuple

variable {m l : ℕ} {k : Fin 3 → ℕ}

/-- The entry `β` of a tuple of framed families has an odd loop. -/
def HasOddLoop (hk : k 1 = 0) (p : StableStrTuple (EuclideanSpace ℝ (Fin 3))
    (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m k l) (β : Fin m) : Prop :=
  ∃ (r : ℕ) (σ : StrSimplex (EuclideanSpace ℝ (Fin 3))
      (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l),
    σ.graphInf = p.1.2 β ∧ σ.HasOddLoop hk

variable {hk : k 1 = 0} {p : StableStrTuple (EuclideanSpace ℝ (Fin 3))
  (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m k l} {β : Fin m}

/-- Whether an entry of a tuple has an odd loop can be seen on any framed family with its graph. -/
theorem hasOddLoop_iff {r : ℕ} {σ : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l} (hσ : σ.graphInf = p.1.2 β) :
    p.HasOddLoop hk β ↔ σ.HasOddLoop hk :=
  ⟨fun ⟨_, _, hτ, h⟩ => h.congr (hτ.trans hσ.symm), fun h => ⟨r, σ, hσ, h⟩⟩

/-- A tuple of families has an odd loop when its member over a vertex has one. -/
theorem hasOddLoop_spatial_iff (v : Fin (0 + 1) → Fin (l + 1)) :
    (p.spatial v).HasOddLoop hk β ↔ p.HasOddLoop hk β := by
  obtain ⟨r, h⟩ := p.2.1
  obtain ⟨σ, -, hσ⟩ := h β
  rw [hasOddLoop_iff hσ, hasOddLoop_iff (σ := σ.spatial v)
    ((σ.graphInf_spatial v).trans (congrArg _ hσ)), σ.hasOddLoop_spatial_iff hk v]

end StableStrTuple

/-- **Odd loops are an invariant of path components.**  Two tuples of framed 3-manifolds with one
interval in the second direction that lie in one path component have odd loops at the same
time. -/
theorem hasOddLoop_iff_of_π₀_eq {m : HigherCat.SegalGamma} {K : Fin 3 → SimplexCategory}
    (hK : (K 1).len = 0) {p q : (((PBordFrGamma 3 3).obj m).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) (β) :
    StableStrTuple.HasOddLoop hK p β ↔ StableStrTuple.HasOddLoop hK q β := by
  let g : (((PBordFrGamma 3 3).obj m).obj (op K)) _⦋0⦌ → Prop := fun p =>
    StableStrTuple.HasOddLoop hK p β
  let f := SSet.π₀.lift g fun x₀ x₁ e => propext <|
    (congrArg g e.src_eq).symm.to_iff.trans <|
      (StableStrTuple.hasOddLoop_spatial_iff (p := e.edge) _).trans <|
        (StableStrTuple.hasOddLoop_spatial_iff (p := e.edge) _).symm.trans
          (congrArg g e.tgt_eq).to_iff
  exact (congrArg f h).to_iff

end HigherBord
