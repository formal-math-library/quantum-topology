/-
The product piece of the symmetric product of a stabilised surface.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointLocal
import Canon.Lemmas.FloerAnalysis.Stab.MapPoints
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# The product piece `Sym^d(U) × W`

For a biholomorphism `e` of an open piece of a surface `S` onto an open piece of a surface `S'`
and an open subset `W` of `S'` disjoint from that piece, the map `(x, p) ↦ e(x) + p` is a
biholomorphism of `Sym^d` of the piece times `W` onto an open subset of `Sym^{d+1}(S')`.  This is
the piece in which the discs of a stabilised diagram live.

## Main results

* `FloerAnalysis.Stab.gluePoint e`: the map; `FloerAnalysis.Stab.injOn_gluePoint`: its injectivity.
* `FloerAnalysis.Stab.contMDiffAt_gluePoint`, `FloerAnalysis.Stab.bijective_mfderiv_gluePoint`,
  `FloerAnalysis.Stab.mfderiv_gluePoint_smul_I`: it is a smooth local diffeomorphism whose
  derivative commutes with `i`.
* `FloerAnalysis.Stab.contMDiffAt_of_gluePoint_comp`: smoothness descends along it.
-/

open Set SymmetricProductSpace Topology Filter

open scoped Manifold ContDiff

namespace FloerAnalysis.Stab

universe u v

variable {S : Type u} [TopologicalSpace S] {S' : Type v} [TopologicalSpace S'] {d : ℕ}

/-- The tuple of the images under `e` of the points of `q.1`, with the point `q.2` added. -/
noncomputable def gluePoint (e : OpenPartialHomeomorph S S')
    (q : SymmetricProductSpace S d × S') : SymmetricProductSpace S' (d + 1) :=
  appendPoint (mapPoints d e q.1, q.2)

/-- The product piece: the tuples of points of the domain of `e`, with a point of `W`. -/
def piece (d : ℕ) (e : OpenPartialHomeomorph S S') (W : Set S') :
    Set (SymmetricProductSpace S d × S') :=
  {q | (∀ x ∈ points q.1, x ∈ e.source) ∧ q.2 ∈ W}

variable {e : OpenPartialHomeomorph S S'} {W : Set S'}

/-- The product piece is open. -/
theorem isOpen_piece (hW : IsOpen W) : IsOpen (piece d e W) :=
  (isOpen_setOf_forall_mem e.open_source).prod hW

/-- The points of a glued tuple. -/
theorem points_gluePoint (q : SymmetricProductSpace S d × S') :
    points (gluePoint e q) = q.2 ::ₘ (points q.1).map e := by
  rw [gluePoint, points_appendPoint]
  rfl

/-- The image under `e` of a tuple of the piece consists of points of the target. -/
theorem mem_target_of_mem_piece {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W)
    {x : S'} (hx : x ∈ points (mapPoints d e q.1)) : x ∈ e.target :=
  (mapPoints d e).map_source hq.1 x hx

/-- On the product piece gluing is injective, when `W` misses the target of `e`. -/
theorem injOn_gluePoint (h : Disjoint e.target W) :
    InjOn (gluePoint (d := d) e) (piece d e W) := by
  intro q hq q' hq' he
  have h' := injOn_appendPoint h (x₁ := (mapPoints d e q.1, q.2))
    ⟨fun x hx => mem_target_of_mem_piece hq hx, hq.2⟩
    (x₂ := (mapPoints d e q'.1, q'.2)) ⟨fun x hx => mem_target_of_mem_piece hq' hx, hq'.2⟩ he
  exact Prod.ext ((mapPoints d e).injOn hq.1 hq'.1 (congrArg Prod.fst h'))
    (congrArg Prod.snd h' :)

/-- The added point is none of the other points of a tuple of the product piece. -/
theorem notMem_points_mapPoints (h : Disjoint e.target W) {q : SymmetricProductSpace S d × S'}
    (hq : q ∈ piece d e W) : q.2 ∉ points (mapPoints d e q.1) :=
  fun hmem => disjoint_left.1 h (mem_target_of_mem_piece hq hmem) hq.2

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)

include he hes

/-- On the product piece gluing is smooth. -/
theorem contMDiffAt_gluePoint {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W) :
    ContMDiffAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
      (gluePoint (d := d) e) q :=
  (contMDiffAt_appendPoint_real (mapPoints d e q.1, q.2)).comp q
    ((((contMDiffOn_mapPoints_real he hes).contMDiffAt
      ((mapPoints d e).open_source.mem_nhds hq.1))).prodMap' contMDiffAt_id)

/-- The derivative of gluing is that of adding a point after that of the action on tuples. -/
theorem mfderiv_gluePoint {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W)
    (v : Fin d → ℂ) (τ : ℂ) :
    mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q
        ((v, τ) : (Fin d → ℂ) × ℂ) =
      (show Fin (d + 1) → ℂ from
        mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) appendPoint
          (mapPoints d e q.1, q.2)
          ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e) q.1 v, τ) :
            (Fin d → ℂ) × ℂ)) := by
  have hm : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e) q.1 :=
    ((contMDiffOn_mapPoints_real he hes).contMDiffAt
      ((mapPoints d e).open_source.mem_nhds hq.1)).mdifferentiableAt (by simp)
  have hp : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      (Prod.map (mapPoints d e) id) q
      ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e) q.1).prodMap
        (ContinuousLinearMap.id ℝ ℂ)) :=
    mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := q.2) ▸
      hm.hasMFDerivAt.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) q.2)
  have hh := HasMFDerivAt.comp q
    ((contMDiffAt_appendPoint_real (mapPoints d e q.1, q.2)).mdifferentiableAt
      (by simp)).hasMFDerivAt hp
  rw [show gluePoint (d := d) e = appendPoint ∘ Prod.map (mapPoints d e) id from rfl, hh.mfderiv]
  rfl

/-- The derivative of the action on tuples is bijective and commutes with `i`. -/
theorem bijective_mfderiv_mapPoints {s : SymmetricProductSpace S d}
    (hs : s ∈ (mapPoints d e).source) :
    Function.Bijective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e) s) :=
  OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
    ⟨(contMDiffOn_mapPoints_real he hes).mdifferentiableOn (by simp),
      (contMDiffOn_mapPoints_symm_real he hes).mdifferentiableOn (by simp)⟩ hs

/-- The derivative of the action on tuples commutes with multiplication by `i`. -/
theorem mfderiv_mapPoints_smul_I {s : SymmetricProductSpace S d}
    (hs : s ∈ (mapPoints d e).source) (v : Fin d → ℂ) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e) s (Complex.I • v : Fin d → ℂ) =
      (Complex.I • (show Fin d → ℂ from
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (mapPoints d e) s v)) :=
  HeegaardFloer.ModuliTransport.mfderiv_real_smul_I
    (((contMDiffOn_mapPoints he hes).contMDiffAt
      ((mapPoints d e).open_source.mem_nhds hs)).mdifferentiableAt (by simp)) v

/-- On the product piece the derivative of gluing is bijective. -/
theorem bijective_mfderiv_gluePoint (h : Disjoint e.target W)
    {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W) :
    Function.Bijective (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (gluePoint (d := d) e) q) := by
  have hmap := (bijective_mfderiv_mapPoints he hes hq.1).prodMap
    (Function.bijective_id (α := ℂ))
  have hb := (bijective_mfderiv_appendPoint_real (p := (mapPoints d e q.1, q.2))
    (notMem_points_mapPoints h hq)).comp hmap
  refine ⟨fun (v w : (Fin d → ℂ) × ℂ) hvw => hb.1 (a₁ := v) (a₂ := w) ?_, fun c => ?_⟩
  · exact ((mfderiv_gluePoint he hes hq v.1 v.2).symm.trans hvw).trans
      (mfderiv_gluePoint he hes hq w.1 w.2)
  · obtain ⟨w, hw⟩ := hb.2 c
    exact ⟨w, (mfderiv_gluePoint he hes hq w.1 w.2).trans hw⟩

/-- The derivative of gluing commutes with multiplication by `i`. -/
theorem mfderiv_gluePoint_smul_I {q : SymmetricProductSpace S d × S'} (hq : q ∈ piece d e W)
    (v : Fin d → ℂ) (τ : ℂ) :
    mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q
        ((Complex.I • v, Complex.I * τ) : (Fin d → ℂ) × ℂ) =
      (Complex.I • (show Fin (d + 1) → ℂ from
        mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q
          ((v, τ) : (Fin d → ℂ) × ℂ))) := by
  rw [mfderiv_gluePoint he hes hq, mfderiv_gluePoint he hes hq,
    mfderiv_mapPoints_smul_I he hes hq.1]
  exact mfderiv_appendPoint_real_smul_I _ _ τ

/-- A continuous map into the product piece is smooth at a point when its composite with gluing
is. -/
theorem contMDiffAt_of_gluePoint_comp (h : Disjoint e.target W) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → SymmetricProductSpace S d × S'} {z : M} (hf : ContinuousAt f z)
    (hz : f z ∈ piece d e W)
    (hu : ContMDiffAt I 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (fun y => gluePoint e (f y)) z) :
    ContMDiffAt I ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ f z := by
  have h1 : ContinuousAt (fun y => mapPoints d e (f y).1) z :=
    ContinuousAt.comp (f := fun y => (f y).1) ((mapPoints d e).continuousAt hz.1) hf.fst
  have hg := contMDiffAt_of_appendPoint_comp (f := fun y => (mapPoints d e (f y).1, (f y).2))
    (h1.prodMk hf.snd) (notMem_points_mapPoints h hz) hu
  rw [contMDiffAt_prod_iff] at hg ⊢
  refine ⟨?_, hg.2⟩
  refine (((contMDiffOn_mapPoints_symm_real he hes).contMDiffAt
    ((mapPoints d e).open_target.mem_nhds ((mapPoints d e).map_source hz.1))).comp z
      hg.1).congr_of_eventuallyEq ?_
  filter_upwards [hf.fst.eventually_mem ((mapPoints d e).open_source.mem_nhds hz.1)] with y hy
  exact ((mapPoints d e).left_inv hy).symm

end FloerAnalysis.Stab
