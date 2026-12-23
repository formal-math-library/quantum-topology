import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Higher.Framed
import Canon.HigherCat.Adjoints
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.StabilisationMap
import Canon.Lemmas.Bordism.Unoriented.CylinderTwist
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi

/-!
# The framed circle as a 1-morphism of framed surfaces

The product of the framed circle with the open unit interval in a second direction is a vertex of
the level `(1, 0)` of the framed two-dimensional bordisms: the circle, regarded as a 1-morphism
from the empty manifold to itself.

## Main definitions

* `HigherBord.circleInterval`: this vertex.
* `HigherBord.circleMid`: the embedding of the circle as its fibre over the height `1/2`.
* `HigherBord.circleTorus`: the circle as the torus of dimension one.
-/

open CategoryTheory Opposite Bundle HigherCat
open scoped Manifold ContDiff Simplicial

namespace HigherBord

noncomputable section

/-- The framed circle, read at a level that is `(1)`. -/
def circleAtLevel {k₁ : Fin 1 → ℕ} (h : (fun _ : Fin 1 => 1) = k₁) :
    StableStrTuple (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 1 k₁ 0 :=
  h ▸ PBordStrGamma.circle

/-- Reading the framed circle at an equal level changes neither its graph nor its intervals. -/
theorem circleAtLevel_spec {k₁ : Fin 1 → ℕ} (h : (fun _ : Fin 1 => 1) = k₁) :
    (circleAtLevel h).1.2 = PBordStrGamma.circle.1.2 ∧
      ((circleAtLevel h).1.1 0).b 0 (ExtSimplex.vertex 0) = 1 / 4 ∧
      ((circleAtLevel h).1.1 0).a (Fin.last _) (ExtSimplex.vertex 0) = 3 / 4 := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- The level `(1, 0)` cut along two directions is `(1)` in the first direction. -/
theorem castSucc_level :
    (fun _ : Fin 1 => 1) =
      fun i : Fin 1 => ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌) i.castSucc).len :=
  funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

/-- The framed circle times the open unit interval, a 1-morphism of framed surfaces cut along two
directions from the empty manifold to itself. -/
def circleInterval :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌ :=
  StableStrTuple.prodInterval
    (k := fun i => ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌) i).len)
    (circleAtLevel castSucc_level)

/-- The affine map `z ↦ (re z / 8, (1/2 + im z / 8, 1/2))` from the complex plane. -/
def midScale (z : ℂ) : (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ) :=
  (fun _ => z.re / 8, ![1 / 2 + z.im / 8, 1 / 2])

/-- The linear part of `midScale`. -/
def midScaleLinear : ℂ →L[ℝ] (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ) :=
  (ContinuousLinearMap.pi fun _ : Fin 1 => (1 / 8 : ℝ) • Complex.reCLM).prod
    (ContinuousLinearMap.pi ![(1 / 8 : ℝ) • Complex.imCLM, 0])

/-- `midScale` is its linear part followed by a translation. -/
theorem midScale_eq : midScale = fun z => midScaleLinear z + (0, fun _ => 1 / 2) := by
  funext z
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · show z.re / 8 = (1 / 8 : ℝ) * z.re + 0
    ring
  · fin_cases i
    · show 1 / 2 + z.im / 8 = (1 / 8 : ℝ) * z.im + 1 / 2
      ring
    · show (1 / 2 : ℝ) = 0 + 1 / 2
      ring

/-- The linear part of `midScale` is injective. -/
theorem injective_midScaleLinear : Function.Injective midScaleLinear := by
  intro z w h
  have h1 : (1 / 8 : ℝ) * z.re = (1 / 8 : ℝ) * w.re := congrFun (congrArg Prod.fst h) 0
  have h2 : (1 / 8 : ℝ) * z.im = (1 / 8 : ℝ) * w.im := congrFun (congrArg Prod.snd h) 0
  exact Complex.ext (by linarith) (by linarith)

/-- The embedding of the circle as the fibre of `circleInterval` over the height `1/2`. -/
def circleMid (z : Circle) : TotalInf (1 + 1) 0 :=
  Total.toInf ((midScale (z : ℂ)).1, (midScale (z : ℂ)).2, ExtSimplex.vertex 0)

/-- The points of `circleInterval`. -/
theorem mem_support_circleInterval (y : TotalInf (1 + 1) 0) :
    y ∈ GraphInf.support (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (circleInterval.1.2 0) ↔
      (y.1, fun i : Fin 1 => y.2.1 i.castSucc, y.2.2) ∈ Total.toInf '' circleSet ∧
        0 < y.2.1 1 ∧ y.2.1 1 < 1 := by
  rw [← PBordStrGamma.support_circle 0, ← congrFun (circleAtLevel_spec castSucc_level).1 0]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z₀, hz₀, t, ht, τ, rfl⟩ := hz
    refine ⟨⟨z₀, hz₀, ?_⟩, ?_, ?_⟩
    · exact Prod.ext rfl (Prod.ext (funext fun i => by simp [PBordFrGamma.IsStabilisation.graphPoint]) rfl)
    · show 0 < Fin.snoc (α := fun _ => ℝ) z₀.1.1.2.1 t (Fin.last 1)
      rw [Fin.snoc_last]
      exact ht.1
    · show Fin.snoc (α := fun _ => ℝ) z₀.1.1.2.1 t (Fin.last 1) < 1
      rw [Fin.snoc_last]
      exact ht.2
  · rintro ⟨⟨z₀, hz₀, he⟩, h0, h1⟩
    refine ⟨PBordFrGamma.IsStabilisation.graphPoint z₀ (y.2.1 1) 0,
      ⟨z₀, hz₀, y.2.1 1, ⟨h0, h1⟩, 0, rfl⟩, ?_⟩
    obtain ⟨v, x, s⟩ := y
    have he' : z₀.1.1 = (v, (fun i : Fin 1 => x i.castSucc), s) := he
    refine Prod.ext (congrArg Prod.fst he' :) (Prod.ext (funext fun i => ?_)
      (congrArg (fun t => t.2.2) he' :))
    have hx := congrArg (fun t => t.2.1) he'
    fin_cases i
    · exact congrFun hx 0
    · rfl

/-- The first interval of `circleInterval` in the first direction ends at `1/4` and the last
begins at `3/4`. -/
theorem intervals_circleInterval :
    (circleInterval.1.1 0).b 0 (ExtSimplex.vertex 0) = 1 / 4 ∧
      (circleInterval.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0) = 3 / 4 :=
  ⟨(circleAtLevel_spec castSucc_level).2.1, (circleAtLevel_spec castSucc_level).2.2⟩

/-- Every point of `circleInterval` lies strictly between its two intervals in the first
direction. -/
theorem between_circleInterval (y : TotalInf (1 + 1) 0)
    (hy : y ∈ GraphInf.support (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (circleInterval.1.2 0)) :
    (circleInterval.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0 ∧
      y.2.1 0 < (circleInterval.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0) := by
  obtain ⟨x, hx, he⟩ := ((mem_support_circleInterval y).1 hy).1
  obtain ⟨h1, h2⟩ := circleSet_height hx
  have he0 : x.2.1 0 = y.2.1 0 := congrFun (congrArg (fun t => t.2.1) he) 0
  rw [intervals_circleInterval.1, intervals_circleInterval.2]
  constructor <;> linarith

/-- The map of the circle under `midScale` is smooth. -/
theorem contMDiff_midScale_circle :
    ContMDiff (𝓡 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ)) ∞
      fun z : Circle => midScale (z : ℂ) := by
  have h : ContDiff ℝ ∞ midScale := by
    rw [midScale_eq]
    exact midScaleLinear.contDiff.add contDiff_const
  exact h.contMDiff.comp Manifold.contMDiff_circle_coe

/-- The map of the circle under `midScale` has injective differentials. -/
theorem injective_mfderiv_midScale_circle (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ))
      (fun z : Circle => midScale (z : ℂ)) z) := by
  have hs : HasFDerivAt midScale midScaleLinear (z : ℂ) := by
    rw [midScale_eq]
    exact midScaleLinear.hasFDerivAt.add_const _
  have hd : mfderiv (𝓡 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin (1 + 1) → ℝ))
      (fun z : Circle => midScale (z : ℂ)) z =
      midScaleLinear.comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) :=
    (hs.hasMFDerivAt.comp z
      ((Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  rw [hd]
  exact injective_midScaleLinear.comp (injective_mfderiv_circle_coe z)

/-- The circle is embedded as the fibre of the bordism of `circleInterval` over the midpoint of
its interval in the second direction. -/
theorem isEmbeddedClosedManifold_circleInterval :
    PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 1)
      ((((PBordStrGamma.forget (F := EuclideanSpace ℝ (Fin (1 + 1)))
          (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).app
            (1 : ℕ)).app _).app (op ⦋0⦌) circleInterval)
      Unoriented.BordismB.circleManifold circleMid := by
  refine ⟨1, fun z : Circle => midScale (z : ℂ), contMDiff_midScale_circle, ?_,
    injective_mfderiv_midScale_circle, fun z => rfl, ?_⟩
  · intro z w h
    rw [midScale_eq] at h
    exact Subtype.ext (injective_midScaleLinear (add_right_cancel h))
  · have hm : ∀ y : TotalInf (1 + 1) 0, y.2.1 (Fin.addNat 0 1) = y.2.1 1 := fun _ => rfl
    ext y
    rw [Set.mem_inter_iff]
    change _ ↔ y ∈ GraphInf.support _ _ (circleInterval.1.2 0) ∧ y.2.1 1 = ((0 : ℝ) + 1) / 2
    rw [mem_support_circleInterval]
    constructor
    · rintro ⟨(z : Circle), rfl⟩
      have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
        have h := Circle.normSq_coe z
        rwa [Complex.normSq_apply] at h
      refine ⟨⟨⟨((fun _ => (z : ℂ).re / 8), (fun _ => 1 / 2 + (z : ℂ).im / 8),
        ExtSimplex.vertex 0), ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · show ((z : ℂ).re / 8) ^ 2 + (1 / 2 + (z : ℂ).im / 8 - 1 / 2) ^ 2 = 1 / 64
        linear_combination (1 / 64 : ℝ) * hz
      · refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
        fin_cases i
        rfl
      · show (0 : ℝ) < 1 / 2
        norm_num
      · show (1 / 2 : ℝ) < 1
        norm_num
      · show (1 / 2 : ℝ) = (0 + 1) / 2
        norm_num
    · rintro ⟨⟨⟨x, hx, he⟩, -, -⟩, h3⟩
      have hx' : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
      have hz : (⟨8 * x.1 0, 8 * (x.2.1 0 - 1 / 2)⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
        refine mem_sphere_zero_iff_norm.2 ?_
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        show Real.sqrt ((8 * x.1 0) ^ 2 + (8 * (x.2.1 0 - 1 / 2)) ^ 2) = 1
        rw [show (8 * x.1 0) ^ 2 + (8 * (x.2.1 0 - 1 / 2)) ^ 2 = 1 by
          linear_combination 64 * hx', Real.sqrt_one]
      refine ⟨(Subtype.mk (⟨8 * x.1 0, 8 * (x.2.1 0 - 1 / 2)⟩ : ℂ) hz : Circle), ?_⟩
      refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
      · have hx1 : extendZero 1 x.1 = y.1 := congrArg Prod.fst he
        refine (congrArg (extendZero 1) (funext fun i => ?_)).trans hx1
        rw [Fin.fin_one_eq_zero i]
        show 8 * x.1 0 / 8 = x.1 0
        ring
      · fin_cases i
        · refine Eq.trans ?_ (congrFun (congrArg (fun t => t.2.1) he) 0)
          show 1 / 2 + 8 * (x.2.1 0 - 1 / 2) / 8 = x.2.1 0
          ring
        · show (1 / 2 : ℝ) = y.2.1 1
          rw [h3]
          norm_num

/-- The circle is the torus of dimension one. -/
def circleTorus :
    Circle ≃ₘ^∞⟮𝓡 1, ModelWithCorners.pi fun _ : Fin 1 => 𝓡 1⟯ (Fin 1 → Circle) where
  toFun z := fun _ => z
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i => by rw [Fin.fin_one_eq_zero i]
  contMDiff_toFun := Manifold.contMDiff_pi (fun _ : Fin 1 => 𝓡 1) fun _ => contMDiff_id
  contMDiff_invFun := Manifold.contMDiff_pi_apply (fun _ : Fin 1 => 𝓡 1) 0

end

end HigherBord
