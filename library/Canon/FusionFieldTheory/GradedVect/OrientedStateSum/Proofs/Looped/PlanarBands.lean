/-
Edges of products and stabilised motions of planar surfaces as bands.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandAgreement
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandInstances
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PlanarSeam
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceEdge

/-!
# Edges of planar surfaces as bands

An edge between the intervals whose graph is the product of a moving surface with the last
interval is, with these intervals, a band: the points of the moving surface are bounded, since
those of a simplex are.  The stabilisation of a motion of planar surfaces, and the edge which
moves the last interval of a surface at a seam, are such products.

## Main definitions and results

* `FusionFieldTheory.lineBand`: the moving surface times the line, affine over the last interval.
* `FusionFieldTheory.exists_isBand_of_productGraph`: **an edge of a product is a band.**
* `FusionFieldTheory.exists_isBand_stabilised`: the stabilised motion of a planar surface.
* `FusionFieldTheory.IsPlanarSeam.exists_isBand`: the edge at a seam.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The band of a moving surface: the surface times the line, run affinely over the last
interval. -/
def lineBand {S : Type} {r l : ℕ} (H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ))
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l) (t : Fin l → ℝ) (p : S × ℝ) :
    (Fin r → ℝ) × (Fin 3 → ℝ) :=
  withHeight r (H t p.1,
    (1 - p.2) * (I 2).a 0 (timePoint t) + p.2 * (I 2).b (Fin.last _) (timePoint t))

/-- The bands of moving surfaces with equal points and equal intervals have equal points. -/
theorem extendZeroProd_lineBand_congr {S : Type} {r r' l l' : ℕ}
    {H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    {H' : (Fin l' → ℝ) → S → (Fin r' → ℝ) × (Fin 2 → ℝ)}
    {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
    {I' : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l'} {t : Fin l → ℝ} {t' : Fin l' → ℝ}
    {p : S × ℝ} (hH : extendZeroProd r 2 (H t p.1) = extendZeroProd r' 2 (H' t' p.1))
    (ha : (I 2).a 0 (timePoint t) = (I' 2).a 0 (timePoint t'))
    (hb : (I 2).b (Fin.last _) (timePoint t) = (I' 2).b (Fin.last _) (timePoint t')) :
    extendZeroProd r 3 (lineBand H I t p) = extendZeroProd r' 3 (lineBand H' I' t' p) := by
  refine Prod.ext ?_ ?_
  · exact (congrArg Prod.fst hH :)
  · refine (withHeight_snd _ _).trans (Eq.trans ?_ (withHeight_snd _ _).symm)
    have h2 : (H t p.1).2 = (H' t' p.1).2 := congrArg Prod.snd hH
    rw [h2, ha, hb]

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {r l : ℕ}
  {H : (Fin l → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}

omit [IsManifold (𝓡 2) ∞ S] in
/-- The points of a moving surface in the graph of a simplex are bounded. -/
theorem isBounded_range_of_productGraph
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌}
    {g : (Fin l → ℝ) × S × ℝ → X} {A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)}
    (hG : σ.1.2 0 = productGraph H σ.1.1 g A) :
    Bornology.IsBounded (range fun z : (Fin l → ℝ) × S => (H z.1 z.2).1) := by
  obtain ⟨r', hr'⟩ := σ.2.1
  obtain ⟨τ, -, hτ⟩ := hr' 0
  let L : (Fin r' → ℝ) → Fin r → ℝ := fun y i => extendZero r' y i
  have hL : Continuous L := continuous_pi fun i => by
    by_cases h : (i : ℕ) < r'
    · simpa only [L, extendZero, dif_pos h] using continuous_apply (⟨i, h⟩ : Fin r')
    · simpa only [L, extendZero, dif_neg h] using continuous_const
  refine (τ.isBounded.isCompact_closure.image hL).isBounded.subset ?_
  rintro _ ⟨⟨t, x⟩, rfl⟩
  obtain ⟨c, h0, h1⟩ := exists_between
    (((σ.1.1 2).lt 0 (timePoint t)).trans_le ((σ.1.1 2).b_mono _ _ (Fin.le_last _) _))
  obtain ⟨q, hq⟩ := hτ.ge (hG.ge ⟨(t, x, c), ⟨h0, h1⟩, 0, 0, rfl⟩)
  have e : extendZero r' q.1.1.1 = extendZero r (H t x).1 :=
    congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 l => z.1.1.1) hq
  refine ⟨q.1.1.1, subset_closure ⟨_, q.2.1, rfl⟩, funext fun i => ?_⟩
  show extendZero r' q.1.1.1 i = (H t x).1 i
  rw [e]
  simp [extendZero]

variable [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]

/-- **An edge of a product is a band.** See the module's doc. -/
theorem exists_isBand_of_productGraph
    (hH : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞
      (fun z : (Fin l → ℝ) × S => H z.1 z.2))
    (hinj : ∀ t, Function.Injective (H t))
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌} (hσ : IsBetween σ)
    {g : (Fin l → ℝ) × S × ℝ → X} {A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)}
    (hG : σ.1.2 0 = productGraph H σ.1.1 g A)
    (hA : Continuous fun w : ((Fin l → ℝ) × S × ℝ) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g w.1) (A w.1 w.2))
    (hfr : ∀ t c, IsFraming φ o (H t) (fun x => g (t, x, c)) fun x => A (t, x, c)) :
    ∃ (g' : (Fin l → ℝ) × (S × ℝ) → X) (A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)),
      IsBand φ o σ.1.1 (lineBand H σ.1.1) g' A' ∧
        IsBandRestriction σ.1.1 (lineBand H σ.1.1) g' A' id σ := by
  obtain ⟨g', A', h, hG'⟩ := exists_isBand_productGraph hH hinj
    (isBounded_range_of_productGraph hG) σ.1.1
    (fun t x i hi => between_of_productGraph hσ hG t x hi) hA hfr
  exact ⟨g', A', h, isBandRestriction_id rfl (hG.trans hG'.symm)⟩

variable {X₀ Q₀ : Type} [TopologicalSpace X₀] {E₀ : X₀ → Type} [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℝ (E₀ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₀)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E₀] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E₀]
  {φ₀ : Q₀ → OrthonormalFrameB 2 E₀} {u : Q₀ → Q}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₀ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}

/-- **The stabilisation of a motion of planar surfaces is a band** with the unit interval as its
last interval. See the module's doc. -/
theorem exists_isBand_stabilised (hΦ : Stabilise.IsStabilisingIso Φ)
    (hframe : ∀ q, Stabilise.IsStabilisedFrame Φ (φ₀ q) (φ (u q)))
    {σ : (((planar E₀).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋l⦌}
    {g : (Fin l → ℝ) × S → X₀} {A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E₀ (g q)}
    (hG : σ.1.2 0 = Stabilise.surfaceGraph H g A)
    (hH : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞
      (fun z : (Fin l → ℝ) × S => H z.1 z.2))
    (hinj : ∀ t, Function.Injective (H t))
    (hbtw : ∀ t x i, (σ.1.1 i).b 0 (timePoint t) < (H t x).2 i ∧
      (H t x).2 i < (σ.1.1 i).a (Fin.last _) (timePoint t))
    (hg : Continuous g)
    (hA : Continuous fun z : ((Fin l → ℝ) × S) × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2))
    (hpos : ∀ t x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x)), b.orientation = o.toFun x → ∃ y : PositiveFrame φ₀, ∀ i,
      (⟨g (t, x), A (t, x) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E₀) = ⟨y.proj, y.vec i⟩) :
    let τ := (Stabilise.stabiliseLevel hΦ).app (op ⦋l⦌) σ
    τ.1.1 2 = IntSimplex.unit _ l ∧
      ∃ (g' : (Fin l → ℝ) × (S × ℝ) → X) (A' : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' q)),
        IsBand φ o τ.1.1 (lineBand H τ.1.1) g' A' ∧
          IsBandRestriction τ.1.1 (lineBand H τ.1.1) g' A' id τ := by
  intro τ
  have hk : (fun i : Fin 2 => surfaceSteps i.castSucc) =
      fun i => (loopIndex 2 (zeroIndex 0) i).len := funext fun i => by fin_cases i <;> rfl
  let J : ∀ i : Fin 2, IntSimplex (surfaceSteps i.castSucc) l := fun i =>
    cast (congrArg (fun n => IntSimplex n l) (congrFun hk i).symm) (σ.1.1 i)
  obtain ⟨σ', hσ, hσI, hσG⟩ := exists_tuple_heq hk.symm J σ fun i => (cast_heq _ _).symm
  have hτ : τ = Stabilise.stabiliseTuple (k := surfaceSteps) Φ hΦ σ' :=
    Stabilise.stabiliseLevel_app hΦ σ σ' hσ
  have hI : τ.1.1 = prodIntervals J := by
    rw [hτ]
    exact congrArg prodIntervals hσI
  have h2 : τ.1.1 2 = IntSimplex.unit _ l := by
    rw [hI, show (2 : Fin 3) = Fin.last 2 from rfl, prodIntervals_last]
  obtain ⟨g', A', -, hA', hfr, -, hgraph⟩ :=
    Stabilise.exists_framing_family hΦ hframe hg A hA hpos
  have hG' : τ.1.2 0 = productGraph H τ.1.1 (fun q => g' (q.1, q.2.1))
      fun q => A' (q.1, q.2.1) := by
    rw [← hgraph τ.1.1 h2, hτ]
    exact congrArg (Stabilise.stabiliseGraph Φ) ((congrFun hσG 0).trans hG)
  have hbtw' : ∀ t x (i : Fin 3), (i : ℕ) < 2 →
      (τ.1.1 i).b 0 (timePoint t) < (withHeight r (H t x, (0 : ℝ))).2 i ∧
        (withHeight r (H t x, (0 : ℝ))).2 i < (τ.1.1 i).a (Fin.last _) (timePoint t) := by
    intro t x i hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, j.castSucc = i := ⟨⟨i, hi⟩, rfl⟩
    have hh := hbtw t x j
    have hJ : J j ≍ σ.1.1 j := cast_heq _ _
    rw [hI, prodIntervals_castSucc, withHeight_snd]
    fin_cases j <;>
    · erw [eq_of_heq hJ]
      exact hh
  refine ⟨h2, ?_⟩
  obtain ⟨g'', A'', h, hG''⟩ := exists_isBand_productGraph (φ := φ) (o := o) hH hinj
    (isBounded_range_of_productGraph hG') τ.1.1 hbtw' (g := fun q => g' (q.1, q.2.1))
    (A := fun q => A' (q.1, q.2.1))
    (hA'.comp (((continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).comp continuous_fst)).prodMk continuous_snd))
    fun t _ => hfr t
  exact ⟨g'', A'', h, isBandRestriction_id rfl (hG'.trans hG''.symm)⟩

variable {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {p₀ : (((planar E₀).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {g' : S → X} {A' : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g' x)}
  {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {τ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}

/-- **The edge at a seam is a band:** the surface at rest times the moving last interval. -/
theorem IsPlanarSeam.exists_isBand (h : IsPlanarSeam Φ φ₀ φ o e p₀ g' A' p τ) :
    ∃ (g : (Fin 1 → ℝ) × (S × ℝ) → X) (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)),
      IsBand φ o τ.1.1 (lineBand (fun _ => e) τ.1.1) g A ∧
        IsBandRestriction τ.1.1 (lineBand (fun _ => e) τ.1.1) g A id τ := by
  obtain ⟨⟨he, hinj, -, -⟩, -, -, hfr, -, hI, hG, hb⟩ := h
  refine exists_isBand_of_productGraph (he.comp contMDiff_snd) (fun _ => hinj) hb
    (g := fun q => g' q.2.1) (A := fun q => A' q.2.1) (hG.trans ?_) ?_ fun _ _ => hfr
  · rw [hI]
    rfl
  · exact hfr.2.1.comp (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk
      continuous_snd)

end FusionFieldTheory
