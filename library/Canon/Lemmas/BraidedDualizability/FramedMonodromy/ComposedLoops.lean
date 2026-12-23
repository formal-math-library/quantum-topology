/-
The loop of a composite of framed diffeomorphisms.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.BlendedLoops

/-!
# Loops of composites

For two framed diffeomorphisms `f` and `g` the mixtures of the marking, its composite with `g`
and that with `f ∘ g` form a triangle whose first edge is the canonical loop of `g`, whose second
is that of `f`, reparametrised by `g`, and whose long edge is a loop of `f ∘ g`. So a
multiplicative function on edges is multiplicative on canonical loops.

## Main results

* `BraidedDualizability.FFT.IsEdgeCocycle.canonical_mul`, `canonical_one`: products and identity.
* `BraidedDualizability.FFT.IsEdgeCocycle.exists_monoidHom`: the homomorphism of the mapping
  class group whose values the function takes on mapping loops.
-/

open CategoryTheory Opposite Bundle Set Function HigherBord HigherBord.PBordFrGamma HigherCat
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace BraidedDualizability.FFT

/-- The weights of the three embeddings in the triangle. -/
def triangleWeights (q : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1 - Real.smoothTransition q.1, Real.smoothTransition q.1 * (1 - Real.smoothTransition q.2),
    Real.smoothTransition q.1 * Real.smoothTransition q.2]

/-- The weights sum to one. -/
theorem sum_triangleWeights (q : ℝ × ℝ) :
    triangleWeights q 0 + triangleWeights q 1 + triangleWeights q 2 = 1 := by
  simp [triangleWeights]
  ring

/-- The weights are smooth. -/
theorem contDiff_triangleWeights (i : Fin 3) : ContDiff ℝ ∞ fun q => triangleWeights q i := by
  have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.2 :=
    Real.smoothTransition.contDiff.comp contDiff_snd
  fin_cases i
  exacts [contDiff_const.sub h₁, h₁.mul (contDiff_const.sub h₂), h₁.mul h₂]

variable {n r : ℕ} [NeZero n] {K : Fin n → SimplexCategory} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {hF : Manifold.IsTangentFraming F}
  {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}

variable (j) in
/-- The mixture of the marking and its composites with `g` and with `f ∘ g`. -/
def triangleMap (f g : Manifold.FramedDiffeo hF) (q : (ℝ × ℝ) × M) :
    (Fin (r + (r + n) + (r + (r + n) + n)) → ℝ) × (Fin n → ℝ) :=
  mixThree r n (triangleWeights q.1)
    (j q.2, j (g.toHomeomorph q.2), j ((f * g).toHomeomorph q.2))

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The mixture is smooth. -/
theorem contMDiff_triangleMap (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j)
    (f g : Manifold.FramedDiffeo hF) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n))
      𝓘(ℝ, (Fin (r + (r + n) + (r + (r + n) + n)) → ℝ) × (Fin n → ℝ)) ∞ (triangleMap j f g) := by
  have h₁ := (contDiff_mixThree (r := r) (n := n)
    (c := fun z : (ℝ × ℝ) × (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)) ×
      ((Fin r → ℝ) × (Fin n → ℝ))) => triangleWeights z.1) (U := fun z => z.2)
    (fun i => (contDiff_triangleWeights i).comp contDiff_fst) contDiff_snd).comp_contMDiff
    (contMDiff_fst.prodMk_space ((hj.comp contMDiff_snd).prodMk_space
      (((hj.comp g.smooth).comp contMDiff_snd).prodMk_space
        ((hj.comp (f * g).smooth).comp contMDiff_snd))) :
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n)) _ ∞ fun q : (ℝ × ℝ) × M =>
        (q.1, (j q.2, j (g.toHomeomorph q.2), j ((f * g).toHomeomorph q.2))))
  simp only [Function.comp_def] at h₁
  exact h₁

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The mixture is injective at every point of the plane. -/
theorem injective_triangleMap (hinj : Function.Injective j) (f g : Manifold.FramedDiffeo hF)
    (q : ℝ × ℝ) :
    Function.Injective fun x => triangleMap j f g (q, x) := fun x y e => by
  rcases eq_or_eq_or_eq_of_mixThree_eq (sum_triangleWeights q) e with e' | e' | e'
  exacts [hinj e', g.toHomeomorph.injective (hinj e'), (f * g).toHomeomorph.injective (hinj e')]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The mixture has injective differentials along the manifold. -/
theorem injective_mfderiv_triangleMap
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x))
    (f g : Manifold.FramedDiffeo hF) (q : ℝ × ℝ) (x : M) :
    Function.Injective (mfderiv (𝓡∂ n)
      𝓘(ℝ, (Fin (r + (r + n) + (r + (r + n) + n)) → ℝ) × (Fin n → ℝ))
      (fun y => triangleMap j f g (q, y)) x) := fun v w e => by
  have hj' : ∀ y, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j y := fun y =>
    hj.mdifferentiableAt (by simp)
  have hφ : ∀ φ : Manifold.FramedDiffeo hF, MDifferentiableAt (𝓡∂ n)
      𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (fun y => j (φ.toHomeomorph y)) x := fun φ =>
    (hj' _).comp x (φ.smooth.mdifferentiableAt (by simp))
  have hcomp : ∀ φ : Manifold.FramedDiffeo hF, Function.Injective (mfderiv (𝓡∂ n)
      𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (fun y => j (φ.toHomeomorph y)) x) := fun φ => by
    rw [show (fun y => j (φ.toHomeomorph y)) = j ∘ φ.toHomeomorph from rfl,
      mfderiv_comp x (hj' _) (φ.smooth.mdifferentiableAt (by simp))]
    exact (hd _).comp (injective_mfderiv_framedDiffeo φ x)
  have key := mfderiv_apply_triple (mixThree r n (triangleWeights q)) (hj' x) (hφ g) (hφ (f * g))
  rcases eq_or_eq_or_eq_of_mixThree_eq (sum_triangleWeights q)
    ((key v).symm.trans (e.trans (key w))) with e' | e' | e'
  exacts [hd x e', hcomp g e', hcomp (f * g) e']

omit [T2Space M] [SecondCountableTopology M] [BoundarylessManifold (𝓡∂ n) M] in
/-- The mixture is bounded. -/
theorem isBounded_triangleMap (hj : Continuous j) (f g : Manifold.FramedDiffeo hF) :
    Bornology.IsBounded (range fun q => (triangleMap j f g q).1) := by
  have hc : Continuous fun z : (ℝ × ℝ) × M =>
      (![1 - z.1.1, z.1.1 * (1 - z.1.2), z.1.1 * z.1.2],
        (j z.2, j (g.toHomeomorph z.2), j ((f * g).toHomeomorph z.2))) :=
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).prodMk
      ((hj.comp continuous_snd).prodMk
        (((hj.comp g.toHomeomorph.continuous).comp continuous_snd).prodMk
          ((hj.comp (f * g).toHomeomorph.continuous).comp continuous_snd)))
  have hm := (contDiff_mixThree (r := r) (n := n)
    (c := fun z : (Fin 3 → ℝ) × (((Fin r → ℝ) × (Fin n → ℝ)) × ((Fin r → ℝ) × (Fin n → ℝ)) ×
      ((Fin r → ℝ) × (Fin n → ℝ))) => z.1) (U := fun z => z.2)
    (fun i => (contDiff_apply ℝ ℝ i).comp contDiff_fst) contDiff_snd).continuous.fst.comp hc
  simp only [Function.comp_def] at hm
  refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod isCompact_univ |>.image hm).isBounded.subset
      (range_subset_iff.2 fun q => ?_)
  exact ⟨((Real.smoothTransition q.1.1, Real.smoothTransition q.1.2), q.2),
    ⟨⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, trivial⟩, rfl⟩

variable (hp : PBordFrGamma.IsClosedFramedManifold p M F) (h : PBordFrGamma.IsMarking p M F j)

/-- The triangle of two framed diffeomorphisms. -/
def triangleFamily (f g : Manifold.FramedDiffeo hF) :
    PlanarFamily n (r + (r + n) + (r + (r + n) + n)) (fun i => (K i).len) M where
  map := triangleMap j f g
  smooth := contMDiff_triangleMap h.1 f g
  injective := injective_triangleMap h.2.1 f g
  immersive := injective_mfderiv_triangleMap h.1 h.2.2.1 f g
  bounded := isBounded_triangleMap h.1.continuous f g
  matrix := ⟨fun q => g.homotopy (projIcc 0 1 zero_le_one (1 - q.1.1), q.2) *
      f.homotopy (projIcc 0 1 zero_le_one (1 - q.1.2), g.toHomeomorph q.2),
    (g.homotopy.continuous.comp ((continuous_projIcc.comp
      (continuous_const.sub continuous_fst.fst)).prodMk continuous_snd)).mul
    (f.homotopy.continuous.comp ((continuous_projIcc.comp
      (continuous_const.sub continuous_fst.snd)).prodMk
        (g.toHomeomorph.continuous.comp continuous_snd)))⟩
  level := hp.1
  lo i b _ := (p.1.1 i).a b (ExtSimplex.vertex 0)
  hi i b _ := (p.1.1 i).b b (ExtSimplex.vertex 0)
  smooth_lo _ _ := contDiff_const
  smooth_hi _ _ := contDiff_const
  lt i b _ := (p.1.1 i).lt b _
  lo_mono i b b' hb _ := (p.1.1 i).a_mono b b' hb _
  hi_mono i b b' hb _ := (p.1.1 i).b_mono b b' hb _
  between q x i := by
    have h12 := between_convex (Real.smoothTransition.nonneg q.2)
      (Real.smoothTransition.le_one q.2)
      (IsMarking.between h hp (g.toHomeomorph x) i)
      (IsMarking.between h hp ((f * g).toHomeomorph x) i)
    have e := between_convex (Real.smoothTransition.nonneg q.1) (Real.smoothTransition.le_one q.1)
      (IsMarking.between h hp x i) h12
    simp only [triangleMap, mixThree_snd, triangleWeights, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · linarith [e.1]
    · linarith [e.2]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- Where the second coordinate is `0` the mixture is the isotopy of `g`, where the first is `1`
that of `f` after `g`. -/
theorem extendZeroProd_triangleMap (f g : Manifold.FramedDiffeo hF) (t : ℝ) (x : M) :
    extendZeroProd _ n (triangleMap j f g ((t, 0), x)) =
        extendZeroProd _ n (isotopy j g t x) ∧
      extendZeroProd _ n (triangleMap j f g ((1, t), x)) =
        extendZeroProd _ n (isotopy j f t (g.toHomeomorph x)) := by
  constructor <;>
  · rw [triangleMap, extendZeroProd_mixThree (by simp [triangleWeights])]
    refine congrArg _ ?_
    simp only [isotopy, mix_apply, combine_apply, triangleWeights]
    simp [mul_comm]

include hp h in
/-- A multiplicative function on edges is multiplicative on canonical loops. -/
theorem IsEdgeCocycle.canonical_mul {G : Type*} [Monoid G]
    {μ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌ → G} (hμ : IsEdgeCocycle p μ)
    (f g : Manifold.FramedDiffeo hF) :
    μ (canonicalLoop hp h (f * g)) = μ (canonicalLoop hp h f) * μ (canonicalLoop hp h g) := by
  let D := triangleFamily hp h f g
  obtain ⟨e₁, e₂, e₃, -⟩ := lowerHalf_comp
  have hsum : ∀ s : ExtSimplex 1, s.1 0 + s.1 1 = 1 := fun s => by
    simpa [Fin.sum_univ_two] using s.2
  -- the corners
  have v₀ : D.IsVertexAt F p j (0, 0) := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, id, surjective_id, mdifferentiable_id,
      fun x => (extendZeroProd_triangleMap f g 0 x).1.trans (extendZeroProd_isotopy_zero g x),
      fun x v => ?_⟩
    change mfderiv (𝓡∂ n) (𝓡∂ n) id x (F x ((g.homotopy (projIcc 0 1 zero_le_one (1 - 0), x) *
      f.homotopy (projIcc 0 1 zero_le_one (1 - 0), g.toHomeomorph x)).val v)) = F x v
    rw [sub_zero, projIcc_right, mfderiv_id,
      show g.homotopy (⟨1, right_mem_Icc.2 zero_le_one⟩, x) = 1 from g.homotopy_one x,
      show f.homotopy (⟨1, right_mem_Icc.2 zero_le_one⟩, g.toHomeomorph x) = 1 from
        f.homotopy_one _, one_mul]
    rfl
  have v₁ : D.IsVertexAt F p j (1, 0) := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, g.toHomeomorph, g.toHomeomorph.surjective,
      g.smooth.mdifferentiable (by simp),
      fun x => (extendZeroProd_triangleMap f g 1 x).1.trans (extendZeroProd_isotopy_one g x),
      fun x v => ?_⟩
    change mfderiv (𝓡∂ n) (𝓡∂ n) g.toHomeomorph x (F x ((g.homotopy
      (projIcc 0 1 zero_le_one (1 - 1), x) * f.homotopy (projIcc 0 1 zero_le_one (1 - 0),
        g.toHomeomorph x)).val v)) = _
    rw [sub_self, sub_zero, projIcc_left, projIcc_right,
      show f.homotopy (⟨1, right_mem_Icc.2 zero_le_one⟩, g.toHomeomorph x) = 1 from
        f.homotopy_one _, mul_one]
    exact g.homotopy_zero x v
  have v₂ : D.IsVertexAt F p j (1, 1) := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, (f * g).toHomeomorph,
      (f * g).toHomeomorph.surjective, (f * g).smooth.mdifferentiable (by simp),
      fun x => (extendZeroProd_triangleMap f g 1 x).2.trans (extendZeroProd_isotopy_one f _),
      fun x v => ?_⟩
    change mfderiv (𝓡∂ n) (𝓡∂ n) (f * g).toHomeomorph x (F x ((g.homotopy
      (projIcc 0 1 zero_le_one (1 - 1), x) * f.homotopy (projIcc 0 1 zero_le_one (1 - 1),
        g.toHomeomorph x)).val v)) = _
    rw [sub_self, projIcc_left]
    exact (f * g).homotopy_zero x v
  have hlow := hμ.map_triangle (D.simplex hF lowerHalf) fun i => by
    fin_cases i
    exacts [v₀.corner_eq hp h hF (by simp), v₁.corner_eq hp h hF (by simp),
      v₂.corner_eq hp h hF (by simp)]
  simp only [D.spatial_simplex hF, e₁, e₂, e₃] at hlow
  -- the edges
  have hg : D.simplex hF timeLine = canonicalLoop hp h g := by
    refine PlanarFamily.simplex_congr hF (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun s x => (extendZeroProd_triangleMap f g _ x).1) fun s x => ?_
    change g.homotopy _ * f.homotopy (projIcc 0 1 zero_le_one (1 - 0), g.toHomeomorph x) =
      g.homotopy _
    rw [sub_zero, projIcc_right,
      show f.homotopy (⟨1, right_mem_Icc.2 zero_le_one⟩, g.toHomeomorph x) = 1 from
        f.homotopy_one _, mul_one]
  have hf : D.simplex hF rightLine = canonicalLoop hp h f := by
    refine PlanarFamily.simplex_eq_simplex hF (fun _ => g.toHomeomorph)
      (fun _ => g.toHomeomorph.surjective) (fun _ => g.smooth.mdifferentiable (by simp))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun s x => ?_) fun s x v => ?_
    · change extendZeroProd _ n (triangleMap j f g ((s.1 0 + s.1 1, s.1 1), x)) = _
      rw [hsum]
      exact (extendZeroProd_triangleMap f g _ x).2
    · change mfderiv (𝓡∂ n) (𝓡∂ n) g.toHomeomorph x (F x ((g.homotopy
        (projIcc 0 1 zero_le_one (1 - (s.1 0 + s.1 1)), x) *
          f.homotopy (projIcc 0 1 zero_le_one (1 - s.1 1), g.toHomeomorph x)).val v)) = _
      rw [hsum, sub_self, projIcc_left]
      exact g.homotopy_zero x _
  have hdiag : μ (D.simplex hF diagLine) = μ (canonicalLoop hp h (f * g)) :=
    hμ.eq_canonical (A := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
      { start := fun x =>
          (extendZeroProd_triangleMap f g 0 x).1.trans (extendZeroProd_isotopy_zero g x)
        finish := fun x =>
          (extendZeroProd_triangleMap f g 1 x).2.trans (extendZeroProd_isotopy_one f _)
        matrix := fun t x => by
          change g.homotopy (projIcc 0 1 zero_le_one (1 - (t : ℝ)), x) *
            f.homotopy (projIcc 0 1 zero_le_one (1 - (t : ℝ)), g.toHomeomorph x) = _
          rw [projIcc_one_sub, projIcc_val]
          rfl
        lo := fun _ _ _ _ => rfl
        hi := fun _ _ _ _ => rfl }
  rw [← hdiag, hlow, hf, hg]

include hp h in
/-- A multiplicative function on edges is one on the canonical loop of the identity. -/
theorem IsEdgeCocycle.canonical_one {G : Type*} [Monoid G]
    {μ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌ → G} (hμ : IsEdgeCocycle p μ) :
    μ (canonicalLoop hp h (1 : Manifold.FramedDiffeo hF)) = 1 := by
  have e := hμ.eq_canonical (D := markingFamily hp h) (A := 0)
    (φ := (1 : Manifold.FramedDiffeo hF)) (hp := hp) (h := h)
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  rw [← e, ContinuousLinearMap.zero_comp, simplex_markingFamily_eq_spatial]
  exact hμ.map_degenerate

include hp h in
/-- A multiplicative function on edges takes on the mapping loops at a marked vertex, starting at
the marking, the values of a homomorphism of the framed mapping class group. -/
theorem IsEdgeCocycle.exists_monoidHom {G : Type*} [Monoid G]
    {μ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌ → G} (hμ : IsEdgeCocycle p μ) :
    ∃ m : Manifold.FramedMCG hF →* G,
      ∀ (γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌) (a : Manifold.FramedMCG hF),
        PBordFrGamma.IsMappingLoop γ M hF j a →
        (∀ i : Fin 2, StableStrTuple.spatial (fun _ : Fin 1 => i) γ = p) → μ γ = m a := by
  let m₀ : Manifold.FramedDiffeo hF →* G :=
    { toFun := fun φ => μ (canonicalLoop hp h φ)
      map_one' := hμ.canonical_one hp h
      map_mul' := hμ.canonical_mul hp h }
  refine ⟨QuotientGroup.lift _ m₀ fun φ hφ => ?_, fun γ a hγ hends => ?_⟩
  · exact (hμ.canonical_congr hφ).trans (hμ.canonical_one hp h)
  · obtain ⟨φ, rfl, e⟩ := hμ.eq_canonical_of_isMappingLoop (hp := hp) (h := h) hγ hends
    exact e

end BraidedDualizability.FFT
