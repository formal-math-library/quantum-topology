/-
The diagrams of genus one of a lens space with the two solid tori exchanged.
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensReversal
import Canon.HeegaardFloer.SpinClass.Sanity
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Sides
import Canon.Lemmas.FloerAnalysis.SpinClass.BasepointRegion
import Canon.Lemmas.StatementNotions.LensInvolution.ConjugateClass

/-!
# Conjugate structures on a lens space

A projection of the three-sphere onto `L(p, 1)` preceded by `(z, w) ↦ (a w, b z)` is again one, for
the same orientation.  For suitable `a` and `b` the two diagrams of genus one have the same circles
in the manifold, with the solid tori and the circles exchanged, and base points in one region.  So a
generator that belongs to a structure on the one belongs to the conjugate structure on the other.

## Main results

* `FloerAnalysis.LensConjugation.mem_spinGenerators`: the generators of conjugate structures.
-/

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.LensConjugation

open FramedUnknot LensDiagram FurtherNotions

attribute [local instance] finrank_real_complexPlane_eq_three_add_one
  LensReversal.fact_finrank_four

/-! ### The exchange -/

/-- The map `(z, w) ↦ (w, b z)`. -/
def turn (b : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.rot 1 b (ComplexSphere.swap x)

/-- It is an isometry of `ℝ⁴` in real coordinates. -/
theorem sphereEquiv_exchange (b : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Manifold.sphereEquiv (FarFloer.LensBerge.Projection.exchange b) (coordSphere x) =
      coordSphere (turn b x) := by
  apply Subtype.ext
  change FarFloer.LensBerge.Projection.exchange b (coordSphere x : EuclideanSpace ℝ (Fin 4)) = _
  rw [coe_coordSphere, coe_coordSphere]
  ext i
  fin_cases i <;> simp [FarFloer.LensBerge.Projection.exchange, Manifold.swapPairs_apply, turn]
  ring

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {p : ℕ} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
theorem isLensSpaceProjection_turn (h : IsLensSpaceProjection (𝓡 3) p 1 f) (b : Circle) :
    IsLensSpaceProjection (𝓡 3) p 1 (f ∘ turn b) :=
  (h.comp_rot 1 b).comp_swap (q' := 1) rfl

omit [T2Space M] in
theorem preserves_turn (h : IsLensSpaceProjection (𝓡 3) p 1 f)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) (b : Circle) :
    (Manifold.sphereOrientation 3).Preserves o ((f ∘ turn b) ∘ coordSphere.symm) := by
  have e : (f ∘ turn b) ∘ coordSphere.symm = (f ∘ coordSphere.symm) ∘
      Manifold.sphereEquiv (FarFloer.LensBerge.Projection.exchange b) := funext fun x => by
    obtain ⟨y, rfl⟩ := coordSphere.toEquiv.surjective x
    refine congrArg f (Eq.trans (congrArg (turn b) (coordSphere.toEquiv.symm_apply_apply y)) ?_)
    exact ((congrArg coordSphere.symm (sphereEquiv_exchange b y)).trans
      (coordSphere.toEquiv.symm_apply_apply _)).symm
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ (f ∘ coordSphere.symm) :=
    h.1.contMDiff.comp coordSphere.symm.contMDiff
  intro x
  rw [e]
  exact (ho _).comp (FarFloer.LensBerge.Projection.preserves_exchange b x)
    ((hf _).mdifferentiableAt (by simp))
    ((Manifold.contMDiff_sphereEquiv _ x).mdifferentiableAt (by simp))

/-- The map `(z, w) ↦ (a w, b z)`. -/
def exchange (a b : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  turn b (turn a (turn 1 x))

theorem exchange_zero (a b : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (exchange a b x : EuclideanSpace ℂ (Fin 2)) 0 = a * (x : EuclideanSpace ℂ (Fin 2)) 1 := by
  simp [exchange, turn]

theorem exchange_one (a b : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (exchange a b x : EuclideanSpace ℂ (Fin 2)) 1 = b * (x : EuclideanSpace ℂ (Fin 2)) 0 := by
  simp [exchange, turn]

theorem exchange_sphereTorusPoint (a b u v : Circle) :
    exchange a b (LensTorus.sphereTorusPoint u v) = LensTorus.sphereTorusPoint (a * v) (b * u) :=
  ComplexSphere.ext (by rw [exchange_zero]; simp [LensTorus.sphereTorusPoint, mul_div_assoc])
    (by rw [exchange_one]; simp [LensTorus.sphereTorusPoint, mul_div_assoc])

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The solid tori are exchanged. -/
theorem body_eq (a b : Circle) : lowerBody (f ∘ exchange a b) = upperBody f ∧
    upperBody (f ∘ exchange a b) = lowerBody f := by
  have hinv : ∀ x, exchange a b (exchange b⁻¹ a⁻¹ x) = x := fun x =>
    ComplexSphere.ext (by rw [exchange_zero, exchange_one]; simp)
      (by rw [exchange_one, exchange_zero]; simp)
  have h0 : ∀ a b x, ‖(exchange a b x : EuclideanSpace ℂ (Fin 2)) 0‖ =
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := fun a b x => by
    rw [exchange_zero, norm_mul, Circle.norm_coe, one_mul]
  have h1 : ∀ a b x, ‖(exchange a b x : EuclideanSpace ℂ (Fin 2)) 1‖ =
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := fun a b x => by
    rw [exchange_one, norm_mul, Circle.norm_coe, one_mul]
  have h : ∀ P : ℝ → ℝ → Prop, (f ∘ exchange a b) '' {x | P ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} = f '' {x | P ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} := fun P => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨exchange a b x, by simpa only [mem_ofPred_eq, h0, h1] using hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨exchange b⁻¹ a⁻¹ x, by simpa only [mem_ofPred_eq, h0, h1] using hx,
        congrArg f (hinv x)⟩
  exact ⟨h (· ≤ ·), h fun r s => s ≤ r⟩

/-! ### The diagrams -/

/-- The projection onto `L(p, 1)` with the solid tori exchanged. -/
def other (p : ℕ) (f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M :=
  f ∘ exchange (Circle.exp ((π / 2 - 2 * π * (p % 2 : ℤ)) / p)) (Circle.exp (-(π / 2) / p))

omit [T2Space M] in
theorem isLensSpaceProjection (h : IsLensSpaceProjection (𝓡 3) p 1 f) :
    IsLensSpaceProjection (𝓡 3) p 1 (other p f) :=
  isLensSpaceProjection_turn (isLensSpaceProjection_turn (isLensSpaceProjection_turn h _) _) _

omit [T2Space M] in
theorem preserves (h : IsLensSpaceProjection (𝓡 3) p 1 f)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    (Manifold.sphereOrientation 3).Preserves o (other p f ∘ coordSphere.symm) :=
  preserves_turn (isLensSpaceProjection_turn (isLensSpaceProjection_turn h _) _)
    (preserves_turn (isLensSpaceProjection_turn h _) (preserves_turn h ho _) _) _

variable (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
  (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm))

include h hp ho in
/-- The torus of the second diagram in the angles of the first. -/
theorem inclusion_eq (x y : ℝ) :
    inclusion (lensMap (other p f) p 1) (AngleTorus.proj ⟨x, y⟩) =
      inclusion (lensMap f p 1)
        (AngleTorus.proj ⟨(π - 2 * π * (p % 2 : ℤ)) / p - x, p * x + y - π / 2⟩) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [inclusion_lensMap (isPlaneCollar_lensMap (s := 1) (isLensSpaceProjection h) hp (by rfl)
      (preserves h ho)),
    inclusion_lensMap (isPlaneCollar_lensMap (s := 1) h hp (by rfl) ho), other, Function.comp_apply,
    exchange_sphereTorusPoint, ← Circle.exp_add, ← Circle.exp_add]
  refine congrArg f (congrArg₂ LensTorus.sphereTorusPoint (congrArg Circle.exp ?_)
    (congrArg Circle.exp ?_)) <;> push_cast <;> field_simp <;> ring

include h hp ho in
/-- The circles of the second diagram are those of the first in the other order. -/
theorem range_eq (i : Fin 1) :
    range (inclusion (lensMap (other p f) p 1) ∘ curveA i) =
        range (inclusion (lensMap f p 1) ∘ curveC (-p) i) ∧
      range (inclusion (lensMap (other p f) p 1) ∘ curveC (-p) i) =
        range (inclusion (lensMap f p 1) ∘ curveA i) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have key : ∀ {a b : Circle → AngleTorus}
      (_ : ∀ θ : ℝ, inclusion (lensMap (other p f) p 1) (a (Circle.exp θ)) =
        inclusion (lensMap f p 1) (b (Circle.exp ((π - 2 * π * (p % 2 : ℤ)) / p - θ)))),
      range (inclusion (lensMap (other p f) p 1) ∘ a) = range (inclusion (lensMap f p 1) ∘ b) :=
    fun {a b} hab => by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        exact ⟨_, (hab θ).symm⟩
      · rintro ⟨u, rfl⟩
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        exact ⟨Circle.exp ((π - 2 * π * (p % 2 : ℤ)) / p - θ), (hab _).trans (by
          rw [sub_sub_cancel, Function.comp_apply])⟩
  have hA : ∀ θ : ℝ, curveA i (Circle.exp θ) = AngleTorus.proj ⟨θ, 0⟩ := fun θ => by
    simp [curveA, TorusCircles.meridianCurve, AngleTorus.proj]
  have hC : ∀ θ : ℝ, curveC (-p) i (Circle.exp θ) = AngleTorus.proj ⟨θ, π / 2 - p * θ⟩ :=
    fun θ => (TorusCircles.graphCurve_exp (framing_exp (-p)) i θ).trans
      (congrArg AngleTorus.proj (Complex.ext (by simp) (by simp; ring)))
  refine ⟨key fun θ => ?_, key fun θ => ?_⟩
  · rw [hA, hC, inclusion_eq h hp ho]
    refine congrArg (inclusion (lensMap f p 1)) (Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-(p % 2), ?_⟩))
    push_cast
    field_simp
    ring
  · rw [hA, hC, inclusion_eq h hp ho]
    refine congrArg (fun w => inclusion (lensMap f p 1) (AngleTorus.proj w)) (Complex.ext rfl ?_)
    show (p : ℝ) * θ + (π / 2 - p * θ) - π / 2 = 0
    ring

/-- The way of the base point of the second diagram to that of the first. -/
def way (p : ℕ) (s : ℝ) : AngleTorus :=
  AngleTorus.proj ⟨-π + (1 - 2 * (p % 2 : ℤ)) * (1 - s) * π / p,
    p * π + π / 2 + s * (1 - 2 * (p % 2 : ℤ)) * (π / 2)⟩

theorem continuous_way (p : ℕ) : Continuous (way p) :=
  AngleTorus.continuous_proj.comp (Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun s : ℝ => (-π + (1 - 2 * (p % 2 : ℤ)) * (1 - s) * π / p,
      p * π + π / 2 + s * (1 - 2 * (p % 2 : ℤ)) * (π / 2))) (by fun_prop))

/-- The number `p` by its parity. -/
theorem exists_parity (p : ℕ) : ∃ m : ℤ, (p : ℝ) = 2 * m + (p % 2 : ℤ) ∧
    (((p % 2 : ℤ) : ℝ) = 0 ∨ ((p % 2 : ℤ) : ℝ) = 1) := by
  refine ⟨p / 2, ?_, ?_⟩
  · exact_mod_cast (show (p : ℤ) = 2 * (p / 2) + p % 2 by omega)
  · rcases (show (p % 2 : ℤ) = 0 ∨ (p % 2 : ℤ) = 1 by omega) with h | h <;> simp [h]

theorem way_one (p : ℕ) : way p 1 = point := by
  obtain ⟨m, hm, -⟩ := exists_parity p
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨-1, ?_⟩) (Circle.exp_eq_exp.2 ⟨m, ?_⟩)
  · push_cast
    ring
  · dsimp only
    generalize ((p % 2 : ℤ) : ℝ) = r at *
    rw [hm]
    ring

/-- No even number is between zero and two. -/
theorem not_two_mul_mem {n : ℤ} (h₁ : (0 : ℝ) < 2 * n) (h₂ : (2 * n : ℝ) < 2) : False := by
  have h₃ : (0 : ℤ) < 2 * n := by exact_mod_cast h₁
  have h₄ : 2 * n < (2 : ℤ) := by exact_mod_cast h₂
  omega

/-- It misses the circles. -/
theorem way_notMem (hp : 0 < p) {s : ℝ} (hs : s ∈ Icc 0 1) :
    way p s ∉ range (curveA 0) ∧ way p s ∉ range (curveC (-p) 0) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  obtain ⟨m, hm, hr⟩ := exists_parity p
  have hπ := Real.pi_pos
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (proj_mem_curveA.1 h)
    dsimp only at hn
    have h1 : (p : ℝ) + 1 / 2 + s * (1 - 2 * (p % 2 : ℤ)) / 2 = 2 * n :=
      mul_right_cancel₀ hπ.ne' (by linear_combination hn)
    generalize ((p % 2 : ℤ) : ℝ) = r at *
    have h2 : (2 * ((n - m : ℤ) : ℝ)) = r + 1 / 2 + s * (1 - 2 * r) / 2 := by
      push_cast
      linarith
    rcases hr with rfl | rfl <;>
      exact not_two_mul_mem (n := n - m) (by linarith [hs.1, hs.2]) (by linarith [hs.1, hs.2])
  · intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (proj_mem_curveC.1 h)
    dsimp only at hn
    have h1 : (1 - 2 * ((p % 2 : ℤ) : ℝ)) * (1 - s / 2) = 2 * n := by
      refine mul_right_cancel₀ hπ.ne' (Eq.trans ?_ (hn.trans (by ring)))
      push_cast
      field_simp
      ring
    generalize ((p % 2 : ℤ) : ℝ) = r at *
    rcases hr with rfl | rfl
    · exact not_two_mul_mem (n := n) (by linarith [hs.1, hs.2]) (by linarith [hs.1, hs.2])
    · refine not_two_mul_mem (n := -n) ?_ ?_ <;> push_cast <;> linarith [hs.1, hs.2]

/-- **The generators of conjugate structures** correspond on the two diagrams. -/
theorem mem_spinGenerators [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
    {t : Manifold.VectorFieldClass (𝓡 3) M} {k : ℤ}
    (hk : lensGenerator (isLensSpaceProjection h) hp (preserves h ho) k ∈
      (lensDiagram (isLensSpaceProjection h) hp (preserves h ho)).spinGenerators t) :
    lensGenerator h hp ho (-k - p % 2) ∈
      (lensDiagram h hp ho).spinGenerators (SmoothEulerStructure.conj t) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  obtain ⟨q, hq, hc⟩ := hk
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q fun _ => lensPoint p k).1 hq
  obtain rfl : q = fun _ => lensPoint p k := funext fun i => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact (congrFun hσ j).symm
  have h1 := LensReversal.isGeneratorSpinClass_of_range_eq (fun i => (range_eq h hp ho i).1)
    (fun i => (range_eq h hp ho i).2) hc
  have hx : inclusion (lensMap (other p f) p 1) (lensPoint p k) =
      inclusion (lensMap f p 1) (lensPoint p (-k - p % 2)) := by
    refine (inclusion_eq h hp ho _ 0).trans (congrArg (inclusion (lensMap f p 1)) ?_)
    refine Prod.ext (congrArg Circle.exp ?_) (Circle.exp_eq_exp.2 ⟨k, ?_⟩) <;> simp [height] <;>
      field_simp <;> ring
  have hz : inclusion (lensMap (other p f) p 1) point = inclusion (lensMap f p 1) (way p 0) := by
    refine (inclusion_eq h hp ho π π).trans (congrArg (inclusion (lensMap f p 1)) ?_)
    refine congrArg AngleTorus.proj (Complex.ext ?_ ?_) <;> simp <;> ring
  have h2 := body_eq (f := f) (Circle.exp ((π / 2 - 2 * π * (p % 2 : ℤ)) / p))
    (Circle.exp (-(π / 2) / p))
  change IsGeneratorSpinClass (lowerBody (other p f)) (upperBody (other p f)) _ _
    (inclusion (lensMap (other p f) p 1) point)
    (fun _ => inclusion (lensMap (other p f) p 1) (lensPoint p k)) t at h1
  rw [other, h2.1, h2.2, ← other, hx, hz] at h1
  have h3 := SpinClassSanity.isGeneratorSpinClass_conj h1
  obtain ⟨e, he⟩ := StatementNotions.LensInvolution.exists_isLocalFrameOn h
  obtain ⟨w, hw, -⟩ := id h3
  have hD := (lensDiagram h hp ho).isDiagram
  have hC := hD.complexStructure
  obtain ⟨hA, hB, -⟩ := DiagramClasses.isCurveFamily_and_crosses hD
    (a := (lensDiagram h hp ho).lower) (b := (lensDiagram h hp ho).upper) fun _ _ => ⟨rfl, rfl⟩
  have hinj : Function.Injective (inclusion (lensMap f p 1)) := hC.isEmbedding.injective
  have hg := (lensGenerator h hp ho (-k - p % 2)).2
  refine ⟨fun _ => lensPoint p (-k - p % 2), rfl, ?_⟩
  change IsGeneratorSpinClass (lowerBody f) (upperBody f) _ _ (inclusion (lensMap f p 1) point) _ _
  rw [← way_one p]
  refine (SpinClass.isGeneratorSpinClass_iff_of_isPreconnected he hw
    hD.isPointed.isHeegaardSplitting.union_eq_univ
    (fun i => hC.isEmbedding.continuous.comp (hA.continuous i))
    (fun i => hC.isEmbedding.continuous.comp (hB.continuous i)) (Equiv.refl _) (Equiv.refl _)
    (fun i => ?_) (fun i => ?_) (R := inclusion (lensMap f p 1) ∘ way p '' Icc 0 1)
    (isPreconnected_Icc.image _ (hC.isEmbedding.continuous.comp (continuous_way p)).continuousOn)
    ?_ ?_ ?_ (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)) _).1 h3
  · obtain rfl := Subsingleton.elim 0 i
    exact (SineBigon.single_mem_torus_iff.1 hg.1).imp fun u => congrArg (inclusion (lensMap f p 1))
  · obtain rfl := Subsingleton.elim 0 i
    exact (SineBigon.single_mem_torus_iff.1 hg.2).imp fun u => congrArg (inclusion (lensMap f p 1))
  · rintro _ ⟨s, -, rfl⟩
    exact hC.range_eq ▸ ⟨_, rfl⟩
  · rintro i _ ⟨s, hs, rfl⟩ ⟨u, hu⟩
    obtain rfl := Subsingleton.elim 0 i
    exact (way_notMem hp hs).1 ⟨u, hinj (hu : inclusion _ (curveA 0 u) = inclusion _ (way p s))⟩
  · rintro i _ ⟨s, hs, rfl⟩ ⟨u, hu⟩
    obtain rfl := Subsingleton.elim 0 i
    exact (way_notMem hp hs).2
      ⟨u, hinj (hu : inclusion _ (curveC (-p) 0 u) = inclusion _ (way p s))⟩

end FloerAnalysis.LensConjugation

end
