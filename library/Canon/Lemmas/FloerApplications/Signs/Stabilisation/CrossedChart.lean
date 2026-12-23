/-
The chart family along a disc with a crossing added, carried by a map.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Regular
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularChart

/-!
# Charts with the crossing last

A chart family along a disc gives one along the disc with a crossing added.  Carried by a local
diffeomorphism, with the coordinate of the crossing put last, its coefficients for a path that the
map intertwines with a split one are the old coefficients and the constant crossing, blockwise.

## Main definitions

* `FarFloer.Signs.rotateFirst`: the last coordinate put first.
* `FarFloer.Signs.crossedChart`: the chart family.

## Main results

* `FarFloer.Signs.exists_isDiscChart_crossedChart`: it is one.
* `FarFloer.Signs.crossedChart_coefficients`: its coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Signs

/-- The last coordinate put first. -/
def rotateFirst (d : ℕ) : (Fin (d + 1) → ℂ) ≃L[ℝ] (Fin (d + 1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => Fin.cons (z (Fin.last d)) (Fin.init z)
      invFun := fun w => Fin.snoc (Fin.tail w) (w 0)
      map_add' := fun z z' => funext fun k => by
        refine Fin.cases ?_ (fun i => ?_) k <;> simp [Fin.init]
      map_smul' := fun r z => funext fun k => by
        refine Fin.cases ?_ (fun i => ?_) k <;> simp [Fin.init]
      left_inv := fun z => by simp
      right_inv := fun w => by simp }

variable {d : ℕ}

/-- Its first coordinate is the last one. -/
@[simp] theorem rotateFirst_apply_zero (z : Fin (d + 1) → ℂ) :
    rotateFirst d z 0 = z (Fin.last d) := rfl

/-- The other ones are the first ones. -/
@[simp] theorem tail_rotateFirst (z : Fin (d + 1) → ℂ) :
    Fin.tail (rotateFirst d z) = (lastSplitting d).fst z :=
  funext fun i => by simp [rotateFirst, lastSplitting, FibreSplitting.fst, Fin.tail]

/-- Its inverse puts the first coordinate last. -/
theorem rotateFirst_symm_cons (w : Fin d → ℂ) (τ : ℂ) :
    (rotateFirst d).symm (Fin.cons τ w) = Fin.snoc w τ :=
  (rotateFirst d).symm_apply_eq.2 (by simp [rotateFirst])

/-- It keeps the norm. -/
theorem norm_rotateFirst (z : Fin (d + 1) → ℂ) : ‖rotateFirst d z‖ = ‖z‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_)
  · refine Fin.cases ?_ (fun i => ?_) k <;> simp [rotateFirst, Fin.init, norm_le_pi_norm]
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa using norm_le_pi_norm (rotateFirst d z) 0
    · simpa [rotateFirst, Fin.init] using norm_le_pi_norm (rotateFirst d z) i.succ

/-- It keeps real vectors. -/
theorem rotateFirst_mem_realVectors_iff (z : Fin (d + 1) → ℂ) :
    rotateFirst d z ∈ realVectors (d + 1) ↔ z ∈ realVectors (d + 1) := by
  show (∀ k, (rotateFirst d z k).im = 0) ↔ ∀ k, (z k).im = 0
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ']
  simp [rotateFirst, Fin.init, and_comm]

section Reparametrised

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  {G : (ℝ × ℝ) × (Fin m → ℂ) → Y} {q : ℝ × ℝ} {v : Fin m → ℂ}
  (L : (Fin m → ℂ) ≃L[ℝ] (Fin m → ℂ))

/-- The derivative of a chart family after a linear change of the fibre. -/
theorem flatDeriv_reparametrised
    (hG : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin m → ℂ)) 𝓘(ℝ, Fin m → ℂ) G (q, L v))
    (w : (ℝ × ℝ) × (Fin m → ℂ)) :
    GLUB.flatDeriv (fun a => G (a.1, L a.2)) (q, v) w =
      GLUB.flatDeriv (E := Fin m → ℂ) G (q, L v) (w.1, L w.2) := by
  have hd : HasFDerivAt (fun a : (ℝ × ℝ) × (Fin m → ℂ) => (a.1, L a.2))
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ))) (q, v) :=
    ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap
      (L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ))).hasFDerivAt
  exact DFunLike.congr_fun (HasMFDerivAt.comp (q, v) hG.hasMFDerivAt hd.hasMFDerivAt).mfderiv w

/-- The coefficients after a linear change of the fibre. -/
theorem chart_coefficients_reparametrised (J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Y)
    (hG : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin m → ℂ)) 𝓘(ℝ, Fin m → ℂ) G (q, L v)) :
    GLUB.fibreDeriv (fun a => G (a.1, L a.2)) (q, v) =
        (GLUB.fibreDeriv G (q, L v)).comp (L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) ∧
      (∀ w, GLUB.chartA (fun a => G (a.1, L a.2)) J (q, v) w =
        L.symm (GLUB.chartA G J (q, L v) (L w))) ∧
      GLUB.chartB (fun a => G (a.1, L a.2)) J (q, v) = L.symm (GLUB.chartB G J (q, L v)) := by
  have hf : GLUB.fibreDeriv (fun a => G (a.1, L a.2)) (q, v) =
      (GLUB.fibreDeriv G (q, L v)).comp (L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)) :=
    ContinuousLinearMap.ext fun w => flatDeriv_reparametrised L hG (0, w)
  have hb : ∀ w, GLUB.baseDeriv (fun a => G (a.1, L a.2)) (q, v) w =
      GLUB.baseDeriv G (q, L v) w := fun w =>
    (flatDeriv_reparametrised L hG (w, 0)).trans (by rw [map_zero]; rfl)
  refine ⟨hf, fun w => ?_, ?_⟩
  · simp [GLUB.chartA, hf, ContinuousLinearMap.inverse_comp_equiv]
  · simp [GLUB.chartB, hf, hb, ContinuousLinearMap.inverse_comp_equiv]

/-- A chart family after an isometric change of the fibre that keeps the real vectors. -/
theorem isDiscChart_reparametrised {Tα Tβ : Set Y} {x y : Y}
    {Ψ : (ℝ × ℝ) × Y → Fin m → ℂ} {V : Set ((ℝ × ℝ) × (Fin m → ℂ))} {W : Set ((ℝ × ℝ) × Y)}
    {ρ R : ℝ} (h : TR.IsDiscChart Tα Tβ x y G Ψ V W ρ R) (hn : ∀ z, ‖L z‖ = ‖z‖)
    (hreal : ∀ z, L z ∈ realVectors m ↔ z ∈ realVectors m) :
    TR.IsDiscChart Tα Tβ x y (fun a => G (a.1, L a.2)) (fun b => L.symm (Ψ b))
      {a | (a.1, L a.2) ∈ V} W ρ R := by
  have hc : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × (Fin m → ℂ) => (a.1, L a.2) :=
    contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)
  have hball : ∀ z ∈ ball (0 : Fin m → ℂ) ρ, L z ∈ ball (0 : Fin m → ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [hn]
  exact
    { radius_pos := h.radius_pos
      time_nonneg := h.time_nonneg
      isOpen_source := h.isOpen_source.preimage hc.continuous
      isOpen_target := h.isOpen_target
      subset_source := fun a ha => h.subset_source ⟨ha.1, hball _ ha.2⟩
      contMDiffOn := h.contMDiffOn.comp hc.contMDiff.contMDiffOn fun _ ha => ha
      isInvertible := fun a ha => by
        rw [(chart_coefficients_reparametrised L (fun _ _ => 0)
          ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds ha)).mdifferentiableAt
            (by simp))).1]
        exact (h.isInvertible _ ha).comp ContinuousLinearMap.isInvertible_equiv
      contMDiffOn_inverse := L.symm.contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn_inverse
      left_inv := fun a ha =>
        ⟨(h.left_inv _ ha).1, by rw [(h.left_inv _ ha).2, L.symm_apply_apply]⟩
      right_inv := fun b hb => by
        simpa using h.right_inv b hb
      static_pos := fun a t ha h1 h2 => h.static_pos (a.1, L a.2) t ha h1 h2
      static_neg := fun a t ha h1 h2 => h.static_neg (a.1, L a.2) t ha h1 h2
      zero_pos := fun p hp ht => by
        rw [map_zero]
        exact h.zero_pos p (by simpa using hp) ht
      zero_neg := fun p hp ht => by
        rw [map_zero]
        exact h.zero_neg p (by simpa using hp) ht
      edge_zero := fun t v hv => (h.edge_zero t _ (hball v hv)).trans (hreal v)
      edge_one := fun t v hv => (h.edge_one t _ (hball v hv)).trans (hreal v) }

end Reparametrised

section Crossed

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin (d + 1) → ℂ) Y]
  (Θ : OpenPartialHomeomorph (SymmetricProductSpace S' (d + 1)) Y)
  (e : OpenPartialHomeomorph S S') (φ : OpenPartialHomeomorph S' ℂ)
  (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)

/-- The chart family of the disc with the crossing added, carried by `Θ`, the crossing last. -/
def crossedChart (a : (ℝ × ℝ) × (Fin (d + 1) → ℂ)) : Y :=
  Θ (glueChart e φ Φ (a.1, rotateFirst d a.2))

/-- Its domain. -/
def crossedSource (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) : Set ((ℝ × ℝ) × (Fin (d + 1) → ℂ)) :=
  {a | (a.1, rotateFirst d a.2) ∈ glueSource φ V}

variable {Θ e φ Φ} {W A B : Set S'} {c : S'} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  (hφ : IsCrossingCoord φ W A B c) (hmaps : MapsTo Φ V (mapPoints d e).source)
  (hin : MapsTo (glueChart e φ Φ) (glueSource φ V) Θ.source)
  (hΘ : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source)
  (hΘ' : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ.symm Θ.target)
include he hes hφ hmaps hin hΘ hΘ'

/-- **It is a chart family** along the disc with the crossing added. -/
theorem exists_isDiscChart_crossedChart (hW : IsOpen W) (hdj : Disjoint e.target W)
    {x y : SymmetricProductSpace S d} {a b : Fin d → Set S}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : TR.IsDiscChart (torus a) (torus b) x y Φ Ψ V W₀ ρ R) (hρ : ball (0 : ℂ) ρ ⊆ φ.target)
    (hA : A ⊆ W) (hB : B ⊆ W) (ha : ∀ i, a i ⊆ e.source) (hb : ∀ i, b i ⊆ e.source)
    {Tα Tβ : Set Y} (hα : ∀ z ∈ Θ.source, Θ z ∈ Tα ↔ z ∈ torus (Fin.cons A fun i => e '' a i))
    (hβ : ∀ z ∈ Θ.source, Θ z ∈ Tβ ↔ z ∈ torus (Fin.cons B fun i => e '' b i)) :
    ∃ Ψ' W', TR.IsDiscChart Tα Tβ (Θ (gluePoint e (x, c))) (Θ (gluePoint e (y, c)))
      (crossedChart Θ e φ Φ) Ψ' (crossedSource φ V) W' ρ R := by
  obtain ⟨Ψ₁, W₁, h₁⟩ := isDiscChart_glueChart he hes hφ hmaps hW hdj h hρ rfl rfl hA hB ha hb
  exact ⟨_, _, isDiscChart_reparametrised (rotateFirst d)
    (h₁.comp_intertwiner hin hΘ hΘ' hα hβ) norm_rotateFirst rotateFirst_mem_realVectors_iff⟩

variable (hV : IsOpen V)
  (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
include hV hΦ

omit hΘ' in
/-- Its derivative is that of the map after the derivative of the glued family. -/
theorem flatDeriv_crossedChart {q : ℝ × ℝ} {v : Fin (d + 1) → ℂ}
    (ha : (q, v) ∈ crossedSource φ V) (w : (ℝ × ℝ) × (Fin (d + 1) → ℂ)) :
    GLUB.flatDeriv (crossedChart Θ e φ Φ) (q, v) w =
      (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ
        (glueChart e φ Φ (q, rotateFirst d v))
        (GLUB.flatDeriv (E := Fin (d + 1) → ℂ) (glueChart e φ Φ) (q, rotateFirst d v)
          (w.1, rotateFirst d w.2))) := by
  have hg : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + 1) → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (glueChart e φ Φ) (q, rotateFirst d v) :=
    ((contMDiffOn_glueChart he hes hφ hmaps hΦ).contMDiffAt
      ((isOpen_glueSource hV).mem_nhds ha)).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ
      (glueChart e φ Φ (q, rotateFirst d v)) :=
    (hΘ.contMDiffAt (Θ.open_source.mem_nhds (hin ha))).mdifferentiableAt (by simp)
  refine (flatDeriv_reparametrised (G := Θ ∘ glueChart e φ Φ) (rotateFirst d) (hm.comp _ hg)
    w).trans ?_
  exact DFunLike.congr_fun (mfderiv_comp (q, rotateFirst d v) hm hg) (w.1, rotateFirst d w.2)

omit hΘ' in
/-- **Its fibre derivative**: the old one and the derivative of the inverse coordinate, glued. -/
theorem fibreDeriv_crossedChart {q : ℝ × ℝ} {v : Fin (d + 1) → ℂ}
    (ha : (q, v) ∈ crossedSource φ V) (u : Fin (d + 1) → ℂ) :
    GLUB.fibreDeriv (crossedChart Θ e φ Φ) (q, v) u =
      (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ
        (glueChart e φ Φ (q, rotateFirst d v))
        (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e)
          (Φ (q, (lastSplitting d).fst v), φ.symm (Stab.turn q.1 * v (Fin.last d)))
          ((GLUB.fibreDeriv Φ (q, (lastSplitting d).fst v) ((lastSplitting d).fst u),
            (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (Stab.turn q.1 * v (Fin.last d))
              (Stab.turn q.1 * u (Fin.last d)))) : (Fin d → ℂ) × ℂ))) := by
  refine (flatDeriv_crossedChart he hes hφ hmaps hin hΘ hV hΦ ha (0, u)).trans
    (congrArg (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ _) ?_)
  set v' := rotateFirst d v with hv'
  have hg : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + 1) → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (glueChart e φ Φ) (q, v') :=
    ((contMDiffOn_glueChart he hes hφ hmaps hΦ).contMDiffAt
      ((isOpen_glueSource hV).mem_nhds ha)).mdifferentiableAt (by simp)
  have hΦd := ((hΦ.contMDiffAt (hV.mem_nhds (show (q, Fin.tail v') ∈ V from
    ha.1))).mdifferentiableAt (by simp)).hasMFDerivAt
  have hin₁ : HasFDerivAt (fun z : Fin (d + 1) → ℂ => (q, Fin.tail z))
      ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)).comp (tailCLM d)) v' :=
    (hasFDerivAt_prodMk_right q (Fin.tail v')).comp v' (tailCLM d).hasFDerivAt
  have h1 := HasMFDerivAt.comp v' hΦd hin₁.hasMFDerivAt
  have hm : HasFDerivAt (fun z : Fin (d + 1) → ℂ => Stab.turn q.1 * z 0)
      (Stab.turn q.1 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) 0)) v' :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) 0).hasFDerivAt.const_mul _
  have h2 := HasMFDerivAt.comp v' ((hφ.contMDiffOn_symm_real.contMDiffAt
    (φ.open_target.mem_nhds (show Stab.turn q.1 * v' 0 ∈ φ.target from ha.2))).mdifferentiableAt
      (by simp)).hasMFDerivAt hm.hasMFDerivAt
  have hglue : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (gluePoint (d := d) e) (Φ (q, Fin.tail v'), φ.symm (Stab.turn q.1 * v' 0)) _ :=
    ((contMDiffAt_gluePoint he hes (glue_mem_piece hφ hmaps ha)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hright := (HasMFDerivAt.comp v' hglue (h1.prodMk h2)).mfderiv
  have hleft := (HasMFDerivAt.comp v' hg.hasMFDerivAt
    (hasFDerivAt_prodMk_right q v').hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun (hleft.symm.trans hright) (rotateFirst d u)).trans ?_
  simp only [rotateFirst_apply_zero]
  show mfderiv _ _ (gluePoint (d := d) e) _ (_, _) = _
  rw [← tail_rotateFirst u]
  rfl

omit hΘ' in
/-- Along the strip, on a section with the crossing constant, it moves as the old family. -/
theorem flatDeriv_crossedChart_time {q : ℝ × ℝ} {v u : Fin (d + 1) → ℂ}
    (ha : (q, v) ∈ crossedSource φ V) (hv : v (Fin.last d) = 0) (hu : u (Fin.last d) = 0) :
    GLUB.flatDeriv (crossedChart Θ e φ Φ) (q, v) (((0 : ℝ), (1 : ℝ)), u) =
      (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ
        (glueChart e φ Φ (q, rotateFirst d v))
        (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e)
          (Φ (q, (lastSplitting d).fst v), φ.symm (Stab.turn q.1 * v (Fin.last d)))
          ((GLUB.flatDeriv Φ (q, (lastSplitting d).fst v)
              (((0 : ℝ), (1 : ℝ)), (lastSplitting d).fst u), (0 : ℂ)) :
            (Fin d → ℂ) × ℂ))) := by
  obtain ⟨α, -, hflat⟩ := exists_flatDeriv_glueChart he hes hφ hmaps hV hΦ ha
  rw [flatDeriv_crossedChart he hes hφ hmaps hin hΘ hV hΦ ha, hflat]
  simp only [rotateFirst_apply_zero, tail_rotateFirst, hu, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, neg_mul, smul_neg, zero_smul, neg_zero, hv, mul_zero, add_zero]
  rfl

/-- **Its coefficients** for a path that `Θ` intertwines with a split one are those of the old
path and of the constant crossing, blockwise. -/
theorem crossedChart_coefficients (hdj : Disjoint e.target W) {q : ℝ × ℝ} {v : Fin (d + 1) → ℂ}
    (ha : (q, v) ∈ crossedSource φ V) (hq : q.1 ∈ Icc (0 : ℝ) 1)
    (hinv : (GLUB.fibreDeriv Φ (q, (lastSplitting d).fst v)).IsInvertible)
    {K : ℝ → S' → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
    {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y} (hsplit : IsSplit e W K J₀)
    (hK : K q.1 (φ.symm (Stab.turn q.1 * v (Fin.last d))) (Φ (q, (lastSplitting d).fst v)) =
      J q.1 (Φ (q, (lastSplitting d).fst v)))
    (hint : ∀ z ∈ Θ.source, ∀ w : Fin (d + 1) → ℂ,
      mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ z (J₀ q.1 z w) =
        J' q.1 (Θ z) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ z w)) :
    GLUB.chartA (crossedChart Θ e φ Φ) J' (q, v) = blockMap (lastSplitting d)
        (GLUB.chartA Φ J (q, (lastSplitting d).fst v)) (Gauge.mulI 1) ∧
      GLUB.chartB (crossedChart Θ e φ Φ) J' (q, v) =
        (lastSplitting d).inl (GLUB.chartB Φ J (q, (lastSplitting d).fst v)) +
          (lastSplitting d).inr (diagI crossAngle ((lastSplitting d).snd v)) := by
  have hg : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + 1) → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (glueChart e φ Φ) (q, rotateFirst d v) :=
    ((contMDiffOn_glueChart he hes hφ hmaps hΦ).contMDiffAt
      ((isOpen_glueSource hV).mem_nhds ha)).mdifferentiableAt (by simp)
  have hd : Θ.MDifferentiable 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) :=
    ⟨hΘ.mdifferentiableOn (by simp), hΘ'.mdifferentiableOn (by simp)⟩
  obtain ⟨hA, hB⟩ := TR.chart_comp_intertwiner_coefficients (J := J₀) (J' := J') hd (hin ha)
    (hint _ (hin ha)) hg
  obtain ⟨-, hcoef⟩ := glueChart_coefficients he hes hφ hmaps hV hΦ hdj ha
    (by rwa [tail_rotateFirst])
  obtain ⟨hA₀, hB₀⟩ := hcoef K J₀ J hsplit hq (by rw [tail_rotateFirst]; exact hK)
  obtain ⟨-, hA₁, hB₁⟩ := chart_coefficients_reparametrised (G := Θ ∘ glueChart e φ Φ)
    (rotateFirst d) J' (((hd.mdifferentiableAt (hin ha))).comp _ hg)
  refine ⟨ContinuousLinearMap.ext fun w => ?_, ?_⟩
  · refine (hA₁ w).trans ?_
    rw [hA, hA₀, tail_rotateFirst, tail_rotateFirst, rotateFirst_symm_cons]
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k <;>
      simp [blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr, FibreSplitting.fst,
        FibreSplitting.snd]
  · refine hB₁.trans ?_
    rw [hB, hB₀, tail_rotateFirst, rotateFirst_symm_cons]
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k <;>
      simp [lastSplitting, FibreSplitting.inl, FibreSplitting.inr, FibreSplitting.fst,
        FibreSplitting.snd, diagI, CR.diagTerm_apply, crossAngle]

end Crossed

end FarFloer.Signs

end
