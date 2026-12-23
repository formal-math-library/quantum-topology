/-
Tests for the Maurer–Cartan forms.
-/
import Canon.FurtherNotions.MaurerCartan
import Canon.Lemmas.Gauge.LieGaugeTransform
import Canon.Lemmas.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Manifold.Parallelizable

/-!
# Tests for the Maurer–Cartan forms

The left form is the only one that is the identity at the unit and invariant under left
translations, and the right form the only one invariant under right translations.  In a matrix group
they are `g⁻¹ dg` and `dg g⁻¹`.  They satisfy the structure equations, differ by the adjoint action,
and both give the Cartan three-form.  On the unit quaternions they differ.
-/

namespace FurtherNotions.MaurerCartan.Sanity

open Filter Metric LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

universe u

section General

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **The left form** is the only field of linear maps to the Lie algebra that is the identity at
the unit and invariant under left translations. -/
theorem eq_leftForm_iff (α : (g : G) → TangentSpace I g →L[ℝ] GroupLieAlgebra I G) :
    α = leftForm ↔ (∀ v, α 1 v = v) ∧ ∀ (a g : G) (v : TangentSpace I g),
      α (a * g) (mfderiv I I (fun h : G => a * h) g v) = α g v := by
  refine ⟨?_, fun ⟨h1, h2⟩ => funext fun g => ContinuousLinearMap.ext fun v => ?_⟩
  · rintro rfl
    refine ⟨fun v => ?_, fun a g v => ?_⟩
    · have h : (fun h : G => (1 : G)⁻¹ * h) = id := funext fun h => by simp
      show mfderiv I I (fun h : G => (1 : G)⁻¹ * h) 1 v = v
      rw [h, mfderiv_id]
      rfl
    · have h := mfderiv_comp_apply (I'' := I) g (g := fun h : G => (a * g)⁻¹ * h)
        (mdifferentiableAt_const_mul (a * g)⁻¹ (a * g)) (mdifferentiableAt_const_mul a g) v
      have he : (fun h : G => (a * g)⁻¹ * h) ∘ (fun h : G => a * h) = fun h => g⁻¹ * h :=
        funext fun h => by simp [mul_assoc]
      rw [he] at h
      exact h.symm
  · have key : ∀ h : G, h = 1 → ∀ w : E, (α h w : E) = w := by
      rintro h rfl w
      exact h1 w
    exact (h2 g⁻¹ g v).symm.trans (key _ (inv_mul_cancel g) _)

/-- **The right form** is the only field of linear maps to the Lie algebra that is the identity at
the unit and invariant under right translations. -/
theorem eq_rightForm_iff (α : (g : G) → TangentSpace I g →L[ℝ] GroupLieAlgebra I G) :
    α = rightForm ↔ (∀ v, α 1 v = v) ∧ ∀ (a g : G) (v : TangentSpace I g),
      α (g * a) (mfderiv I I (fun h : G => h * a) g v) = α g v := by
  refine ⟨?_, fun ⟨h1, h2⟩ => funext fun g => ContinuousLinearMap.ext fun v => ?_⟩
  · rintro rfl
    refine ⟨fun v => ?_, fun a g v => ?_⟩
    · have h : (fun h : G => h * (1 : G)⁻¹) = id := funext fun h => by simp
      show mfderiv I I (fun h : G => h * (1 : G)⁻¹) 1 v = v
      rw [h, mfderiv_id]
      rfl
    · have h := mfderiv_comp_apply (I'' := I) g (g := fun h : G => h * (g * a)⁻¹)
        (mdifferentiableAt_mul_const (g * a)⁻¹ (g * a)) (mdifferentiableAt_mul_const a g) v
      have he : (fun h : G => h * (g * a)⁻¹) ∘ (fun h : G => h * a) = fun h => h * g⁻¹ :=
        funext fun h => by simp [mul_assoc]
      rw [he] at h
      exact h.symm
  · have key : ∀ h : G, h = 1 → ∀ w : E, (α h w : E) = w := by
      rintro h rfl w
      exact h1 w
    exact (h2 g⁻¹ g v).symm.trans (key _ (mul_inv_cancel g) _)

/-- The right form is the left form followed by the adjoint action. -/
theorem rightForm_apply (g : G) (v : TangentSpace I g) :
    rightForm g v = adjointRepresentation I G g (leftForm g v) :=
  rightMaurerCartan_eq_adjointRep g v

/-- A translation from the other side acts on the forms by the adjoint action: the pull-back of `θ`
along `h ↦ h a` is `Ad a⁻¹ θ`, and that of `θ̄` along `h ↦ a h` is `Ad a θ̄`. -/
theorem leftForm_mul_and_rightForm_mul (a g : G) (v : TangentSpace I g) :
    leftForm (g * a) (mfderiv I I (fun h : G => h * a) g v) =
        adjointRepresentation I G a⁻¹ (leftForm g v) ∧
      rightForm (a * g) (mfderiv I I (fun h : G => a * h) g v) =
        adjointRepresentation I G a (rightForm g v) := by
  have hr := ((eq_rightForm_iff (I := I) (G := G) rightForm).1 rfl).2 a g v
  have hl := ((eq_leftForm_iff (I := I) (G := G) leftForm).1 rfl).2 a g v
  constructor
  · rw [rightForm_apply, rightForm_apply] at hr
    have h := congrArg (adjointRepresentation I G (g * a)⁻¹) hr
    simpa [← Module.End.mul_apply, ← map_mul] using h
  · rw [rightForm_apply, rightForm_apply, hl, map_mul, Module.End.mul_apply]

/-- On an abelian group the two forms are equal. -/
theorem leftForm_eq_rightForm (hG : ∀ a b : G, a * b = b * a) (g : G) :
    leftForm (I := I) g = rightForm g := by
  have h : (fun h : G => g⁻¹ * h) = fun h => h * g⁻¹ := funext fun h => hG _ _
  show (mfderiv I I (fun h : G => g⁻¹ * h) g : E →L[ℝ] E) = mfderiv I I (fun h : G => h * g⁻¹) g
  rw [h]

/-- **The forms in a representation**: for a smooth multiplicative map `ρ` to a normed algebra, such
as the inclusion of a matrix group, the differential of `ρ` at the unit carries the forms to
`ρ(g)⁻¹ dρ` and `dρ ρ(g)⁻¹`. -/
theorem mvfderiv_leftForm_and_rightForm {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (ρ : G →* R)
    (hρ : ContMDiff I 𝓘(ℝ, R) ∞ ρ) (g : G) (v : TangentSpace I g) :
    mvfderiv I ρ 1 (leftForm g v) = ρ g⁻¹ * mvfderiv I ρ g v ∧
      mvfderiv I ρ 1 (rightForm g v) = mvfderiv I ρ g v * ρ g⁻¹ := by
  refine ⟨algebraDeriv_leftMaurerCartan ρ hρ g v, ?_⟩
  let L : R →L[ℝ] R := (ContinuousLinearMap.mul ℝ R).flip (ρ g⁻¹)
  have hc := mfderiv_comp_apply_of_eq (I'' := 𝓘(ℝ, R)) (g := ρ) (f := fun h : G => h * g⁻¹) g
    ((hρ 1).mdifferentiableAt (by simp)) (mdifferentiableAt_mul_const g⁻¹ g) (mul_inv_cancel g) v
  have he : ρ ∘ (fun h : G => h * g⁻¹) = L ∘ ρ := funext fun h => by simp [L]
  rw [he, mfderiv_comp g L.differentiableAt.mdifferentiableAt
    ((hρ g).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
  exact hc.symm

/-- The forms on the field of conjugation: `Ad g⁻¹ ξ - ξ` and `ξ - Ad g ξ`. -/
theorem leftForm_and_rightForm_conj (g : G) (ξ : GroupLieAlgebra I G) :
    leftForm g (show TangentSpace I g from mfderiv I I (fun k : G => k * g * k⁻¹) 1 ξ) =
        adjointRepresentation I G g⁻¹ ξ - ξ ∧
      rightForm g (show TangentSpace I g from mfderiv I I (fun k : G => k * g * k⁻¹) 1 ξ) =
        ξ - adjointRepresentation I G g ξ := by
  have hl : leftForm g (show TangentSpace I g from mfderiv I I (fun k : G => k * g * k⁻¹) 1 ξ) =
      adjointRepresentation I G g⁻¹ ξ - ξ := by
    have hi : MDifferentiableAt I I (fun k : G => k⁻¹) 1 :=
      contMDiffAt_id.inv.mdifferentiableAt (n := ∞) (by simp)
    have hc := mfderiv_comp_apply_of_eq (I'' := I) (g := fun h : G => g⁻¹ * h)
      (f := fun k : G => k * g * k⁻¹) 1 (mdifferentiableAt_const_mul g⁻¹ g)
      (((contMDiffAt_id.mul contMDiffAt_const).mul contMDiffAt_id.inv).mdifferentiableAt
        (n := ∞) (by simp)) (by simp) ξ
    have he : (fun h : G => g⁻¹ * h) ∘ (fun k : G => k * g * k⁻¹) =
        fun k => (g⁻¹ * k * g⁻¹⁻¹) * k⁻¹ := funext fun k => by simp [mul_assoc]
    have hm := mfderiv_mul_of_eq_one (f := fun k : G => g⁻¹ * k * g⁻¹⁻¹) (g := fun k : G => k⁻¹)
      (mdifferentiableAt_conj I g⁻¹ 1) hi (by simp) inv_one ξ
    rw [mfderiv_inv_one, ← he] at hm
    rw [sub_eq_add_neg]
    exact hc.symm.trans hm
  refine ⟨hl, ?_⟩
  rw [rightForm_apply, hl, map_sub, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]

/-- Both forms give the **Cartan three-form** `χ = (1/12) (θ, [θ, θ])`. -/
theorem cartanThreeForm_apply_leftForm_and_rightForm [FiniteDimensional ℝ E] [I.Boundaryless]
    (m : OrthogonalStructure I G) (g : G) (u v w : TangentSpace I g) :
    m.cartanThreeForm g ![u, v, w] = 1 / 2 * m.form (leftForm g u) ⁅leftForm g v, leftForm g w⁆ ∧
      m.cartanThreeForm g ![u, v, w] =
        1 / 2 * m.form (rightForm g u) ⁅rightForm g v, rightForm g w⁆ := by
  have hl := cartanThreeForm_apply m g u v w
  have key : ∀ a b c : E, m.formCLM a (lieBracketCLM I G b c) =
      m.formCLM (chartAd I g a) (lieBracketCLM I G (chartAd I g b) (chartAd I g c)) :=
    fun a b c => by rw [lieBracketCLM_chartAd, formCLM_chartAd]
  have hr : ∀ x : TangentSpace I g, chartAd I g (leftForm g x) = rightForm g x := fun x =>
    (id_adjointRep g _).symm.trans (rightForm_apply g x).symm
  exact ⟨hl, hl.trans (congrArg (1 / 2 * ·) ((key _ _ _).trans
    (congr (congrArg (fun a b : E => m.formCLM a b) (hr u))
      (congr (congrArg (fun a b : E => lieBracketCLM I G a b) (hr v)) (hr w)))))⟩

end General

section Structure

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- A field of linear maps to the Lie algebra as a differential form of degree one. -/
def toForm (α : (g : G) → TangentSpace I g →L[ℝ] GroupLieAlgebra I G) (g : G) :
    TangentSpace I g [⋀^Fin 1]→L[ℝ] E :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I g) E (0 : Fin 1) (α g)

/-- As differential forms the two are the ones of which the Cartan three-form and the moment map
condition of quasi-Hamiltonian spaces are made. -/
theorem toForm_eq : toForm leftForm = leftMaurerCartan I (G := G) ∧
    toForm rightForm = rightMaurerCartan I (G := G) :=
  ⟨rfl, rfl⟩

/-- Both forms are smooth. -/
theorem isSmoothForm_toForm [I.Boundaryless] :
    Manifold.IsSmoothForm I (toForm (leftForm (I := I) (G := G))) ∧
      Manifold.IsSmoothForm I (toForm (rightForm (I := I) (G := G))) :=
  ⟨isSmoothForm_leftMaurerCartan, isSmoothForm_rightMaurerCartan⟩

/-- **The structure equations** `dθ = -(1/2) [θ, θ]` and `dθ̄ = (1/2) [θ̄, θ̄]`. -/
theorem extDeriv_leftForm_and_rightForm [I.Boundaryless] [CompleteSpace E] (g : G)
    (v w : TangentSpace I g) :
    Manifold.extDeriv I (toForm leftForm) g ![v, w] = -⁅leftForm g v, leftForm g w⁆ ∧
      Manifold.extDeriv I (toForm rightForm) g ![v, w] = ⁅rightForm g v, rightForm g w⁆ := by
  have key : ∀ {f : G → G}, ContMDiff I I ∞ f → ∀ v w : TangentSpace I g,
      Manifold.extDeriv I (Manifold.pullback I I f (leftMaurerCartan I)) g ![v, w] =
        structureForm I G (Manifold.pullback I I f (leftMaurerCartan I) g ![v])
          (Manifold.pullback I I f (leftMaurerCartan I) g ![w]) := fun {f} hf v w => by
    set F := f ∘ (extChartAt I g).symm with hFdef
    set z₀ := extChartAt I g g with hz₀
    set η := Manifold.formInChartB I g (Manifold.pullback I I f (leftMaurerCartan I)) with hηdef
    let L : (E →L[ℝ] E) →L[ℝ] E [⋀^Fin 1]→L[ℝ] E :=
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := E)
        (0 : Fin 1)).toContinuousLinearEquiv
    have heq : η =ᶠ[𝓝 z₀] fun z => L (logDeriv I F z) := by
      filter_upwards [(isOpen_extChartAt_target g).mem_nhds (mem_extChartAt_target g)] with z hz
      exact formInChartB_pullback_leftMaurerCartan hz ((hf _).mdifferentiableAt (by simp))
    have hF := eventually_contMDiffAt_comp_symm (J := I) (x := g) (.of_forall hf)
    have hd := (contDiffAt_logDeriv I hF.self_of_nhds).differentiableAt (by simp)
    have hη : ∀ a b : E, fderiv ℝ η z₀ a ![b] = fderiv ℝ (logDeriv I F) z₀ a b := fun a b => by
      rw [heq.fderiv_eq, show (fun z => L (logDeriv I F z)) = L ∘ logDeriv I F from rfl,
        (L.hasFDerivAt.comp z₀ hd.hasFDerivAt).fderiv]
      rfl
    have hs : ∀ a b : E, _root_.extDerivWithin η (Set.range I) z₀ ![a, b] =
        structureForm I G (logDeriv I F z₀ a) (logDeriv I F z₀ b) := fun a b => by
      have r0 : Fin.removeNth (0 : Fin 2) ![a, b] = ![b] := by
        funext j; fin_cases j; rfl
      have r1 : Fin.removeNth (1 : Fin 2) ![a, b] = ![a] := by
        funext j; fin_cases j; rfl
      rw [I.range_eq_univ, extDerivWithin_univ, _root_.extDeriv,
        ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, r0, r1,
        ← fderiv_logDeriv_sub I hF, ← hη, ← hη]
      simp [sub_eq_add_neg]
    exact (hs v w).trans (congrArg₂ (fun a b : E => structureForm I G a b)
      (logDeriv_extChartAt_self ((hf g).mdifferentiableAt (by simp)) v)
      (logDeriv_extChartAt_self ((hf g).mdifferentiableAt (by simp)) w))
  have one : ∀ {α β : (a : G) → TangentSpace I a [⋀^Fin 1]→L[ℝ] E},
      (∀ a (u : TangentSpace I a), α a ![u] = β a ![u]) → α = β := fun {α β} h =>
    funext fun a => ContinuousAlternatingMap.ext fun u => by
      rw [show u = ![u 0] from funext fun i => by fin_cases i; rfl]
      exact h a (u 0)
  have happ : ∀ (η : (a : G) → TangentSpace I a [⋀^Fin 1]→L[ℝ] E) (a : G) (u : TangentSpace I a),
      Manifold.pullback I I (fun h : G => h) η a ![u] = η a ![u] := fun η a u => by
    rw [Manifold.pullback_apply]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    exact DFunLike.congr_fun (mfderiv_id (I := I)) u
  have hl : leftMaurerCartan I = Manifold.pullback I I (fun h : G => h) (leftMaurerCartan I) :=
    one fun a u => (happ _ a u).symm
  have hr : ∀ (a : G) (u : TangentSpace I a),
      Manifold.pullback I I (fun h : G => h⁻¹) (leftMaurerCartan I) a ![u] =
        -rightMaurerCartan I a ![u] := fun a u =>
    (pullback_leftMaurerCartan_inv (f := fun h : G => h) mdifferentiableAt_id u).trans
      (congrArg Neg.neg ((pullback_rightMaurerCartan_eq_chartAd (fun h : G => h) a u).symm.trans
        (happ _ a u)))
  have hr' : rightMaurerCartan I =
      (-1 : ℝ) • Manifold.pullback I I (fun h : G => h⁻¹) (leftMaurerCartan I) := one fun a u => by
    rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, hr, neg_smul, one_smul, neg_neg]
  have h1 : Manifold.extDeriv I (leftMaurerCartan I) g ![v, w] =
      structureForm I G (leftMaurerCartan I g ![v]) (leftMaurerCartan I g ![w]) := by
    rw [hl, key (f := fun h : G => h) contMDiff_id]
  have h2 : Manifold.extDeriv I (rightMaurerCartan I) g ![v, w] =
      -structureForm I G (rightMaurerCartan I g ![v]) (rightMaurerCartan I g ![w]) := by
    rw [show Manifold.extDeriv I (rightMaurerCartan I) = (-1 : ℝ) • Manifold.extDeriv I
        (Manifold.pullback I I (fun h : G => h⁻¹) (leftMaurerCartan I)) from
          (congrArg (Manifold.extDeriv I) hr').trans (Manifold.extDeriv_smul _ _),
      Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      key (f := fun h : G => h⁻¹) contMDiff_id.inv v w, hr, hr]
    simp only [map_neg, neg_apply, neg_neg, neg_smul, one_smul]
  exact ⟨h1.trans (neg_eq_iff_eq_neg.1 (bracket_eq_neg_structureForm I _ _).symm),
    h2.trans (bracket_eq_neg_structureForm I _ _).symm⟩

end Structure

/-- On the units of a complete normed algebra, such as the invertible matrices, the forms are
`a⁻¹ v` and `v a⁻¹`. -/
theorem leftForm_and_rightForm_units {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (a : Rˣ) (v : R) :
    leftForm (I := 𝓘(ℝ, R)) a v = (↑a⁻¹ * v : R) ∧
      rightForm (I := 𝓘(ℝ, R)) a v = (v * ↑a⁻¹ : R) := by
  constructor
  · have h := Units.mfderiv_mul_mul_apply (𝕜 := ℝ) a⁻¹ 1 a v
    rw [show (fun k : Rˣ => a⁻¹ * k * 1) = fun k => a⁻¹ * k from funext fun k => mul_one _] at h
    exact h.trans (mul_one (↑a⁻¹ * v : R))
  · have h := Units.mfderiv_mul_mul_apply (𝕜 := ℝ) 1 a⁻¹ a v
    rw [show (fun k : Rˣ => 1 * k * a⁻¹) = fun k => k * a⁻¹ from funext fun k => by simp] at h
    exact h.trans (congrArg (· * (↑a⁻¹ : R)) (one_mul v))

section UnitQuaternion

attribute [local instance] Manifold.finrank_real_quaternion_fact

/-- The unit quaternions, the compact group `SU(2)`, are a smooth Lie group. -/
theorem lieGroup_unitQuaternion : LieGroup (𝓡 3) ∞ (sphere (0 : ℍ[ℝ]) 1) :=
  Manifold.lieGroup_unitSphere_quaternion.of_le (by simp)

attribute [local instance] lieGroup_unitQuaternion

/-- On the unit quaternions the forms are `ḡ dg` and `dg ḡ`.  At `i` they have the values `-k` and
`k` on the tangent vector `j`, so they differ. -/
theorem leftForm_and_rightForm_unitQuaternion :
    let ι : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ] := (↑)
    (∀ (g : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) g),
      mvfderiv (𝓡 3) ι 1 (leftForm g v) = star (ι g) * mvfderiv (𝓡 3) ι g v ∧
        mvfderiv (𝓡 3) ι 1 (rightForm g v) = mvfderiv (𝓡 3) ι g v * star (ι g)) ∧
      ∃ (g : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) g),
        ι g = Quaternion.ofFour 0 1 0 0 ∧ mvfderiv (𝓡 3) ι g v = Quaternion.ofFour 0 0 1 0 ∧
          mvfderiv (𝓡 3) ι 1 (leftForm g v) = Quaternion.ofFour 0 0 0 (-1) ∧
            mvfderiv (𝓡 3) ι 1 (rightForm g v) = Quaternion.ofFour 0 0 0 1 := by
  intro ι
  let ρ : sphere (0 : ℍ[ℝ]) 1 →* ℍ[ℝ] := ⟨⟨ι, rfl⟩, fun _ _ => rfl⟩
  have h : ∀ (g : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) g),
      mvfderiv (𝓡 3) ι 1 (leftForm g v) = star (ι g) * mvfderiv (𝓡 3) ι g v ∧
        mvfderiv (𝓡 3) ι 1 (rightForm g v) = mvfderiv (𝓡 3) ι g v * star (ι g) := fun g v => by
    have h := mvfderiv_leftForm_and_rightForm ρ contMDiff_coe_sphere g v
    rwa [show ρ g⁻¹ = star (ι g) from Manifold.coe_inv_unitSphere_quaternion g] at h
  let g : sphere (0 : ℍ[ℝ]) 1 := ⟨Quaternion.ofFour 0 1 0 0, by
    have h := Quaternion.normSq_eq_norm_mul_self (Quaternion.ofFour 0 1 0 0)
    rw [Quaternion.normSq_def'] at h
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, pow_two, ← h]
    simp⟩
  have hj : (Quaternion.ofFour 0 0 1 0) ∈ (mvfderiv (𝓡 3) ι g).range := by
    rw [range_mvfderiv_subtypeVal]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      rw [Quaternion.inner_def]
      simp [g])
  obtain ⟨v, hv⟩ := hj
  refine ⟨h, g, v, rfl, hv, ?_, ?_⟩
  · rw [(h g v).1, show mvfderiv (𝓡 3) ι g v = _ from hv]
    ext <;> simp [ι, g]
  · rw [(h g v).2, show mvfderiv (𝓡 3) ι g v = _ from hv]
    ext <;> simp [ι, g]

end UnitQuaternion

end

end FurtherNotions.MaurerCartan.Sanity
