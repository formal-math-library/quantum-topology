/-
The connected level surface of two punctured bordisms joined by the neck.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Diffeomorphs

/-!
# The level surface through the neck

A bordism that enters through two spheres and a further surface, and carries a function that is
minus the height on the collar of the first sphere, the height on that of the second and negative
on the further surface, gets a function on its composite with the neck, the height of the
direction on the neck.  When zero is regular and every zero is joined to a sphere inside the zero
set, the zero set of the composite is connected: the equatorial annulus of the neck joins the
parts.

## Main results

* `Canon.Neck.exists_neckLevel`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Neck

open Canon.Manifold
open SphereCurves (sphere₂)

/-- The height of the direction of a point of space. -/
def directionHeight (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖v‖⁻¹ * v 2

/-- The values of the height on the collars of the two spheres: its negative on the inner one,
which is read through the antipodal map, and itself on the outer one. -/
def endHeight : UnitSphere 2 ⊕ UnitSphere 2 → ℝ :=
  Sum.elim (fun y => -y.1 2) fun y => y.1 2

theorem directionHeight_collarMap (p : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ) :
    directionHeight (collarMap p) = endHeight p.1 := by
  have key : ∀ (σ a : ℝ), 0 < a → ∀ (y : UnitSphere 2) (s : ℝ),
      directionHeight (RadialCollar.collarMap 0 σ a (y, s)) = y.1 2 := fun σ a ha y s => by
    have hr : (0 : ℝ) < RadialCollar.radius σ a s := RadialCollar.radius_pos ha s
    simp only [directionHeight, RadialCollar.collarMap, zero_add, norm_smul,
      norm_eq_of_mem_sphere, Real.norm_eq_abs, abs_of_pos hr, mul_one, PiLp.smul_apply,
      smul_eq_mul]
    field_simp
  rcases p with ⟨y | y, s⟩
  · exact (key 1 1 one_pos (antipode y) s).trans (by simp [endHeight, antipode])
  · exact key (-1) outerRadius outerRadius_pos y s

theorem contDiffAt_directionHeight {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ directionHeight v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).mul
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt

theorem differential_directionHeight_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (h : v 2 = 0) : differential (𝓡 3) 𝓘(ℝ, ℝ) directionHeight v ≠ 0 := by
  have hn : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖⁻¹) v :=
    (((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.2 hv)) :
      ContDiffAt ℝ ∞ _ v).differentiableAt (by simp)
  have hd := hn.hasFDerivAt.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  intro h0
  have e : differential (𝓡 3) 𝓘(ℝ, ℝ) directionHeight v (EuclideanSpace.single 2 1) = ‖v‖⁻¹ := by
    refine (DFunLike.congr_fun
      (HasMFDerivAt.mfderiv (hd.hasMFDerivAt :
        HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) directionHeight v _)) _).trans ?_
    show (‖v‖⁻¹ • EuclideanSpace.proj (2 : Fin 3) +
      v 2 • fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖⁻¹) v :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (EuclideanSpace.single 2 1) = _
    simp [h]
  rw [h0] at e
  exact norm_ne_zero_iff.2 hv (inv_eq_zero.1 (by simpa using e.symm))

/-- The equatorial annulus of the neck is connected. -/
theorem isPreconnected_shell_equator :
    IsPreconnected {w : shellDomain.Space | directionHeight (shellDomain.val w) = 0} := by
  rw [← shellDomain.isEmbedding_val.isInducing.isPreconnected_image]
  let ψ : ℝ × Icc (1 : ℝ) outerRadius → EuclideanSpace ℝ (Fin 3) := fun p =>
    (p.2 : ℝ) • WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1, 0]
  have : PreconnectedSpace (Icc (1 : ℝ) outerRadius) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  suffices e : shellDomain.val '' {w | directionHeight (shellDomain.val w) = 0} = range ψ by
    exact e ▸ isPreconnected_range (by fun_prop)
  have hψ : ∀ p, ‖ψ p‖ = p.2 := fun p => by
    have h : ‖WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1, 0]‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [norm_smul, h, mul_one, Real.norm_eq_abs, abs_of_pos (one_pos.trans_le p.2.2.1)]
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    set v := shellDomain.val w with hv
    have h2 : v 2 = 0 := (mul_eq_zero.1 (hw : ‖v‖⁻¹ * v 2 = 0)).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 (shell_val_ne_zero w)))
    let z : ℂ := ⟨v 0, v 1⟩
    have hz : ‖z‖ = ‖v‖ := by
      rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [z, h2, Complex.normSq_apply, pow_two]
    refine ⟨(Complex.arg z, ⟨‖v‖, shellDomain.val_mem w⟩), ?_⟩
    ext i
    fin_cases i
    · simpa [ψ, z, hz] using (hz ▸ Complex.norm_mul_cos_arg z : ‖v‖ * Real.cos z.arg = z.re)
    · simpa [ψ, z, hz] using (hz ▸ Complex.norm_mul_sin_arg z : ‖v‖ * Real.sin z.arg = z.im)
    · simpa [ψ] using h2.symm
  · rintro ⟨p, rfl⟩
    refine ⟨⟨ψ p, show ‖ψ p‖ ∈ Icc _ _ by rw [hψ]; exact p.2.2⟩, ?_, rfl⟩
    show ‖ψ p‖⁻¹ * ψ p 2 = 0
    simp [ψ]

/-- A function has nonzero differential where a composite with it has. -/
theorem differential_ne_zero_of_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H' N] {φ : M → N} {f : N → ℝ} {x : M}
    (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (φ x)) (hφ : MDifferentiableAt I J φ x)
    (h : differential I 𝓘(ℝ, ℝ) (f ∘ φ) x ≠ 0) : differential J 𝓘(ℝ, ℝ) f (φ x) ≠ 0 :=
  fun h0 => h (by rw [differential_comp hf hφ, h0, ContinuousLinearMap.zero_comp])

/-- A function equal to `F` on the first summand has nonzero differential where `F` has. -/
theorem differential_ne_zero_inl {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] {F : M ⊕ M' → ℝ} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F (Sum.inl x))
    (h : differential I 𝓘(ℝ, ℝ) (F ∘ Sum.inl) x ≠ 0) :
    differential I 𝓘(ℝ, ℝ) F (Sum.inl x) ≠ 0 :=
  differential_ne_zero_of_comp hF (mdifferentiableAt_inl x) h

/-- The height of the direction is regular on its zeros off the boundary of the neck. -/
theorem differential_directionHeight_val_ne_zero {s : shellDomain.Space}
    (hs : s ∉ shellDomain.collar '' {p | p.2 = 0})
    (h : directionHeight (shellDomain.val s) = 0) :
    differential (collarModel 2) 𝓘(ℝ, ℝ) (fun w => directionHeight (shellDomain.val w)) s ≠ 0 := by
  have hl := shellDomain.isLocalDiffeomorphAt_val hs
  show differential _ _ (directionHeight ∘ shellDomain.val) s ≠ 0
  rw [differential_comp ((contDiffAt_directionHeight
    (shell_val_ne_zero s)).contMDiffAt.mdifferentiableAt (by simp))
    (hl.mdifferentiableAt (by simp))]
  intro h0
  refine differential_directionHeight_ne_zero (shell_val_ne_zero s)
    ((mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (shell_val_ne_zero s))))
    (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := (bijective_differential hl (by simp)).2 v
  exact DFunLike.congr_fun h0 u

/-- The height of the direction is regular on its zeros of the collars of the neck. -/
theorem differential_endHeight_ne_zero {y : UnitSphere 2 ⊕ UnitSphere 2}
    (hy : endHeight y = 0) :
    differential ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun p : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ => endHeight p.1) (y, 0) ≠ 0 := by
  rw [show (fun p : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ => endHeight p.1) =
    directionHeight ∘ collarMap from funext fun p => (directionHeight_collarMap p).symm]
  have hne : collarMap (y, 0) ≠ 0 := fun e => by
    have h := (collarMap_mem_iff (y, 0)).2 le_rfl
    rw [e] at h
    exact zero_lt_one.not_ge (norm_zero (E := EuclideanSpace ℝ (Fin 3)) ▸ h.1)
  have hl := shellDomain.isLocalDiffeomorph_collarMap (y, (0 : ℝ))
  rw [differential_comp (x := (y, (0 : ℝ))) ((contDiffAt_directionHeight
    hne).contMDiffAt.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))]
  intro h0
  refine differential_directionHeight_ne_zero hne ?_ (ContinuousLinearMap.ext fun v => ?_)
  · exact (mul_eq_zero.1 ((directionHeight_collarMap (y, 0)).trans hy)).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 hne))
  · obtain ⟨u, rfl⟩ := (bijective_differential hl (by simp)).2 v
    exact DFunLike.congr_fun h0 u

/-- A glued function is regular at its zeros if it is so on the two pieces away from the seam and
on the seam. -/
theorem differential_ne_zero_of_gluing {Y W₁ W₂ : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    [TopologicalSpace W₁] [T2Space W₁]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W₁]
    [IsManifold (collarModel 2) ∞ W₁] [TopologicalSpace W₂] [T2Space W₂]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W₂]
    [IsManifold (collarModel 2) ∞ W₂] (G : CollarGluing (𝓡 2) Y W₁ W₂) {f : G.Space → ℝ}
    (hf : MDifferentiable (collarModel 2) 𝓘(ℝ, ℝ) f)
    (h₁ : ∀ w ∈ G.away₁, f (G.inl w) = 0 →
      differential (collarModel 2) 𝓘(ℝ, ℝ) (f ∘ G.inl) w ≠ 0)
    (h₂ : ∀ w ∈ G.away₂, f (G.inr w) = 0 →
      differential (collarModel 2) 𝓘(ℝ, ℝ) (f ∘ G.inr) w ≠ 0)
    (h₀ : ∀ y, f (G.seam (y, 0)) = 0 →
      differential ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f ∘ G.seam) (y, 0) ≠ 0)
    (x : G.Space) (hx : f x = 0) : differential (collarModel 2) 𝓘(ℝ, ℝ) f x ≠ 0 := by
  have hy : ∀ y, G.seam (y, 0) = x → differential (collarModel 2) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    rintro y rfl
    exact differential_ne_zero_of_comp (hf _)
      ((G.isLocalDiffeomorph_seam _).mdifferentiableAt (by simp)) (h₀ y hx)
  rcases G.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases ha : w ∈ G.away₁
    · exact differential_ne_zero_of_comp (hf _)
        ((G.isLocalDiffeomorphAt_inl ha).mdifferentiableAt (by simp)) (h₁ w ha hx)
    · obtain ⟨y, rfl⟩ := not_not.1 ha
      exact hy y (by simp [G.inl_collar₁])
  · by_cases ha : w ∈ G.away₂
    · exact differential_ne_zero_of_comp (hf _)
        ((G.isLocalDiffeomorphAt_inr ha).mdifferentiableAt (by simp)) (h₂ w ha hx)
    · obtain ⟨y, rfl⟩ := not_not.1 ha
      exact hy y (by simp [G.inr_collar₂])

/-- The zero level of a glued function is connected if its part in the first piece is and every
zero of the second piece is joined to it through the seam. -/
theorem isConnected_zero_of_gluing {Y W₁ W₂ : Type} [TopologicalSpace Y] [TopologicalSpace W₁]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W₁]
    [TopologicalSpace W₂]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    [IsManifold (collarModel 2) ∞ W₁] [IsManifold (collarModel 2) ∞ W₂]
    (G : CollarGluing (𝓡 2) Y W₁ W₂)
    {f : G.Space → ℝ} {E : Set W₁} (hE : IsPreconnected E) (hne : E.Nonempty)
    (hE0 : ∀ w, f (G.inl w) = 0 ↔ w ∈ E)
    (hconn : ∀ w, f (G.inr w) = 0 → ∃ y,
      G.collar₂ (y, 0) ∈ connectedComponentIn {v | f (G.inr v) = 0} w) :
    IsConnected (f ⁻¹' {0}) := by
  obtain ⟨e₀, he₀⟩ := hne
  have hEc : G.inl '' E ⊆ connectedComponentIn (f ⁻¹' {0}) (G.inl e₀) :=
    (hE.image _ G.continuous_inl.continuousOn).subset_connectedComponentIn ⟨e₀, he₀, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact (hE0 w).2 hw)
  have hall : f ⁻¹' {0} ⊆ connectedComponentIn (f ⁻¹' {0}) (G.inl e₀) := by
    intro x hx
    rcases G.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact hEc ⟨w, (hE0 w).1 hx, rfl⟩
    · obtain ⟨y, hy⟩ := hconn w hx
      have e : G.inl (G.collar₁ (y, 0)) = G.inr (G.collar₂ (y, 0)) :=
        G.inl_eq_inr_iff.2 ⟨y, rfl, rfl⟩
      have hy0 : f (G.inr (G.collar₂ (y, 0))) = 0 :=
        (connectedComponentIn_subset {v | f (G.inr v) = 0} w hy :)
      have hmem := hEc ⟨_, (hE0 _).1 ((congrArg f e).trans hy0), rfl⟩
      rw [e] at hmem
      rw [connectedComponentIn_eq hmem]
      exact (isPreconnected_connectedComponentIn.image _
        G.continuous_inr.continuousOn).subset_connectedComponentIn ⟨_, hy, rfl⟩
        (by rintro _ ⟨v, hv, rfl⟩
            exact (connectedComponentIn_subset {v | f (G.inr v) = 0} w hv :))
        ⟨w, mem_connectedComponentIn hx, rfl⟩
  refine ⟨⟨G.inl e₀, (hE0 e₀).2 he₀⟩, ?_⟩
  rw [Subset.antisymm hall (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- A neck followed by a bordism with a function of the stated germs has a function with regular
and connected zero level, negative where it enters and positive where it leaves. -/
theorem exists_neckLevel {A B Z : ClosedOrientedManifold 2} (C : Bordism A Z)
    (R : Bordism ((sphere₂.disjointUnion sphere₂).disjointUnion Z) B) {g : R.carrier → ℝ}
    (hg : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ g)
    (hin : ∀ x, g ∘ R.inCollar =ᶠ[𝓝 (x, 0)]
      fun p => Sum.elim endHeight (fun _ => -1 / 2) p.1)
    (hout : ∀ z, 0 < g (R.outCollar (z, 0)))
    (hreg : ∀ w, g w = 0 → differential (collarModel 2) 𝓘(ℝ, ℝ) g w ≠ 0)
    (hconn : ∀ w, g w = 0 → ∃ y,
      R.inCollar (Sum.inl y, 0) ∈ connectedComponentIn (g ⁻¹' {0}) w) :
    ∃ f : ((shell.sum C).comp R).carrier → ℝ,
      ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x, f (((shell.sum C).comp R).inCollar (x, 0)) < 0) ∧
      (∀ z, 0 < f (((shell.sum C).comp R).outCollar (z, 0))) ∧
      (∀ x, f x = 0 → differential (collarModel 2) 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      IsConnected (f ⁻¹' {0}) := by
  set G := (shell.sum C).gluing R with hG
  let f₁ : (shell.sum C).carrier → ℝ :=
    Sum.elim (fun w => directionHeight (shellDomain.val w)) fun _ => -1 / 2
  let Φ : ((UnitSphere 2 ⊕ UnitSphere 2) ⊕ Z.carrier) → ℝ := Sum.elim endHeight fun _ => -1 / 2
  have h₁ : ∀ p, f₁ ((shell.sum C).outCollar p) = Φ p.1 := by
    rintro ⟨y | z, t⟩
    · exact (congrArg directionHeight (shellDomain.val_collar (y, t))).trans
        (directionHeight_collarMap _)
    · rfl
  have h₂ : ∀ y, g (R.inCollar (y, 0)) = Φ y := fun y => (hin y).self_of_nhds
  have hsm₁ : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ f₁ := fun w => by
    refine (ContMDiff.sumElim (fun w => ?_) contMDiff_const) w
    exact (contDiffAt_directionHeight (shell_val_ne_zero w)).contMDiffAt.comp w
      (shellDomain.contMDiff_val w)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let f : ((shell.sum C).comp R).carrier → ℝ :=
    G.desc f₁ g fun y => (h₁ (y, 0)).trans (h₂ y).symm
  -- near the zero section of the seam the function is that of the ends
  have hseam₀ : ∀ y, f ∘ G.seam =ᶠ[𝓝 (y, (0 : ℝ))] fun p => Φ p.1 := fun y => by
    have hc : Continuous fun p : ((UnitSphere 2 ⊕ UnitSphere 2) ⊕ Z.carrier) × ℝ =>
        (p.1, halfLineMk p.2) := continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd)
    have he := (hc.tendsto' (y, (0 : ℝ)) (y, 0)
      (Prod.ext rfl (halfLineMk_of_nonpos le_rfl))).eventually (hin y)
    filter_upwards [he] with p hp
    rcases le_total p.2 0 with h | h
    · exact (congrArg f (G.seam_of_nonpos h)).trans (h₁ _)
    · exact (congrArg f (G.seam_of_nonneg h)).trans hp
  have hsmΦ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ Φ := by
    refine ContMDiff.sumElim (ContMDiff.sumElim ?_ ?_) contMDiff_const
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff.comp
        contMDiff_coe_sphere).neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff.comp contMDiff_coe_sphere
  have hsm : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ f := by
    refine G.contMDiff_iff.2 ⟨fun w _ => hsm₁ w, fun w _ => hg w, fun p => ?_⟩
    rcases lt_trichotomy p.2 0 with h | h | h
    · refine ((hsmΦ.comp contMDiff_fst) p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds h] with q hq
      exact (congrArg f (G.seam_of_nonpos (le_of_lt hq))).trans (h₁ _)
    · obtain ⟨y, t⟩ := p
      obtain rfl : t = 0 := h
      exact ((hsmΦ.comp contMDiff_fst) (y, 0)).congr_of_eventuallyEq (hseam₀ y)
    · have hd : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (collarModel 2) ∞
          (fun q : ((UnitSphere 2 ⊕ UnitSphere 2) ⊕ Z.carrier) × ℝ =>
            R.inCollar (q.1, halfLineMk q.2)) p :=
        (R.isLocalDiffeomorph_inCollar.contMDiff _).comp p
          (contMDiffAt_fst.prodMk ((isLocalDiffeomorphAt_halfLineMk h).contMDiffAt.comp p contMDiffAt_snd))
      refine ((hg _).comp p hd).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds h] with q hq
      exact congrArg f (G.seam_of_nonneg (le_of_lt hq))
  have hmd : ∀ x, MDifferentiableAt (collarModel 2) 𝓘(ℝ, ℝ) f x := hsm.mdifferentiable (by simp)
  have hregAll : ∀ x, f x = 0 → differential (collarModel 2) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    refine differential_ne_zero_of_gluing G hmd ?_ (fun w _ hw => hreg w hw) fun y hy => ?_
    · rintro (s | c) ha hw
      · refine differential_ne_zero_inl (hsm₁.mdifferentiableAt (by simp))
          (differential_directionHeight_val_ne_zero ?_ hw)
        rintro ⟨⟨y, t⟩, ht, rfl⟩
        obtain rfl : t = 0 := ht
        exact ha ⟨Sum.inl y, rfl⟩
      · exact absurd hw (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    · have hy' : Φ y = 0 := ((hseam₀ y).self_of_nhds).symm.trans hy
      refine fun h0 => ?_
      suffices h : differential ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p => Φ p.1) (y, (0 : ℝ)) ≠ 0 from
        h ((hseam₀ y).mfderiv_eq.symm.trans h0)
      rcases y with y | z
      · exact differential_ne_zero_of_comp (φ := Prod.map Sum.inl id) (x := (y, (0 : ℝ)))
          (((hsmΦ.comp contMDiff_fst) _).mdifferentiableAt (by simp))
          ((mdifferentiableAt_inl _).prodMap mdifferentiableAt_id)
          (differential_endHeight_ne_zero hy')
      · exact absurd hy' (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
  refine ⟨f, hsm, ?_, fun z => hout z, hregAll, ?_⟩
  · rintro (x | a)
    · exact isEmptyElim x
    · exact show (-1 / 2 : ℝ) < 0 by norm_num
  let y₀ : UnitSphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hy₀ : directionHeight (shellDomain.val (shellDomain.collar (Sum.inr y₀, 0))) = 0 :=
    (congrArg directionHeight (shellDomain.val_collar (Sum.inr y₀, 0))).trans
      ((directionHeight_collarMap (Sum.inr y₀, halfLineCoord 0)).trans (by simp [endHeight, y₀]))
  refine isConnected_zero_of_gluing G
    (E := Sum.inl '' {w : shellDomain.Space | directionHeight (shellDomain.val w) = 0})
    (isPreconnected_shell_equator.image _ _root_.continuous_inl.continuousOn)
    (Set.Nonempty.image _ ⟨shellDomain.collar (Sum.inr y₀, 0), hy₀⟩) ?_
    fun w hw => (hconn w hw).imp' Sum.inl fun _ h => h
  rintro (s | c)
  · exact ⟨fun h => ⟨s, h, rfl⟩, fun ⟨_, h, e⟩ => Sum.inl_injective e ▸ h⟩
  · exact iff_of_false (show (-1 / 2 : ℝ) ≠ 0 by norm_num) fun ⟨_, _, e⟩ => Sum.inl_ne_inr e

end Canon.Neck

end
