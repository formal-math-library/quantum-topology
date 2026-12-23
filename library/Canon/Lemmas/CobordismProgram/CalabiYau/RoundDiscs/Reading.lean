import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscs.MovingDisc
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Reading the data of a smooth family of round discs

The points that carry the discs vary continuously; along continuous frames over them so do the
vectors and the tilts, as the structure is a homeomorphism; and the projections to the planes and
the vectors of the tilts are smooth, as the planes at the centres are cut out by smooth equations.

## Main results

* `CobordismProgram.RoundDiscs.exists_basePoints`: the points of the discs.
* `CobordismProgram.RoundDiscs.continuous_pair`: continuity of vectors and tilts along frames.
* `CobordismProgram.RoundDiscs.isSmooth_plane`: smoothness of planes and tilts.
-/

open CategoryTheory Simplicial Opposite Set Bundle HigherBord HigherCat Filter Topology
open scoped Matrix ContDiff

noncomputable section

namespace CobordismProgram.RoundDiscs

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {l r : ℕ} {k : Fin 2 → ℕ} (σ : StrSimplex (EuclideanSpace ℝ (Fin 2)) E r 2 2 k l)

/-- The vectors of the discs of a simplex lie in its space. -/
theorem exists_pair {s : ExtSimplex l} {v : Fin 2 → ℕ → ℝ} {c : Fin 2 → ℝ} {x : X}
    {b : Fin 2 → E x} (h : IsDiscAt σ.graphInf s v c x b) :
    ∃ V : Fin 2 → Fin r → ℝ, IsOrthPair V ∧ v = fun i => extendZero r (V i) := by
  have key : ∀ i, ∃ u : Fin r → ℝ, extendZero r u = v i := fun i => by
    obtain ⟨q, hq⟩ := h.mem (w := 0) (by norm_num) (Pi.single i 1)
    refine ⟨q.1.2.1, (congrArg (fun z => z.1.2.1) hq).trans ?_⟩
    fin_cases i <;> simp [roundPoint]
  choose V hV using key
  obtain rfl : (fun i => extendZero r (V i)) = v := funext hV
  exact ⟨V, isOrthPair_of_isOrthonormalPair h.1, rfl⟩

variable {σ} {s : ExtSimplex l} {V : Fin 2 → Fin r → ℝ} {c : Fin 2 → ℝ} {x : X} {b : Fin 2 → E x}
  (h : IsDiscAt σ.graphInf s (fun i => extendZero r (V i)) c x b)
include h

/-- The points of a disc are on the family, with their vectors and frame. -/
theorem exists_vertical {w : Fin 2 → ℝ} (hw : w 0 ^ 2 + w 1 ^ 2 < 4) (a : Fin 2 → ℝ) :
    ∃ (hy : (w 0 • V 0 + w 1 • V 1, times c w, s) ∈ σ.M)
      (hu : (a 0 • V 0 + a 1 • V 1, ![c 0 * a 0 + c 1 * a 1,
        -(2 * (w 0 * a 0 + w 1 * a 1))]) ∈
          verticalSpace σ.M (w 0 • V 0 + w 1 • V 1, times c w, s)),
      σ.total ⟨(_, _), hy, hu⟩ =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (a 0 • b 0 + a 1 • b 1) := by
  have hz : ∀ m : Fin 2 → ℝ, m 0 • extendZero r (V 0) + m 1 • extendZero r (V 1) =
      extendZero r (m 0 • V 0 + m 1 • V 1) := fun m => by
    funext i
    by_cases hi : i < r <;> simp [extendZero, hi]
  obtain ⟨⟨⟨y, u⟩, hy, hu⟩, hq⟩ := h.mem hw a
  obtain rfl : y = (w 0 • V 0 + w 1 • V 1, times c w, s) := by
    refine Prod.ext (extendZero_injective r ?_) (Prod.ext ?_ ?_)
    · exact (congrArg (fun z => z.1.1.1) hq).trans (hz w)
    · exact (congrArg (fun z => z.1.1.2.1) hq)
    · exact (congrArg (fun z => z.1.1.2.2) hq)
  obtain rfl : u = (a 0 • V 0 + a 1 • V 1,
      ![c 0 * a 0 + c 1 * a 1, -(2 * (w 0 * a 0 + w 1 * a 1))]) := by
    refine Prod.ext (extendZero_injective r ?_) ?_
    · exact (congrArg (fun z => z.1.2.1) hq).trans (hz a)
    · exact congrArg (fun z => z.1.2.2) hq
  exact ⟨hy, hu, congrArg (fun z => z.2) hq⟩

/-- The centre of a disc is on the family. -/
theorem centre_mem : ((0, 0, s) : HigherBord.Total r 2 l) ∈ σ.M := by
  obtain ⟨hy, -⟩ := exists_vertical h (w := 0) (by norm_num) 0
  convert hy using 1
  refine Prod.ext (by simp) (Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) rfl) <;>
    simp [times]

omit h

/-- **The points of a family of round discs vary continuously.** -/
theorem exists_basePoints {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}
    (hp : IsRoundDiscFamily E p.1.1 (p.1.2 0)) :
    ∃ g : C(ExtSimplex l, X), ∀ s v c x (b : Fin 2 → E x),
      IsDiscAt (p.1.2 0) s v c x b → g s = x := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, -, hG⟩ := hr 0
  have hd : ∀ s, ∃ v c x, ∃ b : Fin 2 → E x, IsDiscAt σ.graphInf s v c x b := fun s => hG ▸ hp.2 s
  have hmem : ∀ s, ((0, 0, s) : HigherBord.Total r 2 l) ∈ σ.M := fun s => by
    obtain ⟨v, c, x, b, h⟩ := hd s
    obtain ⟨V, -, rfl⟩ := exists_pair σ h
    exact centre_mem h
  refine ⟨⟨fun s => σ.base ⟨_, hmem s⟩, σ.continuous_base.comp (Continuous.subtype_mk
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)) _)⟩, fun s v c x b h => ?_⟩
  rw [← hG] at h
  obtain ⟨V, -, rfl⟩ := exists_pair σ h
  obtain ⟨hy, hu, ht⟩ := exists_vertical h (w := 0) (by norm_num) 0
  refine Eq.trans (congrArg σ.base (Subtype.ext ?_)) (congrArg TotalSpace.proj ht)
  refine Prod.ext (by simp) (Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) rfl) <;>
    simp [times]

/-- **Along continuous frames the vectors and the tilts are continuous.** -/
theorem continuous_pair (g : C(ExtSimplex l, X)) {b : ∀ s, Fin 2 → E (g s)}
    (hb : ∀ i, Continuous fun s => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g s) (b s i))
    {V : ExtSimplex l → Fin 2 → Fin r → ℝ} {C : ExtSimplex l → Fin 2 → ℝ}
    (h : ∀ s, IsDiscAt σ.graphInf s (fun i => extendZero r (V s i)) (C s) (g s) (b s)) :
    Continuous V ∧ Continuous C := by
  have key : ∀ j, Continuous fun s => (V s j, C s j) := fun j => by
    have hq : ∀ s, ∃ hu : (V s j, ![C s j, 0]) ∈ verticalSpace σ.M (0, 0, s),
        σ.total ⟨((0, 0, s), _), centre_mem (h s), hu⟩ =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g s) (b s j) := fun s => by
      obtain ⟨hy, hu, ht⟩ := exists_vertical (h s) (w := 0) (by norm_num) (Pi.single j 1)
      have e : ((((0 : Fin 2 → ℝ) 0 • V s 0 + (0 : Fin 2 → ℝ) 1 • V s 1, times (C s) 0, s),
          ((Pi.single j 1 : Fin 2 → ℝ) 0 • V s 0 + (Pi.single j 1 : Fin 2 → ℝ) 1 • V s 1,
            ![C s 0 * (Pi.single j 1 : Fin 2 → ℝ) 0 + C s 1 * (Pi.single j 1 : Fin 2 → ℝ) 1,
              -(2 * ((0 : Fin 2 → ℝ) 0 * (Pi.single j 1 : Fin 2 → ℝ) 0 +
                (0 : Fin 2 → ℝ) 1 * (Pi.single j 1 : Fin 2 → ℝ) 1))])) :
          HigherBord.Total r 2 l × _) = ((0, 0, s), (V s j, ![C s j, 0])) := by
        refine Prod.ext (Prod.ext (by simp) (Prod.ext (funext (Fin.forall_fin_two.2
          ⟨by simp [times], by simp [times]⟩)) rfl)) ?_
        fin_cases j <;> simp
      have hu' : (V s j, ![C s j, 0]) ∈ verticalSpace σ.M (0, 0, s) := by
        have := congrArg (fun q : HigherBord.Total r 2 l × _ => q.2 ∈ verticalSpace σ.M q.1) e
        exact this.mp hu
      refine ⟨hu', Eq.trans (congrArg σ.total (Subtype.ext e.symm)) (ht.trans ?_)⟩
      refine congrArg (TotalSpace.mk (g s)) ?_
      fin_cases j <;> simp
    choose hu ht using hq
    let q : ExtSimplex l → verticalBundle σ.M :=
      fun s => ⟨((0, 0, s), _), centre_mem (h s), hu s⟩
    have hqc : Continuous q := by
      rw [σ.isHomeomorph_triv.homeomorph.isInducing.continuous_iff,
        (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 2)) E σ.base).continuous_iff]
      refine Continuous.prodMk (Continuous.subtype_mk
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)) _) ?_
      exact (hb j).congr fun s => (ht s).symm
    have hu' : Continuous fun s => (q s).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp hqc)
    exact (continuous_fst.comp hu').prodMk
      (((continuous_apply (0 : Fin 2)).comp (continuous_snd.comp hu')).congr fun s => by simp [q])
  exact ⟨continuous_pi fun j => continuous_fst.comp (key j),
    continuous_pi fun j => continuous_snd.comp (key j)⟩

omit [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- A vector along a disc at its centre, in the ambient space. -/
def centreVector (V : Fin 2 → Fin r → ℝ) (c a : Fin 2 → ℝ) : Ambient r 2 l :=
  (a 0 • V 0 + a 1 • V 1, ![c 0 * a 0 + c 1 * a 1, 0], 0)

/-- **The planes and the tilts are smooth**, whatever vectors present them. -/
theorem isSmooth_plane {V : ExtSimplex l → Fin 2 → Fin r → ℝ} {C : ExtSimplex l → Fin 2 → ℝ}
    (hV : ∀ s, IsOrthPair (V s))
    (hmem : ∀ s (w : Fin 2 → ℝ), w 0 ^ 2 + w 1 ^ 2 < 4 →
      (w 0 • V s 0 + w 1 • V s 1, times (C s) w, s) ∈ σ.M) :
    ExtSimplex.IsSmooth (fun s => fun i : Fin r => V s 0 i • V s 0 + V s 1 i • V s 1) ∧
      ExtSimplex.IsSmooth (fun s => C s 0 • V s 0 + C s 1 • V s 1) := by
  suffices h : ∀ v₀, ContDiffAt ℝ ∞ (fun v => fun i : Fin r =>
        V (coordInv v) 0 i • V (coordInv v) 0 + V (coordInv v) 1 i • V (coordInv v) 1) v₀ ∧
      ContDiffAt ℝ ∞ (fun v => C (coordInv v) 0 • V (coordInv v) 0 +
        C (coordInv v) 1 • V (coordInv v) 1) v₀ from
    ⟨isSmooth_of_contDiff_coordInv (contDiff_iff_contDiffAt.2 fun v => (h v).1),
      isSmooth_of_contDiff_coordInv (contDiff_iff_contDiffAt.2 fun v => (h v).2)⟩
  intro v₀
  set γ : (Fin l → ℝ) → Ambient r 2 l := fun v => Total.toAmbient (0, 0, coordInv v) with hγ
  have hγs : ContDiff ℝ ∞ γ := contDiff_const.prodMk (contDiff_const.prodMk contDiff_coordInv_val)
  have hzero : ∀ s, ((0, 0, s) : HigherBord.Total r 2 l) ∈ σ.M := fun s => by
    convert hmem s 0 (by norm_num) using 1
    refine Prod.ext (by simp) (Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) rfl) <;>
      simp [times]
  obtain ⟨-, c, F, hc, ⟨hF, hsur, W, hW, h₀W, hMW⟩, -, hlift⟩ :=
    σ.submersion _ (hzero (coordInv v₀))
  change γ v₀ ∈ W at h₀W
  change Function.Surjective (fderiv ℝ F (γ v₀)) at hsur
  change ∀ w ∈ simplexDirection l, ∃ e, fderiv ℝ F (γ v₀) e = 0 ∧ _ at hlift
  -- the derivative kills the vectors along the discs
  have hkill : ∀ v, γ v ∈ W → ∀ a, fderiv ℝ F (γ v)
      (centreVector (V (coordInv v)) (C (coordInv v)) a) = 0 := fun v hv a => by
    set s := coordInv v
    let δ : ℝ → Ambient r 2 l := fun t => Total.toAmbient
      ((t * a 0) • V s 0 + (t * a 1) • V s 1, times (C s) (fun i => t * a i), s)
    have hl : ∀ b : ℝ, HasDerivAt (fun t : ℝ => t * b) b 0 := fun b => by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
    have hδ : HasDerivAt δ (centreVector (V s) (C s) a) 0 := by
      refine ((hl _).smul_const _ |>.add ((hl _).smul_const _)).prodMk
        (HasDerivAt.prodMk (hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
          (hasDerivAt_const 0 s.1))
      · exact ((hl _).const_mul (C s 0)).add ((hl _).const_mul (C s 1))
      · exact ((((hl (a 0)).fun_pow 2).fun_add ((hl (a 1)).fun_pow 2)).fun_neg).congr_deriv
          (by simp)
    have hδ0 : δ 0 = γ v := by
      refine Prod.ext (by simp [δ, γ, Total.toAmbient]) (Prod.ext
        (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) rfl) <;> simp [δ, γ, Total.toAmbient, times]
    have hd : HasDerivAt (fun t => F (δ t))
        (fderiv ℝ F (γ v) (centreVector (V s) (C s) a)) 0 :=
      hδ0 ▸ ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hδ)
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq ?_)
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, (t * a 0) ^ 2 + (t * a 1) ^ 2 < 4 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [hsmall, hδ.continuousAt.preimage_mem_nhds (hW.mem_nhds (hδ0.symm ▸ hv))]
      with t ht htW
    exact ((Set.ext_iff.1 hMW (δ t)).1 ⟨⟨_, hmem s (fun i => t * a i) ht, rfl⟩, htW⟩).1
  -- the operator whose solutions are a smooth basis of the planes
  let pr : Ambient r 2 l →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun e j => e.1 ⬝ᵥ V (coordInv v₀) j
      map_add' := fun e e' => funext fun j => add_dotProduct _ _ _
      map_smul' := fun t e => funext fun j => smul_dotProduct _ _ _ }
  let tl : Ambient r 2 l →L[ℝ] (Fin l → ℝ) :=
    ContinuousLinearMap.pi fun i => coordS r 2 l i.succ
  let L : (Fin l → ℝ) → Ambient r 2 l →L[ℝ] (Fin c → ℝ) × (Fin 2 → ℝ) × (Fin l → ℝ) :=
    fun v => (fderiv ℝ F (γ v)).prod (pr.prod tl)
  have hL : ContDiff ℝ ∞ L := by
    have h : ContDiff ℝ ∞ fun v => fderiv ℝ F (γ v) := (hF.fderiv_right (by simp)).comp hγs
    exact (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.contDiff.comp
      (h.prodMk (contDiff_const (c := pr.prod tl)))
  have hprT : ∀ a, pr (centreVector (V (coordInv v₀)) (C (coordInv v₀)) a) = a :=
    fun a => funext ((hV _).combination_dot a)
  have hsurL : Function.Surjective (L v₀) := fun ⟨w, q, τ⟩ => by
    obtain ⟨e₀, he₀⟩ := hsur w
    let δ : Fin (l + 1) → ℝ := Fin.cons (-∑ i, (τ i - tl e₀ i)) fun i => τ i - tl e₀ i
    obtain ⟨e₁, he₁, he₁'⟩ := hlift δ (by simp [simplexDirection, δ, Fin.sum_univ_succ])
    refine ⟨e₀ + e₁ + centreVector (V (coordInv v₀)) (C (coordInv v₀)) (q - pr (e₀ + e₁)),
      Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · show fderiv ℝ F (γ v₀) _ = w
      rw [map_add, map_add, he₀, he₁, hkill v₀ h₀W, add_zero, add_zero]
    · show pr _ = q
      rw [map_add, hprT]
      abel
    · show tl _ = τ
      funext i
      have := congrFun he₁' i.succ
      simp [tl, simplexProj, δ, centreVector] at this ⊢
      linarith
  have hdim : Module.finrank ℝ (Ambient r 2 l) =
      Module.finrank ℝ ((Fin c → ℝ) × (Fin 2 → ℝ) × (Fin l → ℝ)) := by
    rw [← hc]
    simp [Module.finrank_prod]
  let e₀ : Ambient r 2 l ≃L[ℝ] (Fin c → ℝ) × (Fin 2 → ℝ) × (Fin l → ℝ) :=
    (LinearEquiv.ofBijective (L v₀).toLinearMap
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurL,
        hsurL⟩).toContinuousLinearEquiv
  have he₀ : (e₀ : Ambient r 2 l →L[ℝ] _) = L v₀ := rfl
  let sol : (Fin l → ℝ) → Fin 2 → Ambient r 2 l :=
    fun v j => (L v).inverse (0, Pi.single j 1, 0)
  have hsol : ∀ j, ContDiffAt ℝ ∞ (fun v => sol v j) v₀ := fun j =>
    (((he₀ ▸ contDiffAt_map_inverse e₀ :
      ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (L v₀))).comp (g := ContinuousLinearMap.inverse)
        v₀ hL.contDiffAt).clm_apply contDiffAt_const
  have hi : ∀ᶠ v in 𝓝 v₀, (L v).IsInvertible :=
    hL.continuous.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, he₀⟩)
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ lam : Fin 2 → ℝ, ∃ a : Fin 2 → Fin 2 → ℝ,
      (∀ j, sol v j = centreVector (V (coordInv v)) (C (coordInv v)) (a j)) ∧
        ∃ d : Fin 2 → ℝ, centreVector (l := l) (V (coordInv v)) (C (coordInv v)) lam =
          d 0 • sol v 0 + d 1 • sol v 1 := by
    filter_upwards [hi, hγs.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds h₀W)]
      with v hv hvW lam
    have hinj : Function.Injective (L v) := by
      obtain ⟨e, he⟩ := hv
      exact he ▸ e.injective
    have hLT : ∀ a, L v (centreVector (V (coordInv v)) (C (coordInv v)) a) =
        (0, pr (centreVector (V (coordInv v)) (C (coordInv v)) a), 0) := fun a =>
      Prod.ext (hkill v hvW a) (Prod.ext rfl (funext fun i => by simp [L, tl, centreVector]))
    have hsolv : ∀ j, L v (sol v j) = (0, Pi.single j 1, 0) :=
      fun j => hv.self_apply_inverse _
    let J : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun a => pr (centreVector (V (coordInv v)) (C (coordInv v)) a)
        map_add' := fun a a' => by
          rw [← map_add]
          refine congrArg pr (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [centreVector, add_smul]
          · abel
          · ring
        map_smul' := fun t a => by
          rw [RingHom.id_apply, ← map_smul]
          refine congrArg pr (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [centreVector, smul_smul]
          ring }
    have hJ : Function.Injective J := (injective_iff_map_eq_zero J).2 fun a ha => by
      have h0 : centreVector (l := l) (V (coordInv v)) (C (coordInv v)) a = 0 :=
        hinj (by rw [hLT, show pr _ = 0 from ha, map_zero]; rfl)
      exact (hV _).combination_injective (m' := 0)
        (by simpa [centreVector] using congrArg Prod.fst h0)
    choose a ha using fun j => (LinearMap.injective_iff_surjective.1 hJ) (Pi.single j 1)
    have hLa : ∀ j, L v (centreVector (V (coordInv v)) (C (coordInv v)) (a j)) =
        (0, Pi.single j 1, 0) := fun j => (hLT _).trans (Prod.ext rfl (Prod.ext (ha j) rfl))
    refine ⟨a, fun j => hinj ((hsolv j).trans (hLa j).symm), J lam, hinj ?_⟩
    rw [map_add, map_smul, map_smul, hsolv, hsolv, hLT]
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    funext i
    fin_cases i <;> simp [J]
  let B : (Fin l → ℝ) → Fin 2 → Fin r → ℝ := fun v j => (sol v j).1
  have hBs : ContDiffAt ℝ ∞ B v₀ := contDiffAt_pi.2 fun j => (hsol j).fst
  have hB₀ : gramDet (B v₀) ≠ 0 := by
    obtain ⟨a, ha, -⟩ := hev.self_of_nhds 0
    have hs : ∀ j, L v₀ (sol v₀ j) = (0, Pi.single j 1, 0) :=
      fun j => hi.self_of_nhds.self_apply_inverse _
    have hb : B v₀ = V (coordInv v₀) := funext fun j => by
      have e : a j = Pi.single j 1 := by
        rw [← hprT (a j), ← ha j]
        exact congrArg (fun z => z.2.1) (hs j)
      show (sol v₀ j).1 = _
      rw [ha j, e]
      fin_cases j <;> simp [centreVector]
    rw [hb, gramDet, hV _ 0 0, hV _ 1 1, hV _ 0 1]
    norm_num
  have hne : ∀ᶠ v in 𝓝 v₀, gramDet (B v) ≠ 0 := by
    have hg : Continuous (gramDet : (Fin 2 → Fin r → ℝ) → ℝ) := by
      unfold gramDet dotProduct
      fun_prop
    exact (hg.continuousAt.comp hBs.continuousAt).preimage_mem_nhds (isOpen_ne.mem_nhds hB₀)
  have key : ∀ᶠ v in 𝓝 v₀, ∀ lam : Fin 2 → ℝ, ∀ t : Fin 2 → ℝ,
      (∀ j, t j = (lam 0 • V (coordInv v) 0 + lam 1 • V (coordInv v) 1) ⬝ᵥ B v j) →
        dualVector (B v) t = lam 0 • V (coordInv v) 0 + lam 1 • V (coordInv v) 1 := by
    filter_upwards [hev, hne] with v hv hg lam t ht
    obtain ⟨a, ha, d, hd⟩ := hv lam
    exact dualVector_eq hg (γ := d) (congrArg Prod.fst hd :) ht
  refine ⟨contDiffAt_pi.2 fun i => ?_, ?_⟩
  · refine ((contDiffAt_dualVector hB₀ fun j => B v₀ j i).comp
      (g := fun x : (Fin 2 → Fin r → ℝ) × (Fin 2 → ℝ) => dualVector x.1 x.2) v₀
      (hBs.prodMk (contDiffAt_pi.2 fun j => contDiffAt_pi.1 (contDiffAt_pi.1 hBs j) i)))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [key, hev] with v hk hv
    refine (hk (fun j => V (coordInv v) j i) _ fun j => ?_).symm
    obtain ⟨a, ha, -⟩ := hv 0
    show (sol v j).1 i = _ ⬝ᵥ (sol v j).1
    rw [ha j]
    show _ = _ ⬝ᵥ (a j 0 • V (coordInv v) 0 + a j 1 • V (coordInv v) 1)
    refine Eq.trans ?_ ((hV _).dot_combination (fun j => V (coordInv v) j i) (a j)).symm
    simp [centreVector, dotProduct, Fin.sum_univ_two]
    ring
  · refine ((contDiffAt_dualVector hB₀ fun j => (sol v₀ j).2.1 0).comp
      (g := fun x : (Fin 2 → Fin r → ℝ) × (Fin 2 → ℝ) => dualVector x.1 x.2) v₀
      (hBs.prodMk (contDiffAt_pi.2 fun j => contDiffAt_pi.1 (hsol j).snd.fst 0)))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [key, hev] with v hk hv
    refine (hk (C (coordInv v)) _ fun j => ?_).symm
    obtain ⟨a, ha, -⟩ := hv 0
    show (sol v j).2.1 0 = _ ⬝ᵥ (sol v j).1
    rw [ha j]
    show _ = _ ⬝ᵥ (a j 0 • V (coordInv v) 0 + a j 1 • V (coordInv v) 1)
    rw [(hV _).dot_combination]
    simp [centreVector, dotProduct, Fin.sum_univ_two]

end CobordismProgram.RoundDiscs

end
