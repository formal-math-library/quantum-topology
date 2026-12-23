/-
The genus one surfaces with their oval and rim below the cut of the standard torus.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.TorusPoint
import Canon.Lemmas.TopologicalTheories.Rank.Base.TwistKnot
import Canon.Lemmas.Knot.AlexanderOne.Proofs.RealisedBasis

/-!
# The surface of a base knot as a cut torus

A twisted genus one surface is the cut standard torus by a homeomorphism that is smooth in the
coordinates of the torus, under which the oval and the rim become the cores of the two bands,
with their linking numbers with push-offs.

Route: `Knot.exists_diffeomorph_of_symplectic` on the basis of the bands.

## Main results

* `FarTopology.Rank.Base.exists_baseSurface`: the surface, its coordinates and linking numbers.
-/

open Set Function Metric Topology Real Knot
open scoped Manifold ContDiff
open Surface (StandardCut.carrier standard)

noncomputable section

namespace FarTopology.Rank.Base

/-- **The surface of a base knot.**  For all `b`, `n` a genus one surface is the cut standard
torus by a homeomorphism smooth in the coordinates `(a, s)`, with linking numbers `b` of the oval
`a = 0` with its push-off, `n` of the rim `s = π`, and `0`, `±1` of the two with one another. -/
theorem exists_baseSurface (b n : ℤ) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertMatrix.IsOrientedSurface k F ν ∧
      ∃ (e : StandardCut.carrier 1 ≃ₜ F) (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (ε₀ : ℤ),
        (∀ x : StandardCut.carrier 1, (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
          (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level 1) ∧
        (∀ p (hp : torusPoint p 0 < Surface.StandardCut.level 1),
          σ p = e ⟨torusPoint p, torusPoint_mem p, hp.le⟩ ∧ ContDiffAt ℝ ∞ σ p ∧
            Injective (fderiv ℝ σ p) ∧ σ p ∉ k.carrier) ∧
        (ε₀ = 1 ∨ ε₀ = -1) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          curveLinkingNumber (fun t => σ (0, t))
              (IsSeifertMatrix.pushOff ν ε fun t => σ (0, t)) = b ∧
          curveLinkingNumber (fun t => σ (t - π / 2, π))
              (IsSeifertMatrix.pushOff ν ε fun t => σ (t - π / 2, π)) = n ∧
          curveLinkingNumber (fun t => σ (0, t))
              (IsSeifertMatrix.pushOff ν ε fun t => σ (t - π / 2, π)) = -ε₀ ∧
          curveLinkingNumber (fun t => σ (t - π / 2, π))
              (IsSeifertMatrix.pushOff ν ε fun t => σ (0, t)) = 0 := by
  classical
  obtain ⟨k, F, ν, hor, hg, x₀, a, B, hsm, hb, hS⟩ := exists_seifert_twist n b
  refine ⟨k, F, ν, hor, ?_⟩
  obtain ⟨-, hint, hedge, hν, hunit, ho'⟩ := hor
  have ho := fun γ w h1 h2 => (ho' γ w h1 h2).1
  choose γ hγ hbγ using hb
  have : CompactSpace F := hg.compactSpace
  have hF : IsCompact F := isCompact_iff_compactSpace.2 inferInstance
  have : ConnectedSpace F := hg.connectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := exists_chartedSpace_of_isSurfaceAt hint hedge
  let _ := cs
  have : IsManifold (𝓡∂ 2) ∞ F := hm
  have : IsManifold (𝓡∂ 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := hg.isOrientable
  obtain ⟨j₀, hj₀, hje₀, hjd₀, hjr₀, hjb₀⟩ := Surface.exists_embedding_standardCut o hg
  obtain ⟨c₀, hc₀, -, hc₀v⟩ := Surface.exists_lift_standardPairs hj₀ hje₀ hjd₀ hjr₀ hjb₀
  let w : Fin 1 ⊕ Fin 1 → Additive (Abelianization (FundamentalGroup F x₀)) :=
    Sum.elim (fun _ => B 1) fun _ => B 0
  set S : Matrix (Fin 2) (Fin 2) ℤ := !![b, -1; 0, n] with hSdef
  have hw : ∀ x y, Matrix.toLinearMap₂ B B (S - S.transpose) (w x) (w y) =
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) x y := by
    rintro (i | i) (l | l) <;> fin_cases i <;> fin_cases l <;>
      simp [w, hSdef]
  obtain ⟨f, c', hc', hinr, hinl, hcls⟩ := exists_diffeomorph_of_symplectic hF hint hedge hν hunit
    ho hsd.contMDiff hinj hg a γ hγ hsm B hbγ S hS hc₀ w hw
  -- the embedding onto the cut torus and its inverse
  set j : F → standard 1 := j₀ ∘ f.symm with hjdef
  have hj : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j := hj₀.comp f.symm.contMDiff
  have hje : IsEmbedding j := hje₀.comp f.symm.toHomeomorph.isEmbedding
  have hjd : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x) := fun x => by
    rw [hjdef, mfderiv_comp x (hj₀.mdifferentiable (by simp) _)
      (f.symm.mdifferentiable (by simp) x)]
    exact (hjd₀ _).comp ((f.symm.isLocalDiffeomorph x).bijective_mfderiv (by simp))
  have hjr : range j = {q : standard 1 |
      (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ Surface.StandardCut.level 1} := by
    rw [hjdef, range_comp, (show Surjective f.symm from f.symm.toHomeomorph.surjective).range_eq,
      image_univ, hjr₀]
  have hjb : j '' (𝓡∂ 2).boundary F = {q : standard 1 |
      (q : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level 1} := by
    rw [hjdef, image_comp, ← f.symm.isLocalDiffeomorph.preimage_boundary (by simp),
      image_preimage_eq _ (show Surjective f.symm from f.symm.toHomeomorph.surjective), hjb₀]
  let e₁ : StandardCut.carrier 1 ≃ₜ range j :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, by rw [hjr]; exact x.2.2⟩
      invFun := fun q => ⟨q.1, q.1.2, hjr.subset q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : StandardCut.carrier 1 ≃ₜ F := e₁.trans hje.toHomeomorph.symm
  have hje' : ∀ x, j (e x) = ⟨x, x.2.1⟩ := fun x =>
    congrArg Subtype.val (hje.toHomeomorph.apply_symm_apply (e₁ x))
  have hboundary : ∀ x : StandardCut.carrier 1, (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
      (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level 1 := fun x => by
    rw [show ((e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier) ↔ e x ∈ (𝓡∂ 2).boundary F by
      rw [hbd]; rfl, ← hje.injective.mem_set_image, hjb, hje']
    rfl
  have hmid : torusPoint (0, 0) 0 ≤ Surface.StandardCut.level 1 :=
    (torusPoint_zero_lt_level (Or.inl (by norm_num))).le
  let σF : ℝ × ℝ → F := fun p =>
    if h : torusPoint p 0 ≤ Surface.StandardCut.level 1 then e ⟨torusPoint p, torusPoint_mem p, h⟩
    else e ⟨torusPoint (0, 0), torusPoint_mem _, hmid⟩
  -- the curves, the rim in its own direction
  let fC : C(F, F) := ⟨f, f.continuous⟩
  choose u hu huw using hcls
  let d : Fin 1 ⊕ Fin 1 → C(Circle, F) := fun x => fC.comp (c₀ x)
  obtain ⟨ε₀, hε₀, v, hv, hvw⟩ : ∃ ε₀ : ℤ, (ε₀ = 1 ∨ ε₀ = -1) ∧
      ∃ v : Fin 1 ⊕ Fin 1 → FundamentalGroup F x₀,
        (∀ x, FundamentalGroup.RepresentsLoop (v x) (d x)) ∧
          ∀ x, Additive.ofMul (Abelianization.of (v x)) =
            Sum.elim (fun _ => ε₀ • B 1) (fun _ => B 0) x := by
    rcases hinl 0 with h | h
    · refine ⟨1, Or.inl rfl, u, fun x => ?_, fun x => ?_⟩
      · have hx : c' x = c₀ x := by
          rcases x with i | i
          · rw [Subsingleton.elim i 0, h]
          · exact hinr i
        have := hu x
        rwa [hx] at this
      · rw [huw]
        rcases x with i | i <;> simp [w]
    · refine ⟨-1, Or.inr rfl, Sum.elim (fun i => (u (.inl i))⁻¹) fun i => u (.inr i),
        fun x => ?_, fun x => ?_⟩
      · rcases x with i | i
        · refine (hu (.inl i)).inv fun z => ?_
          show f (c₀ (.inl i) z) = f (c' (.inl i) z⁻¹)
          rw [Subsingleton.elim i 0, h, inv_inv]
        · have := hu (.inr i)
          rwa [hinr] at this
      · rcases x with i | i
        · show Additive.ofMul (Abelianization.of (u (.inl i))⁻¹) = _
          rw [map_inv, ofMul_inv, huw]
          simp [w]
        · exact huw (.inr i)
  have hpair := (hc₀.map fC f.contMDiff f.injective fun x =>
    (f.mfderivToContinuousLinearEquiv (by simp) x).injective).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(F, EuclideanSpace ℝ (Fin 3))) hsd.contMDiff
    Subtype.val_injective hinj
  have hlk := eventually_curveLinkingNumber_eq_toLinearMap₂ hF hint hedge hν hunit ho a γ hγ
    hsm B hbγ S hS d v hv fun x => (hpair.contMDiff x).contDiff
  have key : ∀ p (z : F), torusPoint p 0 ≤ Surface.StandardCut.level 1 →
      (j z : EuclideanSpace ℝ (Fin 3)) = torusPoint p → σF p = z := fun p z hp hz => by
    simp only [σF, dif_pos hp]
    exact hje.injective (Subtype.ext (by rw [hje', hz]))
  have hjc : ∀ x z, (j (d x z) : EuclideanSpace ℝ (Fin 3)) = Surface.standardPairs 1 x z :=
    fun x z => by
      show (j₀ (f.symm (f (c₀ x z))) : EuclideanSpace ℝ (Fin 3)) = _
      rw [f.symm_apply_apply, hc₀v]
  have hx : (fun t => (σF (0, t) : EuclideanSpace ℝ (Fin 3))) =
      fun t => (d (.inr 0) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := funext fun t => by
    refine congrArg Subtype.val (key _ _ (torusPoint_zero_lt_level (Or.inl (by norm_num))).le ?_)
    rw [hjc, torusPoint_zero_eq, Surface.StandardSolid.meridianPoint,
      Surface.StandardSolid.discPoint_eq_ovalPoint]
    rfl
  have hy : (fun t => (σF (t - π / 2, π) : EuclideanSpace ℝ (Fin 3))) =
      fun t => (d (.inl 0) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := funext fun t => by
    refine congrArg Subtype.val (key _ _ (torusPoint_zero_lt_level (Or.inr (by simp))).le ?_)
    rw [hjc, torusPoint_pi]
    ext i
    fin_cases i <;>
      simp [Surface.standardPairs, Surface.holeLoop, Surface.holeParam, Surface.holeCentre,
        Surface.holeRadius, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
  refine ⟨e, fun p => σF p, ε₀, hboundary, fun p hp => ?_, hε₀, ?_⟩
  · have heq : σF p = e ⟨torusPoint p, torusPoint_mem p, hp.le⟩ := dif_pos hp.le
    have hoff : (σF p : EuclideanSpace ℝ (Fin 3)) ∉ k.carrier := by
      rw [heq, hboundary]
      exact hp.ne
    let U : TopologicalSpace.Opens (ℝ × ℝ) := ⟨{q | torusPoint q 0 < Surface.StandardCut.level 1},
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        contDiff_torusPoint.continuous) continuous_const⟩
    have hσj : ∀ q ∈ U, (j (σF q) : EuclideanSpace ℝ (Fin 3)) = torusPoint q := fun q hq => by
      have hq' : torusPoint q 0 ≤ Surface.StandardCut.level 1 := le_of_lt (α := ℝ) hq
      simp only [σF]
      rw [dif_pos hq', hje']
    have hev : (fun q => (j (σF q) : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 p] torusPoint := by
      filter_upwards [U.isOpen.mem_nhds hp] with q hq using hσj q hq
    have hjσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (j ∘ σF) p := by
      refine (contMDiffAt_subtype_iff (U := U) (x := ⟨p, hp⟩)).1
        (Surface.contMDiff_standard_of_comp_val 1 ?_).contMDiffAt
      intro q
      refine (contMDiffAt_subtype_iff (U := U)
        (f := fun q => (j (σF q) : EuclideanSpace ℝ (Fin 3)))).2 ?_
      refine (contDiff_torusPoint.contDiffAt.congr_of_eventuallyEq ?_).contMDiffAt
      filter_upwards [U.isOpen.mem_nhds q.2] with r hr using hσj r hr
    have hσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ σF p :=
      Surface.contMDiffAt_of_comp_embedding hj hjd
        (hje.isInducing.continuousAt_iff.2 hjσ.continuousAt) (fun h => hoff (by
          rw [hbd] at h
          exact h)) hjσ
    refine ⟨congrArg Subtype.val heq, ((hsd.contMDiff (σF p)).comp p hσ).contDiffAt, ?_, hoff⟩
    have hmd := hσ.mdifferentiableAt (by simp)
    have hσinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) σF p) := by
      intro v₁ v₂ hv₁₂
      refine injective_fderiv_torusPoint p ?_
      have hchain := mfderiv_comp p ((Surface.contMDiff_standard_val 1).mdifferentiableAt (by simp))
        (hjσ.mdifferentiableAt (by simp))
      have hchain' := mfderiv_comp p (hj.mdifferentiableAt (by simp)) hmd
      rw [← hev.fderiv_eq, ← mfderiv_eq_fderiv]
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ((Subtype.val : standard 1 → _) ∘ j ∘ σF) p v₁ =
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ((Subtype.val : standard 1 → _) ∘ j ∘ σF) p v₂
      rw [hchain, hchain']
      simp only [ContinuousLinearMap.comp_apply, hv₁₂]
    rw [← mfderiv_eq_fderiv]
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((Subtype.val : F → EuclideanSpace ℝ (Fin 3)) ∘ σF) p)
    rw [mfderiv_comp p (hsd.contMDiff.mdifferentiableAt (by simp)) hmd]
    exact (hinj _).comp hσinj
  · filter_upwards [hlk] with ε hε
    simp only [hx, hy, hε, hvw]
    simp [hSdef]
    rcases hε₀ with rfl | rfl <;> simp

end FarTopology.Rank.Base

end
