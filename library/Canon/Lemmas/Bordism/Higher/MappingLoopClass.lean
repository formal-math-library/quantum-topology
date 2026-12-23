import Canon.Bordism.Higher.MappingLoop
import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The framed mapping class of a loop is unique

A loop in the space of closed framed manifolds determines the framed mapping class that it
comes from: two families of embeddings of a compact manifold that trace the same edge differ
by a smooth family of diffeomorphisms starting at the identity, and this family, together with
the two homotopies of framings, is an isotopy of the two framed diffeomorphisms.

## Main results

* `HigherBord.exists_contMDiff_reparametrisation`: two families of embeddings with the same
  images differ by a jointly smooth family of maps of the manifold.
* `HigherBord.PBordFrGamma.IsMappingLoop.class_unique`: an edge is a loop of at most one framed
  mapping class.
-/

open CategoryTheory Opposite Bundle HigherCat Set Function
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace HigherBord

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]

omit [T2Space M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] in
/-- A jointly smooth family of embeddings of a compact manifold, together with the time, has
injective differentials on the product of the line and the manifold. -/
theorem injective_mfderiv_time_family {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℝ → M → V}
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, V) ∞ (fun q : ℝ × M => J q.1 q.2))
    (hd : ∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x)) (p : ℝ × M) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, ℝ × V)
      (fun q : ℝ × M => (q.1, J q.1 q.2)) p) := by
  set f : ℝ × M → ℝ × V := fun q => (q.1, J q.1 q.2) with hf'
  have hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, ℝ × V) f p :=
    (contMDiff_fst.prodMk_space hJ).mdifferentiableAt (by simp)
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h1 : w.1 = (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, ℝ × V) f p w).1 := by
    have hc := mfderiv_comp p
      ((ContinuousLinearMap.fst ℝ ℝ V).contMDiffAt (n := ∞) |>.mdifferentiableAt (by simp)) hf
    have he : (ContinuousLinearMap.fst ℝ ℝ V) ∘ f = (Prod.fst : ℝ × M → ℝ) := rfl
    rw [he, mfderiv_fst, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
    exact congrArg (fun L => L w) hc
  have hw1 : w.1 = 0 := by rw [h1, hw]; rfl
  have h2 := mfderiv_prod_eq_add_apply hf (v := w)
  rw [hw] at h2
  replace h2 := h2.trans (by rw [hw1]; exact (congrArg (· + _) (map_zero _)).trans (zero_add _) :
    _ = mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ × V) (fun z => f (p.1, z)) p.2 w.2)
  have h3 : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ × V) (fun z => f (p.1, z)) p.2 w.2 =
      (0, mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J p.1) p.2 w.2) := by
    have hJp : ContMDiff (𝓡∂ n) 𝓘(ℝ, V) ∞ (J p.1) :=
      (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
    have e : (fun z => f (p.1, z)) =
        (fun u : V => ((p.1, 0) : ℝ × V) + ContinuousLinearMap.inr ℝ ℝ V u) ∘ J p.1 := by
      funext z; simp [f]
    have hi : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × V)
        (fun u : V => ((p.1, 0) : ℝ × V) + ContinuousLinearMap.inr ℝ ℝ V u) (J p.1 p.2) :=
      ((differentiableAt_const _).add
        (ContinuousLinearMap.inr ℝ ℝ V).differentiableAt).mdifferentiableAt
    rw [e, mfderiv_comp p.2 hi (hJp.mdifferentiableAt (by simp))]
    rw [mfderiv_eq_fderiv, fderiv_const_add, ContinuousLinearMap.fderiv]
    rfl
  have h4 : mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J p.1) p.2 w.2 = 0 :=
    (congrArg Prod.snd (h2.trans h3)).symm
  exact Prod.ext hw1 ((injective_iff_map_eq_zero _).1 (hd p.1 p.2) w.2 h4)

omit [T2Space M] in
/-- Two smooth families of embeddings of a compact manifold into `ℝ^r × ℝ^n` and `ℝ^r' × ℝ^n`,
the image of the second in `ℝ^∞ × ℝ^n` lying at each time in that of the first, differ by a
jointly smooth family of maps of the manifold. -/
theorem exists_contMDiff_reparametrisation {r r' : ℕ}
    {J : ℝ → M → (Fin r → ℝ) × (Fin n → ℝ)} {J' : ℝ → M → (Fin r' → ℝ) × (Fin n → ℝ)}
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : ℝ × M => J q.1 q.2))
    (hinj : ∀ t, Injective (J t))
    (hd : ∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (hJ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) ∞
      (fun q : ℝ × M => J' q.1 q.2))
    (hsub : ∀ t x, ∃ y, extendZeroProd r n (J t y) = extendZeroProd r' n (J' t x)) :
    ∃ ψ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun q : ℝ × M => ψ q.1 q.2) ∧
        ∀ t x, extendZeroProd r n (J t (ψ t x)) = extendZeroProd r' n (J' t x) := by
  choose ψ hψ using hsub
  refine ⟨ψ, ?_, hψ⟩
  have hpad : ∀ t x, J t (ψ t x) = padProd r' r n (J' t x) := fun t x =>
    eq_padProd_of_toInf_eq (s := ExtSimplex.vertex 0)
      (Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.1) (hψ t x))
        (Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.2) (hψ t x)) rfl))
  have hg := (padProd r' r n).contMDiff.comp hJ'
  have hψc : Continuous fun q : ℝ × M => ψ q.1 q.2 := continuous_iff_isClosed.2 fun C hC => by
    have : (fun q : ℝ × M => ψ q.1 q.2) ⁻¹' C = Prod.fst ''
        ({z : (ℝ × M) × M | J z.1.1 z.2 = padProd r' r n (J' z.1.1 z.1.2)} ∩
          Prod.snd ⁻¹' C) := by
      ext q
      constructor
      · exact fun hq => ⟨(q, ψ q.1 q.2), ⟨hpad _ _, hq⟩, rfl⟩
      · rintro ⟨⟨q', y⟩, ⟨hy, hyC⟩, rfl⟩
        have : ψ q'.1 q'.2 = y := hinj q'.1 ((hpad _ _).trans hy.symm)
        show ψ q'.1 q'.2 ∈ C
        rwa [this]
    rw [this]
    refine isClosedMap_fst_of_compactSpace _ (IsClosed.inter (isClosed_eq ?_ ?_)
      (hC.preimage continuous_snd))
    · exact hJ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact hg.continuous.comp continuous_fst
  intro m
  have h := Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv
    (j' := fun q : ℝ × M => ((q.1, J q.1 q.2) : ℝ × ((Fin r → ℝ) × (Fin n → ℝ))))
    (g := fun q : ℝ × M => ((q.1, padProd r' r n (J' q.1 q.2)) :
      ℝ × ((Fin r → ℝ) × (Fin n → ℝ))))
    (Φ := fun q : ℝ × M => (q.1, ψ q.1 q.2))
    (contMDiff_fst.prodMk_space hJ) (contMDiff_fst.prodMk_space hg)
    (continuous_fst.prodMk hψc) (fun q => Prod.ext rfl (hpad q.1 q.2))
    (m := m) (injective_mfderiv_time_family hJ hd _)
  exact contMDiffAt_snd.comp m h

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ n) ∞ M] in
/-- The differentials of two maps to `ℝ^r × ℝ^n` and `ℝ^r' × ℝ^n` that agree in `ℝ^∞ × ℝ^n`
agree there. -/
theorem extendZeroProd_mfderiv_eq {r r' : ℕ} {f : M → (Fin r → ℝ) × (Fin n → ℝ)}
    {g : M → (Fin r' → ℝ) × (Fin n → ℝ)} {x : M}
    (hf : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f x)
    (hg : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) g x)
    (h : ∀ y, extendZeroProd r n (f y) = extendZeroProd r' n (g y))
    (w : TangentSpace (𝓡∂ n) x) :
    extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) f x w) =
      extendZeroProd r' n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) g x w) := by
  rcases le_total r r' with hle | hle
  · have e : g = padProd r r' n ∘ f := funext fun y =>
      extendZeroProd_injective r' n ((h y).symm.trans (extendZeroProd_padProd hle n _).symm)
    rw [e]
    exact (extendZeroProd_padProd hle n _).symm.trans
      (congrArg _ (mfderiv_padProd_comp r' hf w).symm)
  · have e : f = padProd r' r n ∘ g := funext fun y =>
      extendZeroProd_injective r n ((h y).trans (extendZeroProd_padProd hle n _).symm)
    rw [e]
    exact (congrArg _ (mfderiv_padProd_comp r hg w)).trans (extendZeroProd_padProd hle n _)

variable [SecondCountableTopology M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {hF : Manifold.IsTangentFraming F}

omit [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- Two framed diffeomorphisms `φ` and `φ'` with `φ' = φ ∘ ψ 1`, for a smooth family of
diffeomorphisms `ψ` starting at the identity whose differentials carry the homotopy of `φ'` to
that of `φ` at the reversed times, are isotopic. -/
theorem isotopic_of_reparametrisation {φ φ' : Manifold.FramedDiffeo hF} {ψ χ : ℝ → M → M}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun q : ℝ × M => ψ q.1 q.2))
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞ (fun q : ℝ × M => χ q.1 q.2))
    (hl : ∀ t, Function.LeftInverse (χ t) (ψ t)) (hr : ∀ t, Function.RightInverse (χ t) (ψ t))
    (h0 : ∀ x, ψ 0 x = x) (h1 : ∀ x, φ'.toHomeomorph x = φ.toHomeomorph (ψ 1 x))
    (hfr : ∀ (t : unitInterval) (x : M) (v : EuclideanSpace ℝ (Fin n)),
      mfderiv (𝓡∂ n) (𝓡∂ n) (ψ t) x (F x ((φ'.homotopy (unitInterval.symm t, x)).val v)) =
        F (ψ t x) ((φ.homotopy (unitInterval.symm t, ψ t x)).val v)) :
    Manifold.FramedDiffeo.Isotopic φ φ' := by
  have hψt : ∀ t, ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (ψ t) := fun t =>
    (hψ.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hχt : ∀ t, ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (χ t) := fun t =>
    (hχ.comp (contMDiff_const.prodMk contMDiff_id) :)
  let b : ℝ → unitInterval := fun u =>
    ⟨Real.smoothTransition u,
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩⟩
  have hb : Continuous b :=
    Real.smoothTransition.continuous.subtype_mk _
  -- the matrices of the homotopies of the family
  let H : ℝ × unitInterval × M →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ := fun p =>
    φ'.homotopy (unitInterval.symm (b p.1 * unitInterval.symm p.2.1), p.2.2) *
      (φ.homotopy (unitInterval.symm (b p.1 * unitInterval.symm p.2.1),
        ψ (b p.1 * unitInterval.symm p.2.1 : unitInterval) p.2.2))⁻¹ *
      φ.homotopy (p.2.1, ψ (b p.1 * unitInterval.symm p.2.1 : unitInterval) p.2.2)
  have hc : Continuous fun p : ℝ × unitInterval × M => b p.1 * unitInterval.symm p.2.1 := by
    refine continuous_induced_rng.2 ?_
    exact (continuous_subtype_val.comp (hb.comp continuous_fst)).mul
      (continuous_subtype_val.comp (unitInterval.continuous_symm.comp
        (continuous_fst.comp continuous_snd)))
  have hy : Continuous fun p : ℝ × unitInterval × M =>
      ψ (b p.1 * unitInterval.symm p.2.1 : unitInterval) p.2.2 :=
    hψ.continuous.comp ((continuous_subtype_val.comp hc).prodMk
      (continuous_snd.comp continuous_snd))
  have hH : Continuous H :=
    ((φ'.homotopy.continuous.comp ((unitInterval.continuous_symm.comp hc).prodMk
      (continuous_snd.comp continuous_snd))).mul
      (φ.homotopy.continuous.comp ((unitInterval.continuous_symm.comp hc).prodMk hy)).inv).mul
      (φ.homotopy.continuous.comp ((continuous_fst.comp continuous_snd).prodMk hy))
  let e : ℝ → M ≃ₜ M := fun u =>
    { toFun := ψ (b u), invFun := χ (b u), left_inv := hl _, right_inv := hr _
      continuous_toFun := (hψt _).continuous, continuous_invFun := (hχt _).continuous }
  let Φ : ℝ → Manifold.FramedDiffeo hF := fun u =>
    { toHomeomorph := (e u).trans φ.toHomeomorph
      homotopy := ⟨fun q => H (u, q), hH.comp (continuous_const.prodMk continuous_id)⟩
      smooth := φ.smooth.comp (hψt _)
      smooth_symm := (hχt _).comp φ.smooth_symm
      homotopy_zero := fun x v => by
        have hz : b u * unitInterval.symm 0 = b u := by rw [unitInterval.symm_zero, mul_one]
        change mfderiv (𝓡∂ n) (𝓡∂ n) (φ.toHomeomorph ∘ ψ (b u)) x
          (F x ((H (u, 0, x)).val v)) = F (φ.toHomeomorph (ψ (b u) x)) v
        rw [mfderiv_comp x (φ.smooth.mdifferentiableAt (by simp))
          ((hψt _).mdifferentiableAt (by simp))]
        change mfderiv (𝓡∂ n) (𝓡∂ n) φ.toHomeomorph (ψ (b u) x)
          (mfderiv (𝓡∂ n) (𝓡∂ n) (ψ (b u)) x (F x ((H (u, 0, x)).val v))) = _
        simp only [H, hz, mul_assoc, Units.val_mul]
        refine (congrArg _ (hfr (b u) x _)).trans ?_
        rw [← φ.homotopy_zero]
        refine congrArg (fun w => mfderiv (𝓡∂ n) (𝓡∂ n) φ.toHomeomorph (ψ (b u) x)
          (F (ψ (b u) x) w)) ?_
        change ((φ.homotopy (unitInterval.symm (b u), ψ (b u) x) *
          ((φ.homotopy (unitInterval.symm (b u), ψ (b u) x))⁻¹ *
            φ.homotopy (0, ψ (b u) x))).val) v = _
        rw [mul_inv_cancel_left]
      homotopy_one := fun x => by
        have hz : b u * unitInterval.symm 1 = 0 := by rw [unitInterval.symm_one, mul_zero]
        change H (u, 1, x) = 1
        simp only [H, hz, unitInterval.symm_zero, φ.homotopy_one, φ'.homotopy_one, one_mul,
          inv_one] }
  have hb0 : b 0 = 0 := Subtype.ext Real.smoothTransition.zero
  have hb1 : b 1 = 1 := Subtype.ext Real.smoothTransition.one
  refine ⟨Φ, ?_, hH, ?_, ?_⟩
  · exact φ.smooth.comp (hψ.comp
      (((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.of_le (by simp)).comp
        contMDiff_fst |>.prodMk contMDiff_snd))
  · refine Manifold.FramedDiffeo.ext (Homeomorph.ext fun x => ?_) (ContinuousMap.ext ?_)
    · change φ.toHomeomorph (ψ (b 0) x) = φ.toHomeomorph x
      rw [hb0]
      exact congrArg _ (h0 x)
    · rintro ⟨τ, x⟩
      change H (0, τ, x) = φ.homotopy (τ, x)
      simp only [H, hb0, zero_mul, unitInterval.symm_zero, φ.homotopy_one, φ'.homotopy_one,
        inv_one, one_mul, Set.Icc.coe_zero, h0]
  · refine Manifold.FramedDiffeo.ext (Homeomorph.ext fun x => ?_) (ContinuousMap.ext ?_)
    · change φ.toHomeomorph (ψ (b 1) x) = φ'.toHomeomorph x
      rw [hb1]
      exact (h1 x).symm
    · rintro ⟨τ, x⟩
      change H (1, τ, x) = φ'.homotopy (τ, x)
      simp only [H, hb1, one_mul, unitInterval.symm_symm, inv_mul_cancel_right]

variable {K : Fin n → SimplexCategory}
  {γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌}
  {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}

/-- An edge is a loop of at most one framed mapping class: both the diffeomorphism and the
homotopy of framings are determined by the edge up to isotopy. -/
theorem PBordFrGamma.IsMappingLoop.class_unique {a a' : Manifold.FramedMCG hF}
    (h : PBordFrGamma.IsMappingLoop γ M hF j a) (h' : PBordFrGamma.IsMappingLoop γ M hF j a') :
    a = a' := by
  obtain ⟨-, -, φ, r₁, J, rfl, hJ, hinj, hd, h0, h1, hsupp, -, hfr⟩ := h
  obtain ⟨-, -, φ', r₂, J', rfl, hJ', hinj', hd', h0', h1', hsupp', -, hfr'⟩ := h'
  let σ : ℝ → ExtSimplex 1 := fun t => ⟨![1 - t, t], by simp [Fin.sum_univ_two]⟩
  have hσ : ∀ t, (σ t).1 1 = t := fun t => by simp [σ]
  have key : ∀ (r₁ r₂ : ℕ) (J : ℝ → M → (Fin r₁ → ℝ) × (Fin n → ℝ))
      (J' : ℝ → M → (Fin r₂ → ℝ) × (Fin n → ℝ)),
      Set.range (fun q : ExtSimplex 1 × M =>
        Total.toInf ((J (q.1.1 1) q.2).1, (J (q.1.1 1) q.2).2, q.1)) =
      Set.range (fun q : ExtSimplex 1 × M =>
        Total.toInf ((J' (q.1.1 1) q.2).1, (J' (q.1.1 1) q.2).2, q.1)) →
      ∀ t x, ∃ y, extendZeroProd r₁ n (J t y) = extendZeroProd r₂ n (J' t x) := by
    intro r₁ r₂ J J' e t x
    obtain ⟨⟨s, y⟩, hy⟩ := e.symm.subset (Set.mem_range_self (σ t, x))
    obtain rfl : s = σ t := congrArg (fun z : TotalInf n 1 => z.2.2) hy
    simp only [hσ] at hy
    exact ⟨y, Prod.ext (congrArg (fun z : TotalInf n 1 => z.1) hy :)
      (congrArg (fun z : TotalInf n 1 => z.2.1) hy :)⟩
  have hr := hsupp.symm.trans hsupp'
  obtain ⟨ψ, hψ, hψJ⟩ := exists_contMDiff_reparametrisation hJ hinj hd hJ' (key _ _ J J' hr)
  obtain ⟨χ, hχ, hχJ⟩ :=
    exists_contMDiff_reparametrisation hJ' hinj' hd' hJ (key _ _ J' J hr.symm)
  have hinjP : ∀ t, Injective fun x => extendZeroProd r₁ n (J t x) := fun t =>
    (extendZeroProd_injective r₁ n).comp (hinj t)
  have hinjP' : ∀ t, Injective fun x => extendZeroProd r₂ n (J' t x) := fun t =>
    (extendZeroProd_injective r₂ n).comp (hinj' t)
  have hJ0 : ∀ x, extendZeroProd r₁ n (J 0 x) = extendZeroProd r₂ n (J' 0 x) := fun x =>
    show (extendZero r₁ (J 0 x).1, (J 0 x).2) = (extendZero r₂ (J' 0 x).1, (J' 0 x).2) by
      rw [(h0 x).1, (h0 x).2, (h0' x).1, (h0' x).2]
  have hψ0 : ∀ x, ψ 0 x = x := fun x => hinjP 0 ((hψJ 0 x).trans (hJ0 x).symm)
  have hψ1 : ∀ x, φ'.toHomeomorph x = φ.toHomeomorph (ψ 1 x) := fun x => hinjP 0 <| by
    show extendZeroProd r₁ n (J 0 _) = extendZeroProd r₁ n (J 0 _)
    rw [hJ0, ← h1', ← h1, hψJ]
  refine QuotientGroup.eq.2 ?_
  have hiso := isotopic_of_reparametrisation hψ hχ
    (fun t x => hinjP' t ((hχJ t (ψ t x)).trans (hψJ t x)))
    (fun t x => hinjP t ((hψJ t (χ t x)).trans (hχJ t x))) hψ0 hψ1 fun t x v => ?_
  · have h2 := (Manifold.FramedDiffeo.Isotopic.refl φ⁻¹).mul hiso.symm
    rw [inv_mul_cancel] at h2
    exact h2
  -- the framings along the two families are the structure of one bordism
  set t' : ℝ := (t : ℝ)
  let w := F x ((φ'.homotopy (unitInterval.symm t, x)).val v)
  obtain ⟨v₂, hv₂⟩ : ∃ v₂, F (ψ t' x) ((φ.homotopy (unitInterval.symm t, ψ t' x)).val v₂) =
      mfderiv (𝓡∂ n) (𝓡∂ n) (ψ t') x w := by
    obtain ⟨u, hu⟩ := (F (ψ t' x)).surjective (mfderiv (𝓡∂ n) (𝓡∂ n) (ψ t') x w)
    refine ⟨(φ.homotopy (unitInterval.symm t, ψ t' x))⁻¹.val u, ?_⟩
    rw [← hu]
    refine congrArg _ ?_
    show (φ.homotopy (unitInterval.symm t, ψ t' x) *
      (φ.homotopy (unitInterval.symm t, ψ t' x))⁻¹).val u = u
    rw [mul_inv_cancel]
    rfl
  rw [← hv₂]
  suffices v₂ = v by rw [this]
  have ht : ∀ s : ExtSimplex 1, s = σ t' → 1 - s.1 1 ∈ unitInterval := by
    rintro s rfl
    rw [hσ]
    exact (unitInterval.symm t).2
  have hσt : (⟨1 - (σ t').1 1, ht _ rfl⟩ : unitInterval) = unitInterval.symm t :=
    Subtype.ext (by show 1 - (σ t').1 1 = 1 - (t : ℝ); rw [hσ])
  have e1 := hfr (σ t') (ht _ rfl) (ψ t' x) v₂
  have e2 := hfr' (σ t') (ht _ rfl) x v
  rw [hσt] at e1 e2
  rw [hσ] at e1 e2
  have hpt : Total.toInf ((J t' (ψ t' x)).1, (J t' (ψ t' x)).2, σ t') =
      Total.toInf ((J' t' x).1, (J' t' x).2, σ t') :=
    Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.1) (hψJ t' x))
      (Prod.ext (congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.2) (hψJ t' x)) rfl)
  have hJt : ∀ t, ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r₁ → ℝ) × (Fin n → ℝ)) ∞ (J t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hψt : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (ψ t') :=
    (hψ.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hvec : extendZeroProd r₁ n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r₁ → ℝ) × (Fin n → ℝ)) (J t')
        (ψ t' x) (F (ψ t' x) ((φ.homotopy (unitInterval.symm t, ψ t' x)).val v₂))) =
      extendZeroProd r₂ n
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r₂ → ℝ) × (Fin n → ℝ)) (J' t') x w) := by
    rw [hv₂]
    have hJ't : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r₂ → ℝ) × (Fin n → ℝ)) ∞ (J' t') :=
      (hJ'.comp (contMDiff_const.prodMk contMDiff_id) :)
    refine Eq.trans ?_ (extendZeroProd_mfderiv_eq (f := J t' ∘ ψ t')
      (((hJt t').comp hψt).mdifferentiableAt (by simp)) (hJ't.mdifferentiableAt (by simp))
      (fun y => hψJ t' y) w)
    rw [mfderiv_comp x ((hJt t').mdifferentiableAt (by simp)) (hψt.mdifferentiableAt (by simp))]
    rfl
  change ((_, extendZeroProd r₁ n _), _) ∈ _ at e1
  change ((_, extendZeroProd r₂ n _), _) ∈ _ at e2
  rw [hvec, hpt] at e1
  obtain ⟨y, V, T, hG⟩ := StableStrTuple.exists_linearEquiv_graph γ 0 (x := Total.toInf
    ((J' t' x).1, (J' t' x).2, σ t')) ⟨_, e2, rfl⟩
  obtain ⟨_, g1⟩ := (hG _ _).1 e1
  obtain ⟨_, g2⟩ := (hG _ _).1 e2
  have g := g1.trans g2.symm
  simpa using g

end HigherBord
