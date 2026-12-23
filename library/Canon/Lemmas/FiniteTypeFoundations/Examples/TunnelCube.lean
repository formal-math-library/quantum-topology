/-
The cube with tunnels over `F_g`.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology
import Canon.Lemmas.FiniteTypeFoundations.ProductModel
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingTransport
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurfaceLoopsFix

/-!
# The cube with tunnels

The cube `[-1, 1]² × [0, 2]` less the open half tubes of the handles of `F_g` is the cube with
`g` tunnels, with `F_g` as the bottom.  Parallels bound discs in it and the angles around the cores
extend to it, so the classes which die in it are the combinations of parallels.
-/

open CategoryTheory AlgebraicTopology Set Topology

noncomputable section

namespace FiniteTypeFoundations

open HandleTwist Windings

variable {g : ℕ}

/-- The classes `α_i` and `β_i` generate the first homology: a class is the combination of them
given by its windings round the cores and along the handles. -/
theorem eq_winding_combination (x : firstHomology (standardSurface g)) :
    x = ∑ i, winding (angleMap i) x • meridianClass i -
      ∑ i, winding (alongMap i) x • parallelClass i := by
  obtain ⟨p, hp⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ))
    (surfaceBasepoint g) (x - (∑ i, winding (angleMap i) x • meridianClass i -
      ∑ i, winding (alongMap i) x • parallelClass i))
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective p
  obtain ⟨e⟩ := SurfaceLoops.exists_mulEquiv_freeGroup g
  let Φ := (SurfaceLoops.windingHom g).comp e.symm.toMonoidHom
  have hΦ : Function.Surjective Φ := fun v => by
    have hv : v ∈ (Subgroup.closure (SurfaceLoops.loopClasses g)).map
        (SurfaceLoops.windingHom g) := by
      rw [MonoidHom.map_closure, SurfaceLoops.closure_windingHom_loopClasses]; trivial
    obtain ⟨w, -, rfl⟩ := hv
    exact ⟨e w, by simp [Φ]⟩
  have hq : e q ∈ commutator (FreeGroup (Fin g ⊕ Fin g)) := by
    refine SurfaceLoops.ker_le_commutator hΦ ?_
    rw [MonoidHom.mem_ker]
    show SurfaceLoops.windingHom g (e.symm (e q)) = 1
    rw [MulEquiv.symm_apply_apply]
    refine Multiplicative.toAdd.injective (funext fun a => ?_)
    show winding _ (Hurewicz.loopClass _ _ (Additive.ofMul q)) = 0
    rw [hp]
    rcases a with k | k <;>
      simp [core_meridianClass, core_parallelClass, along_meridianClass, along_parallelClass]
  have hq' : q ∈ commutator (FundamentalGroup (standardSurface g) (surfaceBasepoint g)) := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker] at hq ⊢
    have h := congrArg (Abelianization.map e.symm.toMonoidHom) hq
    rw [Abelianization.map_of, map_one] at h
    simpa using h
  rw [(Hurewicz.loopClass_eq_zero_iff _ _ q).2 hq'] at hp
  exact sub_eq_zero.1 hp.symm

/-- The cube with `g` tunnels standing on `F_g`. -/
def tunnelCube (g : ℕ) : Set Space :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 ∈ Icc 0 2 ∧ ∀ i : Fin g, (1 / 12) ^ 2 ≤ coreDistSq g i q}

variable {g : ℕ}

/-- `F_g` lies in the cube with tunnels. -/
theorem standardSurface_subset_tunnelCube (g : ℕ) : standardSurface g ⊆ tunnelCube g := by
  rintro q ⟨h0, h1, h2, hq⟩
  have hz : q 2 ≤ 2 := (apply_two_le ⟨h0, h1, h2, hq⟩).trans (by norm_num)
  refine ⟨h0, h1, ⟨h2, hz⟩, fun i => ?_⟩
  rcases hq with ⟨-, hf⟩ | ⟨j, hj⟩
  · exact hf i
  · rcases eq_or_ne j i with rfl | hne
    · exact hj.ge
    · by_contra hc
      exact (lt_coreDistSq_of_ne hne (by
        linarith [abs_handleCoord_le_of_coreDistSq_le (not_le.1 hc).le] :
          |handleCoord g i q| < 1 / 2)).ne hj.symm

/-- The inclusion of `F_g` in the cube with tunnels. -/
def tunnelInclusion (g : ℕ) : C(standardSurface g, tunnelCube g) :=
  ⟨inclusion (standardSurface_subset_tunnelCube g), continuous_inclusion _⟩

/-- The angle around the core of handle `i` is defined on all the cube with tunnels. -/
theorem exists_extension_angleMap (i : Fin g) :
    ∃ G : C(tunnelCube g, Circle), G.comp (tunnelInclusion g) = angleMap i := by
  have hne : ∀ q : tunnelCube g, position i (q : Space) ≠ 0 := fun q h => by
    have h1 : radius i (q : Space) - 1 / 4 = 0 := congrArg Complex.re h
    have h2 : (q : Space) 1 = 0 := congrArg Complex.im h
    have := q.2.2.2.2 i
    rw [coreDistSq_eq, h1, h2] at this
    norm_num at this
  refine ⟨⟨fun q => ⟨position i (q : Space) / ‖position i (q : Space)‖, by
    simp [Submonoid.unitSphere, hne q]⟩, ?_⟩, ContinuousMap.ext fun x => rfl⟩
  have hp : ∀ k : Fin 3, Continuous fun q : tunnelCube g => (q : Space) k := fun k =>
    (EuclideanSpace.proj (k : Fin 3)).continuous.comp continuous_subtype_val
  have hX : Continuous fun q : tunnelCube g => position i (q : Space) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((((((continuous_handleCoord i).comp continuous_subtype_val).pow 2).add
        ((hp 2).pow 2)).sqrt.sub continuous_const).prodMk (hp 1))
  exact (hX.div (Complex.continuous_ofReal.comp hX.norm) fun x => by simp [hne x]).subtype_mk _

/-- The disc which a parallel bounds over the square, outside its tube. -/
def parallelDisc (i : Fin g) (u : ℝ × ℝ) : Space :=
  handlePoint i u.1 (min 0 u.2 - √(1 / 9 - u.1 ^ 2 - u.2 ^ 2))
    (max 0 u.2 + √(1 / 9 - u.1 ^ 2 - u.2 ^ 2))

/-- The disc lies in the cube with tunnels. -/
theorem parallelDisc_mem (i : Fin g) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 ≤ 1 / 9) :
    parallelDisc i u ∈ tunnelCube g := by
  obtain ⟨X, a⟩ := u
  simp only at hu
  set c := √(1 / 9 - X ^ 2 - a ^ 2) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 / 9 - X ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hc3 : c ≤ 1 / 3 := by nlinarith
  have hX : |X| ≤ 1 / 3 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have ha : |a| ≤ 1 / 3 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  refine ⟨abs_handlePoint_zero_le i (hX.trans (by norm_num)) _ _, ?_, ?_, fun j => ?_⟩
  · show |min 0 a - c| ≤ 1
    rw [abs_le]
    constructor <;> rcases le_total 0 a with h | h <;>
      first
        | (rw [min_eq_left h]; linarith)
        | (rw [min_eq_right h]; linarith)
  · show max 0 a + c ∈ Icc (0 : ℝ) 2
    exact ⟨add_nonneg (le_max_left _ _) hc0, by
      linarith [max_le (show (0 : ℝ) ≤ 1 / 3 by norm_num) ha2]⟩
  rw [coreDistSq, parallelDisc, handleCoord_handlePoint]
  show _ ≤ (√(_ ^ 2 + (max 0 a + c) ^ 2) - 1 / 4) ^ 2 + (min 0 a - c) ^ 2
  rcases eq_or_ne j i with rfl | hne
  · rw [sub_self, add_zero]
    set y := min 0 a - c
    set r := √(X ^ 2 + (max 0 a + c) ^ 2) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = X ^ 2 + (max 0 a + c) ^ 2 := Real.sq_sqrt (by positivity)
    have hsum : 1 / 9 ≤ r ^ 2 + y ^ 2 := by
      rw [hr2]
      rcases le_total 0 a with h | h
      · simp only [y, max_eq_right h, min_eq_left h]; nlinarith
      · simp only [y, max_eq_left h, min_eq_right h]; nlinarith
    set ρ := √(r ^ 2 + y ^ 2)
    have hρ2 : ρ ^ 2 = r ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hρr : r ≤ ρ := by nlinarith [Real.sqrt_nonneg (r ^ 2 + y ^ 2)]
    have hρ : 1 / 3 ≤ ρ := by nlinarith [Real.sqrt_nonneg (r ^ 2 + y ^ 2)]
    nlinarith
  · set W := X + (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))
    have hW : 2 / 3 ≤ |W| := by
      have hd : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne (fun e : (j : ℕ) = i => hne (Fin.ext e)) with h | h
        · exact le_trans (by linarith [(by exact_mod_cast h : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ))])
            (le_abs_self _)
        · exact le_trans (by linarith [(by exact_mod_cast h : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ))])
            (neg_le_abs _)
      have := abs_sub W X
      simp only [W, add_sub_cancel_left] at this
      linarith
    have hs : |W| ≤ √(W ^ 2 + (max 0 a + c) ^ 2) :=
      (Real.sqrt_sq_eq_abs W).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    nlinarith

/-- **Parallels die in the cube with tunnels.** -/
theorem firstHomologyMap_tunnelInclusion_parallelClass (i : Fin g) :
    firstHomologyMap (tunnelInclusion g) (parallelClass i) = 0 := by
  let B : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1 / 9}
  have hB : Convex ℝ B := by
    intro u hu v hv s t hs ht hst
    simp only [B, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hu hv ⊢
    obtain rfl : t = 1 - s := by linarith
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u.1 - v.1)),
      mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u.2 - v.2))]
  have : ContractibleSpace B := hB.contractibleSpace ⟨(0, 0), by simp [B]⟩
  have : Subsingleton (firstHomology B) :=
    subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _
  let D : C(B, tunnelCube g) :=
    ⟨fun u => ⟨parallelDisc i u.1, parallelDisc_mem i u.2⟩, by
      unfold parallelDisc handlePoint; fun_prop⟩
  let b : ℝ → B := fun t => ⟨(Real.cos t / 3, Real.sin t / 3), by
    show (Real.cos t / 3) ^ 2 + (Real.sin t / 3) ^ 2 ≤ 1 / 9
    nlinarith [Real.sin_sq_add_cos_sq t]⟩
  have hD : ∀ t, (D (b t) : Space) = parallelPoint i t := fun t => by
    have : (1 : ℝ) / 9 - (Real.cos t / 3) ^ 2 - (Real.sin t / 3) ^ 2 = 0 := by
      linear_combination (-1 / 9 : ℝ) * Real.sin_sq_add_cos_sq t
    show parallelDisc i (Real.cos t / 3, Real.sin t / 3) = _
    rw [parallelDisc, this, Real.sqrt_zero, sub_zero, add_zero]
    rfl
  let γ : Path (b 0) (b 0) :=
    { toFun := fun t => b (2 * Real.pi * (t : ℝ))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := Subtype.ext (by simp [b]) }
  let x₀ : standardSurface g := ⟨parallelPoint i 0, parallelPoint_mem i 0⟩
  let δ : Path x₀ x₀ :=
    { toFun := fun t => ⟨parallelPoint i (2 * Real.pi * (t : ℝ)), parallelPoint_mem i _⟩
      continuous_toFun := by have := continuous_parallelPoint i; fun_prop
      source' := by simp [x₀]
      target' := by simp [x₀, parallelPoint] }
  let δ' : Path (tunnelInclusion g x₀) (tunnelInclusion g x₀) :=
    δ.map (tunnelInclusion g).continuous
  have h1 : firstHomologyMap (tunnelInclusion g) (loopClassInt δ) = loopClassInt δ' :=
    firstHomologyMap_loopClassInt_of_forall _ fun _ => rfl
  have h2 : firstHomologyMap D (loopClassInt γ) = loopClassInt δ' :=
    firstHomologyMap_loopClassInt_of_forall _ fun t => Subtype.ext (hD _)
  rw [Subsingleton.elim (loopClassInt γ) 0, map_zero] at h2
  exact h1.trans h2.symm

/-- **The classes which die in the cube with tunnels are the combinations of parallels.** -/
theorem ker_tunnelInclusion (g : ℕ) :
    LinearMap.ker (firstHomologyMap (tunnelInclusion g)) = surfaceComplement g := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 (range_subset_iff.2 fun i =>
    firstHomologyMap_tunnelInclusion_parallelClass i))
  have hcore : ∀ i : Fin g, winding (angleMap i) x = 0 := fun i => by
    obtain ⟨G, hG⟩ := exists_extension_angleMap i
    have e : firstHomologyMap (angleMap i) x =
        firstHomologyMap G (firstHomologyMap (tunnelInclusion g) x) :=
      hG ▸ congrArg (fun m => m.hom x) ((singularHomologyB ℤ 1).map_comp
        (TopCat.ofHom (tunnelInclusion g)) (TopCat.ofHom G))
    rw [LinearMap.mem_ker.1 hx, map_zero] at e
    show Hurewicz.circleHomologyOneEquiv _ (firstHomologyMap (angleMap i) x) = 0
    rw [e]; exact map_zero _
  rw [eq_winding_combination x]
  simp only [hcore, zero_smul, Finset.sum_const_zero, zero_sub]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
    zsmul_mem (Submodule.subset_span (mem_range_self i)) _)

end FiniteTypeFoundations

end
