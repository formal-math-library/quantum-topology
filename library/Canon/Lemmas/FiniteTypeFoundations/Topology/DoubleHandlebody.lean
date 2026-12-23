/-
A cobordism from the square to itself which is not a homology cube.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyWindings
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.Composite
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces
import Canon.Lemmas.SingularHomology.HomologyOfPoint

/-!
# A cobordism between squares with homology

The handlebody turned upside down, stacked on the handlebody, is a cobordism from the square to
itself which retracts onto the handlebody; so it is not a homology cube when the genus is
positive.

## Main results

* `FiniteTypeFoundations.exists_upsideDown`: a cobordism from `F_g` to `F₀` turned upside down.
* `FiniteTypeFoundations.exists_not_isHomologyCube`: the doubled solid torus.
-/

open Set Topology AlgebraicTopology TopManifold

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- The reflection of the vertical faces in the middle height. -/
def sideFlip (p : sideFaces) : sideFaces :=
  ⟨!₂[(p : Space) 0, (p : Space) 1, -(p : Space) 2], by simpa using p.2.1, by simpa using p.2.2⟩

/-- A homeomorphism between the models with the two ends exchanged. -/
theorem exists_modelExchange (g : ℕ) :
    ∃ τ : C(modelSurface 0 g, modelSurface g 0), Function.Bijective τ ∧
      (∀ x, τ (modelTop 0 g x) = modelBottom g 0 x) ∧
      (∀ x, τ (modelBottom 0 g x) = modelTop g 0 x) ∧
      ∀ p, τ (modelSide 0 g p) = modelSide g 0 (sideFlip p) := by
  classical
  let T : Set Space := (· + vertical) '' standardSurface 0
  let S : Set Space := sideFaces
  let B : Set Space := (· - vertical) '' standardSurface g
  let F : Space → Space := fun q =>
    if q ∈ T then q - 2 • vertical else if q ∈ B then q + 2 • vertical
      else !₂[q 0, q 1, -(q 2)]
  have hTB : ∀ q ∈ T, q ∉ B := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have := congrArg (· 2) e
    simp [vertical] at this
    obtain ⟨-, -, hx2, ⟨hx0, -⟩ | ⟨i, -⟩⟩ := hx
    · obtain ⟨-, -, -, ⟨hy0, -⟩ | ⟨i, hy'⟩⟩ := hy
      · linarith
      · simp only [coreDistSq] at hy'
        have h := (abs_le.1 (abs_le_of_sq_le_sq (show
          (√(handleCoord g i y ^ 2 + y 2 ^ 2) - 1 / 4) ^ 2 ≤ (1 / 12) ^ 2 by
            linarith [sq_nonneg (y 1)]) (by norm_num))).2
        linarith [(le_abs_self (y 2)).trans ((Real.sqrt_sq_eq_abs (y 2)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (handleCoord g i y)))))]
    · exact i.elim0
  have hFT : ∀ x ∈ standardSurface 0, F (x + vertical) = x - vertical := fun x hx => by
    simp only [F, if_pos (show x + vertical ∈ T from ⟨x, hx, rfl⟩), two_smul]
    abel
  have hFB : ∀ x ∈ standardSurface g, F (x - vertical) = x + vertical := fun x hx => by
    have h : x - vertical ∈ B := ⟨x, hx, rfl⟩
    simp only [F, if_neg (fun h' => hTB _ h' h), if_pos h, two_smul]
    abel
  have hFS : ∀ q ∈ S, F q = !₂[q 0, q 1, -(q 2)] := by
    intro q hq
    simp only [F]
    split_ifs with h1 h2
    · obtain ⟨x, ⟨-, -, -, ⟨hx0, -⟩ | ⟨i, -⟩⟩, rfl⟩ := h1
      · refine PiLp.ext fun i => ?_
        fin_cases i <;> simp [vertical, hx0] <;> norm_num
      · exact i.elim0
    · obtain ⟨x, hx, rfl⟩ := h2
      have hm : max |x 0| |x 1| = 1 := by simpa [vertical] using hq.1
      have hx0 : x 2 = 0 := by
        obtain ⟨-, -, -, ⟨h, -⟩ | ⟨i, hi⟩⟩ := hx
        · exact h
        exfalso
        simp only [coreDistSq] at hi
        have h1 := abs_le.1 (abs_le_of_sq_le_sq (show
          (√(handleCoord g i x ^ 2 + x 2 ^ 2) - 1 / 4) ^ 2 ≤ (1 / 12) ^ 2 by
            linarith [sq_nonneg (x 1)]) (by norm_num))
        have hy : |x 1| ≤ 1 / 12 := abs_le_of_sq_le_sq
          (by linarith [sq_nonneg (√(handleCoord g i x ^ 2 + x 2 ^ 2) - 1 / 4)]) (by norm_num)
        have hX : |handleCoord g i x| ≤ 1 / 3 := ((Real.sqrt_sq_eq_abs _).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (x 2))))).trans (by linarith)
        have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
        have hi1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
        have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        have h0 : |x 0| < 1 := by
          rw [abs_lt]
          unfold handleCoord at hX
          rw [abs_le] at hX
          constructor <;> nlinarith
        exact absurd hm (max_lt h0 (lt_of_le_of_lt hy (by norm_num))).ne
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [vertical, hx0] <;> norm_num
    · rfl
  have hST : IsClosed T := ((isCompact_iff_compactSpace.2
    (compactSpace_standardSurface 0)).image (by fun_prop)).isClosed
  have hSB : IsClosed B := ((isCompact_iff_compactSpace.2
    (compactSpace_standardSurface g)).image (by fun_prop)).isClosed
  have hSS : IsClosed S := (isClosed_eq
      ((PiLp.continuous_apply 2 _ 0).abs.max (PiLp.continuous_apply 2 _ 1).abs)
      continuous_const).and (isClosed_le (PiLp.continuous_apply 2 _ 2).abs continuous_const)
  have hc : ContinuousOn F (T ∪ S ∪ B) := by
    have hrefl : Continuous fun q : Space => (!₂[q 0, q 1, -(q 2)] : Space) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
      fin_cases l <;> fun_prop
    refine ((ContinuousOn.union_of_isClosed (ContinuousOn.congr
      (f := fun q => q - 2 • vertical) (by fun_prop) ?_) (hrefl.continuousOn.congr hFS) hST
      hSS).union_of_isClosed (ContinuousOn.congr (f := fun q => q + 2 • vertical) (by fun_prop) ?_)
      (hST.union hSS) hSB)
    · intro q hq
      simp only [F, if_pos hq]
    · intro q hq
      simp only [F, if_neg (fun h' => hTB _ h' hq), if_pos hq]
  have hF : ∀ q : modelSurface 0 g, F q ∈ modelSurface g 0 := by
    rintro ⟨q, (⟨x, hx, rfl⟩ | hq) | ⟨x, hx, rfl⟩⟩
    · exact hFT x hx ▸ Or.inr ⟨x, hx, rfl⟩
    · exact hFS q hq ▸ Or.inl (Or.inr (sideFlip ⟨q, hq⟩).2)
    · exact hFB x hx ▸ Or.inl (Or.inl ⟨x, hx, rfl⟩)
  refine ⟨⟨fun q => ⟨F q, hF q⟩, (hc.comp_continuous continuous_subtype_val fun q => q.2).subtype_mk
    _⟩, ⟨?_, ?_⟩, fun x => Subtype.ext (hFT x x.2), fun x => Subtype.ext (hFB x x.2),
    fun p => Subtype.ext (hFS p p.2)⟩
  · intro q q' e
    have e' : F q = F q' := congrArg Subtype.val e
    let G : Space → Space := fun r =>
      if r ∈ (· - vertical) '' standardSurface 0 then r + 2 • vertical
      else if r ∈ (· + vertical) '' standardSurface g then r - 2 • vertical
      else !₂[r 0, r 1, -(r 2)]
    suffices hG : ∀ r : modelSurface 0 g, G (F r) = r from
      Subtype.ext ((hG q).symm.trans ((congrArg G e').trans (hG q')))
    rintro ⟨r, (⟨x, hx, rfl⟩ | hr) | ⟨x, hx, rfl⟩⟩
    · simp only [hFT x hx, G, if_pos (show x - vertical ∈ (· - vertical) '' standardSurface 0 from
        ⟨x, hx, rfl⟩), two_smul]
      abel
    · simp only [hFS r hr, G]
      split_ifs with h1 h2
      · obtain ⟨x, ⟨-, -, -, ⟨hx0, -⟩ | ⟨i, -⟩⟩, e⟩ := h1
        · have e2 := congrArg (· 2) e
          simp [vertical, hx0] at e2
          refine PiLp.ext fun l => ?_
          fin_cases l <;> simp [vertical] <;> linarith
        · exact i.elim0
      · obtain ⟨x, hx, e⟩ := h2
        have e2 := congrArg (· 2) e
        simp [vertical] at e2
        have hx2 : 0 ≤ x 2 := hx.2.2.1
        have hr2 := abs_le.1 hr.2
        refine PiLp.ext fun l => ?_
        fin_cases l <;> simp [vertical] <;> linarith
      · refine PiLp.ext fun l => ?_
        fin_cases l <;> simp
    · have hx' : x + vertical ∉ (· - vertical) '' standardSurface 0 := by
        rintro ⟨y, ⟨-, -, -, ⟨hy0, -⟩ | ⟨i, -⟩⟩, e⟩
        · have e2 := congrArg (· 2) e
          simp [vertical, hy0] at e2
          linarith [hx.2.2.1]
        · exact i.elim0
      simp only [hFB x hx, G, if_neg hx', if_pos (show x + vertical ∈
        (· + vertical) '' standardSurface g from ⟨x, hx, rfl⟩), two_smul]
      abel
  · rintro ⟨r, (⟨x, hx, rfl⟩ | hr) | ⟨x, hx, rfl⟩⟩
    · exact ⟨modelBottom 0 g ⟨x, hx⟩, Subtype.ext (hFB x hx)⟩
    · refine ⟨modelSide 0 g (sideFlip ⟨r, hr⟩), Subtype.ext ((hFS _ (sideFlip ⟨r, hr⟩).2).trans ?_)⟩
      refine PiLp.ext fun l => ?_
      fin_cases l <;> simp [sideFlip]
    · exact ⟨modelTop 0 g ⟨x, hx⟩, Subtype.ext (hFT x hx)⟩

/-- **A cobordism from `F_g` to `F₀` can be turned upside down.** -/
theorem exists_upsideDown (M : Cobordism g 0) :
    ∃ (N : Cobordism 0 g) (e : N.carrier ≃ₜ M.carrier),
      (∀ x, e (N.top x) = M.bottom x) ∧ ∀ x, e (N.bottom x) = M.top x := by
  obtain ⟨τ, hτ, htop, hbot, -⟩ := exists_modelExchange g
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have hemb : IsEmbedding (M.param.comp τ) :=
    M.isEmbedding_param.comp (τ.continuous.isClosedEmbedding hτ.1).isEmbedding
  have hrange : range (M.param.comp τ) = manifoldBoundary 3 M.carrier := by
    rw [← M.range_param]
    exact (hτ.2.range_comp M.param)
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation M.isTopologicalManifold hemb hrange
    ⟨M.orientation⟩
  refine ⟨⟨M.carrier, M.isTopologicalManifold, M.compactSpace, M.connectedSpace, o,
    M.param.comp τ, hemb, hrange, ho⟩, Homeomorph.refl _, fun x => ?_, fun x => ?_⟩
  · exact congrArg M.param (htop x)
  · exact congrArg M.param (hbot x)

/-- **A cobordism from the square to itself which is not a homology cube.** -/
theorem exists_not_isHomologyCube : ∃ B : Cobordism 0 0, ¬ B.IsHomologyCube := by
  classical
  obtain ⟨M, ⟨e⟩⟩ := exists_capCobordism 1
  obtain ⟨N, eN, htop, hbot⟩ := exists_upsideDown M
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N M
  refine ⟨P, fun hcube => ?_⟩
  obtain ⟨i, j, hi, hj, hcov, hmeet, -⟩ := hP
  have := N.compactSpace
  have := M.compactSpace
  have : T2Space P.carrier := P.isTopologicalManifold.t2Space
  have key : ∀ a b, i a = j b → eN a = b := fun a b h => by
    obtain ⟨x, rfl, rfl⟩ := (hmeet a b).1 h
    exact hbot x
  let r : P.carrier → M.carrier := fun p =>
    if h : p ∈ range i then eN h.choose else
      ((eq_univ_iff_forall.1 hcov p).resolve_left h).choose
  have hri : ∀ a, r (i a) = eN a := fun a => by
    have h : i a ∈ range i := mem_range_self a
    simp only [r, dif_pos h, hi.injective h.choose_spec]
  have hrj : ∀ b, r (j b) = b := fun b => by
    by_cases h : j b ∈ range i
    · simp only [r, dif_pos h]
      exact key _ _ h.choose_spec
    · simp only [r, dif_neg h]
      exact hj.injective ((eq_univ_iff_forall.1 hcov (j b)).resolve_left h).choose_spec
  have hrc : Continuous r := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (i.continuous.isClosedEmbedding hi.injective).isClosed_range
      (j.continuous.isClosedEmbedding hj.injective).isClosed_range
    · rw [continuousOn_iff_continuous_domRestrict, show (range i).domRestrict r =
        eN ∘ hi.toHomeomorph.symm from funext fun p => ?_]
      · exact eN.continuous.comp hi.toHomeomorph.symm.continuous
      · obtain ⟨a, rfl⟩ := hi.toHomeomorph.surjective p
        rw [Function.comp_apply, Homeomorph.symm_apply_apply]
        exact hri a
    · rw [continuousOn_iff_continuous_domRestrict, show (range j).domRestrict r =
        hj.toHomeomorph.symm from funext fun p => ?_]
      · exact hj.toHomeomorph.symm.continuous
      · obtain ⟨b, rfl⟩ := hj.toHomeomorph.surjective p
        rw [Homeomorph.symm_apply_apply]
        exact hrj b
  have hsub : Subsingleton (singularHomology ℤ 1 P.carrier) :=
    have : Subsingleton (singularHomology ℤ 1 Unit) :=
      subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
        one_ne_zero Unit
    (hcube 1).some.toEquiv.subsingleton
  obtain ⟨x, hx⟩ : ∃ x : firstHomology M.carrier, x ≠ 0 := by
    let e' : C(standardHandlebody 1, M.carrier) := ⟨e.symm, e.symm.continuous⟩
    refine ⟨firstHomologyMap e' (firstHomologyMap (handlebodyInclusion 1)
      (parallelClass (0 : Fin 1))), fun h => ?_⟩
    let e'' : C(M.carrier, standardHandlebody 1) := ⟨e, e.continuous⟩
    have h' := congrArg (firstHomologyMap e'') h
    rw [map_zero, firstHomologyMap_leftInverse (u := e') (v := e'') e.apply_symm_apply] at h'
    have h0 := Windings.winding_alongMap_eq_zero (0 : Fin 1) (x := parallelClass 0) h'
    simp [Windings.along_parallelClass] at h0
  refine hx ?_
  have : Subsingleton (firstHomology P.carrier) := hsub
  let r' : C(P.carrier, M.carrier) := ⟨r, hrc⟩
  rw [← firstHomologyMap_leftInverse (u := j) (v := r') hrj x,
    Subsingleton.elim (firstHomologyMap j x) 0, map_zero]

end FiniteTypeFoundations
