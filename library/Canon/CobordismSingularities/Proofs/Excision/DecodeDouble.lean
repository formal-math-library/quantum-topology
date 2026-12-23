import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Canon.CobordismSingularities.Proofs.Excision.Slices
import Canon.CobordismSingularities.Reduction.Proofs.StratumMove

/-!
# The doubles in a smooth family of stand-ins

If the positions of a smooth family of dimension `n` start with stand-ins and the family is
invariant under the motions of the stand-ins of codimension `j`, then its points over the standard
point of the `j`-sphere are, read in the coordinates of the double, a smooth family of dimension
`n - j` with the same intervals, whose vertical vectors are those that lift to vertical vectors.

## Main results

* `CobordismSingularities.Excision.exists_pBordSimplex_double`: the double as a smooth family.
-/

open Set Filter HigherBord
open CobordismSingularities.Reduction (pad extendZero_pad affineMove movePoint moveVec
  moveVec_affineMove exists_pBordSimplex_affine exists_pBordSimplex_pad)
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Excision

section Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- A linear map that vanishes at a point and is onto on the tangent vectors killed by `p` cuts a
set on which `p` is submersive in one on which it still is, with the kernel as tangent space. -/
theorem isSubmersiveOnAt_inter_kerMap {g D D' : ℕ} {M : Set E} {p : E →ₗ[ℝ] G}
    {T : Submodule ℝ G} {x : E} (L : E →L[ℝ] (Fin g → ℝ)) (hLx : L x = 0)
    (hu : ∀ w, ∃ u ∈ tangentSpace M x, p u = 0 ∧ L u = w) (h : IsSubmersiveOnAt D M p T x)
    (hD : D' + g = D) :
    IsSubmersiveOnAt D' (M ∩ {e | L e = 0}) p T x ∧
      tangentSpace (M ∩ {e | L e = 0}) x =
        tangentSpace M x ⊓ LinearMap.ker L.toLinearMap := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := id hF
  rw [tangentSpace_eq_ker hF hxM] at hu
  let app : ((Fin g → ℝ) × (Fin c → ℝ)) →L[ℝ] (Fin (g + c) → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Fin.append v.1 v.2
      map_add' := fun v v' ↦ funext (Fin.addCases (fun i ↦ by simp) fun i ↦ by simp)
      map_smul' := fun b v ↦ funext (Fin.addCases (fun i ↦ by simp) fun i ↦ by simp) }
  have happ : ∀ v, app v = 0 ↔ v.1 = 0 ∧ v.2 = 0 := fun v ↦ by
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    · simpa [app] using congrFun h (Fin.castAdd c i)
    · simpa [app] using congrFun h (Fin.natAdd g i)
    · rw [show v = 0 from Prod.ext h₁ h₂, map_zero]
  let A : E → Fin (g + c) → ℝ := fun e ↦ app (L e, F e)
  have hd : HasFDerivAt A (app.comp (L.prod (fderiv ℝ F x))) x :=
    app.hasFDerivAt.comp x (L.hasFDerivAt.prodMk (hFs.differentiable (by simp) x).hasFDerivAt)
  have hker : ∀ e, fderiv ℝ A x e = 0 ↔ L e = 0 ∧ fderiv ℝ F x e = 0 := fun e ↦ by
    rw [hd.fderiv]
    exact happ _
  have hAeq : IsLocalEquation (M ∩ {e | L e = 0}) x A := by
    refine ⟨app.contDiff.comp (L.contDiff.prodMk hFs), fun y ↦ ?_, U, hU, hxU, ?_⟩
    · obtain ⟨e, he⟩ := hsurj fun i ↦ y (Fin.natAdd g i)
      obtain ⟨u, hu0, -, hLu⟩ := hu ((fun i ↦ y (Fin.castAdd c i)) - L e)
      have hFu : fderiv ℝ F x u = 0 := hu0
      refine ⟨e + u, ?_⟩
      rw [hd.fderiv]
      refine funext (Fin.addCases (fun i ↦ ?_) fun i ↦ ?_)
      · simp [app, hLu]
      · simp [app, hFu, he]
    · ext e
      have he := Set.ext_iff.1 hMU e
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq, A, happ] at he ⊢
      tauto
  have hx' : x ∈ M ∩ {e | L e = 0} := ⟨hxM, hLx⟩
  refine ⟨⟨hx', g + c, A, by omega, hAeq, fun e he ↦ hmaps e ((hker e).1 he).2,
    fun w hw ↦ ?_⟩, ?_⟩
  · obtain ⟨e, he, hpe⟩ := hT w hw
    obtain ⟨u, hu0, hpu, hLu⟩ := hu (L e)
    have hFu : fderiv ℝ F x u = 0 := hu0
    exact ⟨e - u, (hker _).2 ⟨by simp [hLu], by simp [he, hFu]⟩, by simp [hpu, hpe]⟩
  · rw [tangentSpace_eq_ker hAeq hx', tangentSpace_eq_ker hF hxM]
    ext e
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_inf, hker]
    exact and_comm

/-- A linear map that is constant on a submanifold kills its tangent vectors. -/
theorem map_eq_zero_of_mem_tangentSpace {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : ℕ} {M : Set E} {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x v : E}
    (h : IsSubmersiveOnAt D M p T x) (L : E →L[ℝ] H) (hL : ∀ e ∈ M, L e = L x)
    (hv : v ∈ tangentSpace M x) : L v = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hxM, c, F, -, hF, -⟩ := h
  rw [tangentSpace_eq_ker hF hxM] at hv
  obtain ⟨γ, hγ, -, hγM⟩ := hF.exists_curve hxM (by simpa using hv)
  exact (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).unique
    ((hasDerivAt_const (0 : ℝ) (L x)).congr_of_eventuallyEq
      (hγM.mono fun t ht ↦ hL _ ht))

end Section

variable {n j r l : ℕ} {K : Fin n → ℕ}

/-- A position which starts with the standard point of the sphere is that point placed over its
coordinates of the double. -/
theorem placeCoord_coordPart {y : ℕ → ℝ} (hy : ∀ q < n + 2, y q = placeCoord n j 0 q) :
    placeCoord n j (coordPart n y) = y := by
  funext q
  by_cases hq : q < n + 2
  · rw [hy q hq]
    simp [placeCoord, hq]
  · simp [placeCoord, coordPart, hq, Nat.add_sub_cancel' (not_lt.1 hq)]

/-- The coordinates of the double of a lifted vector. -/
theorem coordPart_liftVector (e : Canon.Bordism.Ambient n) :
    coordPart n (liftVector e).1 = e.1 := by
  funext q
  simp [coordPart, liftVector]

/-- The double of a smooth family of stand-ins with room for them. -/
theorem exists_pBordSimplex_double_of_room {N : ℕ} (σ : PBordSimplex N n n K l) (hN : n + 2 ≤ N)
    (hj : j ≤ n)
    (htag : ∀ q ∈ Total.toInf '' σ.M, ∃ i, IsStandIn n i q.1)
    (hinv : ∀ q ∈ Total.toInf '' σ.M, IsStandIn n j q.1 → ∀ z, IsStandIn n j z →
      coordPart n z = coordPart n q.1 → (z, q.2) ∈ Total.toInf '' σ.M) :
    ∃ (N' : ℕ) (τ : PBordSimplex N' (n - j) n K l), τ.I = σ.I ∧
      Total.toInf '' τ.M = {q | (placeCoord n j q.1, q.2) ∈ Total.toInf '' σ.M} ∧
      ∀ x ∈ τ.M, ∀ y ∈ σ.M, y.toInf = (placeCoord n j x.toInf.1, x.toInf.2) →
        ∀ e : Canon.Bordism.Ambient n,
          (∃ u ∈ verticalSpace τ.M x, (extendZero N' u.1, u.2) = e) ↔
            ∃ v ∈ verticalSpace σ.M y, (extendZero N v.1, v.2) = liftVector e := by
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le hN
  let A := Total.toAmbient '' σ.M
  let C : Set (Total N n l) := {y | ∀ q : Fin N, (q : ℕ) < n + 2 → y.1 q = placeCoord n j 0 q}
  have hC : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply q).comp continuous_fst) continuous_const
  let L : HigherBord.Ambient N n l →L[ℝ] (Fin j → ℝ) := ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨i + 2, by omega⟩).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) _)
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let W : Set (HigherBord.Ambient N n l) := {e | |e.1 i₀ - j| < 1 / 2 ∧ 0 < e.1 i₁}
  have hW : IsOpen W := by
    refine IsOpen.inter (s := {e : HigherBord.Ambient N n l | |e.1 i₀ - (j : ℝ)| < 1 / 2})
      (t := {e | 0 < e.1 i₁}) ?_ ?_
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt continuous_const (by fun_prop)
  have hext : ∀ (y : Total N n l) (q : Fin N), y.toInf.1 q = y.1 q := fun y q ↦ dif_pos q.2
  have hCinf : ∀ y ∈ C, ∀ q < n + 2, y.toInf.1 q = placeCoord n j 0 q := fun y hy q hq ↦
    (hext y ⟨q, by omega⟩).trans (hy ⟨q, by omega⟩ hq)
  have hCst : ∀ y ∈ C, IsStandIn n j y.toInf.1 := fun y hy ↦
    (placeCoord_coordPart (hCinf y hy)) ▸ isStandIn_placeCoord hj _
  have hCW : ∀ y ∈ C, L y.toAmbient = 0 ∧ y.toAmbient ∈ W := fun y hy ↦ by
    refine ⟨funext fun i ↦ ?_, ?_, ?_⟩
    · refine (hy ⟨i + 2, by omega⟩ (show (i : ℕ) + 2 < n + 2 by omega)).trans ?_
      simp [placeCoord, show (i : ℕ) + 2 < n + 2 by omega]
    · show |y.1 i₀ - j| < 1 / 2
      rw [hy i₀ (by simp [i₀])]
      simp [placeCoord, i₀]
    · show 0 < y.1 i₁
      rw [hy i₁ (by simp [i₁])]
      simp [placeCoord, i₁]
  have hWC : ∀ y ∈ σ.M, L y.toAmbient = 0 → y.toAmbient ∈ W → y ∈ C := by
    intro y hy hL hyW
    obtain ⟨h0, h1⟩ : |y.1 i₀ - j| < 1 / 2 ∧ 0 < y.1 i₁ := hyW
    obtain ⟨i, hi⟩ := htag _ ⟨y, hy, rfl⟩
    have ht : y.toInf.1 0 = y.1 i₀ := hext y i₀
    obtain rfl : i = j := by
      rw [← ht, hi.tag, abs_lt] at h0
      have h₁ : (i : ℝ) < j + 1 := by linarith
      have h₂ : (j : ℝ) < i + 1 := by linarith
      norm_cast at h₁ h₂
      omega
    have hz : ∀ q < i, y.toInf.1 (q + 2) = 0 := fun q hq ↦
      (hext y ⟨q + 2, by omega⟩).trans (congrFun hL ⟨q, hq⟩)
    have hone : y.toInf.1 1 = 1 := by
      have hsum := hi.sphere
      rw [Finset.sum_range_succ',
        Finset.sum_eq_zero (fun q hq ↦ by simp [hz q (Finset.mem_range.1 hq)]), zero_add,
        zero_add] at hsum
      exact (sq_eq_sq₀ ((hext y i₁).symm ▸ h1.le) zero_le_one).1 (by rw [hsum, one_pow])
    intro q hq
    rw [← hext]
    simp only [placeCoord, if_pos hq]
    split_ifs with h0' h1'
    · rw [h0', hi.tag]
    · rw [h1', hone]
    · rcases lt_or_ge (i + 1) (q : ℕ) with h | h
      · exact hi.rest q h hq
      · rw [show (q : ℕ) = (q : ℕ) - 2 + 2 by omega]
        exact hz _ (by omega)
  have himg : (A ∩ {e | L e = 0}) ∩ W = Total.toAmbient '' (σ.M ∩ C) ∩ W := by
    ext e
    constructor
    · rintro ⟨⟨⟨y, hy, rfl⟩, hL⟩, hyW⟩
      exact ⟨⟨y, ⟨hy, hWC y hy hL hyW⟩, rfl⟩, hyW⟩
    · rintro ⟨⟨y, ⟨hy, hyC⟩, rfl⟩, hyW⟩
      exact ⟨⟨⟨y, hy, rfl⟩, (hCW y hyC).1⟩, hyW⟩
  -- turning the sphere gives the vectors of its other coordinates
  have hturn : ∀ y ∈ σ.M ∩ C, ∀ w : Fin j → ℝ, ∃ u ∈ tangentSpace A y.toAmbient,
      u.2 = 0 ∧ L u = w := by
    rintro y ⟨hy, hyC⟩ w
    let δ : Fin N → HigherBord.Ambient N n l := fun q ↦ (Pi.single q 1, 0)
    have hδ : ∀ i : Fin j, δ ⟨i + 2, by omega⟩ ∈ tangentSpace A y.toAmbient := fun i ↦ by
      let i₂ : Fin N := ⟨i + 2, by omega⟩
      refine mem_tangentSpace_of_hasDerivAt
        (γ := fun θ ↦ y.toAmbient + (Real.cos θ - 1) • δ i₁ + Real.sin θ • δ i₂) ?_ (by simp)
        (Eventually.of_forall fun θ ↦ ?_)
      · have h₁ := (((Real.hasDerivAt_cos 0).sub_const 1).smul_const (δ i₁)).const_add y.toAmbient
        simpa using h₁.fun_add ((Real.hasDerivAt_sin 0).smul_const (δ i₂))
      · let v : Fin N → ℝ := Function.update (Function.update y.1 i₁ (Real.cos θ)) i₂ (Real.sin θ)
        let y' : Total N n l := (v, y.2)
        have h12 : i₁ ≠ i₂ := fun h ↦ by simp [i₁, i₂, Fin.ext_iff] at h
        have hv : ∀ q : ℕ, y'.toInf.1 q =
            if q = (i : ℕ) + 2 then Real.sin θ else if q = 1 then Real.cos θ else y.toInf.1 q := by
          intro q
          by_cases hq : q < N
          · show extendZero N v q = _
            rw [extendZero, dif_pos hq]
            simp only [v, Function.update_apply, i₁, i₂, Fin.ext_iff, Total.toInf, extendZero,
              dif_pos hq]
          · simp [y', Total.toInf, extendZero, hq, show q ≠ (i : ℕ) + 2 by omega,
              show q ≠ 1 by omega]
        have hst : IsStandIn n j y'.toInf.1 := by
          refine ⟨?_, ?_, fun q hq hq' ↦ ?_⟩
          · rw [hv, if_neg (by omega), if_neg (by omega)]
            exact (hCst y hyC).tag
          · rw [Finset.sum_range_succ', Finset.sum_eq_single (i : ℕ)
              (fun q hq hqi ↦ ?_) fun hi ↦ absurd (Finset.mem_range.2 i.2) hi]
            · simp [hv]
            · have := Finset.mem_range.1 hq
              rw [hv, if_neg (by omega), if_neg (by omega), hCinf y hyC _ (by omega)]
              simp [placeCoord, show q + 1 + 1 < n + 2 by omega]
          · rw [hv, if_neg (by omega), if_neg (by omega)]
            exact (hCst y hyC).rest q hq hq'
        have hcp : coordPart n y'.toInf.1 = coordPart n y.toInf.1 := funext fun q ↦ by
          show y'.toInf.1 (n + 2 + q) = _
          rw [hv, if_neg (by omega), if_neg (by omega)]
          rfl
        obtain ⟨y'', hy'', he⟩ := hinv _ ⟨y, hy, rfl⟩ (hCst y hyC) _ hst hcp
        obtain rfl : y'' = y' := Total.toInf_injective he
        refine ⟨y', hy'', Prod.ext (funext fun q ↦ ?_) (by simp [y', δ, Total.toAmbient])⟩
        have h0' := hyC i₁ (by simp [i₁])
        have h2' := hyC i₂ (show (i : ℕ) + 2 < n + 2 by omega)
        simp only [placeCoord, i₁, i₂, show (1 : ℕ) < n + 2 by omega,
          show (i : ℕ) + 2 < n + 2 by omega] at h0' h2'
        simp only [y', v, δ, Total.toAmbient, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, Pi.single_apply, smul_eq_mul, Function.update_apply]
        rcases eq_or_ne q i₂ with rfl | h2
        · simp [h12.symm, i₂] at h2' ⊢
          simp [h2']
        rcases eq_or_ne q i₁ with rfl | h1
        · simp [i₁] at h0' ⊢
          simp [h0', Fin.ext_iff, i₂]
        · simp [h1, h2]
    refine ⟨∑ i, w i • δ ⟨i + 2, by omega⟩,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hδ i), ?_, funext fun i ↦ ?_⟩
    · simp [δ, Prod.snd_sum]
    · simp [L, δ, Finset.sum_apply, Pi.single_apply, Fin.val_inj]
  have hcut : ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (p : HigherBord.Ambient N n l →ₗ[ℝ] G)
      (T : Submodule ℝ G), (∀ u, u.2 = 0 → p u = 0) → ∀ y ∈ σ.M ∩ C,
      IsSubmersiveOnAt (n + l) A p T y.toAmbient →
      IsSubmersiveOnAt (n - j + l) (Total.toAmbient '' (σ.M ∩ C)) p T y.toAmbient ∧
        tangentSpace (Total.toAmbient '' (σ.M ∩ C)) y.toAmbient =
          tangentSpace A y.toAmbient ⊓ LinearMap.ker L.toLinearMap := by
    intro G _ _ p T hp y hy h
    obtain ⟨hyL, hyW⟩ := hCW y hy.2
    obtain ⟨hs, ht⟩ := isSubmersiveOnAt_inter_kerMap L hyL
      (fun w ↦ (hturn y hy w).imp fun u hu ↦ ⟨hu.1, hp u hu.2.1, hu.2.2⟩) h
      (show n - j + l + j = n + l by omega)
    refine ⟨hs.congr_inter hW hyW himg, ?_⟩
    rw [← tangentSpace_inter_of_isOpen hW hyW, ← himg, tangentSpace_inter_of_isOpen hW hyW, ht]
  let τ₀ : PBordSimplex N (n - j) n K l :=
    { I := σ.I
      M := σ.M ∩ C
      subset_box := fun x hx ↦ σ.subset_box x hx.1
      isBounded := σ.isBounded.subset (image_mono inter_subset_left)
      isClosed := fun x hx hb ↦ ⟨σ.isClosed x (closure_mono inter_subset_left hx) hb,
        hC.closure_subset_iff.2 inter_subset_right hx⟩
      proper := fun K' hK hKc ↦ by
        rw [inter_right_comm]
        exact (σ.proper K' hK hKc).inter_right hC
      submersion := fun x hx ↦ (hcut _ _ (fun u hu ↦ by simp [simplexProj, hu]) x hx
        (σ.submersion x hx.1)).1
      cut_submersive := fun i i' x hx h₁ h₂ ↦ (hcut _ _
        (fun u hu ↦ by ext <;> simp [cutProj, hu]) x hx (σ.cut_submersive i i' x hx.1 h₁ h₂)).1 }
  have hV : ∀ y ∈ σ.M ∩ C, ∀ v, v ∈ verticalSpace τ₀.M y ↔
      v ∈ verticalSpace σ.M y ∧ L (v.1, v.2, 0) = 0 := fun y hy v ↦ by
    rw [verticalSpace, Submodule.mem_comap,
      (hcut _ _ (fun u hu ↦ by simp [simplexProj, hu]) y hy (σ.submersion y hy.1)).2,
        Submodule.mem_inf]
    rfl
  have hV0 : ∀ y ∈ σ.M ∩ C, ∀ v ∈ verticalSpace τ₀.M y, ∀ q : Fin N, (q : ℕ) < n + 2 →
      v.1 q = 0 := fun y hy v hv q hq ↦
    map_eq_zero_of_mem_tangentSpace (τ₀.submersion y hy)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) q).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) _))
      (by rintro _ ⟨z, hz, rfl⟩; exact (hz.2 q hq).trans (hy.2 q hq).symm) hv
  -- the coordinates of the double come first
  let P : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.pi fun q ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
      (if h : (q : ℕ) < R then ⟨n + 2 + q, by omega⟩ else ⟨q - R, by omega⟩)
  let std : Fin N → ℝ := fun q ↦ if (q : ℕ) < n + 2 then placeCoord n j 0 q else 0
  have hP : Function.Injective P := fun v w h ↦ funext fun q ↦ by
    by_cases hq : (q : ℕ) < n + 2
    · simpa [P, show ¬ (q : ℕ) + R < R by omega, hq] using
        congrFun h ⟨q + R, by omega⟩
    · have := congrFun h ⟨q - (n + 2), by omega⟩
      simpa [P, show (q : ℕ) - (n + 2) < R by omega,
        Nat.add_sub_cancel' (not_lt.1 hq)] using this
  have hPc : ∀ v : Fin N → ℝ, (∀ q : Fin N, (q : ℕ) < n + 2 → v q = 0) →
      extendZero N (P v) = coordPart n (extendZero N v) := fun v hv ↦ funext fun p ↦ by
    by_cases hp : p < R
    · simp [extendZero, coordPart, P, hp, show p < N by omega, show n + 2 + p < N by omega]
    · by_cases hpN : p < N
      · simp [extendZero, coordPart, P, hp, hpN, show ¬ n + 2 + p < N by omega,
          hv ⟨p - R, by omega⟩ (show p - R < n + 2 by omega)]
      · simp [extendZero, coordPart, hpN, show ¬ n + 2 + p < N by omega]
  have hpt : ∀ y ∈ σ.M ∩ C, extendZero N (P y.1 + -P std) = coordPart n y.toInf.1 := fun y hy ↦ by
    rw [← sub_eq_add_neg, ← map_sub, hPc _ fun q hq ↦ by simp [std, hq, hy.2 q hq]]
    funext p
    by_cases hp : n + 2 + p < N
    · simp [coordPart, Total.toInf, extendZero, hp, std]
    · simp [coordPart, Total.toInf, extendZero, hp]
  have hbd : Bornology.IsBounded
      ((fun x : Total N n l ↦ P x.1 + -P std) '' τ₀.M) := by
    refine ((P.lipschitz.isBounded_image τ₀.isBounded).add
      (Bornology.isBounded_singleton (x := -P std))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Set.add_mem_add ⟨_, ⟨x, hx, rfl⟩, rfl⟩ rfl
  obtain ⟨τ, g, -, -, hI, hM, hτV⟩ := exists_pBordSimplex_affine τ₀
    (A := fun _ ↦ P) (b := fun _ ↦ -P std) contDiff_const (fun _ ↦ hP) contDiff_const hbd
  let f : Total N n l → Total (N + N) n l := movePoint (affineMove (fun _ ↦ P) fun _ ↦ -P std)
  have hf : ∀ y ∈ σ.M ∩ C, (f y).toInf = (coordPart n y.toInf.1, y.toInf.2) := fun y hy ↦
    Prod.ext ((extendZero_pad (Nat.le_add_left N N) _).trans (hpt y hy)) rfl
  have hback : ∀ y ∈ C, (placeCoord n j (coordPart n y.toInf.1), y.toInf.2) = y.toInf :=
    fun y hy ↦ Prod.ext (placeCoord_coordPart (hCinf y hy)) rfl
  refine ⟨N + N, τ, hI, ?_, ?_⟩
  · rw [hM]
    ext q
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy.1, ?_⟩
      rw [hf y hy]
      exact (hback y hy.2).symm
    · rintro ⟨y, hy, hyq⟩
      have hyC : y ∈ C := fun p hp ↦ by
        rw [← hext, hyq]
        simp [placeCoord, hp]
      exact ⟨_, ⟨y, ⟨hy, hyC⟩, rfl⟩, (hf y ⟨hy, hyC⟩).trans
        (Prod.ext (by rw [hyq, coordPart_placeCoord]) (by rw [hyq]))⟩
  · intro x hx y hy hxy e
    rw [hM] at hx
    obtain ⟨y₀, hy₀, rfl⟩ := hx
    rw [hf y₀ hy₀, hback y₀ hy₀.2] at hxy
    obtain rfl := Total.toInf_injective hxy
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := (Set.ext_iff.1 (hτV y hy₀) u).1 hu
      refine ⟨v, ((hV y hy₀ v).1 hv).1, Prod.ext (funext fun q ↦ ?_) ?_⟩
      · rw [moveVec_affineMove contDiff_const contDiff_const]
        show extendZero N v.1 q =
          if q < n + 2 then 0 else extendZero (N + N) (pad N (N + N) (P v.1)) (q - (n + 2))
        rw [extendZero_pad (Nat.le_add_left N N), hPc _ (hV0 y hy₀ v hv)]
        split_ifs with hq
        · exact (dif_pos (show q < N by omega)).trans (hV0 y hy₀ v hv _ hq)
        · simp [coordPart, Nat.add_sub_cancel' (not_lt.1 hq)]
      · rfl
    · rintro ⟨v, hv, hve⟩
      have hz : ∀ q : Fin N, (q : ℕ) < n + 2 → v.1 q = 0 := fun q hq ↦ by
        have h' : extendZero N v.1 q = 0 := by
          rw [show extendZero N v.1 = _ from congrArg Prod.fst hve]
          exact if_pos hq
        simpa [extendZero] using h'
      refine ⟨_, (Set.ext_iff.1 (hτV y hy₀) _).2 ⟨v, (hV y hy₀ v).2
        ⟨hv, funext fun i ↦ hz _ (show (i : ℕ) + 2 < n + 2 by omega)⟩, rfl⟩, ?_⟩
      rw [moveVec_affineMove contDiff_const contDiff_const]
      refine Prod.ext ?_ (congrArg Prod.snd hve :)
      show extendZero (N + N) (pad N (N + N) (P v.1)) = e.1
      rw [extendZero_pad (Nat.le_add_left N N), hPc _ hz,
        show extendZero N v.1 = _ from congrArg Prod.fst hve, coordPart_liftVector]

/-- **The double in a smooth family.**  The points of a smooth family of stand-ins over the
standard point of the `j`-sphere form, in the coordinates of the double, a smooth family of
dimension `n - j` with the same intervals; a vector is vertical for it exactly when its lift is
vertical for the family. -/
theorem exists_pBordSimplex_double (σ : PBordSimplex r n n K l) (hj : j ≤ n)
    (htag : ∀ q ∈ Total.toInf '' σ.M, ∃ i, IsStandIn n i q.1)
    (hinv : ∀ q ∈ Total.toInf '' σ.M, IsStandIn n j q.1 → ∀ z, IsStandIn n j z →
      coordPart n z = coordPart n q.1 → (z, q.2) ∈ Total.toInf '' σ.M) :
    ∃ (N : ℕ) (τ : PBordSimplex N (n - j) n K l), τ.I = σ.I ∧
      Total.toInf '' τ.M = {q | (placeCoord n j q.1, q.2) ∈ Total.toInf '' σ.M} ∧
      ∀ x ∈ τ.M, ∀ y ∈ σ.M, y.toInf = (placeCoord n j x.toInf.1, x.toInf.2) →
        ∀ e : Canon.Bordism.Ambient n,
          (∃ u ∈ verticalSpace τ.M x, (extendZero N u.1, u.2) = e) ↔
            ∃ v ∈ verticalSpace σ.M y, (extendZero r v.1, v.2) = liftVector e := by
  have hr : r ≤ n + 2 + r := Nat.le_add_left r (n + 2)
  obtain ⟨σ', hI', hM', hV'⟩ := exists_pBordSimplex_pad σ hr
  have hinf : Total.toInf '' σ'.M = Total.toInf '' σ.M := by
    rw [hM', image_image]
    exact image_congr fun x _ ↦ Prod.ext (extendZero_pad hr x.1) rfl
  obtain ⟨N, τ, hI, hM, hV⟩ := exists_pBordSimplex_double_of_room σ'
    (Nat.le_add_right (n + 2) r) hj (hinf ▸ htag)
    (hinf ▸ hinv)
  refine ⟨N, τ, hI.trans hI', hinf ▸ hM, fun x hx y hy hxy e ↦ ?_⟩
  have hy' : ((pad r (n + 2 + r) y.1, y.2) : Total (n + 2 + r) n l) ∈ σ'.M :=
    hM' ▸ ⟨y, hy, rfl⟩
  have hpad : Total.toInf ((pad r (n + 2 + r) y.1, y.2) : Total (n + 2 + r) n l) = y.toInf :=
    Prod.ext (extendZero_pad hr y.1) rfl
  rw [hV x hx _ hy' (hpad.trans hxy) e]
  constructor
  · rintro ⟨w, hw, hwe⟩
    obtain ⟨v, hv, rfl⟩ := (Set.ext_iff.1 (hV' y hy) w).1 hw
    exact ⟨v, hv, by rwa [extendZero_pad hr] at hwe⟩
  · rintro ⟨v, hv, hve⟩
    exact ⟨_, (Set.ext_iff.1 (hV' y hy) _).2 ⟨v, hv, rfl⟩, by rwa [extendZero_pad hr]⟩

end CobordismSingularities.Excision
