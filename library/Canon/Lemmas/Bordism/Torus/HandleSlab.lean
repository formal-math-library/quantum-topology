import Canon.Lemmas.Bordism.Torus.HandleCoordinates
import Canon.Lemmas.Bordism.Torus.HandleLevel
import Canon.Lemmas.Bordism.Torus.StructuredRegular
import Canon.Lemmas.HigherCat.TwoFold.Invertible
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The closed slabs containing the handles

On `ℝ × ℝ^j × ℝ^l` the levels of `σ · ringFun 1 0` near `0` are spheres and those near `±1/4` are
products of two spheres, so the 1-morphisms there are invertible; the slab between the levels
near `0` and near `±2` is joined to one without critical points, so it is invertible, and hence so
are the two slabs into which the level near `±1/4` cuts it.

## Main results

* `HigherBord.TorusHandle.invHor_cell_zeroLevel`, `HigherBord.TorusHandle.invHor_cell_quarterLevel`.
* `HigherBord.TorusHandle.invVert_cell_ringSlab`.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

noncomputable section

namespace HigherBord.TorusHandle

variable {j l : ℕ}

/-- A number and a vector as one tuple. -/
def consEquiv (j : ℕ) : (ℝ × EuclideanSpace ℝ (Fin j)) ≃L[ℝ] (Fin (j + 1) → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin j) ℝ)).trans
    (Fin.consEquivL ℝ fun _ : Fin (j + 1) => ℝ)

theorem sum_sq_consEquiv (p : ℝ × EuclideanSpace ℝ (Fin j)) :
    ∑ i, consEquiv j p i ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rw [Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The coordinates of the sphere at the level zero as one tuple. -/
def zeroLevelEquiv (j l : ℕ) :
    (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) ≃L[ℝ] (Fin (j + l + 1) → ℝ) :=
  ((((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ _ _).prodCongr (ContinuousLinearEquiv.refl ℝ _))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)).trans
        ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr EuclideanSpace.finAddEquivProd.symm)).trans
          (consEquiv (j + l))

theorem norm_sq_eq_finAddEquivProd (x : EuclideanSpace ℝ (Fin (j + l))) :
    ‖x‖ ^ 2 = ‖(EuclideanSpace.finAddEquivProd x).1‖ ^ 2 +
      ‖(EuclideanSpace.finAddEquivProd x).2‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_add]
  rfl

theorem sum_sq_zeroLevelEquiv (y : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) :
    ∑ i, zeroLevelEquiv j l y i ^ 2 = ‖y.1‖ ^ 2 + (y.2.1 ^ 2 + ‖y.2.2‖ ^ 2) := by
  obtain ⟨θ, x, w⟩ := y
  show ∑ i, consEquiv (j + l) (x, EuclideanSpace.finAddEquivProd.symm (θ, w)) i ^ 2 = _
  rw [sum_sq_consEquiv, norm_sq_eq_finAddEquivProd, ContinuousLinearEquiv.apply_symm_apply]
  ring

variable {σ : ℝ}

/-- The values sent into an open interval by a sign form an open interval. -/
theorem exists_forall_mul_mem_Ioo_iff (hσ : σ = 1 ∨ σ = -1) (p q : ℝ) :
    ∃ lo hi : ℝ, ∀ x, x ∈ Ioo lo hi ↔ σ * x ∈ Ioo p q := by
  rcases hσ with rfl | rfl
  · exact ⟨p, q, fun x => by rw [one_mul]⟩
  · refine ⟨-q, -p, fun x => ?_⟩
    simp only [mem_Ioo, neg_one_mul]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}
  {N : StructuredSubset F E n (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l))}

/-- A band of levels of `σ · ringFun 1 0` that a map identifies with a product of spheres. -/
theorem invHor_cell_signedBand {ι : Type} [Fintype ι] {a : ι → ℕ} (hn : n = ∑ i, a i + 1)
    (hC : IsSymmetricMonoidalComplete C)
    (hP : Torus.ClosedInvertible Z a)
    (hN : N.carrier = univ) (hσ : σ = 1 ∨ σ = -1) {p q c : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) →
      (i : ι) → Fin (a i + 1) → ℝ}
    {ψ : ((i : ι) → Fin (a i + 1) → ℝ) × ℝ →
      ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hfφ : ∀ v, ringFun 1 0 v ∈ Ioo p q →
      φ v ∈ Torus.sphereProd a ∧ ψ (φ v, ringFun 1 0 v) = v)
    (hfψ : ∀ y t, y ∈ Torus.sphereProd a → t ∈ Ioo p q →
      ringFun 1 0 (ψ (y, t)) = t ∧ φ (ψ (y, t)) = y)
    {I : Cuts 1 0} (hc₀ : I.right 0 0 < c) (hc₁ : c < I.left 0 1)
    (hband : ∀ x ∈ Icc (I.left 1 0) (I.right 1 0), σ * x ∈ Ioo p q)
    (h : N.Fits (fun v => ![c, σ * ringFun 1 0 v]) I) :
    InvHor C Z (N.cell _
      (contDiff_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply 1 0))) I h) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨lo, hi, hlh⟩ := exists_forall_mul_mem_Ioo_iff hσ p q
  have hIlt : I.left 1 0 < I.right 1 0 := (I 1).lt 0 _
  have hσf : ∀ t : ℝ, σ * (σ * t) = t := fun t => by rw [← mul_assoc, hσσ, one_mul]
  refine N.invHor_cell_of_band hn hC hP hN (f := fun v => σ * ringFun 1 0 v)
    (contDiff_const.mul (contDiff_ringFun_apply 1 0))
    (Φ := fun v => (φ v, σ * ringFun 1 0 v)) (Ψ := fun z => ψ (z.1, σ * z.2))
    (hφ.prodMk (contDiff_const.mul (contDiff_ringFun_apply 1 0)))
    (hψ.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))) (lo := lo) (hi := hi)
    (fun v hv => ?_) (fun z hz hz' => ?_) hc₀ hc₁
    ((hlh _).2 (hband _ ⟨le_rfl, hIlt.le⟩)).1 ((hlh _).2 (hband _ ⟨hIlt.le, le_rfl⟩)).2 h
  · have hv' := (hlh _).1 hv
    rw [hσf] at hv'
    exact ⟨(hfφ v hv').1, rfl, by simp only [hσf]; exact (hfφ v hv').2⟩
  · obtain ⟨h₁, h₂⟩ := hfψ z.1 (σ * z.2) hz ((hlh _).1 hz')
    refine ⟨by simp only [h₁, hσf], ?_⟩
    simp only [h₁, h₂, hσf]

variable (hC : IsSymmetricMonoidalComplete C) (hn : n = j + l + 1)
  (hP : ∀ (ι : Type) [Fintype ι] (a : ι → ℕ), ∑ i, a i = j + l → Torus.ClosedInvertible Z a)

include hC hn hP

/-- **The levels near zero are spheres**: their cells are invertible. -/
theorem invHor_cell_zeroLevel (hN : N.carrier = univ) (hσ : σ = 1 ∨ σ = -1) {c : ℝ} {I : Cuts 1 0}
    (hc₀ : I.right 0 0 < c) (hc₁ : c < I.left 0 1)
    (hband : ∀ x ∈ Icc (I.left 1 0) (I.right 1 0), |σ * x| < 1 / 8192)
    (h : N.Fits (fun v => ![c, σ * ringFun 1 0 v]) I) :
    InvHor C Z (N.cell _
      (contDiff_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply 1 0))) I h) := by
  have hsum : ∑ _i : Unit, (j + l) = j + l := by simp
  refine invHor_cell_signedBand (a := fun _ : Unit => j + l) (by rw [hn, hsum]) hC
    (hP Unit _ hsum) hN hσ (p := -(1 / 8192)) (q := 1 / 8192)
    (φ := fun v _ => zeroLevelEquiv j l (bottomMap v).1)
    (ψ := fun z => bottomInv ((zeroLevelEquiv j l).symm (z.1 ()), z.2))
    (contDiff_pi.2 fun _ => (zeroLevelEquiv j l).contDiff.comp contDiff_bottomMap.fst)
    (contDiff_bottomInv.comp ((((zeroLevelEquiv j l).symm).contDiff.comp
      ((contDiff_apply ℝ _ ()).comp contDiff_fst)).prodMk contDiff_snd))
    (fun v hv => ?_) (fun y t hy ht => ?_) hc₀ hc₁ (fun x hx => abs_lt.1 (hband x hx)) h
  · have hv' : |ringFun 1 0 v| ≤ 1 / 8192 := (abs_lt.2 hv).le
    refine ⟨fun _ => (sum_sq_zeroLevelEquiv _).trans (bottomMap_mem hv').1, ?_⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact bottomInv_bottomMap hv'
  · have hy' := hy ()
    rw [← (zeroLevelEquiv j l).apply_symm_apply (y ()), sum_sq_zeroLevelEquiv] at hy'
    obtain ⟨h₁, h₂⟩ := bottomInv_spec hy' (abs_lt.2 ht).le
    refine ⟨h₁, funext fun _ => ?_⟩
    simp only [h₂, ContinuousLinearEquiv.apply_symm_apply]

/-- **The levels near `±1/4` are products of two spheres**: their cells are invertible. -/
theorem invHor_cell_quarterLevel (hN : N.carrier = univ) (hσ : σ = 1 ∨ σ = -1) {c : ℝ}
    {I : Cuts 1 0} (hc₀ : I.right 0 0 < c) (hc₁ : c < I.left 0 1)
    (hband : ∀ x ∈ Icc (I.left 1 0) (I.right 1 0), σ * x ∈ Ioo (1 / 8) (3 / 8))
    (h : N.Fits (fun v => ![c, σ * ringFun 1 0 v]) I) :
    InvHor C Z (N.cell _
      (contDiff_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply 1 0))) I h) := by
  let a : Bool → ℕ := fun i => Bool.rec j l i
  have hsum : ∑ i, a i = j + l := by rw [Fintype.sum_bool]; exact Nat.add_comm _ _
  let e : (ℝ × EuclideanSpace ℝ (Fin j)) × (ℝ × EuclideanSpace ℝ (Fin l)) →
      (i : Bool) → Fin (a i + 1) → ℝ := fun y i =>
    Bool.rec (motive := fun i => Fin (a i + 1) → ℝ) (consEquiv j y.1) (consEquiv l y.2) i
  let e' : ((i : Bool) → Fin (a i + 1) → ℝ) →
      (ℝ × EuclideanSpace ℝ (Fin j)) × (ℝ × EuclideanSpace ℝ (Fin l)) :=
    fun y => ((consEquiv j).symm (y false), (consEquiv l).symm (y true))
  have he : ContDiff ℝ ∞ e := contDiff_pi.2 fun i => by
    cases i
    exacts [(consEquiv j).contDiff.comp contDiff_fst, (consEquiv l).contDiff.comp contDiff_snd]
  have he' : ContDiff ℝ ∞ e' :=
    ((consEquiv j).symm.contDiff.comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i => Fin (a i + 1) → ℝ) false).contDiff).prodMk
      ((consEquiv l).symm.contDiff.comp (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun i => Fin (a i + 1) → ℝ) true).contDiff)
  refine invHor_cell_signedBand (a := a) (by rw [hn, hsum]) hC (hP Bool a hsum) hN hσ
    (p := 1 / 8) (q := 3 / 8) (φ := fun v => e (middleMap v).1)
    (ψ := fun z => middleInv (e' z.1, z.2)) (he.comp contDiff_middleMap.fst)
    (contDiff_middleInv.comp ((he'.comp contDiff_fst).prodMk contDiff_snd))
    (fun v hv => ?_) (fun y t hy ht => ?_) hc₀ hc₁ hband h
  · obtain ⟨hξ, hb, -⟩ := middleMap_mem hv.1.le hv.2.le
    refine ⟨fun i => ?_, ?_⟩
    · cases i
      exacts [(sum_sq_consEquiv _).trans hξ, (sum_sq_consEquiv _).trans hb]
    · simp only [e', e, ContinuousLinearEquiv.symm_apply_apply]
      exact middleInv_middleMap hv.1.le hv.2.le
  · have hξ := hy false
    have hb := hy true
    rw [← (consEquiv j).apply_symm_apply (y false)] at hξ
    rw [← (consEquiv l).apply_symm_apply (y true)] at hb
    obtain ⟨h₁, h₂⟩ := middleInv_spec ((sum_sq_consEquiv _).symm.trans hξ)
      ((sum_sq_consEquiv _).symm.trans hb) ht.1.le ht.2.le
    refine ⟨h₁, funext fun i => ?_⟩
    simp only [e', h₂]
    cases i <;> simp [e]

omit hC hn hP

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The functions `(c, σ · ringFun μ s)` are transversal to cuts whose strips avoid `c` and the
critical values. -/
theorem transversal_ringFun (N : StructuredSubset F E n
      (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l))) (hN : N.carrier = univ)
    (hσ : σ = 1 ∨ σ = -1) {μ s c : ℝ} {a b : ℕ} {I : Cuts a b}
    (hs : ∀ i, c ∉ Icc (I.left 0 i) (I.right 0 i))
    (hreg : ∀ i (v : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)),
      σ * ringFun μ s v ∈ Icc (I.left 1 i) (I.right 1 i) →
      fderiv ℝ (ringFun μ s) v ≠ 0) :
    N.Transversal (fun v => ![c, σ * ringFun μ s v]) I := by
  refine N.transversal_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply μ s))
    (fun i v _ _ hi => absurd hi (hs i)) fun i v _ _ hi => ?_
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (ringFun μ s) v u ≠ 0 := by
    by_contra hall
    exact hreg i v hi (ContinuousLinearMap.ext fun u => by simpa using not_exists_not.1 hall u)
  refine ⟨u, ?_, ?_⟩
  · rw [hN, tangentSpace_eq_top_of_mem_nhds Filter.univ_mem]; trivial
  · rw [fderiv_const_mul ((contDiff_ringFun_apply μ s).differentiable (by simp) v)]
    rcases hσ with rfl | rfl <;> simpa using hu

/-- The part of the space over a box of bounded values of `σ · ringFun` lies in a compact set,
uniformly in the parameters. -/
theorem exists_isCompact_ringFun (j l : ℕ) :
    ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)), IsCompact K ∧
      ∀ μ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ringFun μ s v ≤ 3 → v ∈ K :=
  ⟨_, (isCompact_sublevel 3).image continuous_snd,
    fun μ hμ s hs v hv => ⟨((μ, s), v), ⟨⟨hμ, hs⟩, hv⟩, rfl⟩⟩

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The functions `(c, σ · ringFun 1 0)` fit cuts whose strips lie over the bands round `0`, `±1/4`
and `±2`. -/
theorem fits_ringFun (hN : N.carrier = univ) (hσ : σ = 1 ∨ σ = -1) {c : ℝ} {a b : ℕ} {I : Cuts a b}
    (hs : ∀ i, c ∉ Icc (I.left 0 i) (I.right 0 i))
    (hreg : ∀ i (v : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)),
      σ * ringFun 1 0 v ∈ Icc (I.left 1 i) (I.right 1 i) →
      fderiv ℝ (ringFun 1 0) v ≠ 0)
    (hbox : ∀ x ∈ Icc (I.left 1 0) (I.right 1 (Fin.last _)), σ * x ≤ 3) :
    N.Fits (fun v => ![c, σ * ringFun 1 0 v]) I := by
  obtain ⟨K, hK, hKv⟩ := exists_isCompact_ringFun j l
  refine ⟨⟨K, hN ▸ subset_univ _, hK, fun v _ hv => hKv 1 ⟨zero_le_one, le_rfl⟩ 0
    ⟨le_rfl, zero_le_one⟩ v ?_⟩, transversal_ringFun N hN hσ hs hreg⟩
  have := hbox _ ⟨(hv 1).1.le, (hv 1).2.le⟩
  rcases hσ with rfl | rfl <;> simpa using this

/-- Outside the value `1/16` the slab of `ringFun 1 0` from `-η` to `3/8` is regular. -/
theorem fderiv_ringFun_ne_zero_of_ne {v : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)}
    (h₁ : -(1 / 8192) ≤ ringFun 1 0 v) (h₂ : ringFun 1 0 v ≤ 3 / 8)
    (hne : ringFun 1 0 v ≠ 1 / 16) : fderiv ℝ (ringFun 1 0) v ≠ 0 := fun h => by
  have e := eq_pole_of_fderiv_ringFun_eq_zero h₁ h₂ h
  refine hne ?_
  rw [e]
  have h1 := invSqrt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 ≤ 1)
  simp [ringFun, sqRadius, ringWeight] at h1 ⊢
  rw [h1, one_div]

/-- The functions along a path of parameters are smooth. -/
theorem contDiff_ringPath {σ c : ℝ} {P : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ fun z : (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)) × ℝ =>
      ![c, σ * ringFun (P z.2).1 (P z.2).2 z.1] := by
  have h₁ : ContDiff ℝ ∞
      fun z : (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)) × ℝ => (P z.2, z.1) :=
    (hP.comp contDiff_snd).prodMk contDiff_fst
  have h₂ := (contDiff_ringFun (U := EuclideanSpace ℝ (Fin j))
    (W := EuclideanSpace ℝ (Fin l))).comp h₁
  exact contDiff_pair contDiff_const (contDiff_const.mul h₂)

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- A path of parameters with `μ = 1` or `s = 1` fits cuts over the bands round `0` and `±2`. -/
theorem fitsHomotopy_ringFun (hN : N.carrier = univ) (hσ : σ = 1 ∨ σ = -1) {c : ℝ}
    {K : Cuts 1 1} (hs : ∀ i, c ∉ Icc (K.left 0 i) (K.right 0 i))
    (hout : ∀ i, ∀ x ∈ Icc (K.left 1 i) (K.right 1 i), |σ * x| ≤ 1 / 8192 ∨ 7 / 4 ≤ σ * x)
    (hbox : ∀ x ∈ Icc (K.left 1 0) (K.right 1 (Fin.last _)),
      -(1 / 8192) ≤ σ * x ∧ σ * x ≤ 3) {P : ℝ → ℝ × ℝ}
    (hP : ∀ p ∈ Icc (0 : ℝ) 1, (P p).1 ∈ Icc (0 : ℝ) 1 ∧ (P p).2 ∈ Icc (0 : ℝ) 1 ∧
      ((P p).1 = 1 ∨ (P p).2 = 1)) :
    N.FitsHomotopy (fun z => ![c, σ * ringFun (P z.2).1 (P z.2).2 z.1]) K K := by
  have hσσ : ∀ x : ℝ, σ * (σ * x) = x := fun x => by rcases hσ with rfl | rfl <;> ring
  obtain ⟨K', hK', hK'v⟩ := exists_isCompact_ringFun j l
  refine ⟨⟨K', hN ▸ subset_univ _, hK', fun p v _ hv => ?_⟩, fun p => ?_⟩
  · rw [Cuts.lerp_self] at hv
    refine hK'v _ (hP p p.2).1 _ (hP p p.2).2.1 v ((hσσ _).symm.trans_le ?_)
    exact (hbox _ ⟨(hv 1).1.le, (hv 1).2.le⟩).2
  · rw [Cuts.lerp_self]
    refine transversal_ringFun (μ := (P p).1) (s := (P p).2) N hN hσ hs fun i v hv => ?_
    obtain ⟨hμ, hs', h1⟩ := hP p p.2
    have h' := hout i _ hv
    rw [hσσ] at h'
    rcases h' with h' | h'
    · exact fderiv_ringFun_ne_zero_of_abs_le hμ hs' h1 h'
    · exact fderiv_ringFun_ne_zero_of_top hμ hs' h1 h'

include hC hn hP
omit hP hn

/-- **The composite of the two slabs is invertible**: it is joined, through slabs whose critical
values stay away from the cuts, to a slab without critical points. -/
theorem invVert_cell_ringComposite (hN : N.carrier = univ) (hσ : σ = 1 ∨ σ = -1) {c : ℝ}
    {K : Cuts 1 1} (hs : ∀ i, c ∉ Icc (K.left 0 i) (K.right 0 i))
    (hout : ∀ i, ∀ x ∈ Icc (K.left 1 i) (K.right 1 i), |σ * x| ≤ 1 / 8192 ∨ 7 / 4 ≤ σ * x)
    (hbox : ∀ x ∈ Icc (K.left 1 0) (K.right 1 (Fin.last _)),
      -(1 / 8192) ≤ σ * x ∧ σ * x ≤ 3)
    (h : N.Fits (fun v => ![c, σ * ringFun 1 0 v]) K) :
    InvVert C Z (N.cell _
      (contDiff_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply 1 0))) K h) := by
  let P₁ : ℝ → ℝ × ℝ := fun p => (1, p)
  let P₂ : ℝ → ℝ × ℝ := fun p => (1 - p, 1)
  have h₁ := fitsHomotopy_ringFun (N := N) hN hσ hs hout hbox (P := P₁)
    fun p hp => ⟨⟨zero_le_one, le_rfl⟩, hp, Or.inl rfl⟩
  have h₂ := fitsHomotopy_ringFun (N := N) hN hσ hs hout hbox (P := P₂)
    fun p hp => ⟨⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩, ⟨zero_le_one, le_rfl⟩, Or.inr rfl⟩
  have hP₁ : ContDiff ℝ ∞ P₁ := contDiff_const.prodMk contDiff_id
  have hP₂ : ContDiff ℝ ∞ P₂ := (contDiff_const.sub contDiff_id).prodMk contDiff_const
  have e₁ : (fun v : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) =>
      ![c, σ * ringFun (P₁ 1).1 (P₁ 1).2 v]) =
      fun v => ![c, σ * ringFun (P₂ 0).1 (P₂ 0).2 v] := by simp [P₁, P₂]
  refine (invVert_congr hC ((N.piZero_mk_cell_eq_of_homotopy (contDiff_ringPath hP₁) h₁).trans
    ((congrArg SSet.π₀.mk (N.cell_congr _ h₂.left e₁ rfl)).trans
      (N.piZero_mk_cell_eq_of_homotopy (contDiff_ringPath hP₂) h₂)))).2
        (N.invVert_cell_of_regular hC _ _ ?_)
  intro v _ hv
  have hv' := (hbox _ ⟨(hv 1).1.le, (hv 1).2.le⟩).1
  have e₂ : (fun v : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) =>
      ![c, σ * ringFun (P₂ 1).1 (P₂ 1).2 v]) = fun v => ![c, σ * ringFun 0 1 v] := by simp [P₂]
  have hd : fderiv ℝ (ringFun 0 1) v ≠ 0 := fderiv_ringFun_ne_zero_of_straight (by
    rcases hσ with rfl | rfl <;> simpa [P₂] using hv')
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (ringFun 0 1) v u ≠ 0 := by
    by_contra hall
    exact hd (ContinuousLinearMap.ext fun u => by simpa using not_exists_not.1 hall u)
  refine ⟨u, by rw [hN, tangentSpace_eq_top_of_mem_nhds Filter.univ_mem]; trivial, ?_⟩
  rw [e₂, fderiv_pair_apply (differentiable_const _ v)
    (((contDiff_ringFun_apply 0 1).differentiable (by simp) v).const_mul σ)]
  show fderiv ℝ (fun w => σ * ringFun 0 1 w) v u ≠ 0
  rw [fderiv_const_mul ((contDiff_ringFun_apply 0 1).differentiable (by simp) v)]
  rcases hσ with rfl | rfl <;> simpa using hu

include hn hP

/-- **The closed slabs are invertible**: cuts near `0`, near `±1/4` and near `±2`, the middle one
near `±1/4`, give two invertible 2-morphisms. -/
theorem invVert_cell_ringSlab (hN : N.carrier = univ) (hσ : σ = 1 ∨ σ = -1) {c : ℝ}
    {J : Cuts 1 2} (hc₀ : J.right 0 0 < c) (hc₁ : c < J.left 0 1)
    (hmid : ∀ x ∈ Icc (J.left 1 1) (J.right 1 1), σ * x ∈ Icc (3 / 16) (5 / 16))
    (hout : ∀ i, i ≠ 1 → ∀ x ∈ Icc (J.left 1 i) (J.right 1 i),
      |σ * x| ≤ 1 / 16384 ∨ 7 / 4 ≤ σ * x)
    (hzero : ∃ i, i ≠ 1 ∧ ∀ x ∈ Icc (J.left 1 i) (J.right 1 i), |σ * x| ≤ 1 / 16384)
    (hbox : ∀ x ∈ Icc (J.left 1 0) (J.right 1 2), -(1 / 8192) ≤ σ * x ∧ σ * x ≤ 3)
    (h : N.Fits (fun v => ![c, σ * ringFun 1 0 v]) J) :
    InvVert C Z ((N.cell _
        (contDiff_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply 1 0))) J
          h).vertFace 2) ∧
      InvVert C Z ((N.cell _
        (contDiff_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply 1 0))) J
          h).vertFace 0) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let hf := contDiff_pair
    (s := fun _ : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) => c)
    contDiff_const ((contDiff_const (c := σ)).mul (contDiff_ringFun_apply 1 0))
  set q := N.cell _ hf J h with hq
  have hsJ : ∀ {b' : ℕ} (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋2⦌) i,
      c ∉ Icc ((J.select (𝟙 _) g).left 0 i) ((J.select (𝟙 _) g).right 0 i) := by
    intro b' g i (hi : c ∈ Icc (J.left 0 i) (J.right 0 i))
    fin_cases i
    · exact absurd hi.2 (not_le.2 hc₀)
    · exact absurd hi.1 (not_le.2 hc₁)
  -- the three levels
  have hlevel : ∀ i : Fin 3, i ≠ 1 → (∀ x ∈ Icc (J.left 1 i) (J.right 1 i), |σ * x| ≤ 1 / 16384) →
      InvHor C Z (q.reindex (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)) := by
    intro i _ hi
    rw [hq, N.reindex_cell hf h]
    refine invHor_cell_zeroLevel hC hn hP hN hσ hc₀ hc₁ (fun x hx => ?_) _
    exact (hi x hx).trans_lt (by norm_num)
  have hmiddle : InvHor C Z (q.reindex (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) := by
    rw [hq, N.reindex_cell hf h]
    refine invHor_cell_quarterLevel hC hn hP hN hσ hc₀ hc₁ (fun x hx => ?_) _
    obtain ⟨h₁, h₂⟩ := hmid x hx
    exact ⟨lt_of_lt_of_le (by norm_num) h₁, lt_of_le_of_lt h₂ (by norm_num)⟩
  -- the composite
  have hcomp : InvVert C Z (q.vertFace 1) := by
    rw [hq, Cell.vertFace, N.reindex_cell hf h]
    exact invVert_cell_ringComposite hC hN hσ (hsJ (SimplexCategory.δ (1 : Fin 3)))
      (fun i x hx => (hout _ (Fin.succAbove_ne 1 i) x hx).imp_left
        fun h' => h'.trans (by norm_num))
      (fun x hx => hbox x hx) _
  -- the sides
  have hside : ∀ i : Fin 3, InvHor C Z (q.reindex (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)) := by
    intro i
    rcases eq_or_ne i 1 with rfl | hi
    · exact hmiddle
    obtain ⟨i₀, hi₀, hband⟩ := hzero
    have e : ∀ k : Fin 2, (q.vertFace 1).vertFace k =
        q.reindex (𝟙 _)
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ ((1 : Fin 3).succAbove (k.succAbove 0))) := by
      intro k
      refine (Cell.reindex_reindex _ _ _ _ q).trans (congrArg₂ (fun f g => q.reindex f g)
        (Category.id_comp _) ?_)
      ext x; fin_cases x; fin_cases k <;> rfl
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin 2, (1 : Fin 3).succAbove (k.succAbove 0) = i₀ := by
      fin_cases i₀ <;> first | exact absurd rfl hi₀ | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, (1 : Fin 3).succAbove (k.succAbove 0) = i := by
      fin_cases i <;> first | exact absurd rfl hi | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
    rw [← hk, ← e]
    refine invHor_vertFace_of_invVert hC hcomp k₀ k ?_
    rw [e, hk₀]
    exact hlevel i₀ hi₀ hband
  have hsel : ∀ k : Fin 2, (q.vertFace 2).vertFace k =
      q.reindex (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ ((2 : Fin 3).succAbove (k.succAbove 0))) := by
    intro k
    refine (Cell.reindex_reindex _ _ _ _ q).trans (congrArg₂ (fun f g => q.reindex f g)
      (Category.id_comp _) ?_)
    ext x; fin_cases x; fin_cases k <;> rfl
  refine invVert_sides_of_invVert hC q hcomp (fun k => by rw [hsel]; exact hside _)
    fun k => ⟨0, ?_⟩
  rw [hsel, hq, N.reindex_cell hf h]
  exact N.invObj_horFace_cell_of_ne hC hf _ 0 fun v _ hv =>
    hsJ _ _ ⟨hv.1.le, hv.2.le⟩

end HigherBord.TorusHandle
