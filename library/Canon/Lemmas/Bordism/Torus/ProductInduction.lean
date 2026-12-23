import Canon.Lemmas.Bordism.Torus.ProductPieces
import Canon.Lemmas.Bordism.Torus.ProductSplit

/-!
# The induction over products of spheres

A closed product of spheres has an invertible value as soon as the tori and the middle objects of
the cuts have.  A factor `S^0` splits the product in two; a factor `S^q`, `q ≥ 2`, is cut into
`S^(q-2) × D^2` and `S^1 × D^(q-1)`, and the tori extending these halves have smaller excess
`∑ (a i - 1)`.

## Main definitions

* `HigherBord.Torus.excess`: the sum of the dimensions above one.
* `HigherBord.Torus.middleDims`: a product with one more sphere and one more circle.
* `HigherBord.Torus.splitEquiv`: an orthogonal splitting of the coordinates.

## Main results

* `HigherBord.Torus.closedInvertible_of_zero`, `HigherBord.Torus.closedInvertible_of_two_le`: the
  two steps.
* `HigherBord.Torus.closedInvertible_of_tori_of_middle`: the induction.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {ι : Type} [Fintype ι]

/-- The sum of the dimensions above one. -/
def excess (a : ι → ℕ) : ℕ := ∑ i, (a i - 1)

/-- The product of the spheres, one sphere of dimension `μ` and a circle. -/
abbrev middleDims {κ : Type} (b : κ → ℕ) (μ : ℕ) : Option (Option κ) → ℕ := fun o =>
  o.elim 1 fun o => o.elim μ b

/-- The excess of a product with a sphere and a circle more. -/
theorem excess_middleDims (b : ι → ℕ) (μ : ℕ) : excess (middleDims b μ) = μ - 1 + excess b := by
  simp [excess, Fintype.sum_option]

/-- The excess of a product with a torus is that of the product. -/
theorem excess_withCircles (a : ι → ℕ) (m : ℕ) : excess (withCircles a m) = excess a := by
  simp [excess, Fintype.sum_sum_type]

/-- The sum of the dimensions of a product with a torus. -/
theorem sum_withCircles (a : ι → ℕ) (m : ℕ) : ∑ i, withCircles a m i = ∑ i, a i + m := by
  simp [Fintype.sum_sum_type]

/-- The sum of the dimensions of a product with a sphere and a circle more. -/
theorem sum_middleDims (b : ι → ℕ) (μ : ℕ) : ∑ o, middleDims b μ o = 1 + (μ + ∑ i, b i) := by
  simp [Fintype.sum_option]

/-- A sum over all indices, one of them apart. -/
theorem sum_ne_add [DecidableEq ι] (f : ι → ℕ) (i₀ : ι) :
    f i₀ + ∑ k : {i : ι // i ≠ i₀}, f k = ∑ i, f i := by
  rw [Fintype.sum_eq_add_sum_compl i₀, Finset.sum_subtype ({i₀}ᶜ : Finset ι) (p := fun i => i ≠ i₀)
    (fun i => by simp) f]

/-- The sum of the dimensions after splitting a factor. -/
theorem sum_splitDims [DecidableEq ι] (a : ι → ℕ) (i₀ : ι) (α : ℕ) :
    a i₀ + ∑ o, splitDims a i₀ α o = α + ∑ i, a i := by
  rw [Fintype.sum_option, ← sum_ne_add a i₀]
  exact add_left_comm _ _ _

/-- The excess after splitting a factor. -/
theorem excess_splitDims [DecidableEq ι] (a : ι → ℕ) (i₀ : ι) (α : ℕ) :
    a i₀ - 1 + excess (splitDims a i₀ α) = α - 1 + excess a := by
  rw [excess, excess, Fintype.sum_option, ← sum_ne_add (fun i => a i - 1) i₀]
  exact add_left_comm _ _ _

/-- The coordinates of `ℝ^N` split into the first `p` and the last `r`. -/
def splitEquiv {N p r : ℕ} (h : N = p + r) :
    (Fin N → ℝ) ≃L[ℝ] (Fin p → ℝ) × (Fin r → ℝ) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv.trans (finCongr h.symm))).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin r) ℝ ℝ)).toContinuousLinearEquiv

/-- The splitting keeps the sum of the squares. -/
theorem sumSq_splitEquiv {N p r : ℕ} (h : N = p + r) (x : Fin N → ℝ) :
    sumSq (splitEquiv h x).1 + sumSq (splitEquiv h x).2 = sumSq x := by
  show ∑ j, x (finCongr h.symm (finSumFinEquiv (Sum.inl j))) ^ 2 +
    ∑ j, x (finCongr h.symm (finSumFinEquiv (Sum.inr j))) ^ 2 = ∑ j, x j ^ 2
  rw [← Equiv.sum_comp (finSumFinEquiv.trans (finCongr h.symm)) fun j => x j ^ 2,
    Fintype.sum_sum_type]
  rfl

/-- A linear map that keeps the sum of the squares keeps the inner products. -/
theorem sum_mul_eq_of_sumSq {N p r : ℕ} (L : (Fin N → ℝ) ≃L[ℝ] (Fin p → ℝ) × (Fin r → ℝ))
    (hL : ∀ x, sumSq (L x).1 + sumSq (L x).2 = sumSq x) (x u : Fin N → ℝ) :
    ∑ j, x j * u j = ∑ j, (L x).1 j * (L u).1 j + ∑ j, (L x).2 j * (L u).2 j := by
  have key : ∀ {k : ℕ} (y v : Fin k → ℝ),
      sumSq (y + v) = sumSq y + sumSq v + 2 * ∑ j, y j * v j := fun y v => by
    simp only [sumSq, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h := hL (x + u)
  rw [map_add, Prod.fst_add, Prod.snd_add, key, key, key] at h
  linarith [hL x, hL u]

variable [DecidableEq ι] {a : ι → ℕ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **A factor `S^0`**: the product is two copies of the product of the other factors. -/
theorem closedInvertible_of_zero (hC : IsSymmetricMonoidalComplete C) (hn : n = ∑ i, a i + 1)
    {i₀ : ι} (h0 : a i₀ = 0) (hP : ClosedInvertible Z fun k : {i : ι // i ≠ i₀} => a k) :
    ClosedInvertible Z a := by
  intro N hN s hs I hI
  set b : {i : ι // i ≠ i₀} → ℕ := fun k => a k
  let e : Fin 2 → ℝ := ![1, -1]
  have he : ∀ β, e β * e β = 1 := by intro β; fin_cases β <;> simp [e]
  have hj : ∀ j : Fin (a i₀ + 1), j = 0 := fun j => by ext; have := j.2; simp; omega
  let c₀ : LineSpace a → ℝ := fun x => x.1 i₀ 0
  have hc₀ : Continuous c₀ := (continuous_apply 0).comp ((continuous_apply i₀).comp continuous_fst)
  let O : Fin 2 → Set (LineSpace a) := fun β => {x | 0 < e β * c₀ x}
  have hO : ∀ β, IsOpen (O β) := fun β => isOpen_lt continuous_const (continuous_const.mul hc₀)
  have hsq : ∀ x ∈ N.carrier, c₀ x * c₀ x = 1 := fun x hx => by
    have hsum := (hN ▸ hx : x ∈ sphereProd a ×ˢ univ).1 i₀
    rw [Finset.sum_eq_single (0 : Fin (a i₀ + 1)) (fun j _ hne => absurd (hj j) hne)
      (fun hne => absurd (Finset.mem_univ _) hne)] at hsum
    exact (sq (c₀ x)).symm.trans hsum
  have hdisj : Disjoint (O 0) (O 1) := Set.disjoint_left.2 fun x h h' => by
    change 0 < e 0 * c₀ x at h
    change 0 < e 1 * c₀ x at h'
    simp [e] at h h'
    linarith
  have hcov : N.carrier ⊆ O 0 ∪ O 1 := fun x hx => by
    have := hsq x hx
    rcases lt_trichotomy (c₀ x) 0 with h | h | h
    · exact Or.inr (show 0 < e 1 * c₀ x by simp [e]; linarith)
    · simp [h] at this
    · exact Or.inl (show 0 < e 0 * c₀ x by simpa [e] using h)
  refine N.invHor_cell_of_pieces hC (contDiff_lineFun hs) (hI.fits N hN hs) O hO hdisj
    (fun _ hv _ => hcov hv)
    (fun β => (hI.fits N hN hs).restrict_piece (hO β) (hO β.rev)
      (by fin_cases β; exacts [hdisj, hdisj.symm])
      (by fin_cases β; exacts [hcov, hcov.trans (Set.union_comm _ _).subset])) fun β => ?_
  let k : LineSpace b → LineSpace a := fun z =>
    ((Equiv.piSplitAt i₀ fun i => Fin (a i + 1) → ℝ).symm (fun _ => e β, z.1), z.2)
  let g : LineSpace a → LineSpace b := fun x => (fun i => x.1 i, x.2)
  have hk0 : ∀ z, (k z).1 i₀ = fun _ => e β := fun z => by simp [k]
  have hkne : ∀ z {i : ι} (h : i ≠ i₀), (k z).1 i = z.1 ⟨i, h⟩ := fun z i h => by
    simp [k, h]
  have hk : ContDiff ℝ ∞ k := by
    refine (contDiff_pi.2 fun i => ?_).prodMk contDiff_snd
    by_cases h : i = i₀
    · subst h
      show ContDiff ℝ ∞ fun z => (k z).1 i
      rw [funext hk0]
      exact contDiff_const
    · show ContDiff ℝ ∞ fun z => (k z).1 i
      rw [funext fun z => hkne z h]
      exact ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun i : {i : ι // i ≠ i₀} => Fin (b i + 1) → ℝ)
        ⟨i, h⟩).comp (ContinuousLinearMap.fst ℝ _ ℝ)).contDiff (𝕜 := ℝ)
  have hg : ContDiff ℝ ∞ g := (contDiff_pi.2 fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : ι => Fin (a i + 1) → ℝ) i.1).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).contDiff (𝕜 := ℝ)).prodMk contDiff_snd
  have hM' : IsSubmanifold n (sphereProd b ×ˢ (univ : Set ℝ)) := by
    have h := isSubmanifold_sphereProd (W := ℝ) b
    rwa [Module.finrank_self, show ∑ i, b i = ∑ i, a i by
      rw [← sum_ne_add a i₀, h0, zero_add], ← hn] at h
  have hkM : MapsTo k ((sphereProd b ×ˢ univ) ∩ univ) (N.restrict (O β) (hO β)).carrier := by
    intro z hz
    refine ⟨hN ▸ ⟨fun i => ?_, mem_univ _⟩, show 0 < e β * (k z).1 i₀ 0 by rw [hk0, he]; norm_num⟩
    by_cases h : i = i₀
    · subst h
      rw [hk0]
      show ∑ j : Fin (a i + 1), e β ^ 2 = 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h0, zero_add, one_smul, sq, he]
    · rw [hkne z h]
      exact hz.1.1 ⟨i, h⟩
  have hgk : LeftInvOn g k ((sphereProd b ×ˢ univ) ∩ univ) := fun z _ =>
    Prod.ext (funext fun i => hkne z i.2) rfl
  let N' := (N.restrict (O β) (hO β)).pullChart hM' hk hg isOpen_univ hkM hgk continuous_id
    (fun v hv => ⟨hv, mem_univ _⟩) (fun _ _ => rfl)
  have hb : Between (fun z => s (k z)) I := fun z hz => by
    obtain ⟨hm, -⟩ := hkM ⟨hz, mem_univ z⟩
    exact hI _ (hN ▸ hm)
  refine (invHor_congr hC (StructuredSubset.piZero_mk_cell_pullChart (N.restrict (O β) (hO β))
    hM' hk hg isOpen_univ hkM hgk continuous_id (fun v hv => ⟨hv, mem_univ _⟩) (fun _ _ => rfl)
    isOpen_univ (fun v _ => rfl) isOpen_univ (fun z hz => ⟨hkM hz, mem_univ _⟩)
    (fun x hx => ⟨⟨fun i => (hN ▸ hx.1.1 : x ∈ sphereProd a ×ˢ univ).1 i, mem_univ _⟩, mem_univ _⟩)
    ?_ (contDiff_lineFun hs) (contDiff_lineFun (hs.comp hk))
    (fun z _ => rfl) isClosed_univ (subset_univ _) (fun _ _ _ => mem_univ _)
    isClosed_univ (subset_univ _) (fun _ _ _ => mem_univ _) _ (hb.fits N' rfl (hs.comp hk)))).1
    (hP N' rfl (fun z => s (k z)) (hs.comp hk) I hb)
  intro x hx
  obtain ⟨⟨hxN, hxO⟩, -⟩ := hx
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases h : i = i₀
  · subst h
    rw [hk0]
    funext j
    rw [hj j]
    change 0 < e β * c₀ x at hxO
    show e β = c₀ x
    nlinarith [hsq x hxN, he β, mul_self_nonneg (e β - c₀ x)]
  · exact hkne (g x) h

/-- **A factor `S^(s+2)`**: the product is cut into two halves of smaller tori. -/
theorem closedInvertible_of_two_le (hC : IsSymmetricMonoidalComplete C) (hn : n = ∑ i, a i + 1)
    {i₀ : ι} {r : ℕ} (hi₀ : a i₀ = r + 2)
    (hP₂ : ClosedInvertible Z (withCircles (splitDims a i₀ r) 2))
    (hM₂ : MiddleInvertible Z (splitDims a i₀ r) 2)
    (hP₁ : ClosedInvertible Z (withCircles (splitDims a i₀ 1) (r + 1)))
    (hM₁ : MiddleInvertible Z (splitDims a i₀ 1) (r + 1)) : ClosedInvertible Z a := by
  let L : (Fin (a i₀ + 1) → ℝ) ≃L[ℝ] (Fin (r + 1) → ℝ) × (Fin 2 → ℝ) :=
    splitEquiv (show a i₀ + 1 = r + 1 + 2 by omega)
  have hL : ∀ x, sumSq (L x).1 + sumSq (L x).2 = sumSq x := fun x => sumSq_splitEquiv _ x
  let L' : (Fin (a i₀ + 1) → ℝ) ≃L[ℝ] (Fin 2 → ℝ) × (Fin (r + 1) → ℝ) :=
    L.trans (ContinuousLinearEquiv.prodComm ℝ _ _)
  have hL' : ∀ x, sumSq (L' x).1 + sumSq (L' x).2 = sumSq x := fun x =>
    (add_comm _ _).trans (hL x)
  let K : LineSpace a →L[ℝ] Fin 2 → ℝ := (ContinuousLinearMap.snd ℝ _ _).comp
    (L.toContinuousLinearMap.comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : ι => Fin (a i + 1) → ℝ) i₀).comp (ContinuousLinearMap.fst ℝ _ ℝ)))
  let s : LineSpace a → ℝ := fun x => sumSq (K x)
  have hs : ContDiff ℝ ∞ s := contDiff_sumSq.comp (K.contDiff (𝕜 := ℝ))
  intro N hN s' hs' I hI
  let T : Cuts 2 0 := Cuts.mk
    (IntSimplex.ofEnds ![-(2 * r : ℝ) - 4, 2 / 5, 6] ![-(2 * r : ℝ) - 3, 3 / 5, 7]
      (fun j => by have : (0 : ℝ) ≤ r := r.cast_nonneg; fin_cases j <;> norm_num)
      (Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2
        ⟨show -(2 * r : ℝ) - 4 ≤ 2 / 5 by linarith [r.cast_nonneg (α := ℝ)],
          show (2 / 5 : ℝ) ≤ 6 by norm_num⟩))
      (Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2
        ⟨show -(2 * r : ℝ) - 3 ≤ 3 / 5 by linarith [r.cast_nonneg (α := ℝ)],
          show (3 / 5 : ℝ) ≤ 7 by norm_num⟩)))
    (I 1)
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hsum : ∀ x ∈ N.carrier, sumSq (L (x.1 i₀)).1 + s x = 1 := fun x hx =>
    (hL _).trans ((hN ▸ hx : x ∈ sphereProd a ×ˢ univ).1 i₀)
  have hT : N.Fits (lineFun s) T := by
    refine fits_lineFun N hN hs T fun j v hv hlo hhi => ?_
    have h1 := sumSq_nonneg (L (v.1 i₀)).1
    have h2 := sumSq_nonneg (L (v.1 i₀)).2
    have hsv := hsum v hv
    obtain rfl | rfl | rfl : j = (0 : Fin 3) ∨ j = (1 : Fin 3) ∨ j = (2 : Fin 3) := by
      rcases j with ⟨_ | _ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        absurd hj (show ¬ j + 3 < 3 by omega)]
    · change s v ≤ -(2 * r : ℝ) - 3 at hhi
      exact absurd hhi (not_le.2 (lt_of_lt_of_le (by linarith) h2))
    · change (2 / 5 : ℝ) ≤ s v at hlo
      change s v ≤ (3 / 5 : ℝ) at hhi
      obtain ⟨⟨w, w'⟩, horth, hne⟩ := exists_tangent_joinLevel_ne
        (p := ((L (v.1 i₀)).2, (L (v.1 i₀)).1)) ((add_comm _ _).trans hsv)
        (show 0 < s v by linarith) (show s v < 1 by linarith)
      let u : LineSpace a := (Pi.single i₀ (L.symm (w', w)), 0)
      refine ⟨u, ?_, rfl, ?_⟩
      · rw [hN] at hv ⊢
        refine (mem_tangentSpace_sphereProd hv.1).2 fun i => ?_
        by_cases h : i = i₀
        · subst h
          rw [sum_mul_eq_of_sumSq L hL,
            show L (u.1 i) = (w', w) by simp [u]]
          exact (add_comm _ _).trans horth
        · simp [u, h]
      · have hd : fderiv ℝ (fun x : (Fin 2 → ℝ) × (Fin (r + 1) → ℝ) => sumSq x.1)
            ((L (v.1 i₀)).2, (L (v.1 i₀)).1) (w, w') = fderiv ℝ sumSq (L (v.1 i₀)).2 w := by
          rw [show (fun x : (Fin 2 → ℝ) × (Fin (r + 1) → ℝ) => sumSq x.1) =
              sumSq ∘ Prod.fst from rfl,
            fderiv_comp _ (hasFDerivAt_sumSq _).differentiableAt differentiableAt_fst, fderiv_fst]
          rfl
        rw [hd] at hne
        rw [show s = sumSq ∘ K from rfl, fderiv_comp _ (hasFDerivAt_sumSq _).differentiableAt
          K.differentiableAt, K.fderiv]
        show fderiv ℝ sumSq (L (v.1 i₀)).2 (K u) ≠ 0
        rwa [show K u = w by simp [K, u]]
    · change (6 : ℝ) ≤ s v at hlo
      linarith
  have hsl : ∀ x ∈ N.carrier, s x = 0 + 1 * sumSq (L (x.1 i₀)).2 := fun x _ => by
    rw [zero_add, one_mul]
    rfl
  have hsu : ∀ x ∈ N.carrier, s x = 1 + (-1) * sumSq (L' (x.1 i₀)).2 := fun x hx => by
    show s x = 1 + (-1) * sumSq (L (x.1 i₀)).1
    linarith [hsum x hx]
  have hsd := sum_splitDims a i₀
  have h₂ : InvHor C Z (N.cell (lineFun s) (contDiff_lineFun hs)
      (T.select (SimplexCategory.δ 2) (𝟙 _)) (hT.select _ _)) := by
    refine invHor_cell_split_side hC hL (by have := hsd r; omega) hP₂ hM₂ N hN hs one_ne_zero hsl T
      ?_ ?_ ?_ (Or.inl rfl) ?_ ?_ _
    · intro h hh
      change -(2 * r : ℝ) - 3 < 0 + 1 * h
      linarith [hh.1]
    · intro h hh
      change 0 + 1 * h < (6 : ℝ)
      obtain ⟨-, h4⟩ := hh
      norm_num at h4
      linarith
    · intro h hl hh
      change (2 / 5 : ℝ) ≤ 0 + 1 * h at hl
      change 0 + 1 * h ≤ (3 / 5 : ℝ) at hh
      constructor <;> linarith
    · intro y hy h _ he
      obtain ⟨-, hr⟩ := hy 0
      change y 0 < (3 / 5 : ℝ) at hr
      linarith
    · intro j h _ hl hh
      obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · change 0 + 1 * h ≤ -(2 * r : ℝ) - 3 at hh
        linarith
      · change (2 / 5 : ℝ) ≤ 0 + 1 * h at hl
        linarith
  have h₀ : InvHor C Z (N.cell (lineFun s) (contDiff_lineFun hs)
      (T.select (SimplexCategory.δ 0) (𝟙 _)) (hT.select _ _)) := by
    refine invHor_cell_split_side hC hL' (by have := hsd 1; omega) hP₁ hM₁ N hN hs
      (neg_ne_zero.2 one_ne_zero) hsu T ?_ ?_ ?_ (Or.inr rfl) ?_ ?_ _
    · intro h hh
      change -(2 * r : ℝ) - 3 < 1 + -1 * h
      obtain ⟨-, h4⟩ := hh
      push_cast at h4
      linarith
    · intro h hh
      change 1 + -1 * h < (6 : ℝ)
      linarith [hh.1]
    · intro h hl hh
      change (2 / 5 : ℝ) ≤ 1 + -1 * h at hl
      change 1 + -1 * h ≤ (3 / 5 : ℝ) at hh
      constructor <;> linarith
    · intro y hy h _ he
      obtain ⟨hl, -⟩ := hy 0
      change (2 / 5 : ℝ) < y 0 at hl
      linarith
    · intro j h _ hl hh
      obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · change 1 + -1 * h ≤ (3 / 5 : ℝ) at hh
        linarith
      · change (6 : ℝ) ≤ 1 + -1 * h at hl
        linarith
  have h₁ := invHor_horFace_one hC (N.cell (lineFun s) (contDiff_lineFun hs) T hT)
    (by rw [Cell.horFace, StructuredSubset.reindex_cell]; exact h₂)
    (by rw [Cell.horFace, StructuredSubset.reindex_cell]; exact h₀)
  rw [Cell.horFace, StructuredSubset.reindex_cell] at h₁
  have hb : Between s (T.select (SimplexCategory.δ 1) (𝟙 _)) := fun v hv => by
    have := sumSq_nonneg (L (v.1 i₀)).1
    have h2 : 0 ≤ s v := sumSq_nonneg _
    have hs1 := hsum v (hN ▸ hv)
    change -(2 * r : ℝ) - 3 < s v ∧ s v < (6 : ℝ)
    constructor <;> linarith
  exact (invHor_congr hC (piZero_mk_cell_between N hN hs' hs hI hb)).2 h₁

omit [DecidableEq ι] in
/-- **The induction**: if the tori and the middle objects of the cuts, given the smaller
products, have invertible values, so have all closed products of spheres. -/
theorem closedInvertible_of_tori_of_middle (hC : IsSymmetricMonoidalComplete C)
    (hT : ∀ {κ : Type} [Fintype κ] (b : κ → ℕ), (∀ i, b i = 1) → n = ∑ i, b i + 1 →
      ClosedInvertible Z b)
    (hM : ∀ {κ : Type} [Fintype κ] (b : κ → ℕ) (μ : ℕ), n = ∑ i, b i + μ + 2 →
      (∃ i, b i = 1) ∨ μ = 1 → ClosedInvertible Z (middleDims b μ) →
        MiddleInvertible Z b (μ + 1))
    (a : ι → ℕ) (hn : n = ∑ i, a i + 1) : ClosedInvertible Z a := by
  suffices key : ∀ e k, ∀ (κ : Type) [Fintype κ] (b : κ → ℕ), excess b = e →
      Fintype.card κ = k → n = ∑ i, b i + 1 → ClosedInvertible Z b from
    key _ _ ι a rfl rfl hn
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ihe =>
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro κ _ b he hk hn
  classical
  by_cases h1 : ∀ i, b i = 1
  · exact hT b h1 hn
  obtain ⟨i₀, hi₀⟩ := not_forall.1 h1
  have hsum := sum_ne_add b i₀
  rcases Nat.lt_or_ge (b i₀) 1 with h0 | h2
  · have h0 : b i₀ = 0 := by omega
    refine closedInvertible_of_zero hC hn h0 (ihk _ ?_ _ _ ?_ rfl (by omega))
    · rw [← hk]
      exact Fintype.card_subtype_lt (x := i₀) (by simp)
    · have := sum_ne_add (fun i => b i - 1) i₀
      simp only [excess] at he ⊢
      omega
  · obtain ⟨r, hr⟩ : ∃ r, b i₀ = r + 2 := ⟨b i₀ - 2, by omega⟩
    have hd₂ := sum_splitDims b i₀ r
    have hd₁ := sum_splitDims b i₀ 1
    have he₂ := excess_splitDims b i₀ r
    have he₁ := excess_splitDims b i₀ 1
    have hn₂ : n = ∑ o, splitDims b i₀ r o + 2 + 1 := by omega
    have hn₁ : n = ∑ o, splitDims b i₀ 1 o + (r + 1) + 1 := by omega
    refine closedInvertible_of_two_le hC hn hr
      (ihe _ ?_ _ _ _ rfl rfl ?_) (hM _ 1 (by omega) (Or.inr rfl) (ihe _ ?_ _ _ _ rfl rfl ?_))
      (ihe _ ?_ _ _ _ rfl rfl ?_)
      (hM _ r (by omega) (Or.inl ⟨none, rfl⟩) (ihe _ ?_ _ _ _ rfl rfl ?_))
    · rw [excess_withCircles]; omega
    · rw [sum_withCircles]; omega
    · rw [excess_middleDims]; omega
    · rw [sum_middleDims]; omega
    · rw [excess_withCircles]; omega
    · rw [sum_withCircles]; omega
    · rw [excess_middleDims]; omega
    · rw [sum_middleDims]; omega

end HigherBord.Torus
