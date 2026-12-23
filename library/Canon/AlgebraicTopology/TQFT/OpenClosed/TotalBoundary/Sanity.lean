import Canon.AlgebraicTopology.TQFT.OpenClosed.TotalBoundary

open DirectSum OpenClosedTFT

noncomputable section

universe v w

namespace OpenClosedTotalBoundarySanity

variable {L : Type w} {H : L → L → Type v} [∀ a b, AddCommGroup (H a b)] [∀ a b, Module ℂ (H a b)]

set_option hygiene false in
/-- The inclusion of the sector `H_ab` in `H_o`. -/
local notation "ι[" a ", " b "]" => lof ℂ (L × L) (fun p => H p.1 p.2) (a, b)

section Helpers

variable [DecidableEq L]

/-- The component of an inclusion at another index vanishes. -/
lemma component_lof_ne (i j : L × L) (h : j ≠ i) (x : H j.1 j.2) :
    component ℂ (L × L) (fun p => H p.1 p.2) i (lof ℂ (L × L) (fun p => H p.1 p.2) j x) = 0 := by
  rw [component.of, dif_neg h]

/-- `B` on composable pure states. -/
lemma product_same (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (a b c : L) (x : H a b)
    (y : H b c) : totalBoundaryProduct B (ι[a, b] x) (ι[b, c] y) = ι[a, c] (B a b c x y) := by
  simp only [totalBoundaryProduct, toModule_lof, LinearMap.flip_apply]
  rw [dif_pos trivial]
  rfl

/-- `B` on non-composable pure states. -/
lemma product_ne (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (a b b' c : L) (hb : b ≠ b')
    (x : H a b) (y : H b' c) : totalBoundaryProduct B (ι[a, b] x) (ι[b', c] y) = 0 := by
  simp only [totalBoundaryProduct, toModule_lof, LinearMap.flip_apply]
  rw [dif_neg hb]
  rfl

/-- `ρ` on matching pure states. -/
lemma metric_same (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a b : L) (x : H a b) (y : H b a) :
    totalBoundaryMetric ρ (ι[a, b] x) (ι[b, a] y) = ρ a b x y := by
  simp only [totalBoundaryMetric, toModule_lof, LinearMap.flip_apply, Prod.swap_prod_mk]
  rw [dif_pos trivial]

/-- `ρ` on non-matching pure states. -/
lemma metric_ne (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a b c d : L) (h : (b, a) ≠ (c, d))
    (x : H a b) (y : H c d) : totalBoundaryMetric ρ (ι[a, b] x) (ι[c, d] y) = 0 := by
  simp only [totalBoundaryMetric, toModule_lof, LinearMap.flip_apply, Prod.swap_prod_mk]
  rw [dif_neg h]
  rfl

/-- `Σ_a g(a)` on a diagonal sector. -/
lemma diag_same {N : Type*} [AddCommGroup N] [Module ℂ N] (g : ∀ a, H a a →ₗ[ℂ] N) (a : L)
    (x : H a a) : totalDiagonalMap g (ι[a, a] x) = g a x := by
  simp only [totalDiagonalMap, toModule_lof]
  rw [dif_pos trivial]

/-- `Σ_a g(a)` on an off-diagonal sector. -/
lemma diag_ne {N : Type*} [AddCommGroup N] [Module ℂ N] (g : ∀ a, H a a →ₗ[ℂ] N) (a b : L)
    (h : a ≠ b) (x : H a b) : totalDiagonalMap g (ι[a, b] x) = 0 := by
  simp only [totalDiagonalMap, toModule_lof]
  rw [dif_neg h]
  rfl

end Helpers

/-- With no boundary labels the total boundary space is zero. -/
theorem totalBoundarySpace_subsingleton [IsEmpty L] : Subsingleton (TotalBoundarySpace H) :=
  ⟨fun _ _ => ext_component ℂ fun p => (IsEmpty.false p.1).elim⟩

/-- `H_ab` and `H_ba` are different summands: an `H_ab` state has no `H_ba` component, `a ≠ b`. -/
theorem component_swap_lof [DecidableEq L] (a b : L) (h : a ≠ b) (x : H a b) :
    component ℂ (L × L) (fun p => H p.1 p.2) (b, a) (ι[a, b] x) = 0 :=
  component_lof_ne (b, a) (a, b) (fun e => h (Prod.ext_iff.1 e).1) x

/-- Every sector, off-diagonal ones included, embeds in the total boundary space. -/
theorem lof_injective [DecidableEq L] (a b : L) :
    Function.Injective (ι[a, b] : H a b →ₗ[ℂ] TotalBoundarySpace H) := fun x y h => by
  simpa only [component.lof_self] using
    congrArg (component ℂ (L × L) (fun p => H p.1 p.2) (a, b)) h

/-- A diagonal sector lies in `H_d`. -/
theorem lof_mem_diagonalSubspace [DecidableEq L] (a : L) (x : H a a) :
    ι[a, a] x ∈ diagonalSubspace H := by
  simp only [diagonalSubspace, Submodule.mem_iInf, LinearMap.mem_ker]
  exact fun p hp => component_lof_ne p (a, a) (fun e => hp (by subst e; rfl)) x

/-- A nonzero off-diagonal state does not lie in `H_d`. -/
theorem lof_not_mem_diagonalSubspace [DecidableEq L] (a b : L) (h : a ≠ b) (x : H a b)
    (hx : x ≠ 0) : ι[a, b] x ∉ diagonalSubspace H := by
  simp only [diagonalSubspace, Submodule.mem_iInf, LinearMap.mem_ker, not_forall]
  exact ⟨(a, b), h, by rwa [component.lof_self]⟩

variable [DecidableEq L]

/-- `B(ψ₁^ab, ψ₂^bc) = B(abc)(ψ₁, ψ₂) ∈ H_ac`: the left factor's source label is kept. -/
theorem totalBoundaryProduct_lof_lof (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (a b c : L)
    (x : H a b) (y : H b c) :
    totalBoundaryProduct B (ι[a, b] x) (ι[b, c] y) = ι[a, c] (B a b c x y) :=
  product_same B a b c x y

/-- Non-composable pure states multiply to zero. -/
theorem totalBoundaryProduct_lof_lof_of_ne (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (a b b' c : L) (hb : b ≠ b') (x : H a b) (y : H b' c) :
    totalBoundaryProduct B (ι[a, b] x) (ι[b', c] y) = 0 :=
  product_ne B a b b' c hb x y

/-- `ρ(ψ₁^ab, ψ₂^ba) = ρ(ab)(ψ₁, ψ₂)`, in that order. -/
theorem totalBoundaryMetric_lof_lof (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a b : L) (x : H a b)
    (y : H b a) : totalBoundaryMetric ρ (ι[a, b] x) (ι[b, a] y) = ρ a b x y :=
  metric_same ρ a b x y

/-- `ρ` vanishes on pure states with `(a₂, b₂) ≠ (b₁, a₁)`. -/
theorem totalBoundaryMetric_lof_lof_of_ne (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a b c d : L)
    (h : (b, a) ≠ (c, d)) (x : H a b) (y : H c d) :
    totalBoundaryMetric ρ (ι[a, b] x) (ι[c, d] y) = 0 :=
  metric_ne ρ a b c d h x y

/-- `Tr` vanishes on every off-diagonal sector. -/
theorem totalBoundaryTrace_lof_of_ne (θ : ∀ a, H a a →ₗ[ℂ] ℂ) (a b : L) (h : a ≠ b) (x : H a b) :
    totalBoundaryTrace θ (ι[a, b] x) = 0 :=
  diag_ne θ a b h x

/-- If `ρ(ab)(ψ₁, ψ₂) = Tr_a(B(aba)(ψ₁, ψ₂))` in every sector, then `ρ(ψ₁, ψ₂) = Tr(B(ψ₁, ψ₂))` on
all of `H_o`. -/
theorem totalBoundaryMetric_eq_trace_product (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ)
    (θ : ∀ a, H a a →ₗ[ℂ] ℂ) (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (h : ∀ a b (x : H a b) (y : H b a), ρ a b x y = θ a (B a b a x y))
    (ψ₁ ψ₂ : TotalBoundarySpace H) :
    totalBoundaryMetric ρ ψ₁ ψ₂ = totalBoundaryTrace θ (totalBoundaryProduct B ψ₁ ψ₂) := by
  suffices hm : totalBoundaryMetric ρ = (totalBoundaryProduct B).compr₂ (totalBoundaryTrace θ) by
    rw [hm, LinearMap.compr₂_apply]
  refine linearMap_ext ℂ fun p => LinearMap.ext fun x => linearMap_ext ℂ fun q =>
    LinearMap.ext fun y => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [LinearMap.comp_apply, LinearMap.compr₂_apply]
  by_cases hc : b = c
  · subst hc
    rw [product_same]
    by_cases hd : a = d
    · subst hd
      rw [metric_same, totalBoundaryTrace, diag_same, h]
    · rw [metric_ne ρ a b b d (fun e => hd (Prod.ext_iff.1 e).2), totalBoundaryTrace,
        diag_ne θ a d hd]
  · rw [metric_ne ρ a b c d (fun e => hc (Prod.ext_iff.1 e).1), product_ne B a b c d hc, map_zero]

/-- `⟨ψ₁^ab, ψ₂^bc, ψ₃^ca⟩ = Tr_a(B(aca)(B(abc)(ψ₁, ψ₂), ψ₃))`. -/
theorem totalBoundaryCorrelator_lof (θ : ∀ a, H a a →ₗ[ℂ] ℂ)
    (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (a b c : L) (x : H a b) (y : H b c) (z : H c a) :
    totalBoundaryCorrelator θ B (ι[a, b] x) (ι[b, c] y) (ι[c, a] z) =
      θ a (B a c a (B a b c x y) z) := by
  rw [totalBoundaryCorrelator, product_same, product_same, totalBoundaryTrace, diag_same]

/-- The correlator vanishes when `b₃ ≠ a₁` although `b₁ = a₂`, `b₂ = a₃`. -/
theorem totalBoundaryCorrelator_lof_of_ne (θ : ∀ a, H a a →ₗ[ℂ] ℂ)
    (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (a b c d : L) (h : a ≠ d) (x : H a b)
    (y : H b c) (z : H c d) :
    totalBoundaryCorrelator θ B (ι[a, b] x) (ι[b, c] y) (ι[c, d] z) = 0 := by
  rw [totalBoundaryCorrelator, product_same, product_same, totalBoundaryTrace, diag_ne θ a d h]

variable [Fintype L]

/-- `B(ψ, |0⟩_o) = ψ` on all of `H_o`, given `B(abb)(ψ, |0⟩_b) = ψ` sector-wise. -/
theorem totalBoundaryProduct_vacuum_right (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (v : ∀ a, H a a) (hv : ∀ a b (x : H a b), B a b b x (v b) = x) (ψ : TotalBoundarySpace H) :
    totalBoundaryProduct B ψ (totalBoundaryVacuum v) = ψ := by
  suffices hm : (totalBoundaryProduct B).flip (totalBoundaryVacuum v) = LinearMap.id from
    LinearMap.congr_fun hm ψ
  refine linearMap_ext ℂ fun p => LinearMap.ext fun x => ?_
  obtain ⟨a, b⟩ := p
  simp only [LinearMap.comp_apply, LinearMap.id_apply, totalBoundaryVacuum, map_sum,
    LinearMap.sum_apply, LinearMap.flip_apply]
  rw [Finset.sum_eq_single b (fun c _ hc => product_ne B a b c c (Ne.symm hc) x (v c))
    (fun hb => absurd (Finset.mem_univ b) hb), product_same, hv]

/-- `B(|0⟩_o, ψ) = ψ` on all of `H_o`, given `B(aab)(|0⟩_a, ψ) = ψ` sector-wise. -/
theorem totalBoundaryProduct_vacuum_left (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (v : ∀ a, H a a) (hv : ∀ a b (x : H a b), B a a b (v a) x = x) (ψ : TotalBoundarySpace H) :
    totalBoundaryProduct B (totalBoundaryVacuum v) ψ = ψ := by
  suffices hm : totalBoundaryProduct B (totalBoundaryVacuum v) = LinearMap.id from
    LinearMap.congr_fun hm ψ
  refine linearMap_ext ℂ fun p => LinearMap.ext fun x => ?_
  obtain ⟨a, b⟩ := p
  simp only [LinearMap.comp_apply, LinearMap.id_apply, totalBoundaryVacuum, map_sum,
    LinearMap.sum_apply]
  rw [Finset.sum_eq_single a (fun c _ hc => product_ne B c c a b hc (v c) x)
    (fun ha => absurd (Finset.mem_univ a) ha), product_same, hv]

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The `H_ab` component of `e(φ)`. -/
lemma component_totalBulkBoundaryMap (e : ∀ a, M →ₗ[ℂ] H a a) (φ : M) (p : L × L) :
    component ℂ (L × L) (fun p => H p.1 p.2) p (totalBulkBoundaryMap e φ) =
      if h : p.1 = p.2 then Eq.rec (motive := fun x _ => H p.1 x) (e p.1 φ) h else 0 := by
  obtain ⟨a, b⟩ := p
  by_cases hab : a = b
  · subst hab
    rw [dif_pos rfl]
    simp only [totalBulkBoundaryMap, LinearMap.sum_apply, LinearMap.comp_apply,
      map_sum]
    rw [Finset.sum_eq_single a
      (fun c _ hc => component_lof_ne (a, a) (c, c) (fun e => hc (Prod.ext_iff.1 e).1) _)
      (fun ha => absurd (Finset.mem_univ a) ha), component.lof_self]
  · rw [dif_neg hab]
    simp only [totalBulkBoundaryMap, LinearMap.sum_apply, LinearMap.comp_apply,
      map_sum]
    exact Finset.sum_eq_zero fun c _ => component_lof_ne (a, b) (c, c)
      (fun e => hab ((Prod.ext_iff.1 e).1.symm.trans (Prod.ext_iff.1 e).2)) _

/-- The `H_aa` component of `e(φ)` is `e(a)φ`. -/
theorem component_totalBulkBoundaryMap_diag (e : ∀ a, M →ₗ[ℂ] H a a) (φ : M) (a : L) :
    component ℂ (L × L) (fun p => H p.1 p.2) (a, a) (totalBulkBoundaryMap e φ) = e a φ := by
  rw [component_totalBulkBoundaryMap, dif_pos rfl]

/-- `e` lands in the diagonal subspace. -/
theorem totalBulkBoundaryMap_mem_diagonalSubspace (e : ∀ a, M →ₗ[ℂ] H a a) (φ : M) :
    totalBulkBoundaryMap e φ ∈ diagonalSubspace H := by
  simp only [diagonalSubspace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro p hp
  rw [component_totalBulkBoundaryMap, dif_neg hp]

/-- `e` preserves units: `e(a)|0⟩ = |0⟩_a` for all `a` gives `e|0⟩ = |0⟩_o`. -/
theorem totalBulkBoundaryMap_vacuum (e : ∀ a, M →ₗ[ℂ] H a a) (v : ∀ a, H a a) (v₀ : M)
    (hv : ∀ a, e a v₀ = v a) : totalBulkBoundaryMap e v₀ = totalBoundaryVacuum v := by
  simp only [totalBulkBoundaryMap, totalBoundaryVacuum, LinearMap.sum_apply,
    LinearMap.comp_apply, hv]

/-- `φ · ψ^bc = B(bbc)(e(b)φ, ψ)`: the bulk acts on the left, through the `H_bb` component. -/
theorem bulkAction_lof (e : ∀ a, M →ₗ[ℂ] H a a) (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (φ : M) (b c : L) (y : H b c) :
    bulkAction e B φ (ι[b, c] y) = ι[b, c] (B b b c (e b φ) y) := by
  simp only [bulkAction, LinearMap.comp_apply, totalBulkBoundaryMap, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single b (fun a _ ha => product_ne B a a b c ha (e a φ) y)
    (fun hb => absurd (Finset.mem_univ b) hb), product_same]

/-- The bulk vacuum acts as the identity, given the sector-wise left unit laws. -/
theorem bulkAction_vacuum (e : ∀ a, M →ₗ[ℂ] H a a) (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (v : ∀ a, H a a) (v₀ : M) (he : ∀ a, e a v₀ = v a)
    (hv : ∀ a b (x : H a b), B a a b (v a) x = x) (ψ : TotalBoundarySpace H) :
    bulkAction e B v₀ ψ = ψ := by
  rw [bulkAction, LinearMap.comp_apply, totalBulkBoundaryMap_vacuum e v v₀ he,
    totalBoundaryProduct_vacuum_left B v hv]

omit [Fintype L] in
/-- `f` restricts to `f(a)` on the diagonal sector `H_aa`. -/
theorem totalBoundaryBulkMap_lof (f : ∀ a, H a a →ₗ[ℂ] M) (a : L) (x : H a a) :
    totalBoundaryBulkMap f ⟨ι[a, a] x, lof_mem_diagonalSubspace a x⟩ = f a x := by
  rw [totalBoundaryBulkMap, LinearMap.domRestrict_apply, diag_same]

/-- `f(e(φ)) = Σ_a f(a)(e(a)φ)`. -/
theorem totalBoundaryBulkMap_totalBulkBoundaryMap (f : ∀ a, H a a →ₗ[ℂ] M)
    (e : ∀ a, M →ₗ[ℂ] H a a) (φ : M) :
    totalBoundaryBulkMap f
      ⟨totalBulkBoundaryMap e φ, totalBulkBoundaryMap_mem_diagonalSubspace e φ⟩ =
      ∑ a, f a (e a φ) := by
  simp only [totalBoundaryBulkMap, LinearMap.domRestrict_apply, totalBulkBoundaryMap,
    LinearMap.sum_apply, LinearMap.comp_apply, map_sum, diag_same]

omit [Fintype L] in
/-- `Σ_a f(a)` vanishes on the off-diagonal sectors of `H_o`. -/
theorem totalDiagonalMap_lof_of_ne (f : ∀ a, H a a →ₗ[ℂ] M) (a b : L) (h : a ≠ b) (x : H a b) :
    totalDiagonalMap f (ι[a, b] x) = 0 :=
  diag_ne f a b h x

end OpenClosedTotalBoundarySanity
