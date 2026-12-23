import Canon.Geometry.Manifold.MorseTheory.ZPath

/-!
# Reduced Z-paths

A Z-path may begin or end with a constant vertical piece. Such a piece adds nothing to the path: the
same points are passed in the same order without it. Here every Z-path is reduced to one without
constant pieces, with the same ends, and two paths that differ by reparametrisations and by constant
pieces at their ends have equivalent reductions. So every path has exactly one reduced form up to
reparametrisation.
-/

open Set Bundle Manifold

noncomputable section

namespace ComplementaryLemmas

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] {J : ModelWithCorners ℝ EB HB}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {f : TotalSpace F E → ℝ} {ξ : TotalSpace F E → F} {h : B → ℝ} {η : (b : B) → TangentSpace J b}
  {x y : TotalSpace F E}

namespace ZPath

/-- A Z-path is reduced if none of its pieces is constant. -/
def IsReduced (γ : Bundle.ZPath J f ξ h η x y) : Prop :=
  ∀ i, (γ.seg i).lo < (γ.seg i).hi

theorem lo_le_hi (γ : Bundle.ZPath J f ξ h η x y) (i : Fin γ.n) : (γ.seg i).lo ≤ (γ.seg i).hi := by
  rcases hv : γ.vertical i with _ | _
  · exact (γ.horizontal i hv).2.1.le
  · exact (γ.flowLine i hv).1.1.1.1

/-- Only the first and the last piece of a Z-path can be constant. -/
theorem lt_of_ne_ends (γ : Bundle.ZPath J f ξ h η x y) (i : Fin γ.n) (h0 : i.1 ≠ 0)
    (h1 : i.1 + 1 ≠ γ.n) : (γ.seg i).lo < (γ.seg i).hi := by
  rcases hv : γ.vertical i with _ | _
  · exact (γ.horizontal i hv).2.1
  · exact (γ.flowLine i hv).2 h0 h1

/-- A constant piece is vertical. -/
theorem vertical_of_not_lt (γ : Bundle.ZPath J f ξ h η x y) (i : Fin γ.n)
    (hi : ¬ (γ.seg i).lo < (γ.seg i).hi) : γ.vertical i = true := by
  by_contra hv
  exact hi (γ.horizontal i (by simpa using hv)).2.1

open scoped Classical in
/-- The number (`0` or `1`) of constant pieces at the beginning of a Z-path. -/
def head (γ : Bundle.ZPath J f ξ h η x y) : ℕ :=
  if (γ.seg ⟨0, γ.pos⟩).lo < (γ.seg ⟨0, γ.pos⟩).hi then 0 else 1

open scoped Classical in
/-- The number (`0` or `1`) of constant pieces at the end of a Z-path. -/
def tail (γ : Bundle.ZPath J f ξ h η x y) : ℕ :=
  if (γ.seg ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩).lo < (γ.seg ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩).hi
    then 0 else 1

theorem head_le_one (γ : Bundle.ZPath J f ξ h η x y) : head γ ≤ 1 := by
  unfold head; split_ifs <;> simp

theorem tail_le_one (γ : Bundle.ZPath J f ξ h η x y) : tail γ ≤ 1 := by
  unfold tail; split_ifs <;> simp

/-- Some piece is left when the constant ones are dropped. -/
theorem head_add_tail_lt (γ : Bundle.ZPath J f ξ h η x y) : head γ + tail γ < γ.n := by
  have hpos := γ.pos
  rcases (show γ.n = 1 ∨ γ.n = 2 ∨ 3 ≤ γ.n by omega) with h1 | h2 | h3
  · have h := γ.single ⟨0, γ.pos⟩ h1
    have h' : (⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ : Fin γ.n) = ⟨0, γ.pos⟩ := by
      ext; simp [h1]
    rw [head, tail, h', if_pos h]; simpa using γ.pos
  · have h' := γ.alternate ⟨0, γ.pos⟩ ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ (by simp [h2])
    unfold head tail
    split_ifs with ha hb hb
    · omega
    · omega
    · omega
    · rw [vertical_of_not_lt γ _ ha, vertical_of_not_lt γ _ hb] at h'
      simp at h'
  · have := head_le_one γ
    have := tail_le_one γ
    rcases (show γ.n = 2 + 1 ∨ 3 < γ.n by omega) with h | h <;> omega

/-- The pieces that are kept are not constant. -/
theorem lt_of_between (γ : Bundle.ZPath J f ξ h η x y) (i : Fin γ.n) (h0 : head γ ≤ i.1)
    (h1 : i.1 + tail γ < γ.n) : (γ.seg i).lo < (γ.seg i).hi := by
  by_cases hi0 : i.1 = 0
  · by_contra hc
    have : i = ⟨0, γ.pos⟩ := Fin.ext hi0
    rw [head, if_neg (this ▸ hc)] at h0
    omega
  by_cases hi1 : i.1 + 1 = γ.n
  · by_contra hc
    have : i = ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ := Fin.ext (by simp; omega)
    rw [tail, if_neg (this ▸ hc)] at h1
    omega
  exact lt_of_ne_ends γ i hi0 hi1

/-- A constant first piece begins and ends at the same parameter. -/
theorem lo_eq_hi_of_head {γ : Bundle.ZPath J f ξ h η x y} (h0 : head γ ≠ 0) :
    (γ.seg ⟨0, γ.pos⟩).lo = (γ.seg ⟨0, γ.pos⟩).hi :=
  le_antisymm (lo_le_hi γ _) (not_lt.1 fun hlt ↦ h0 (if_pos hlt))

/-- A constant last piece begins and ends at the same parameter. -/
theorem lo_eq_hi_of_tail {γ : Bundle.ZPath J f ξ h η x y} (h0 : tail γ ≠ 0) :
    (γ.seg ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩).lo =
      (γ.seg ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩).hi :=
  le_antisymm (lo_le_hi γ _) (not_lt.1 fun hlt ↦ h0 (if_pos hlt))

/-- The piece after a constant one is not constant. -/
theorem lt_of_succ {γ : Bundle.ZPath J f ξ h η x y} (i j : Fin γ.n) (hij : j.1 = i.1 + 1)
    (hi : ¬ (γ.seg i).lo < (γ.seg i).hi) : (γ.seg j).lo < (γ.seg j).hi := by
  refine (γ.horizontal j ?_).2.1
  rw [γ.alternate i j hij, vertical_of_not_lt γ i hi, Bool.not_true]

/-- The piece before a constant one is not constant. -/
theorem lt_of_pred {γ : Bundle.ZPath J f ξ h η x y} (i j : Fin γ.n) (hij : j.1 = i.1 + 1)
    (hj : ¬ (γ.seg j).lo < (γ.seg j).hi) : (γ.seg i).lo < (γ.seg i).hi := by
  refine (γ.horizontal i ?_).2.1
  have := γ.alternate i j hij
  rw [vertical_of_not_lt γ j hj] at this
  simpa using this.symm

/-- A Z-path without its first `a` and its last `b` pieces, which are constant (`a, b ≤ 1`). -/
def drop (γ : Bundle.ZPath J f ξ h η x y) (a b : ℕ) (ha : a ≤ head γ) (hb : b ≤ tail γ) :
    Bundle.ZPath J f ξ h η x y where
  n := γ.n - a - b
  seg i := γ.seg ⟨i.1 + a, by omega⟩
  vertical i := γ.vertical ⟨i.1 + a, by omega⟩
  pos := by have := head_add_tail_lt γ; omega
  descending i := γ.descending _
  start i hi := by
    by_cases h0 : a = 0
    · exact γ.start _ (by simp [hi, h0])
    · have hle := head_le_one γ
      rw [← γ.chain ⟨0, γ.pos⟩ _ (by simp [hi]; omega), ← lo_eq_hi_of_head (by omega)]
      exact γ.start _ rfl
  finish i hi := by
    have hpos := γ.pos
    have hlt := head_add_tail_lt γ
    by_cases h0 : b = 0
    · exact γ.finish _ (by simp; omega)
    · have hle := tail_le_one γ
      rw [γ.chain _ ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ (by simp; omega),
        lo_eq_hi_of_tail (by omega)]
      exact γ.finish _ (by simp; omega)
  chain i j hij := γ.chain _ _ (by simp [hij]; omega)
  alternate i j hij := γ.alternate _ _ (by simp [hij]; omega)
  flowLine i hi := ⟨(γ.flowLine _ hi).1, fun _ _ ↦ lt_of_ne_ends γ _ (by simp; omega)
    (by simp; omega)⟩
  horizontal i hi := γ.horizontal _ hi
  single i hi := by
    have hpos := γ.pos
    have hlt := head_add_tail_lt γ
    have hle := head_le_one γ
    have hle' := tail_le_one γ
    by_cases h0 : a = 0
    · by_cases h1 : b = 0
      · exact γ.single _ (by omega)
      · exact lt_of_pred _ ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ (by simp; omega)
          (lo_eq_hi_of_tail (by omega)).not_lt
    · exact lt_of_succ ⟨0, γ.pos⟩ _ (by simp; omega) (lo_eq_hi_of_head (by omega)).not_lt

/-- A Z-path without its constant pieces. -/
def reduce (γ : Bundle.ZPath J f ξ h η x y) : Bundle.ZPath J f ξ h η x y :=
  drop γ (head γ) (tail γ) le_rfl le_rfl

theorem isReduced_reduce (γ : Bundle.ZPath J f ξ h η x y) : IsReduced (reduce γ) :=
  fun i ↦ lt_of_between γ _ (by simp) (by have := i.2; simp [reduce, drop] at this ⊢; omega)

theorem head_eq_zero {γ : Bundle.ZPath J f ξ h η x y} (hγ : IsReduced γ) : head γ = 0 :=
  if_pos (hγ _)

theorem tail_eq_zero {γ : Bundle.ZPath J f ξ h η x y} (hγ : IsReduced γ) : tail γ = 0 :=
  if_pos (hγ _)

/-- Equivalent segments are both constant or both not. -/
theorem lt_iff_of_reparam {Y : Type*} {σ τ : PathSegment Y} (hστ : σ.Reparam τ) :
    σ.lo < σ.hi ↔ τ.lo < τ.hi := by
  obtain ⟨φ, hmono, himage, -⟩ := hστ
  have key : ∀ a b : ℝ, a < b ↔ (Icc a b).Nontrivial := fun a b ↦
    ⟨fun hab ↦ ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩,
      fun ⟨c, hc, d, hd, hcd⟩ ↦ by
        by_contra hab
        exact hcd (le_antisymm (hc.2.trans ((not_lt.1 hab).trans hd.1))
          (hd.2.trans ((not_lt.1 hab).trans hc.1)))⟩
  rw [key, key, ← himage]
  exact ⟨fun hn ↦ nontrivial_of_image _ _ hn, fun hn ↦ hn.image_of_injOn hmono.injOn⟩

theorem reparam_refl {Y : Type*} (σ : PathSegment Y) : σ.Reparam σ :=
  ⟨id, strictMonoOn_id, image_id _, fun _ _ ↦ rfl⟩

theorem reparam_trans {Y : Type*} {σ τ ρ : PathSegment Y} (h₁ : σ.Reparam τ) (h₂ : τ.Reparam ρ) :
    σ.Reparam ρ := by
  obtain ⟨φ, hφ, himφ, heφ⟩ := h₁
  obtain ⟨ψ, hψ, himψ, heψ⟩ := h₂
  have hmaps : MapsTo ψ (Icc ρ.lo ρ.hi) (Icc τ.lo τ.hi) := fun T hT ↦
    himψ ▸ mem_image_of_mem ψ hT
  refine ⟨φ ∘ ψ, hφ.comp hψ hmaps, by rw [image_comp, himψ, himφ], fun T hT ↦ ?_⟩
  rw [heψ T hT, heφ _ (hmaps hT), Function.comp_apply]

theorem reparam_symm {Y : Type*} {σ τ : PathSegment Y} (h₁ : σ.Reparam τ) : τ.Reparam σ := by
  obtain ⟨φ, hφ, himφ, heφ⟩ := h₁
  have hbij : BijOn φ (Icc τ.lo τ.hi) (Icc σ.lo σ.hi) :=
    ⟨fun T hT ↦ himφ ▸ mem_image_of_mem φ hT, hφ.injOn, himφ.ge⟩
  have hinv := hbij.invOn_invFunOn
  have hmaps : MapsTo (Function.invFunOn φ (Icc τ.lo τ.hi)) (Icc σ.lo σ.hi) (Icc τ.lo τ.hi) :=
    hbij.surjOn.mapsTo_invFunOn
  refine ⟨Function.invFunOn φ (Icc τ.lo τ.hi), ?_, ?_, fun T hT ↦ ?_⟩
  · intro S hS T hT hST
    by_contra hle
    have := hφ.monotoneOn (hmaps hT) (hmaps hS) (not_lt.1 hle)
    rw [hinv.2 hS, hinv.2 hT] at this
    exact absurd this (not_le.2 hST)
  · exact subset_antisymm hmaps.image_subset fun T hT ↦ ⟨φ T, hbij.mapsTo hT, hinv.1 hT⟩
  · rw [heφ _ (hmaps hT), hinv.2 hT]

theorem equivalent_refl (γ : Bundle.ZPath J f ξ h η x y) : γ.Equivalent γ :=
  ⟨rfl, fun _ ↦ reparam_refl _⟩

theorem equivalent_symm {γ γ' : Bundle.ZPath J f ξ h η x y} (hγ : γ.Equivalent γ') :
    γ'.Equivalent γ := by
  obtain ⟨e, he⟩ := hγ
  refine ⟨e.symm, fun i ↦ ?_⟩
  simpa using reparam_symm (he (Fin.cast e.symm i))

theorem equivalent_trans {γ γ' γ'' : Bundle.ZPath J f ξ h η x y} (h₁ : γ.Equivalent γ')
    (h₂ : γ'.Equivalent γ'') : γ.Equivalent γ'' := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨e', he'⟩ := h₂
  exact ⟨e.trans e', fun i ↦ reparam_trans (he i) (he' (Fin.cast e i))⟩

/-- Two paths have the same class exactly if they are equivalent. -/
theorem quot_mk_eq_iff {γ γ' : Bundle.ZPath J f ξ h η x y} :
    Quot.mk (fun γ γ' : Bundle.ZPath J f ξ h η x y ↦ γ.Equivalent γ') γ = Quot.mk _ γ' ↔
      γ.Equivalent γ' := by
  refine ⟨fun he ↦ ?_, fun he ↦ Quot.sound he⟩
  have := Quot.eqvGen_exact he
  clear he
  induction this with
  | rel _ _ he => exact he
  | refl => exact equivalent_refl _
  | symm _ _ _ ih => exact equivalent_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact equivalent_trans ih₁ ih₂

/-- `γ'` is `γ` without its first piece, which is constant. -/
def DropsFirst (γ γ' : Bundle.ZPath J f ξ h η x y) : Prop :=
  ∃ e : γ.n = γ'.n + 1, ¬ (γ.seg ⟨0, γ.pos⟩).lo < (γ.seg ⟨0, γ.pos⟩).hi ∧
    ∀ i : Fin γ'.n, (γ.seg (Fin.cast e.symm i.succ)).Reparam (γ'.seg i)

/-- `γ'` is `γ` without its last piece, which is constant. -/
def DropsLast (γ γ' : Bundle.ZPath J f ξ h η x y) : Prop :=
  ∃ e : γ.n = γ'.n + 1,
    ¬ (γ.seg (Fin.cast e.symm (Fin.last _))).lo < (γ.seg (Fin.cast e.symm (Fin.last _))).hi ∧
    ∀ i : Fin γ'.n, (γ.seg (Fin.cast e.symm i.castSucc)).Reparam (γ'.seg i)

/-- Two Z-paths are the same up to constant pieces if one comes from the other by
reparametrisations and by dropping and adding constant pieces at the ends. -/
inductive SamePath : Bundle.ZPath J f ξ h η x y → Bundle.ZPath J f ξ h η x y → Prop
  | equivalent {γ γ'} : γ.Equivalent γ' → SamePath γ γ'
  | dropsFirst {γ γ'} : DropsFirst γ γ' → SamePath γ γ'
  | dropsLast {γ γ'} : DropsLast γ γ' → SamePath γ γ'
  | symm {γ γ'} : SamePath γ γ' → SamePath γ' γ
  | trans {γ γ' γ''} : SamePath γ γ' → SamePath γ' γ'' → SamePath γ γ''

theorem head_eq_of_reparam {γ γ' : Bundle.ZPath J f ξ h η x y}
    (hs : (γ.seg ⟨0, γ.pos⟩).Reparam (γ'.seg ⟨0, γ'.pos⟩)) : head γ = head γ' := by
  unfold head
  simp only [lt_iff_of_reparam hs]

theorem tail_eq_of_reparam {γ γ' : Bundle.ZPath J f ξ h η x y}
    (hs : (γ.seg ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩).Reparam
      (γ'.seg ⟨γ'.n - 1, Nat.sub_lt γ'.pos one_pos⟩)) : tail γ = tail γ' := by
  unfold tail
  simp only [lt_iff_of_reparam hs]

/-- If the pieces of two paths agree after a shift, and the same pieces are kept, then the reduced
paths are equivalent. -/
theorem reduce_equivalent_of_shift {γ γ' : Bundle.ZPath J f ξ h η x y} (a : ℕ)
    (hhead : head γ = head γ' + a) (hn : γ.n - tail γ = γ'.n - tail γ' + a)
    (hs : ∀ (i : Fin γ'.n) (hi : i.1 + a < γ.n), (γ.seg ⟨i.1 + a, hi⟩).Reparam (γ'.seg i)) :
    (reduce γ).Equivalent (reduce γ') := by
  have h₁ := head_add_tail_lt γ
  have h₂ := head_add_tail_lt γ'
  refine ⟨by simp only [reduce, drop]; omega, fun i ↦ ?_⟩
  have hi : i.1 < γ.n - head γ - tail γ := i.2
  have := hs ⟨i.1 + head γ', by omega⟩ (by simp; omega)
  simp only [reduce, drop]
  convert this using 3
  · simp; omega
  · rfl

/-- Reducing does not see constant pieces and reparametrisations. -/
theorem reduce_equivalent_of_samePath {γ γ' : Bundle.ZPath J f ξ h η x y} (hγ : SamePath γ γ') :
    (reduce γ).Equivalent (reduce γ') := by
  induction hγ with
  | @equivalent γ γ' hγ =>
    obtain ⟨e, he⟩ := hγ
    have hh : head γ = head γ' := head_eq_of_reparam (he ⟨0, γ.pos⟩)
    have ht : tail γ = tail γ' := by
      refine tail_eq_of_reparam ?_
      convert he ⟨γ.n - 1, Nat.sub_lt γ.pos one_pos⟩ using 3
      simp [e]
    exact reduce_equivalent_of_shift 0 (by omega) (by omega) fun i hi ↦ he ⟨i.1, hi⟩
  | @dropsFirst γ γ' hγ =>
    obtain ⟨e, hc, he⟩ := hγ
    have hpos := γ'.pos
    have hh : head γ = 1 := if_neg hc
    have hh' : head γ' = 0 :=
      if_pos ((lt_iff_of_reparam (he ⟨0, hpos⟩)).1 (lt_of_succ ⟨0, γ.pos⟩ _ (by simp) hc))
    have ht : tail γ = tail γ' := by
      refine tail_eq_of_reparam ?_
      convert he ⟨γ'.n - 1, Nat.sub_lt hpos one_pos⟩ using 3
      simp [e]; omega
    exact reduce_equivalent_of_shift 1 (by omega) (by have := tail_le_one γ'; omega)
      fun i hi ↦ he i
  | @dropsLast γ γ' hγ =>
    obtain ⟨e, hc, he⟩ := hγ
    have hpos := γ'.pos
    have ht : tail γ = 1 := by
      refine if_neg fun hlt ↦ hc ?_
      convert hlt using 4 <;> simp [e]
    have ht' : tail γ' = 0 :=
      if_pos ((lt_iff_of_reparam (he ⟨γ'.n - 1, Nat.sub_lt hpos one_pos⟩)).1
        (lt_of_pred _ _ (by simp; omega) hc))
    have hh : head γ = head γ' := head_eq_of_reparam (he ⟨0, hpos⟩)
    exact reduce_equivalent_of_shift 0 (by omega) (by omega) fun i hi ↦ he i
  | symm _ ih => exact equivalent_symm ih
  | trans _ _ ih₁ ih₂ => exact equivalent_trans ih₁ ih₂

/-- A reduced path is its own reduction, up to reparametrisation. -/
theorem reduce_equivalent_self {γ : Bundle.ZPath J f ξ h η x y} (hγ : IsReduced γ) :
    (reduce γ).Equivalent γ := by
  refine ⟨by simp only [reduce, drop, head_eq_zero hγ, tail_eq_zero hγ, Nat.sub_zero], fun i ↦ ?_⟩
  simp only [reduce, drop, head_eq_zero hγ]
  exact reparam_refl _

/-- A path and its reduction are the same up to constant pieces. -/
theorem samePath_reduce (γ : Bundle.ZPath J f ξ h η x y) : SamePath γ (reduce γ) := by
  have hpos := γ.pos
  have hlt := head_add_tail_lt γ
  have hle := head_le_one γ
  have hle' := tail_le_one γ
  have first : SamePath γ (drop γ (head γ) 0 le_rfl (Nat.zero_le _)) := by
    by_cases h0 : head γ = 0
    · refine .equivalent ⟨by simp [drop, h0], fun i ↦ ?_⟩
      simp only [drop, h0]
      exact reparam_refl _
    · refine .dropsFirst ⟨by simp [drop]; omega, (lo_eq_hi_of_head h0).not_lt, fun i ↦ ?_⟩
      have hi : i.1 + head γ = i.1 + 1 := by omega
      simp only [drop, hi]
      exact reparam_refl _
  refine first.trans ?_
  by_cases h0 : tail γ = 0
  · exact .equivalent ⟨by simp [reduce, drop, h0], fun i ↦ reparam_refl _⟩
  · refine .dropsLast ⟨by simp [reduce, drop]; omega, ?_, fun i ↦ ?_⟩
    · have hi : ∀ (k : ℕ) (hk : k < γ.n), k = γ.n - 1 →
          ¬ (γ.seg ⟨k, hk⟩).lo < (γ.seg ⟨k, hk⟩).hi := by
        rintro k hk rfl
        exact (lo_eq_hi_of_tail h0).not_lt
      exact hi _ _ (show γ.n - head γ - tail γ + head γ = γ.n - 1 by omega)
    · exact reparam_refl _

/-- Two paths are the same up to constant pieces exactly if their reductions are equivalent. -/
theorem samePath_iff {γ γ' : Bundle.ZPath J f ξ h η x y} :
    SamePath γ γ' ↔ (reduce γ).Equivalent (reduce γ') :=
  ⟨reduce_equivalent_of_samePath, fun hr ↦
    (samePath_reduce γ).trans ((SamePath.equivalent hr).trans (samePath_reduce γ').symm)⟩

/-- Every path that starts with a horizontal piece also occurs with a constant vertical piece in
front. -/
theorem exists_dropsFirst (γ : Bundle.ZPath J f ξ h η x y) (hv : γ.vertical ⟨0, γ.pos⟩ = false) :
    ∃ γ' : Bundle.ZPath J f ξ h η x y, DropsFirst γ' γ := by
  let c : PathSegment (TotalSpace F E) := ⟨0, 0, fun _ ↦ x⟩
  have hc : c.IsFlowLine ξ :=
    ⟨⟨⟨le_rfl, by simpa only [c, Icc_self] using continuousOn_singleton _ _,
      by simpa only [c, Icc_self] using injOn_singleton _ _⟩, x.proj, fun _ _ ↦ rfl⟩,
      ⟨contMDiffOn_const (c := trivializationCoord x), fun h0 ↦ absurd h0 (lt_irrefl _)⟩,
      fun T hT ↦ absurd (hT.1.trans hT.2) (lt_irrefl _)⟩
  suffices hγ' : ∃ γ' : Bundle.ZPath J f ξ h η x y, ∃ e : γ'.n = γ.n + 1,
      ∀ i, γ'.seg (Fin.cast e.symm i) = (Fin.cons c γ.seg : Fin (γ.n + 1) → _) i by
    obtain ⟨γ', e, he⟩ := hγ'
    refine ⟨γ', e, ?_, fun i ↦ ?_⟩
    · rw [show (⟨0, γ'.pos⟩ : Fin γ'.n) = Fin.cast e.symm 0 from rfl, he 0]
      exact lt_irrefl (0 : ℝ)
    · rw [he i.succ]
      exact reparam_refl _
  refine ⟨⟨γ.n + 1, Fin.cons c γ.seg, Fin.cons true γ.vertical, Nat.succ_pos _, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, rfl, fun _ ↦ rfl⟩
  · intro i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact le_rfl
    · exact γ.descending i
  · intro i hi
    obtain rfl : i = 0 := Fin.ext hi
    rfl
  · intro i
    refine Fin.cases (fun hi ↦ ?_) (fun i hi ↦ ?_) i
    · have := γ.pos
      simp at hi
      omega
    · exact γ.finish i (by simpa using hi)
  · intro i j
    refine Fin.cases (fun hij ↦ ?_) (fun j hij ↦ ?_) j
    · simp at hij
    · refine Fin.cases (fun hij ↦ ?_) (fun i hij ↦ ?_) i hij
      · exact (γ.start j (by simpa using hij)).symm
      · exact γ.chain i j (by simpa using hij)
  · intro i j
    refine Fin.cases (fun hij ↦ ?_) (fun j hij ↦ ?_) j
    · simp at hij
    · refine Fin.cases (fun hij ↦ ?_) (fun i hij ↦ ?_) i hij
      · obtain rfl : j = ⟨0, γ.pos⟩ := Fin.ext (by simpa using hij)
        exact hv
      · exact γ.alternate i j (by simpa using hij)
  · intro i
    refine Fin.cases (fun _ ↦ ?_) (fun i hi ↦ ?_) i
    · exact ⟨hc, fun h0 ↦ absurd rfl h0⟩
    · refine ⟨(γ.flowLine i hi).1, fun _ h1 ↦ ?_⟩
      refine (γ.flowLine i hi).2 (fun h0 ↦ ?_) (by simpa using h1)
      obtain rfl : i = ⟨0, γ.pos⟩ := Fin.ext h0
      exact absurd (hv.symm.trans hi) (by decide)
  · intro i
    refine Fin.cases (fun hi ↦ ?_) (fun i hi ↦ ?_) i
    · exact absurd hi (by simp)
    · exact γ.horizontal i hi
  · intro i hi
    have := γ.pos
    omega

theorem not_equivalent_of_dropsFirst {γ γ' : Bundle.ZPath J f ξ h η x y} (hγ : DropsFirst γ γ') :
    ¬ γ.Equivalent γ' := fun he ↦ by
  obtain ⟨e, -⟩ := hγ
  obtain ⟨e', -⟩ := he
  omega

end ZPath

end ComplementaryLemmas
