import Canon.Lemmas.ClassicalLanglands.DeRham.Coregular
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# De Rham complexes of coregular triangular frames are exact

Let `b` be a basis of a Lie–Rinehart ring in which the bracket of a vector with an earlier one lies
in the span of the vectors before the first. Let `N` be a module with a flat connection in which
each covariant derivative maps the joint kernel of the earlier ones onto itself. Then every closed
form of positive degree is exact. For nilpotent Lie algebras there are such bases.

## Main results

* `ClassicalLanglands.DeRhamForm.exists_diff_eq_of_isCoregular`
* `ClassicalLanglands.DeRhamForm.exists_diff_eq_of_triangular`
-/

universe u v w

noncomputable section

namespace ClassicalLanglands.DeRhamForm

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] {N : Type w}
  [AddCommGroup N] [Module A N] {S : Submodule A L} {x : L} {p : ℕ}

/-- The form vanishes on the tuples of elements of the submodule `S`. -/
private def VanishesOn (S : Submodule A L) (θ : L [⋀^Fin p]→ₗ[A] N) : Prop :=
  ∀ v : Fin p → L, (∀ i, v i ∈ S) → θ v = 0

/-- A form vanishes on a submodule if and only if its contractions with the elements do. -/
private theorem vanishesOn_succ_iff {θ : L [⋀^Fin (p + 1)]→ₗ[A] N} :
    VanishesOn S θ ↔ ∀ y ∈ S, VanishesOn S (θ.curryLeft y) := by
  refine ⟨fun h y hy v hv => h _ (Fin.cases hy hv), fun h v hv => ?_⟩
  have h1 := h (v 0) (hv 0) (Fin.tail v) fun i => hv i.succ
  rwa [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, Fin.cons_self_tail] at h1

private theorem VanishesOn.mono {S' : Submodule A L} {θ : L [⋀^Fin p]→ₗ[A] N} (h : VanishesOn S θ)
    (hS : S' ≤ S) : VanishesOn S' θ := fun v hv => h v fun i => hS (hv i)

private theorem VanishesOn.add {θ θ' : L [⋀^Fin p]→ₗ[A] N} (h : VanishesOn S θ)
    (h' : VanishesOn S θ') : VanishesOn S (θ + θ') :=
  fun v hv => by rw [AlternatingMap.add_apply, h v hv, h' v hv, add_zero]

private theorem VanishesOn.sub {θ θ' : L [⋀^Fin p]→ₗ[A] N} (h : VanishesOn S θ)
    (h' : VanishesOn S θ') : VanishesOn S (θ - θ') :=
  fun v hv => by rw [AlternatingMap.sub_apply, h v hv, h' v hv, sub_zero]

/-- Contractions anticommute. -/
private theorem curryLeft_curryLeft_eq_neg (θ : L [⋀^Fin (p + 2)]→ₗ[A] N) (x y : L) :
    (θ.curryLeft x).curryLeft y = -((θ.curryLeft y).curryLeft x) := by
  have := θ.curryLeft_same (x + y)
  simp only [map_add, AlternatingMap.curryLeft_add, LinearMap.add_apply,
    AlternatingMap.curryLeft_same, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at this)

/-- A form vanishes on a larger submodule if its contraction vanishes. -/
private theorem VanishesOn.sup : ∀ {p : ℕ} {θ : L [⋀^Fin (p + 1)]→ₗ[A] N}, VanishesOn S θ →
    VanishesOn S (θ.curryLeft x) → VanishesOn (S ⊔ A ∙ x) θ := by
  have h0 {p : ℕ} {θ : L [⋀^Fin (p + 1)]→ₗ[A] N}
      (h1 : ∀ y ∈ S, VanishesOn (S ⊔ A ∙ x) (θ.curryLeft y))
      (h2 : VanishesOn (S ⊔ A ∙ x) (θ.curryLeft x)) : VanishesOn (S ⊔ A ∙ x) θ := by
    refine vanishesOn_succ_iff.2 fun y hy v hv => ?_
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
    rw [map_add, map_smul, AlternatingMap.add_apply, AlternatingMap.smul_apply, h1 s hs v hv,
      h2 v hv, smul_zero, add_zero]
  intro p
  induction p with
  | zero =>
    refine fun {θ} h h' => h0 (fun y hy v _ => ?_) fun v _ => ?_
    · exact vanishesOn_succ_iff.1 h y hy v fun i => i.elim0
    · exact h' v fun i => i.elim0
  | succ p ih =>
    refine fun {θ} h h' => h0 (fun y hy => ih (vanishesOn_succ_iff.1 h y hy) ?_) (ih h' ?_)
    · rw [curryLeft_curryLeft_eq_neg]
      intro v hv
      rw [AlternatingMap.neg_apply, vanishesOn_succ_iff.1 h' y hy v hv, neg_zero]
    · rw [AlternatingMap.curryLeft_same]
      exact fun v _ => rfl

/-- Each form is the contraction of a form that vanishes on the submodule. -/
private theorem exists_vanishesOn_curryLeft_sub {f : L →ₗ[A] A} (hf : ∀ y ∈ S, f y = 0)
    (hx : f x = 1) (β : L [⋀^Fin p]→ₗ[A] N) : ∃ η : L [⋀^Fin (p + 1)]→ₗ[A] N, VanishesOn S η ∧
      VanishesOn S (η.curryLeft x - β) := by
  refine ⟨.alternatizeUncurryFin (f.smulRight β), fun v hv => ?_, fun v hv => ?_⟩
  · rw [AlternatingMap.alternatizeUncurryFin_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [hf _ (hv i)]
  · rw [AlternatingMap.sub_apply, AlternatingMap.curryLeft_apply_apply,
      AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ, Finset.sum_eq_zero]
    · simp [hx]
    · exact fun i _ => by simp [hf _ (hv i)]

variable [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N]

/-- Lie derivatives along vectors that preserve the submodule. -/
private theorem VanishesOn.lieDeriv (hx : ∀ y ∈ S, ⁅x, y⁆ ∈ S) : ∀ {p : ℕ} {θ : L [⋀^Fin p]→ₗ[A] N},
    VanishesOn S θ → VanishesOn S (lieDeriv p x θ)
  | 0, θ, h => fun v _ => by
    rw [Subsingleton.elim v ![], lieDeriv_zero_apply, h ![] fun i => i.elim0, lie_zero]
  | p + 1, θ, h => vanishesOn_succ_iff.2 fun y hy => by
    rw [curryLeft_lieDeriv]
    exact (VanishesOn.lieDeriv hx (vanishesOn_succ_iff.1 h y hy)).sub
      (vanishesOn_succ_iff.1 h _ (hx y hy))

/-- The differential of a form that vanishes on a subalgebra vanishes on it. -/
private theorem VanishesOn.diff (hS : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S) :
    ∀ {p : ℕ} {θ : L [⋀^Fin p]→ₗ[A] N}, VanishesOn S θ → VanishesOn S (diff p θ)
  | 0, θ, h => vanishesOn_succ_iff.2 fun x hx => by
    rw [curryLeft_diff_zero]
    exact h.lieDeriv (hS x hx)
  | p + 1, θ, h => vanishesOn_succ_iff.2 fun x hx => by
    rw [curryLeft_diff]
    exact (h.lieDeriv (hS x hx)).sub (VanishesOn.diff hS (vanishesOn_succ_iff.1 h x hx))

variable {n : ℕ} (b : Module.Basis (Fin n) A L)
  (hb : ∀ i j, j < i → ⁅b i, b j⁆ ∈ Submodule.span A (b '' Set.Iio i))

/-- The span of the first `l` vectors of a basis. -/
private def flag (l : ℕ) : Submodule A L := Submodule.span A (b '' {i | i.val < l})

omit [LieRingModule L A] [LieRinehartRing A L] in
private theorem basis_mem_flag {l : ℕ} {i : Fin n} (h : i.val < l) : b i ∈ flag b l :=
  Submodule.subset_span ⟨i, h, rfl⟩

omit [LieRingModule L A] [LieRinehartRing A L] in
private theorem flag_mono {l m : ℕ} (h : l ≤ m) : flag b l ≤ flag b m :=
  Submodule.span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)

omit [LieRingModule L A] [LieRinehartRing A L] in
private theorem flag_succ {l : ℕ} (h : l < n) : flag b (l + 1) = flag b l ⊔ A ∙ b ⟨l, h⟩ := by
  rw [flag, flag, ← Submodule.span_union, ← Set.image_singleton, ← Set.image_union]
  congr 2
  ext i
  simp [Fin.ext_iff, le_iff_eq_or_lt]

include hb in
/-- The brackets with a vector of the basis preserve the span of the earlier ones. -/
private theorem lie_basis_mem_flag {l : ℕ} (h : l < n) {x : L} (hx : x ∈ flag b l) :
    ⁅b ⟨l, h⟩, x⁆ ∈ flag b l := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hb ⟨l, h⟩ i hi
  | zero =>
    rw [lie_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [lie_add]
    exact add_mem hx hy
  | smul a x hx h' =>
    rw [LieRinehartRing.leibniz_smul_right]
    exact add_mem (Submodule.smul_mem _ _ h') (Submodule.smul_mem _ _ hx)

include hb in
/-- The spans are closed under brackets. -/
private theorem lie_mem_flag {l : ℕ} {x : L} (hx : x ∈ flag b l) {y : L} (hy : y ∈ flag b l) :
    ⁅x, y⁆ ∈ flag b l := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      have h1 {i j : Fin n} (hi : i.val < l) (hij : j < i) : ⁅b i, b j⁆ ∈ flag b l :=
        Submodule.span_mono (Set.image_mono fun m hm => lt_trans (Fin.lt_def.1 hm) hi) (hb i j hij)
      rcases lt_trichotomy i j with h | rfl | h
      · rw [← lie_skew]
        exact neg_mem (h1 hj h)
      · rw [lie_self]
        exact zero_mem _
      · exact h1 hi h
    | zero =>
      rw [lie_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [lie_add]
      exact add_mem hy hz
    | smul a y hy h =>
      rw [LieRinehartRing.leibniz_smul_right]
      exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hy)
  | zero =>
    rw [zero_lie]
    exact zero_mem _
  | add x z _ _ hx hz =>
    rw [add_lie]
    exact add_mem hx hz
  | smul a x hx h =>
    rw [lie_smul_left]
    exact sub_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hx)

include hb in
/-- A form that is closed on the span of the first vectors is exact there. -/
private theorem exists_vanishesOn_sub (hN : IsCoregular b (N := N)) : ∀ {l : ℕ}, l ≤ n → ∀ {p : ℕ}
    {θ : L [⋀^Fin (p + 1)]→ₗ[A] N}, VanishesOn (flag b l) (DeRhamForm.diff (p + 1) θ) →
      ∃ η, VanishesOn (flag b l) (θ - DeRhamForm.diff p η)
  | 0, _, p, θ, _ => ⟨0, fun v hv => by
    have h1 : v 0 = 0 := by simpa [flag] using hv 0
    rw [map_zero, sub_zero]
    exact θ.map_coord_zero 0 h1⟩
  | l + 1, h, p, θ, hθ => by
    have hl : l < n := h
    set x := b ⟨l, hl⟩
    have hS := fun {y} hy {z} hz => lie_mem_flag b hb (l := l) (x := y) hy (y := z) hz
    obtain ⟨η₁, h1⟩ := exists_vanishesOn_sub hN hl.le (hθ.mono (flag_mono b l.le_succ))
    obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁, θ₁ = θ - DeRhamForm.diff p η₁ := ⟨_, rfl⟩
    rw [← hθ₁] at h1
    -- the contraction is closed
    have hx (y) (hy : y ∈ flag b l) : ⁅x, y⁆ ∈ flag b l := lie_basis_mem_flag b hb hl hy
    have h2 : VanishesOn (flag b l) (DeRhamForm.diff p (θ₁.curryLeft x)) := by
      have h3 := curryLeft_diff p x θ₁
      rw [hθ₁, map_sub, diff_diff, sub_zero, ← hθ₁] at h3
      rw [← sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 h3.symm)]
      exact (h1.lieDeriv hx).sub ((vanishesOn_succ_iff.1 hθ x
        (basis_mem_flag b l.lt_succ_self)).mono (flag_mono b l.le_succ))
    -- it is enough to correct the form
    suffices h3 : ∃ η₂, VanishesOn (flag b l) (DeRhamForm.diff p η₂) ∧
        VanishesOn (flag b l) ((θ₁ - DeRhamForm.diff p η₂).curryLeft x) by
      obtain ⟨η₂, h3, h4⟩ := h3
      refine ⟨η₁ + η₂, ?_⟩
      rw [map_add, ← sub_sub, ← hθ₁, flag_succ b hl]
      exact (h1.sub h3).sup h4
    cases p with
    | zero =>
      obtain ⟨y, hy, hy'⟩ := hN ⟨l, hl⟩ (θ₁.curryLeft x ![]) fun i hi => by
        have h3 := vanishesOn_succ_iff.1 h2 (b i) (basis_mem_flag b hi) ![] fun i => i.elim0
        rwa [curryLeft_diff_zero, lieDeriv_zero_apply] at h3
      refine ⟨ofElem y, vanishesOn_succ_iff.2 fun z hz v _ => ?_, fun v _ => ?_⟩
      · rw [curryLeft_diff_zero, Subsingleton.elim v ![], lieDeriv_zero_apply]
        change ⁅z, y⁆ = 0
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨i, hi, rfl⟩ := hz
          exact hy i hi
        | zero => exact zero_lie y
        | add z z' _ _ h h' => rw [add_lie, h, h', add_zero]
        | smul a z _ h => rw [IsFlatConnection.smul_lie, h, smul_zero]
      · rw [AlternatingMap.curryLeft_sub, LinearMap.sub_apply, curryLeft_diff_zero,
          AlternatingMap.sub_apply, Subsingleton.elim v ![], lieDeriv_zero_apply]
        exact sub_eq_zero.2 hy'.symm
    | succ p =>
      obtain ⟨β, h3⟩ := exists_vanishesOn_sub hN hl.le h2
      have hf (y) (hy : y ∈ flag b l) : b.coord ⟨l, hl⟩ y = 0 := by
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, hi, rfl⟩ := hy
          have h4 : i ≠ ⟨l, hl⟩ := fun h4 => (show i.val < l from hi).ne (congrArg Fin.val h4)
          simp [h4]
        | zero => exact map_zero _
        | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
        | smul a y _ hy => rw [map_smul, hy, smul_zero]
      obtain ⟨η₂, h4, h5⟩ := exists_vanishesOn_curryLeft_sub hf (x := x) (by simp [x]) (-β)
      refine ⟨η₂, h4.diff fun y hy z hz => hS hy hz, ?_⟩
      rw [AlternatingMap.curryLeft_sub, LinearMap.sub_apply, curryLeft_diff]
      have h6 := (h3.sub (h4.lieDeriv hx)).add (h5.diff fun y hy z hz => hS hy hz)
      rw [map_sub, map_neg, sub_neg_eq_add] at h6
      convert h6 using 1
      abel

include hb in
/-- **Triangular frames**: if the brackets of a coregular frame with its earlier vectors lie in the
span of the earlier vectors, then every closed form of positive degree is exact. -/
theorem exists_diff_eq_of_isCoregular (hN : IsCoregular b (N := N))
    (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (hθ : DeRhamForm.diff (p + 1) θ = 0) :
    ∃ η, DeRhamForm.diff p η = θ := by
  obtain ⟨η, h⟩ := exists_vanishesOn_sub b hb hN le_rfl (θ := θ) fun v _ => by rw [hθ]; rfl
  refine ⟨η, (sub_eq_zero.1 (AlternatingMap.ext fun v => h v fun i => ?_)).symm⟩
  have h1 : flag b n = ⊤ := by
    rw [flag, ← b.span_eq, ← Set.image_univ]
    congr 2
    exact Set.eq_univ_of_forall fun i => i.isLt
  rw [h1]
  trivial

/-- **Forms on a nilpotent Lie algebra**: let the bracket of two vectors of a coregular frame lie in
the span of the vectors before both. Then every closed form of positive degree is exact. -/
theorem exists_diff_eq_of_triangular
    (hb : ∀ i j, ⁅b i, b j⁆ ∈ Submodule.span A (b '' {l | l < i ∧ l < j}))
    (hN : IsCoregular b (N := N)) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N)
    (hθ : DeRhamForm.diff (p + 1) θ = 0) : ∃ η, DeRhamForm.diff p η = θ :=
  exists_diff_eq_of_isCoregular b (fun i j _ =>
    Submodule.span_mono (Set.image_mono fun _ h => h.1) (hb i j)) hN θ hθ

end ClassicalLanglands.DeRhamForm
