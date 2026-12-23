/-
The vectors fixed by one handle when no variation of the representation decreases them.
-/
import Canon.Lemmas.Goldman.Ergodicity.FixedNullTools
import Canon.Lemmas.Goldman.Symplectic.RelatorDifferential

/-!
# The vectors fixed by one handle

Let a group act on a Euclidean space by isometries preserving an alternating bracket for which
the inner product is invariant.  The vectors fixed by a pair `a, b` are the kernel of
`handleDefect`, and the linearised commutator `handleMap` has their orthogonal as range.  A fixed
vector `η` is rigid along the variations `(x, y)` of the pair with allowed first order term when
each `([η, x], [η, y])` is a defect: then the derivative of the defect does not move `η`.

If all fixed vectors of two handles are rigid, each along the variations that the other can
compensate, then both fix only vectors that bracket trivially with everything.  No structure
theory is used: the brackets of fixed vectors vanish, a count of dimensions shows that the
commutator fixes the range of `[η, ·]`, so `η` commutes with what is orthogonal to both fixed
spaces, and the rest follows by invariance.

## Main results

* `Goldman.CompactErgodicity.range_handleMap`: the range of the linearised commutator.
* `Goldman.CompactErgodicity.bracket_eq_zero_of_rigid`: one handle.
* `Goldman.CompactErgodicity.bracket_eq_zero_of_rigid_pair`: two handles.
-/

open Function Module
open scoped commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℝ V]
  (ρ : Representation ℝ Γ V) (a b : Γ)

/-- The displacements of a vector by the two elements of a handle. -/
def handleDefect : V →ₗ[ℝ] V × V := (ρ a - LinearMap.id).prod (ρ b - LinearMap.id)

/-- The linearised commutator of a handle. -/
def handleMap : V × V →ₗ[ℝ] V :=
  (LinearMap.id - ρ (a * b * a⁻¹)) ∘ₗ LinearMap.fst ℝ V V +
    (ρ a - ρ ⁅a, b⁆) ∘ₗ LinearMap.snd ℝ V V

variable {ρ a b}

/-- The kernel of the defect consists of the fixed vectors. -/
theorem mem_ker_handleDefect {z : V} :
    z ∈ LinearMap.ker (handleDefect ρ a b) ↔ ρ a z = z ∧ ρ b z = z := by
  simp [handleDefect, sub_eq_zero]

/-- The linearised commutator moves a defect by the commutator. -/
theorem handleMap_handleDefect (v : V) :
    handleMap ρ a b (handleDefect ρ a b v) = ρ ⁅a, b⁆ v - v := by
  have h : ρ ⁅a, b⁆ (ρ b v) = ρ (a * b * a⁻¹) v := by
    rw [← Module.End.mul_apply, ← map_mul]
    simp [commutatorElement_def, mul_assoc]
  simp [handleMap, handleDefect, h, ← Module.End.mul_apply, ← map_mul]
  abel

variable [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}
  (hB : ∀ (k : Γ) x y, B (ρ k x) (ρ k y) = B x y) (hsym : B.IsSymm)
  (hpos : ∀ x, x ≠ 0 → 0 < B x x)

include hpos in
omit [FiniteDimensional ℝ V] in
/-- A vector of non-positive square is zero. -/
theorem eq_zero_of_self_eq_zero {x : V} (h : B x x = 0) : x = 0 :=
  by_contra fun hx => (hpos x hx).ne' h

include hpos in
omit [FiniteDimensional ℝ V] in
/-- A positive form is nondegenerate. -/
theorem nondegenerate_of_pos : B.Nondegenerate :=
  ⟨fun x hx => eq_zero_of_self_eq_zero hpos (hx x), fun x hx => eq_zero_of_self_eq_zero hpos (hx x)⟩

include hB hsym hpos in
/-- **The range of the linearised commutator** is the orthogonal of the fixed vectors. -/
theorem range_handleMap :
    LinearMap.range (handleMap ρ a b) = B.orthogonal (LinearMap.ker (handleDefect ρ a b)) := by
  have hfix : fixedSpace ρ (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) =
      LinearMap.ker (handleDefect ρ a b) := by
    ext z
    rw [mem_ker_handleDefect]
    simp [mem_fixedSpace]
  rw [← hfix, ← range_relatorDifferential hB (nondegenerate_of_pos hpos) hsym.isRefl]
  have key : ∀ ξ, relatorDifferential ρ (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ξ =
      handleMap ρ a b (ξ.1 0, ξ.2 0) := fun ξ => by
    simp [relatorDifferential, handleMap]
  ext w
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(fun _ => p.1, fun _ => p.2), key _⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, (key ξ).symm⟩

variable (br : V →ₗ[ℝ] V →ₗ[ℝ] V) (hbr : ∀ x y, br x y = -br y x)
  (hinv : ∀ d x y, B (br d x) y + B x (br d y) = 0)
  (heq : ∀ (k : Γ) x y, ρ k (br x y) = br (ρ k x) (ρ k y))

variable (ρ a b) in
/-- A fixed vector is rigid along the variations with first order term in `C` when bracketing it
with each of them gives a defect. -/
def IsRigid (C : Submodule ℝ V) (η : V) : Prop :=
  ∀ p : V × V, handleMap ρ a b p ∈ C → (br η p.1, br η p.2) ∈ LinearMap.range (handleDefect ρ a b)

include hB hpos hinv heq in
omit [FiniteDimensional ℝ V] in
/-- If all fixed vectors are rigid, their brackets vanish. -/
theorem bracket_fixed_eq_zero {C : Submodule ℝ V}
    (hr : ∀ η ∈ LinearMap.ker (handleDefect ρ a b), IsRigid ρ a b br C η) {η w : V}
    (hη : η ∈ LinearMap.ker (handleDefect ρ a b)) (hw : w ∈ LinearMap.ker (handleDefect ρ a b)) :
    br η w = 0 := by
  obtain ⟨hηa, hηb⟩ := mem_ker_handleDefect.1 hη
  obtain ⟨hwa, hwb⟩ := mem_ker_handleDefect.1 hw
  set r := br η w
  have hra : ρ a r = r := by rw [heq, hηa, hwa]
  have hrb : ρ b r = r := by rw [heq, hηb, hwb]
  have hconj : ρ (a * b * a⁻¹) r = r := by
    have : ρ a⁻¹ r = r := by
      conv_lhs => rw [← hra]
      simp
    simp [this, hra, hrb]
  obtain ⟨v, hv⟩ := hr η hη (r, 0) (by
    show (r - ρ (a * b * a⁻¹) r) + (ρ a - ρ ⁅a, b⁆) 0 ∈ C
    rw [hconj, sub_self, map_zero, add_zero]
    exact C.zero_mem)
  have h2 : B (br η r) (br η r) = 0 := by
    have h1 : ρ a v - v = br η r := by simpa [handleDefect] using congrArg Prod.fst hv
    have h3 : ρ a⁻¹ (br η r) = br η r := by
      conv_lhs => rw [show br η r = ρ a (br η r) by rw [heq, hηa, hra]]
      simp
    have h : B (ρ a v - v) (br η r) = 0 := by
      rw [map_sub, LinearMap.sub_apply, apply_left_eq hB, h3, sub_self]
    rwa [h1] at h
  have h4 := eq_zero_of_self_eq_zero hpos h2
  refine eq_zero_of_self_eq_zero hpos ?_
  show B (br η w) r = 0
  have := hinv η w r
  rw [h4, map_zero, add_zero] at this
  exact this

include hB hsym hpos hinv heq in
/-- **One handle.** A rigid fixed vector brackets trivially with every allowed vector orthogonal to
the fixed ones. -/
theorem bracket_eq_zero_of_rigid {C : Submodule ℝ V} {η y : V}
    (hη : η ∈ LinearMap.ker (handleDefect ρ a b)) (hr : IsRigid ρ a b br C η) (hyC : y ∈ C)
    (hy : y ∈ B.orthogonal (LinearMap.ker (handleDefect ρ a b))) : br η y = 0 := by
  obtain ⟨hηa, hηb⟩ := mem_ker_handleDefect.1 hη
  set T : V →ₗ[ℝ] V := br η
  have hfixη : ∀ k ∈ Subgroup.closure {a, b}, ρ k η = η := fun k hk => by
    induction hk using Subgroup.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> assumption
    | one => simp
    | mul x y _ _ hx hy => simp [hy, hx]
    | inv x _ hx =>
      conv_lhs => rw [← hx]
      simp
  have hT : ∀ k ∈ Subgroup.closure {a, b}, ∀ x, T (ρ k x) = ρ k (T x) := fun k hk x => by
    rw [heq, hfixη k hk]
  have hma : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (Or.inl rfl)
  have hmb : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (Or.inr rfl)
  set R := LinearMap.range T
  set K := LinearMap.ker T
  have hd : Disjoint K R := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨w, rfl⟩
    refine eq_zero_of_self_eq_zero hpos ?_
    have := hinv η w (T w)
    rw [show br η (T w) = 0 from hx, map_zero, add_zero] at this
    exact this
  have hRinv : ∀ k ∈ Subgroup.closure {a, b}, ∀ x ∈ R, ρ k x ∈ R := by
    rintro k hk _ ⟨w, rfl⟩
    exact ⟨ρ k w, hT k hk w⟩
  have hcomm : ∀ p : V × V, handleMap ρ a b (p.map T T) = T (handleMap ρ a b p) := fun p => by
    simp only [handleMap, commutatorElement_def, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, Prod.map_fst, Prod.map_snd,
      LinearMap.id_apply, map_add, map_sub]
    rw [hT a hma, hT _ (mul_mem (mul_mem hma hmb) (inv_mem hma)),
      hT _ (mul_mem (mul_mem (mul_mem hma hmb) (inv_mem hma)) (inv_mem hmb))]
  -- the variations in the range with vanishing first order term are defects of the range
  let D : Submodule ℝ (V × V) := R.prod R ⊓ LinearMap.ker (handleMap ρ a b)
  let δ : R →ₗ[ℝ] V × V := handleDefect ρ a b ∘ₗ R.subtype
  let TT : V × V →ₗ[ℝ] V × V := T.prodMap T
  have hmap : Set.MapsTo TT D D := fun p hp =>
    ⟨⟨⟨p.1, rfl⟩, p.2, rfl⟩, by
      show handleMap ρ a b (p.map T T) = 0
      rw [hcomm, show handleMap ρ a b p = 0 from hp.2, map_zero]⟩
  have hinj : Injective (TT.restrict hmap) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => Subtype.ext ?_
    have h := congrArg Subtype.val hp
    exact Prod.ext (Submodule.disjoint_def.1 hd _ (congrArg Prod.fst h) p.2.1.1)
      (Submodule.disjoint_def.1 hd _ (congrArg Prod.snd h) p.2.1.2)
  have hDδ : D ≤ LinearMap.range δ := fun p hp => by
    obtain ⟨⟨q, hq⟩, hqp⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨p, hp⟩
    obtain ⟨v, hv⟩ := hr q (by rw [show handleMap ρ a b q = 0 from hq.2]; exact C.zero_mem)
    have hv' : handleDefect ρ a b v = p := hv.trans (congrArg Subtype.val hqp)
    have hKR : K ⊔ R = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K R
      rw [hd.eq_bot, finrank_bot, add_zero] at h
      rw [h, add_comm, LinearMap.finrank_range_add_finrank_ker])
    obtain ⟨v₀, hv₀, vR, hvR, rfl⟩ :=
      Submodule.mem_sup.1 (hKR ▸ Submodule.mem_top : v ∈ K ⊔ R)
    refine ⟨⟨vR, hvR⟩, ?_⟩
    rw [← hv']
    show handleDefect ρ a b vR = _
    suffices h : handleDefect ρ a b v₀ = 0 by rw [map_add, h, zero_add]
    have hpR : handleDefect ρ a b v₀ ∈ R.prod R := by
      have : handleDefect ρ a b v₀ = p - handleDefect ρ a b vR := by
        rw [← hv', map_add, add_sub_cancel_right]
      rw [this]
      exact sub_mem hp.1 ⟨sub_mem (hRinv a hma _ hvR) hvR, sub_mem (hRinv b hmb _ hvR) hvR⟩
    have hker : ∀ k ∈ Subgroup.closure {a, b}, ρ k v₀ - v₀ ∈ K := fun k hk => by
      show T _ = 0
      rw [map_sub, hT k hk, show T v₀ = 0 from hv₀, map_zero, sub_zero]
    exact Prod.ext (Submodule.disjoint_def.1 hd _ (hker a hma) hpR.1)
      (Submodule.disjoint_def.1 hd _ (hker b hmb) hpR.2)
  have hdim : finrank ℝ R ≤ finrank ℝ D := by
    let L : R × R →ₗ[ℝ] R := LinearMap.codRestrict R
      (handleMap ρ a b ∘ₗ R.subtype.prodMap R.subtype) fun p => by
        simp only [handleMap, commutatorElement_def]
        exact add_mem (sub_mem p.1.2 (hRinv _ (mul_mem (mul_mem hma hmb) (inv_mem hma)) _ p.1.2))
          (sub_mem (hRinv a hma _ p.2.2) (hRinv _
            (mul_mem (mul_mem (mul_mem hma hmb) (inv_mem hma)) (inv_mem hmb)) _ p.2.2))
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := Submodule.finrank_le (LinearMap.range L)
    have h3 : finrank ℝ (LinearMap.ker L) ≤ finrank ℝ D := by
      let f : LinearMap.ker L →ₗ[ℝ] D := LinearMap.codRestrict D
        (R.subtype.prodMap R.subtype ∘ₗ (LinearMap.ker L).subtype) fun p =>
          ⟨⟨p.1.1.2, p.1.2.2⟩, congrArg Subtype.val p.2⟩
      refine LinearMap.finrank_le_finrank_of_injective (f := f) ((injective_iff_map_eq_zero f).2
        fun p hp => ?_)
      have h := congrArg Subtype.val hp
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
    rw [finrank_prod] at h1
    omega
  have hrange : LinearMap.range δ = D := (Submodule.eq_of_le_of_finrank_le hDδ
    ((LinearMap.finrank_range_le δ).trans hdim)).symm
  have hfixR : ∀ x ∈ R, ρ ⁅a, b⁆ x = x := fun x hx => by
    have h : δ ⟨x, hx⟩ ∈ D := hrange ▸ LinearMap.mem_range_self _ _
    have h' : handleMap ρ a b (handleDefect ρ a b x) = 0 := h.2
    rwa [handleMap_handleDefect, sub_eq_zero] at h'
  -- the bracket is a displacement of the commutator, so fixed, hence zero
  obtain ⟨p, rfl⟩ : y ∈ LinearMap.range (handleMap ρ a b) := by
    rwa [range_handleMap hB hsym hpos]
  obtain ⟨v, hv⟩ := hr p hyC
  have hTy : T (handleMap ρ a b p) = ρ ⁅a, b⁆ v - v := by
    rw [← hcomm, ← handleMap_handleDefect, hv]
    rfl
  refine eq_zero_of_self_eq_zero hpos ?_
  show B (T _) (T _) = 0
  conv_lhs => arg 1; arg 2; rw [hTy]
  rw [map_sub, LinearMap.sub_apply, apply_left_eq hB]
  have : ρ ⁅a, b⁆⁻¹ (T (handleMap ρ a b p)) = T (handleMap ρ a b p) := by
    conv_lhs => rw [← hfixR (T (handleMap ρ a b p)) ⟨_, rfl⟩]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [this, sub_self]

include hB hsym hpos hbr hinv heq in
/-- **Two handles.** If all vectors fixed by each of two handles are rigid along the variations
that the other, moved by `k`, can compensate, then they bracket trivially with everything. -/
theorem bracket_eq_zero_of_rigid_pair {a' b' k : Γ}
    (hr : ∀ η ∈ LinearMap.ker (handleDefect ρ a b), IsRigid ρ a b br
      ((LinearMap.range (handleMap ρ a' b')).map (ρ k)) η)
    (hr' : ∀ η ∈ LinearMap.ker (handleDefect ρ a' b'), IsRigid ρ a' b' br
      ((LinearMap.range (handleMap ρ a b)).map (ρ k⁻¹)) η)
    {η : V} (hη : η ∈ LinearMap.ker (handleDefect ρ a b)) (z : V) : br η z = 0 := by
  set H := LinearMap.ker (handleDefect ρ a b)
  set H' := (LinearMap.ker (handleDefect ρ a' b')).map (ρ k)
  set W := B.orthogonal (H ⊔ H')
  have hki : ∀ x, ρ k (ρ k⁻¹ x) = x := fun x => by simp
  have hW : ∀ {x}, x ∈ W ↔ x ∈ B.orthogonal H ∧ x ∈ B.orthogonal H' := fun {x} => by
    simp only [W, LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_sup]
    exact ⟨fun h => ⟨fun n hn => h n ⟨n, hn, 0, zero_mem _, add_zero n⟩,
      fun n hn => h n ⟨0, zero_mem _, n, hn, zero_add n⟩⟩,
      fun h n ⟨p, hp, q, hq, hpq⟩ => by
        rw [← hpq]
        simp [h.1 p hp, h.2 q hq]⟩
  have hshift : ∀ x, x ∈ B.orthogonal H' ↔
      ρ k⁻¹ x ∈ B.orthogonal (LinearMap.ker (handleDefect ρ a' b')) := fun x => by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, H', Submodule.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, apply_left_eq hB]
  -- both fixed spaces commute with what is orthogonal to both
  have h1 : ∀ ζ ∈ H, ∀ x ∈ W, br ζ x = 0 := fun ζ hζ x hx => by
    refine bracket_eq_zero_of_rigid hB hsym hpos br hinv heq hζ (hr ζ hζ) ?_ (hW.1 hx).1
    refine ⟨ρ k⁻¹ x, ?_, hki x⟩
    rw [range_handleMap hB hsym hpos]
    exact (hshift x).1 (hW.1 hx).2
  have h2 : ∀ ζ ∈ H', ∀ x ∈ W, br ζ x = 0 := by
    rintro _ ⟨ζ, hζ, rfl⟩ x hx
    rw [← hki x, ← heq, bracket_eq_zero_of_rigid hB hsym hpos br hinv heq hζ (hr' ζ hζ)
      ⟨x, by rw [range_handleMap hB hsym hpos]; exact (hW.1 hx).1, rfl⟩
      ((hshift x).1 (hW.1 hx).2), map_zero]
  have hab : ∀ p ∈ H, ∀ q ∈ H, br p q = 0 := fun p hp q hq =>
    bracket_fixed_eq_zero hB hpos br hinv heq hr hp hq
  have hab' : ∀ p ∈ H', ∀ q ∈ H', br p q = 0 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [← heq, bracket_fixed_eq_zero hB hpos br hinv heq hr' hp hq, map_zero]
  -- so they commute with one another
  have hcross : ∀ p ∈ H, ∀ q ∈ H', br p q = 0 := fun p hp q hq => by
    have hmem : br p q ∈ W := hW.2
      ⟨LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => by
        show B n (br p q) = 0
        have h := hinv p q n
        rw [hab p hp n hn, map_zero, add_zero] at h
        rw [← h]
        exact hsym.eq _ _,
      LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => by
        show B n (br p q) = 0
        have h := hinv q p n
        rw [hab' q hq n hn, map_zero, add_zero, hbr q p, map_neg, LinearMap.neg_apply,
          neg_eq_zero] at h
        rw [← h]
        exact hsym.eq _ _⟩
    refine eq_zero_of_self_eq_zero hpos ?_
    have h := hinv p q (br p q)
    rwa [h1 p hp _ hmem, map_zero, add_zero] at h
  have hsup : z ∈ (H ⊔ H') ⊔ W := by
    rw [(LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hsym.isRefl
      (nondegenerate_of_pos (B := B.restrict (H ⊔ H')) fun x hx =>
        hpos x (by simpa using hx))).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hsup
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hs
  rw [map_add, map_add, hab η hη p hp, hcross η hη q hq, h1 η hη w hw]
  simp

end Goldman.CompactErgodicity
