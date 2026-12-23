import Canon.Lemmas.ClassicalLanglands.LineModule.Basic

/-!
# Subsheaves and quotients on the projective line

## Main definitions

* `LineSheaf.IsSubsheaf`: submodules over the charts and the intersection that form a subsheaf.
* `LineSheaf.IsSubsheaf.sub`, `LineSheaf.IsSubsheaf.quotient`: the subsheaf and the quotient.
* `LineSheaf.FormMap.IsStable`: subsheaves which a map to the differential forms preserves.
-/

noncomputable section

namespace LineSheaf

variable {S N₀ N₁ N : Type*} [Ring S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N]

/-- Submodules over the charts and over the intersection that form a subsheaf. -/
structure IsSubsheaf (L : LineSheaf S N₀ N₁ N) (P₀ : Submodule S N₀) (P₁ : Submodule S N₁)
    (P : Submodule S N) : Prop where
  coord₀_mem : ∀ x ∈ P₀, L.coord₀ x ∈ P₀
  coord₁_mem : ∀ x ∈ P₁, L.coord₁ x ∈ P₁
  mem_iff₀ : ∀ y, y ∈ P ↔ ∃ i : ℕ, ∃ x ∈ P₀, L.res₀ x = (L.coord ^ i) y
  mem_iff₁ : ∀ y, y ∈ P ↔ ∃ i : ℕ, ∃ x ∈ P₁, (L.coord ^ i) (L.res₁ x) = y

namespace IsSubsheaf

variable {L : LineSheaf S N₀ N₁ N} {P₀ : Submodule S N₀} {P₁ : Submodule S N₁} {P : Submodule S N}
  (h : L.IsSubsheaf P₀ P₁ P)

include h

theorem res₀_mem (x : N₀) (hx : x ∈ P₀) : L.res₀ x ∈ P := (h.mem_iff₀ _).2 ⟨0, x, hx, rfl⟩

theorem res₁_mem (x : N₁) (hx : x ∈ P₁) : L.res₁ x ∈ P := (h.mem_iff₁ _).2 ⟨0, x, hx, rfl⟩

theorem map_coord : P.map (L.coord : N →ₗ[S] N) = P := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := (h.mem_iff₁ y).1 hy
    exact (h.mem_iff₁ _).2 ⟨i + 1, x, hx, by rw [pow_succ']; rfl⟩
  · intro y hy
    obtain ⟨i, x, hx, hy⟩ := (h.mem_iff₀ y).1 hy
    refine ⟨L.coord.symm y, (h.mem_iff₀ _).2 ⟨i + 1, x, hx, ?_⟩, L.coord.apply_symm_apply y⟩
    rw [hy, pow_succ, LinearEquiv.mul_apply, L.coord.apply_symm_apply]

theorem pow_coord₀_mem (i : ℕ) (x : N₀) (hx : x ∈ P₀) : (L.coord₀ ^ i) x ∈ P₀ := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [pow_succ']; exact h.coord₀_mem _ ih

theorem pow_coord₁_mem (i : ℕ) (x : N₁) (hx : x ∈ P₁) : (L.coord₁ ^ i) x ∈ P₁ := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [pow_succ']; exact h.coord₁_mem _ ih

omit h in
theorem coe_pow_ofSubmodules (hP : P.map (L.coord : N →ₗ[S] N) = P) (i : ℕ) (y : P) :
    (((L.coord.ofSubmodules P P hP) ^ i) y : N) = (L.coord ^ i) y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ← ih]; rfl

omit h in
theorem coe_pow_restrict {Q : Type*} [AddCommGroup Q] [Module S Q] {P : Submodule S Q}
    {a : Module.End S Q} (ha : ∀ x ∈ P, a x ∈ P) (i : ℕ) (y : P) :
    (((a.restrict ha) ^ i) y : Q) = (a ^ i) y := by
  rw [Module.End.pow_restrict i ha]
  rfl

/-- The subsheaf which submodules over the charts form. -/
def sub : LineSheaf S P₀ P₁ P where
  coord₀ := L.coord₀.restrict h.coord₀_mem
  coord₁ := L.coord₁.restrict h.coord₁_mem
  coord := L.coord.ofSubmodules P P h.map_coord
  res₀ := L.res₀.restrict h.res₀_mem
  res₁ := L.res₁.restrict h.res₁_mem
  res₀_coord₀ x := Subtype.ext (L.res₀_coord₀ x)
  coord_res₁ x := Subtype.ext (L.coord_res₁ x)
  exists_res₀ y := by
    obtain ⟨i, x, hx, hy⟩ := (h.mem_iff₀ y).1 y.2
    exact ⟨i, ⟨x, hx⟩, Subtype.ext (hy.trans (coe_pow_ofSubmodules _ _ _).symm)⟩
  exists_res₁ y := by
    obtain ⟨i, x, hx, hy⟩ := (h.mem_iff₁ y).1 y.2
    exact ⟨i, ⟨x, hx⟩, Subtype.ext ((coe_pow_ofSubmodules _ _ _).trans hy)⟩
  exists_coord₀ x hx := by
    obtain ⟨i, hi⟩ := L.exists_coord₀ x (congrArg Subtype.val hx)
    exact ⟨i, Subtype.ext ((coe_pow_restrict _ _ _).trans hi)⟩
  exists_coord₁ x hx := by
    obtain ⟨i, hi⟩ := L.exists_coord₁ x (congrArg Subtype.val hx)
    exact ⟨i, Subtype.ext ((coe_pow_restrict _ _ _).trans hi)⟩

omit h in
theorem pow_quotientEquiv_mk (hP : P.map (L.coord : N →ₗ[S] N) = P) (i : ℕ) (y : N) :
    ((Submodule.Quotient.equiv P P L.coord hP) ^ i) (P.mkQ y) = P.mkQ ((L.coord ^ i) y) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih]; rfl

/-- The quotient by a subsheaf. -/
def quotient : LineSheaf S (N₀ ⧸ P₀) (N₁ ⧸ P₁) (N ⧸ P) where
  coord₀ := P₀.mapQ P₀ L.coord₀ h.coord₀_mem
  coord₁ := P₁.mapQ P₁ L.coord₁ h.coord₁_mem
  coord := Submodule.Quotient.equiv P P L.coord h.map_coord
  res₀ := P₀.mapQ P L.res₀ h.res₀_mem
  res₁ := P₁.mapQ P L.res₁ h.res₁_mem
  res₀_coord₀ x := by
    obtain ⟨x, rfl⟩ := P₀.mkQ_surjective x
    exact congrArg P.mkQ (L.res₀_coord₀ x)
  coord_res₁ x := by
    obtain ⟨x, rfl⟩ := P₁.mkQ_surjective x
    exact congrArg P.mkQ (L.coord_res₁ x)
  exists_res₀ y := by
    obtain ⟨y, rfl⟩ := P.mkQ_surjective y
    obtain ⟨i, x, hx⟩ := L.exists_res₀ y
    exact ⟨i, P₀.mkQ x, (congrArg P.mkQ hx).trans (pow_quotientEquiv_mk _ _ _).symm⟩
  exists_res₁ y := by
    obtain ⟨y, rfl⟩ := P.mkQ_surjective y
    obtain ⟨i, x, hx⟩ := L.exists_res₁ y
    exact ⟨i, P₁.mkQ x, (pow_quotientEquiv_mk _ _ _).trans (congrArg P.mkQ hx)⟩
  exists_coord₀ x hx := by
    obtain ⟨x, rfl⟩ := P₀.mkQ_surjective x
    obtain ⟨i, w, hw, h1⟩ := (h.mem_iff₀ _).1 ((Submodule.Quotient.mk_eq_zero P).1 hx)
    rw [← L.res₀_pow_coord₀, ← sub_eq_zero, ← map_sub] at h1
    obtain ⟨k, hk⟩ := L.exists_coord₀ _ h1
    refine ⟨k + i, ?_⟩
    rw [← Submodule.mapQ_pow]
    refine (Submodule.Quotient.mk_eq_zero P₀).2 ?_
    rw [map_sub, sub_eq_zero, ← Module.End.mul_apply, ← pow_add] at hk
    rw [← hk]
    exact h.pow_coord₀_mem _ _ hw
  exists_coord₁ x hx := by
    obtain ⟨x, rfl⟩ := P₁.mkQ_surjective x
    obtain ⟨i, w, hw, h1⟩ := (h.mem_iff₁ _).1 ((Submodule.Quotient.mk_eq_zero P).1 hx)
    rw [← L.pow_coord_res₁ i x, (L.coord ^ i).injective.eq_iff, ← sub_eq_zero, ← map_sub] at h1
    obtain ⟨k, hk⟩ := L.exists_coord₁ _ h1
    refine ⟨k + i, ?_⟩
    rw [← Submodule.mapQ_pow]
    refine (Submodule.Quotient.mk_eq_zero P₁).2 ?_
    rw [map_sub, sub_eq_zero, ← Module.End.mul_apply, ← pow_add] at hk
    rw [← hk]
    exact h.pow_coord₁_mem _ _ hw

end IsSubsheaf

namespace FormMap

variable {L : LineSheaf S N₀ N₁ N} {P₀ : Submodule S N₀} {P₁ : Submodule S N₁} {P : Submodule S N}

/-- Subsheaves that a map to the twist by the differential forms preserves. -/
structure IsStable (f : L.FormMap) (P₀ : Submodule S N₀) (P₁ : Submodule S N₁)
    (P : Submodule S N) : Prop extends L.IsSubsheaf P₀ P₁ P where
  op₀_mem : ∀ x ∈ P₀, f.op₀ x ∈ P₀
  op₁_mem : ∀ x ∈ P₁, f.op₁ x ∈ P₁
  op_mem : ∀ x ∈ P, f.op x ∈ P

namespace IsStable

variable {f : L.FormMap} (h : f.IsStable P₀ P₁ P)

/-- The restriction to a subsheaf. -/
def sub : h.toIsSubsheaf.sub.FormMap where
  op₀ := f.op₀.restrict h.op₀_mem
  op₁ := f.op₁.restrict h.op₁_mem
  op := f.op.restrict h.op_mem
  res₀_op₀ x := Subtype.ext (f.res₀_op₀ x)
  res₁_op₁ x := Subtype.ext (f.res₁_op₁ x)

/-- The map on the quotient by a subsheaf. -/
def quotient : h.toIsSubsheaf.quotient.FormMap where
  op₀ := P₀.mapQ P₀ f.op₀ h.op₀_mem
  op₁ := P₁.mapQ P₁ f.op₁ h.op₁_mem
  op := P.mapQ P f.op h.op_mem
  res₀_op₀ x := by
    obtain ⟨x, rfl⟩ := P₀.mkQ_surjective x
    exact congrArg P.mkQ (f.res₀_op₀ x)
  res₁_op₁ x := by
    obtain ⟨x, rfl⟩ := P₁.mkQ_surjective x
    exact congrArg P.mkQ (f.res₁_op₁ x)

end IsStable

end FormMap

end LineSheaf
