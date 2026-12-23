import Canon.LanglandsStatement.SupportedExt
import Canon.Lemmas.LanglandsStatement.SupportedExtUniv

/-! # Tests of extensions in integer degrees -/

namespace LanglandsStatement

universe t w v u
open CategoryTheory Abelian TopologicalSpace

variable {k : Type t} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- There are no extensions in negative degrees. -/
theorem intExt_subsingleton (X Y : C) {i : ℤ} (h : i < 0) : Subsingleton (IntExt X Y i) :=
  ⟨fun a b => funext fun m => absurd m.2 (by omega)⟩

/-- In a natural degree the integer extension group is the usual one. -/
theorem intExt_bijective (X Y : C) (n : ℕ) :
    Function.Bijective fun a : IntExt X Y (n : ℤ) => a ⟨n, rfl⟩ := by
  refine ⟨fun a b h => funext fun ⟨m, hm⟩ => ?_, fun x => ?_⟩
  · obtain rfl : m = n := by omega
    exact h
  · refine ⟨fun m => cast (congrArg (Ext X Y) (show n = m.1 by omega)) x, ?_⟩
    rfl

/-- The composite is zero when one of the degrees is negative. -/
theorem intExt_comp_negative (O M : C) (p q : ℤ) (r : ℕ) (h : p + q = r) (hq : q < 0)
    (a : IntExt O M p) (b : IntExt M O q) : IntExt.comp (k := k) O M p q r h a b = 0 := by
  simp [IntExt.comp, not_le.2 hq]

/-- Composition in integer degrees is the composition of extensions. -/
theorem intExt_comp_natCast (O M : C) (p q : ℕ) (a : IntExt O M (p : ℤ)) (b : IntExt M O (q : ℤ)) :
    IntExt.comp (k := k) O M p q (p + q) (by push_cast; rfl) a b =
      (a ⟨p, rfl⟩).comp (b ⟨q, rfl⟩) rfl :=
  intExt_comp_apply O M p q (p + q) _ a b

end LanglandsStatement
