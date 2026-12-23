/-
Deleted clasps among fewer bands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.TwoLeaves

/-!
# Deleted clasps among fewer bands

Bands in front which are closed up, or taken to the objects beside the bands, leave the deletion
of a clasp of the bands behind them.

## Main results

* `FiniteTypeFoundations.PureBraid.shiftHom_A`: a block takes generators to generators.
* `FiniteTypeFoundations.LinkedRings.DeletesClasp.dropPrefix`.
-/

open CategoryTheory MonoidalCategory Braid Braid.Combing

universe v u

noncomputable section

namespace FiniteTypeFoundations

/-- A block takes a generator of the pure braid group to the generator of its places. -/
theorem PureBraid.shiftHom_A {o n N : ℕ} (h : o + n ≤ N) (a b : Fin n) (a' b' : Fin N)
    (ha : a'.val = o + a.val) (hb : b'.val = o + b.val) :
    BraidGroup.shiftHom o h (PureBraidGroup.A a b) = PureBraidGroup.A a' b' := by
  have key : ∀ k d : ℕ, k + d + 1 < n →
      BraidGroup.shiftHom o h (pureGen (Combing.gen n) k d) =
        pureGen (Combing.gen N) (o + k) d := by
    intro k d
    induction d with
    | zero =>
      intro hk
      rw [pureGen_zero, pureGen_zero, map_mul, Combing.gen_of_lt (show k < n - 1 by omega),
        BraidGroup.shiftHom_σ, Combing.gen_of_lt (show o + k < N - 1 by omega)]
    | succ d ih =>
      intro hk
      rw [pureGen_succ, pureGen_succ, map_mul, map_mul, map_inv, ih (by omega),
        Combing.gen_of_lt (show k + d + 1 < n - 1 by omega), BraidGroup.shiftHom_σ,
        Combing.gen_of_lt (show o + k + d + 1 < N - 1 by omega)]
      simp only [show o + k + d + 1 = o + (k + d + 1) by omega]
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d + 1 := ⟨b.val - a.val - 1, by omega⟩
    rw [Combing.A_eq_pureGen a.val d rfl hd, key _ _ (by omega),
      Combing.A_eq_pureGen (o + a.val) d ha (by omega)]
  · obtain rfl : a = b := Fin.ext hab
    obtain rfl : a' = b' := Fin.ext (by omega)
    rw [PureBraidGroup.A_self, PureBraidGroup.A_self, map_one]
  · obtain ⟨d, hd⟩ : ∃ d, a.val = b.val + d + 1 := ⟨a.val - b.val - 1, by omega⟩
    rw [Combing.A_eq_pureGen' b.val d hd rfl, key _ _ (by omega),
      Combing.A_eq_pureGen' (o + b.val) d (by omega) hb]

namespace LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- A pure braid of the bands behind a block. -/
theorem braidMap_prepend {n N : ℕ} (O M : List C) (hM : M.length = n)
    (hN : (O ++ M).length = N) {x : ↥(PureBraidGroup n)} {z : ↥(PureBraidGroup N)}
    (h : O.length + n ≤ N) (hz : z.1 = BraidGroup.shiftHom O.length h x.1) :
    braidMap (O ++ M) hN z =
      (appendIso O M).inv ≫ prodList O ◁ braidMap M hM x ≫ (appendIso O M).hom := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, hz'⟩ := z
  obtain ⟨vx, rfl⟩ : ∃ v, BraidGroup.mk n (FreeGroup.mk v) = x := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n x
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  obtain rfl : z = BraidGroup.mk N (FreeGroup.mk (vx.map (shiftLetter O.length h))) := by
    rw [mk_map_shiftLetter]; exact hz
  simp only [braidMap, bandsHom_mk]
  refine wordMap_eq ?_
  rw [show positions (vx.map (shiftLetter O.length h)) = shiftBy O.length (positions vx) by
      simp [positions, shiftBy, shiftLetter, List.map_reverse, Function.comp_def, Nat.add_comm],
    crossTo_shiftBy, crossTo_eq_wordMap (permuteBy_positions_of_mem hx hM)]
  rfl

/-- The deletion stays when bands in front are closed up or put beside the others. -/
theorem DeletesClasp.dropPrefix {S X' X'' : C} {n N : ℕ} {O M : List C}
    {hn : (O ++ M).length = N} (hM : M.length = n) {P : S ⟶ X' ⊗ prodList (O ++ M)}
    {p q : Fin N} {p' q' : Fin n} (h : DeletesClasp Ψ (O ++ M) hn P p q)
    (hp : p.val = O.length + p'.val) (hq : q.val = O.length + q'.val)
    (f : X' ⊗ prodList O ⟶ X'') :
    DeletesClasp Ψ M hM
      (P ≫ X' ◁ (appendIso O M).inv ≫ (α_ X' _ _).inv ≫ f ▷ prodList M) p' q' := by
  intro x y hx hy
  have hle : O.length + n ≤ N := by rw [← hn, List.length_append, hM]
  let sh : ↥(PureBraidGroup n) →* ↥(PureBraidGroup N) :=
    ((BraidGroup.shiftHom O.length hle).comp (PureBraidGroup n).subtype).codRestrict _
      fun z => shiftHom_mem_pureBraidGroup _ hle z.2
  have hsh : (sh x : BraidGroup N) = PureBraidGroup.A p q := by
    show BraidGroup.shiftHom O.length hle x.1 = _
    rw [hx]
    exact PureBraid.shiftHom_A hle p' q' p q hp hq
  have hy' : sh y ∈ Subgroup.normalClosure {sh x} := by
    refine (Subgroup.normalClosure_le_normal (N := (Subgroup.normalClosure {sh x}).comap sh) ?_) hy
    rintro z rfl
    exact Subgroup.subset_normalClosure rfl
  have hB : X' ◁ (appendIso O M).inv ≫ (α_ X' _ _).inv ≫ f ▷ prodList M ≫
        X'' ◁ braidMap M hM y =
      X' ◁ braidMap (O ++ M) hn (sh y) ≫
        X' ◁ (appendIso O M).inv ≫ (α_ X' _ _).inv ≫ f ▷ prodList M := by
    rw [braidMap_prepend O M hM hn hle (z := sh y) rfl, ← whisker_exchange f (braidMap M hM y),
      ← associator_inv_naturality_right_assoc]
    simp
  refine (SlotEq.of_eq ?_).trans ((h (sh x) (sh y) hsh hy').comp_right _)
  simp only [Category.assoc]
  exact congrArg (P ≫ ·) hB

end LinkedRings

end FiniteTypeFoundations

end
