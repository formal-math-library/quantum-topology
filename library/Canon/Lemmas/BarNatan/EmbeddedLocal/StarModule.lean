/-
The morphisms of Cob³/l with a port are a free module over the polynomials.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Counting
import Canon.Lemmas.BarNatan.EmbeddedLocal.Independent
import Canon.Lemmas.BarNatan.EmbeddedLocal.StarTubes

/-!
# Coordinates of stars

Let `s` be a port of the cobordisms from `O` to `O'`.  The stars at `s` are known from the boundary
circles on the component through `s` and from its genus.  So the morphisms of `Cob³/l` from `O` to
`O'` map onto a free module over the polynomials, where a handle on the component through `s`
becomes the variable.

## Main results

* `BarNatan.Cobordism.exists_isStar`: stars with a given component through `s`.
* `BarNatan.Cob3l.exists_surjective_addMonoidHom`: the coordinates.
-/

open Finset Polynomial Function

namespace BarNatan

variable {k : ℕ} {O O' : Smoothing k} {s : Port O O'}

namespace Cobordism

/-- **Stars** with a given component through `s`, a union of boundary circles, and a given genus. -/
theorem exists_isStar {M : Port O O' → Prop} (hs : M s)
    (hM : ∀ x y, O.OnCircle O' x y → M x → M y) (n : ℕ) :
    ∃ C : Cobordism O O', C.IsStar s ∧ (∀ x, C.rel.r s x ↔ M x) ∧ C.genus s = n := by
  classical
  have hM' : ∀ {x y}, O.OnCircle O' x y → (M x ↔ M y) := fun h =>
    ⟨hM _ _ h, hM _ _ (O.onCircle_symm O' h)⟩
  refine ⟨{
    rel := {
      r := fun x y => O.OnCircle O' x y ∨ M x ∧ M y
      iseqv := ⟨fun x => Or.inl (O.onCircle_refl O' x),
        fun h => h.imp (O.onCircle_symm O') And.symm, fun h h' => ?_⟩ }
    decRel := Classical.decRel _
    rel_pair := fun i => Or.inl (O.sameCircle_pair O' i)
    rel_pair' := fun i => Or.inl (O.sameCircle_pair' O' i)
    genus := fun x => if M x then n else 0
    genus_congr := fun x y h => if_congr (h.elim hM' fun h => iff_of_true h.1 h.2) rfl rfl
    closed := 0 }, ⟨rfl, fun x hx => ?_, fun x y hx h => ?_⟩, fun x => ?_, if_pos hs⟩
  · rcases h with h | h <;> rcases h' with h' | h'
    exacts [Or.inl (O.onCircle_trans O' h h'), Or.inr ⟨(hM' h).2 h'.1, h'.2⟩,
      Or.inr ⟨h.1, (hM' h').1 h.2⟩, Or.inr ⟨h.1, h'.2⟩]
  · exact if_neg fun h => hx (Or.inr ⟨hs, h⟩)
  · exact h.resolve_right fun h => hx (Or.inr ⟨hs, h.1⟩)
  · exact ⟨fun h => h.elim (fun h => hM _ _ h hs) And.right, fun h => Or.inr ⟨hs, h⟩⟩

/-- A handle on the component through `s` keeps stars. -/
theorem IsStar.attach_self {C : Cobordism O O'} (hC : C.IsStar s) : (C.attach s s).IsStar s ∧
    (∀ x y, (C.attach s s).rel.r x y ↔ C.rel.r x y) ∧ (C.attach s s).genus s = C.genus s + 1 := by
  have hr : ∀ x y, (C.attach s s).rel.r x y ↔ C.rel.r x y := fun x y => by
    rw [attach_rel, or_self, or_self]
    exact ⟨fun h => h.elim id fun h => C.rel.trans (C.rel.symm h.1) h.2, Or.inl⟩
  refine ⟨⟨(C.attach_closed s s).trans hC.closed, fun x hx => ?_, fun x y hx h => ?_⟩, hr, ?_⟩
  · rw [hr] at hx
    rw [attach_genus, if_neg fun h => hx (h.elim id id), hC.genus_eq_zero x hx]
  · exact hC.onCircle x y (mt (hr s x).2 hx) ((hr x y).1 h)
  · rw [attach_genus, if_pos (Or.inl (C.rel.refl s)), if_pos (C.rel.refl s)]

end Cobordism

namespace Cob3l

open Cobordism CategoryTheory

/-- **Coordinates of stars.**  Let the ports `y i` be on different boundary circles, and `s` on that
of `y i₀`.  Then the morphisms map onto the free module over the polynomials that has the sets of
other circles as its basis, and a handle on the component through `s` becomes the variable. -/
theorem exists_surjective_addMonoidHom {ι : Type*} {y : ι → Port O O'} {i₀ : ι}
    (h₀ : O.OnCircle O' s (y i₀)) (hi : ∀ i j, O.OnCircle O' (y i) (y j) → i = j)
    {H : (Cob3l.of O ⟶ Cob3l.of O') →+ (Cob3l.of O ⟶ Cob3l.of O')}
    (hH : ∀ C : Cobordism O O', C.IsStar s → H (Cob3l.homMk C) = Cob3l.homMk (C.attach s s)) :
    ∃ ψ : (Cob3l.of O ⟶ Cob3l.of O') →+ ({t : Set ι // i₀ ∉ t} →₀ ℤ[X]), Surjective ψ ∧
      ∀ f, ψ (H f) = (X : ℤ[X]) • ψ f := by
  let t (C : Cobordism O O') : {t : Set ι // i₀ ∉ t} :=
    ⟨{i | i ≠ i₀ ∧ C.rel.r s (y i)}, fun h => h.1 rfl⟩
  let ψ := (starBasis s).constr ℤ fun C => Finsupp.single (t C.1) ((X : ℤ[X]) ^ C.1.genus s)
  have hψ : ∀ C : Cobordism O O', C.IsStar s →
      ψ (Cob3l.homMk C) = Finsupp.single (t C) (X ^ C.genus s) := fun C hC => by
    have h := (starBasis s).constr_basis ℤ
      (fun C => Finsupp.single (t C.1) ((X : ℤ[X]) ^ C.1.genus s)) ⟨C, hC⟩
    rwa [starBasis_apply] at h
  refine ⟨ψ.toAddMonoidHom, fun m => ?_, fun f => ?_⟩
  · induction m using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add m m' h h' =>
      obtain ⟨f, rfl⟩ := h
      obtain ⟨f', rfl⟩ := h'
      exact ⟨f + f', map_add _ _ _⟩
    | single u p =>
      induction p using Polynomial.induction_on' with
      | add p q h h' =>
        obtain ⟨f, hf⟩ := h
        obtain ⟨f', hf'⟩ := h'
        exact ⟨f + f', by rw [map_add, hf, hf', Finsupp.single_add]⟩
      | monomial n a =>
        obtain ⟨C, hC, hM, rfl⟩ := exists_isStar (O := O) (O' := O') (s := s)
          (M := fun x => ∃ i, (i = i₀ ∨ i ∈ u.1) ∧ O.OnCircle O' x (y i)) ⟨i₀, Or.inl rfl, h₀⟩
          (fun x z hxz ⟨i, hi, hx⟩ => ⟨i, hi, O.onCircle_trans O' (O.onCircle_symm O' hxz) hx⟩) n
        have ht : t C = u := Subtype.ext <| Set.ext fun i => by
          refine (and_congr_right fun _ => hM (y i)).trans ⟨fun ⟨h, j, hj, hij⟩ => ?_, fun h =>
            ⟨fun h' => u.2 (h' ▸ h), i, Or.inr h, O.onCircle_refl O' _⟩⟩
          obtain rfl := hi i j hij
          exact hj.resolve_left h
        refine ⟨a • Cob3l.homMk C, ?_⟩
        change ψ (a • Cob3l.homMk C) = _
        rw [map_smul, hψ C hC, ht, Finsupp.smul_single, smul_X_eq_monomial]
  · have h : ψ ∘ₗ H.toIntLinearMap =
        (DistribSMul.toAddMonoidHom _ (X : ℤ[X])).toIntLinearMap ∘ₗ ψ := by
      refine (starBasis s).ext fun C => ?_
      obtain ⟨hC, hr, hg⟩ := C.2.attach_self
      rw [starBasis_apply]
      change ψ (H (Cob3l.homMk C.1)) = (X : ℤ[X]) • ψ (Cob3l.homMk C.1)
      rw [hH C.1 C.2, hψ _ hC, hψ _ C.2, hg, Finsupp.smul_single, smul_eq_mul, ← pow_succ']
      congr 1
      exact Subtype.ext (Set.ext fun i => and_congr_right fun _ => hr _ _)
    exact LinearMap.congr_fun h f

end Cob3l

end BarNatan
