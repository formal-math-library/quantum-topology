import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.NodupEquivFin


open scoped BigOperators

namespace List

def IsWord {n : ℕ} (w : List (Fin n)) : Prop :=
  w.Nodup ∧ ∀ a, a ∈ w

theorem IsWord.length_eq {n : ℕ} {w : List (Fin n)} (h : IsWord w) : w.length = n :=
  Fin.equiv_iff_eq.mp ⟨List.Nodup.getEquivOfForallMemList w h.1 h.2⟩

theorem isWord_ofFn {n : ℕ} (o : Equiv.Perm (Fin n)) : IsWord (List.ofFn o) :=
  ⟨List.nodup_ofFn.2 o.injective, fun a => List.mem_ofFn.2 ⟨o.symm a, o.apply_symm_apply a⟩⟩

theorem IsWord.map {m n : ℕ} (e : Fin m ≃ Fin n) {w : List (Fin m)} (h : IsWord w) :
    IsWord (w.map e) :=
  ⟨h.1.map e.injective, fun a => List.mem_map.2 ⟨e.symm a, h.2 _, e.apply_symm_apply a⟩⟩

def wordComp {k : ℕ} (js : Fin k → ℕ) (w : List (Fin k)) (v : ∀ i, List (Fin (js i))) :
    List (Fin (∑ i, js i)) :=
  w.flatMap fun i => (v i).map fun r => finSigmaFinEquiv ⟨i, r⟩

theorem IsWord.wordComp {k : ℕ} (js : Fin k → ℕ) {w : List (Fin k)}
    {v : ∀ i, List (Fin (js i))} (hw : IsWord w) (hv : ∀ i, IsWord (v i)) :
    IsWord (List.wordComp js w v) := by
  refine ⟨List.nodup_flatMap.2 ⟨fun i _ => (hv i).1.map fun r r' h => ?_, hw.1.imp
    fun {i i'} hii' a ha ha' => ?_⟩, fun a => ?_⟩
  · simpa using finSigmaFinEquiv.injective h
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r', -, h⟩ := List.mem_map.1 ha'
    exact hii' (congrArg Sigma.fst (finSigmaFinEquiv.injective h)).symm
  · obtain ⟨⟨i, r⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    exact List.mem_flatMap.2 ⟨i, hw.2 i, List.mem_map.2 ⟨r, (hv i).2 r, rfl⟩⟩

end List

namespace Equiv.Perm

def ofWord {n : ℕ} (w : List (Fin n)) (h : w.IsWord) : Equiv.Perm (Fin n) :=
  (finCongr h.length_eq).symm.trans (List.Nodup.getEquivOfForallMemList w h.1 h.2)

@[simp]
theorem ofFn_ofWord {n : ℕ} (w : List (Fin n)) (h : w.IsWord) : List.ofFn (ofWord w h) = w :=
  calc List.ofFn (ofWord w h)
      = List.ofFn fun i : Fin n => w.get (Fin.cast h.length_eq.symm i) := rfl
    _ = List.ofFn w.get := (List.ofFn_congr h.length_eq _).symm
    _ = w := List.ofFn_get w

theorem ext_ofFn {n : ℕ} {o o' : Equiv.Perm (Fin n)} (h : List.ofFn o = List.ofFn o') :
    o = o' :=
  Equiv.ext (congrFun (List.ofFn_inj.1 h))

end Equiv.Perm
