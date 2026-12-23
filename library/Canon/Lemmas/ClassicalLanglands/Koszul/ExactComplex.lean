import Canon.Lemmas.ClassicalLanglands.Koszul.ExactAt
import Canon.Lemmas.ClassicalLanglands.Koszul.Symbol.Complex

/-!
# Exactness of Koszul complexes in terms of cochains

The Koszul complex of operators on a module is exact in a degree if and only if the cocycles with
values in the module are coboundaries. This does not depend on the ring of scalars.

## Main results

* `Koszul.exactAt_koszulComplex_iff_isExactAt`
* `Koszul.exactAt_koszulComplex_of_neg`: the degrees in which the complex is zero.
-/

noncomputable section

open CategoryTheory

namespace Koszul

variable {A B M : Type*} [CommRing A] [Ring B] [AddCommGroup M] [Module A M] [Module B M] {n : ℕ}
  {f : Fin n → Module.End A M} {hf : ∀ i j, ModuleCat.ofHom (f i) ≫ ModuleCat.ofHom (f j) =
    ModuleCat.ofHom (f j) ≫ ModuleCat.ofHom (f i)} {m : ℤ}

/-- **Exactness in terms of cochains**, for operators that are linear over two rings. -/
theorem exactAt_koszulComplex_iff_isExactAt {g : Fin n → Module.End B M} (h : ∀ i x, f i x = g i x)
    {p : ℕ} (hp : m + n = p) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (f i)) hf).ExactAt m ↔
      IsExactAt g Finset.univ p := by
  have h1 (c : Finset (Fin n) → M) : deriv f c = deriv g c := funext fun t => by
    rw [deriv_apply, deriv_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [h]
  rw [exactAt_koszulComplex_iff, hp]
  refine ⟨fun h a ha h0 => ?_, fun h c hc h0 => ?_⟩
  · obtain ⟨b, hb⟩ := h a (fun t ht => ha t (Finset.subset_univ t) (by omega))
      ((h1 a).trans (funext fun t => h0 t (Finset.subset_univ t)))
    exact ⟨b, fun t _ => congrFun ((h1 b).symm.trans hb) t⟩
  · obtain ⟨b, hb⟩ := h c (fun t _ ht => hc t (by omega)) fun t _ =>
      congrFun ((h1 c).symm.trans h0) t
    exact ⟨b, (h1 b).trans (funext fun t => hb t (Finset.subset_univ t))⟩

/-- The complex is exact where it is zero. -/
theorem exactAt_koszulComplex_of_neg (hm : m + n < 0) :
    (CochainComplex.koszulComplex n (fun i => ModuleCat.ofHom (f i)) hf).ExactAt m :=
  (exactAt_koszulComplex_iff _ _).2 fun c hc _ =>
    ⟨0, (map_zero _).trans (funext fun t => (hc t (by omega)).symm)⟩

end Koszul

end
