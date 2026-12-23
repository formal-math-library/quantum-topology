/-
Embedded and abstract cobordisms modulo the local relations form equivalent categories.
-/
import Canon.Lemmas.BarNatan.DiskCob3.EssSurj
import Canon.Lemmas.BarNatan.DiskCob3l.BesideStrand
import Canon.Lemmas.BarNatan.Proofs.EmptyEnds
import Canon.Lemmas.BarNatan.Proofs.FullFaithful
import Canon.Lemmas.BarNatan.Proofs.SingleCircle

/-!
# Embedded and abstract cobordisms modulo the local relations

Bar-Natan's category `Cob³/l(2k)` has surfaces in the cylinder as its morphisms, up to isotopy and
modulo the local relations `S`, `T` and `4Tu`.  Modulo these relations only the surface matters, not
how it lies in the cylinder: the functor that forgets the embedding is an equivalence of categories.

## Main results

* `BarNatan.DiskCob3l.isEquivalence_forget`: forgetting the embedding is an equivalence.
-/

open CategoryTheory Function

namespace BarNatan.DiskCob3l

private theorem bijective_forget_zero_map' (S T : DiskCob3 (circlePoints 0)) :
    Bijective ((forget 0).map : ((proj _).obj S ⟶ (proj _).obj T) → _) :=
  bijective_forget_zero_map (fun _ _ hS hT hne => ⟨injective_forget_zero_map
    (fun S T => (bijective_forget_map S T).1) (by
      simpa only [Set.nonempty_iff_ne_empty, ← not_and_or] using hne),
    surjective_forget_zero_map hS hT hne⟩) S T

instance (k : ℕ) : (forget k).EssSurj where
  mem_essImage O := by
    obtain ⟨S, c, hS⟩ := DiskCob3.exists_isReading (k := k) O.as
    exact ⟨(proj _).obj S, ⟨forgetObjIso hS⟩⟩

/-- **Embedded cobordisms modulo the local relations are the same as abstract ones**: the functor
from `Cob³/l(2k)`, surfaces in the cylinder modulo `S`, `T` and `4Tu`, to abstract surfaces modulo
these relations is an equivalence of categories. -/
instance isEquivalence_forget : ∀ k, (forget k).IsEquivalence
  | 0 =>
    { full := ⟨fun {X Y} => (bijective_forget_zero_map' X.as Y.as).2⟩
      faithful := ⟨fun {X Y} _ _ h => (bijective_forget_zero_map' X.as Y.as).1 h⟩ }
  | _ + 1 => { }

end BarNatan.DiskCob3l
