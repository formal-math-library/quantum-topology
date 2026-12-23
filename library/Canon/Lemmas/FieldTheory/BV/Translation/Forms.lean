/-
Convenient structures carried over to the values of a prefactorization algebra of elements.
-/
import Canon.FieldTheory.ConvenientSpace

/-!
# Linear forms read through an identification

The forms `φ i (e a)` make a vector space convenient when `e` identifies it with a convenient space
with the forms `φ i`, and the bounded sets are those whose images are bounded.

## Main results

* `IsConvenientOn.of_identification`: the convenient structure.
* `IsScalarlyBoundedMap.of_identification`: bounded maps.
* `isScalarlyBounded_forms_iff`: its bounded sets.
-/

open Filter Set
open scoped Topology

variable {V Z ι : Type*} {φ : ι → Z → ℝ} {e : V → Z} {P : Set (V → ℝ)}

/-- The bounded sets of the forms read through a map are those with bounded images. -/
theorem isScalarlyBounded_forms_iff (hP : P = {ψ | ∃ i, ψ = fun a => φ i (e a)}) {B : Set V} :
    IsScalarlyBounded (fun ψ : P => ψ.1) B ↔ IsScalarlyBounded φ (e '' B) := by
  subst hP
  constructor
  · intro h i
    obtain ⟨c, hc⟩ := h ⟨_, i, rfl⟩
    exact ⟨c, by rintro _ ⟨a, ha, rfl⟩; exact hc a ha⟩
  · rintro h ⟨_, i, rfl⟩
    obtain ⟨c, hc⟩ := h i
    exact ⟨c, fun a ha => hc _ ⟨a, ha, rfl⟩⟩

/-- A map that is bounded on the identified spaces is bounded. -/
theorem IsScalarlyBoundedMap.of_identification {V' Z' ι' : Type*} {ψ : ι' → Z' → ℝ} {e' : V' → Z'}
    {Q : Set (V' → ℝ)} {S : Set Z} {D : Z → Z'} (hD : IsScalarlyBoundedMap φ ψ S D)
    (hS : ∀ a, e a ∈ S) {f : V → V'} (hf : ∀ a, e' (f a) = D (e a))
    (hP : P = {ψ | ∃ i, ψ = fun a => φ i (e a)}) (hQ : Q = {χ | ∃ i, χ = fun a => ψ i (e' a)}) :
    IsScalarlyBoundedMap (fun ψ : P => ψ.1) (fun χ : Q => χ.1) univ f := fun B _ hB => by
  have h := hD (e '' B) (by rintro _ ⟨a, -, rfl⟩; exact hS a)
    ((isScalarlyBounded_forms_iff hP).1 hB)
  refine (isScalarlyBounded_forms_iff hQ).2 ?_
  rw [image_image] at h ⊢
  simpa only [hf] using h

/-- **A space identified with a convenient one is convenient.** -/
theorem IsConvenientOn.of_identification [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    {S : Set Z} (h : IsConvenientOn φ S) (hadd : ∀ a b, e (a + b) = e a + e b)
    (hsmul : ∀ (c : ℝ) a, e (c • a) = c • e a) (hinj : Function.Injective e) (hS : range e = S)
    (hP : P = {ψ | ∃ i, ψ = fun a => φ i (e a)}) : IsConvenientOn (fun ψ : P => ψ.1) univ := by
  have hmem : ∀ a, e a ∈ S := fun a => hS ▸ mem_range_self a
  have hb := fun B : Set V => isScalarlyBounded_forms_iff (φ := φ) (e := e) hP (B := B)
  subst hP
  have h0 : e 0 = 0 := by simpa using hadd 0 0
  have hsub : ∀ a b, e (a - b) = e a - e b := fun a b => by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  refine ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, i, rfl⟩ a - b -
    exact (congrArg (φ i) (hadd a b)).trans (h.map_add i _ (hmem a) _ (hmem b))
  · rintro ⟨_, i, rfl⟩ c a -
    exact (congrArg (φ i) (hsmul c a)).trans (h.map_smul i c _ (hmem a))
  · intro a _ ha
    exact hinj ((h.eq_zero _ (hmem a) fun i => ha ⟨_, i, rfl⟩).trans h0.symm)
  · intro x t B _ _ hB ht hd
    obtain ⟨_, hz, hlim⟩ := h.exists_tendsto (fun j => e (x j)) t (e '' B) (fun j => hmem _)
      (by rintro _ ⟨a, -, rfl⟩; exact hmem a) ((hb B).1 hB) ht fun j k => by
        obtain ⟨b, hbB, hb⟩ := hd j k
        exact ⟨e b, ⟨b, hbB, rfl⟩, by rw [← hsub, hb, hsmul]⟩
    rw [← hS] at hz
    obtain ⟨a, rfl⟩ := hz
    refine ⟨a, trivial, ?_⟩
    rintro ⟨_, i, rfl⟩
    exact hlim i
