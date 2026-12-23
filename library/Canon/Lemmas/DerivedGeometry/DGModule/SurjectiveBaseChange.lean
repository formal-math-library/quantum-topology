import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange

/-!
# Base change along an acyclic surjection of algebras

A semifree module maps by an acyclic surjection to its base change along a surjection of dg
algebras with acyclic kernel, so a map out of it that is a quasi-isomorphism extends to one.

## Main results

* `DerivedGeometry.DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel`;
* `DerivedGeometry.DGModule.quasiIsomorphisms_baseChangeLift_of_kernel`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {A B : DGAlgCat.{u} k} (φ : A ⟶ B)
  (hsurj : ∀ (n : ℤ) (b : B.carrier), b ∈ B.deg n → ∃ a ∈ A.deg n, φ.toAlgHom a = b)
  (hker : ∀ (m : ℤ) (a : A.carrier), a ∈ A.deg (m - 1) → φ.toAlgHom a = 0 → A.d a = 0 →
    ∃ c ∈ A.deg m, φ.toAlgHom c = 0 ∧ A.d c = a)

include hsurj hker

/-- A semifree module maps by an acyclic surjection to its base change along a surjection of
algebras with acyclic kernel. -/
theorem isAcyclicSurjection_toBaseChangeHom_of_kernel (M : SemifreeModule A) :
    IsAcyclicSurjection (toBaseChangeHom φ M) := by
  refine ⟨fun n y hy => ?_, fun n x hx hφ hd => ?_⟩
  · let y' : M.basis →₀ B.carrier := y
    choose a ha he using fun i : M.basis => hsurj (n - M.degree i) (y' i) (hy i)
    let x : M.basis →₀ A.carrier := ∑ i ∈ y'.support, Finsupp.single i (a i)
    refine ⟨x, sum_mem fun i _ => M.single_mem (ha i) (sub_add_cancel _ _), ?_⟩
    show M.toBaseChange φ (∑ i ∈ y'.support, Finsupp.single i (a i)) = y'
    rw [map_sum]
    conv_rhs => rw [← y'.sum_single]
    exact Finset.sum_congr rfl fun i _ => (Finsupp.mapRange.addMonoidHom_apply _ _).trans
      ((Finsupp.mapRange_single (hf := map_zero φ.toAlgHom.toRingHom.toAddMonoidHom)).trans
        (congrArg _ (he i)))
  · have hx' : x ∈ M.degSubgroup (n + 1 - 1) := by rw [add_sub_cancel_right]; exact hx
    obtain ⟨y, hy, hy₀, hdy⟩ := M.exists_kernel_primitive (B := fun _ : PUnit.{1} => _)
      (fun _ => φ) (fun m a ha h₀ hda => by
        obtain ⟨c, hc, hc₀, e⟩ := hker m a ha (h₀ PUnit.unit) hda
        exact ⟨c, hc, fun _ => hc₀, e⟩)
      hx' (fun i _ => congrArg (fun w : M.basis →₀ B.carrier => w i) hφ) hd
    exact ⟨y, hy, Finsupp.ext fun i => hy₀ i PUnit.unit, hdy⟩

/-- The extension of a quasi-isomorphism along such a surjection is a quasi-isomorphism. -/
theorem quasiIsomorphisms_baseChangeLift_of_kernel {M : SemifreeModule A} {P : DGModule B}
    {f : M.toDGModule ⟶ P.restrictScalars φ} (hf : quasiIsomorphisms A f) :
    quasiIsomorphisms B (baseChangeLift φ f) :=
  quasiIsomorphisms_baseChangeLift φ
    (isAcyclicSurjection_toBaseChangeHom_of_kernel φ hsurj hker M).quasiIsomorphisms hf

end DerivedGeometry.DGModule
