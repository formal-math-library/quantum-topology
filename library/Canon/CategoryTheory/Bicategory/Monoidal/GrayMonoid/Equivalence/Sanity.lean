import Canon.CategoryTheory.Bicategory.Monoidal.GrayMonoid.Equivalence
import Canon.Models.ThinMonoidBicat
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Ring.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MonoidalTwoFunctorEquivalenceSanity

open CategoryTheory Bicategory ThinMonoidBicat
open scoped Pseudofunctor.StrongTrans

section Properties

variable {M M' : Type*} [Bicategory M] [Bicategory M'] {MB : MonoidalBicategory M}
  {MB' : MonoidalBicategory M'} {H : MonoidalHomomorphism MB MB'}

/-- Property: a monoidal 2-functor equivalence reaches every object up to equivalence. -/
theorem exists_equivalent_obj (h : H.IsEquivalence) (y : M') :
    ∃ x, Bicategory.Equivalent M' y (H.obj x) := by
  obtain ⟨G, ⟨f, g, ⟨i⟩, ⟨j⟩⟩, -⟩ := h
  exact ⟨G.obj y, f.app y, g.app y,
    ⟨⟨i.hom.as.app y, i.inv.as.app y,
      congrArg (fun t => t.as.app y) i.hom_inv_id, congrArg (fun t => t.as.app y) i.inv_hom_id⟩⟩,
    ⟨⟨j.hom.as.app y, j.inv.as.app y,
      congrArg (fun t => t.as.app y) j.hom_inv_id, congrArg (fun t => t.as.app y) j.inv_hom_id⟩⟩⟩

/-- Property: an object can be recovered, up to equivalence, from its image under a monoidal
2-functor equivalence. -/
theorem exists_equivalent_of_obj (h : H.IsEquivalence) :
    ∃ G : M' → M, ∀ x, Bicategory.Equivalent M x (G (H.obj x)) := by
  obtain ⟨G, -, f, g, ⟨i⟩, ⟨j⟩⟩ := h
  exact ⟨G.obj, fun x => ⟨f.app x, g.app x,
    ⟨⟨i.hom.as.app x, i.inv.as.app x,
      congrArg (fun t => t.as.app x) i.hom_inv_id, congrArg (fun t => t.as.app x) i.inv_hom_id⟩⟩,
    ⟨⟨j.hom.as.app x, j.inv.as.app x,
      congrArg (fun t => t.as.app x) j.hom_inv_id, congrArg (fun t => t.as.app x) j.inv_hom_id⟩⟩⟩⟩

end Properties

/-- Instance (Remark 2.1.8): negation `n ↦ -n` on the thin model of `ℤ` is a monoidal 2-functor
equivalence, with inverse 2-functor negation again. -/
theorem isEquivalence_tHom_neg : (tHom (AddMonoidHom.mulLeft (-1 : ℤ))).IsEquivalence :=
  ⟨tMap fun n => -1 * n,
    equivalent_of_equivalence (tEquiv _ _ fun x => ThinPt.ext (by
      change x.val = -1 * (-1 * x.val)
      ring)),
    equivalent_of_equivalence (tEquiv _ _ fun x => ThinPt.ext (by
      change x.val = -1 * (-1 * x.val)
      ring))⟩

/-- Instance (Remark 2.1.8): the swap of the two summands is a monoidal 2-functor equivalence of the
thin model of `ℕ × ℕ`, with inverse 2-functor the swap again. -/
theorem isEquivalence_tHom_swap :
    (tHom (AddEquiv.prodComm : ℕ × ℕ ≃+ ℕ × ℕ).toAddMonoidHom).IsEquivalence :=
  ⟨tMap Prod.swap, equivalent_of_equivalence (tEquiv _ _ fun _ => ThinPt.ext rfl),
    equivalent_of_equivalence (tEquiv _ _ fun _ => ThinPt.ext rfl)⟩

/-- Halving is a retraction of doubling on the thin model of `ℕ`: the identity is equivalent to
`H ⋙ G` for `H` doubling and `G` halving. So the condition `1 ≃ H ⋙ G` alone holds for doubling. -/
theorem double_retraction :
    Bicategory.Equivalent (ThinPt ℕ ⥤ᵖ ThinPt ℕ) (Pseudofunctor.id (ThinPt ℕ))
      ((tHom (AddMonoidHom.mulLeft (2 : ℕ))).toPseudofunctor.comp (tMap fun n => n / 2)) :=
  equivalent_of_equivalence (tEquiv _ _ fun x => ThinPt.ext (by
    change x.val = 2 * x.val / 2
    omega))

/-- Non-instance (Remark 2.1.8): doubling on the thin model of `ℕ` is not a monoidal 2-functor
equivalence, although it has a retraction (`double_retraction`): the object `1` is not equivalent
to any doubled object, so `1 ≃ G ⋙ H` fails for every `G`. -/
theorem not_isEquivalence_tHom_double :
    ¬ (tHom (AddMonoidHom.mulLeft (2 : ℕ))).IsEquivalence := by
  rintro ⟨G, ⟨f, -⟩, -⟩
  have h := congrArg ThinPt.val (f.app ⟨1⟩).eq
  change 1 = 2 * (G.obj ⟨1⟩).val at h
  omega

/-- Every object of the point is the image of an object of `ℕ` under the zero map: the identity
of the point is equivalent to `G ⋙ H` for `H` the zero map and `G` constant at `0`. -/
theorem zero_essSurj :
    Bicategory.Equivalent (ThinPt PUnit ⥤ᵖ ThinPt PUnit) (Pseudofunctor.id (ThinPt PUnit))
      ((tMap fun _ => (0 : ℕ)).comp (tHom (0 : ℕ →+ PUnit.{1})).toPseudofunctor) :=
  equivalent_of_equivalence (tEquiv _ _ fun _ => ThinPt.ext rfl)

/-- Non-instance (Remark 2.1.8): the zero map from the thin model of `ℕ` to the point is not a
monoidal 2-functor equivalence, although every object of the point is hit (`zero_essSurj`): the
objects `0` and `1` would both be equivalent to `G` of the point, so `1 ≃ H ⋙ G` fails. -/
theorem not_isEquivalence_tHom_zero : ¬ (tHom (0 : ℕ →+ PUnit.{1})).IsEquivalence := by
  rintro ⟨G, -, ⟨f, -⟩⟩
  have h₀ := congrArg ThinPt.val (f.app ⟨0⟩).eq
  have h₁ := congrArg ThinPt.val (f.app ⟨1⟩).eq
  exact Nat.zero_ne_one (h₀.trans h₁.symm)

/-- Instance of the relation (Remark 2.1.8): the thin models of `ℕ` and of `ULift ℕ`, one monoid on
two types of objects (a relabelling), are equivalent by a monoidal 2-functor equivalence. -/
theorem monoidallyEquivalent_ulift : (tM ℕ).MonoidallyEquivalent (tM (ULift.{0} ℕ)) :=
  ⟨tHom AddEquiv.ulift.symm.toAddMonoidHom, tMap ULift.down,
    equivalent_of_equivalence (tEquiv _ _ fun _ => ThinPt.ext rfl),
    equivalent_of_equivalence (tEquiv _ _ fun _ => ThinPt.ext rfl)⟩

/-- The underlying 2-categories of the thin models of `ℕ` and `ℤ` are equivalent: the bijection
`ℕ ≃ ℤ` induces an equivalence of bicategories (no monoidal structure asked). -/
theorem isEquivalence_tMap_nat_int : (tMap Equiv.intEquivNat.symm).IsEquivalence :=
  ⟨tMap Equiv.intEquivNat,
    equivalent_of_equivalence (tEquiv _ _ fun x => ThinPt.ext
      (Equiv.intEquivNat.symm_apply_apply x.val).symm),
    equivalent_of_equivalence (tEquiv _ _ fun x => ThinPt.ext
      (Equiv.intEquivNat.apply_symm_apply x.val).symm)⟩

/-- Non-instance of the relation (Remark 2.1.8): the thin models of `ℕ` and `ℤ` are not
equivalent by any monoidal 2-functor equivalence `tM ℕ → tM ℤ`, although their underlying
2-categories are equivalent (`isEquivalence_tMap_nat_int`). The comparisons `χ`, `ι` of a
monoidal homomorphism force `H(n) = n · H(1)` on objects, and such a map hits not both `1` and
`-1`. -/
theorem not_monoidallyEquivalent_nat_int : ¬ (tM ℕ).MonoidallyEquivalent (tM ℤ) := by
  rintro ⟨H, G, ⟨f, -⟩, -⟩
  have hι : (H.obj ⟨0⟩).val = 0 := (congrArg ThinPt.val H.ι.hom.eq).symm
  have hχ : ∀ m n : ℕ, (H.obj ⟨m⟩).val + (H.obj ⟨n⟩).val = (H.obj ⟨m + n⟩).val :=
    fun m n => congrArg ThinPt.val (H.χ.hom.app (⟨m⟩, ⟨n⟩)).eq
  have hlin : ∀ n : ℕ, (H.obj ⟨n⟩).val = n * (H.obj ⟨1⟩).val := by
    intro n
    induction n with
    | zero => simpa using hι
    | succ n ih =>
      rw [← hχ n 1, ih]
      push_cast
      ring
  have hf : ∀ b : ℤ, b = (H.obj (G.obj ⟨b⟩)).val := fun b => congrArg ThinPt.val (f.app ⟨b⟩).eq
  have hp : (1 : ℤ) = (G.obj ⟨1⟩).val * (H.obj ⟨1⟩).val := (hf 1).trans (hlin _)
  have hn : (-1 : ℤ) = (G.obj ⟨-1⟩).val * (H.obj ⟨1⟩).val := (hf (-1)).trans (hlin _)
  have hc : (H.obj ⟨1⟩).val ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hp
    exact one_ne_zero hp
  have hsum : (((G.obj ⟨1⟩).val + (G.obj ⟨-1⟩).val : ℕ) : ℤ) * (H.obj ⟨1⟩).val = 0 := by
    push_cast
    linarith
  rcases mul_eq_zero.mp hsum with h | h
  · have h1 : (G.obj ⟨1⟩).val = 0 := by omega
    rw [h1] at hp
    norm_num at hp
  · exact hc h

end MonoidalTwoFunctorEquivalenceSanity
