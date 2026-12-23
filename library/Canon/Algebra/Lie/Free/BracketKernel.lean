import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Basic

open TensorProduct

namespace FreeLieAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

/-- The degree-`k` part `L_k(H)`: the span of the values of the Lie monomials of degree `k`
(bracketings of `k` generators). Meilhan–Suzuki do not define `L_k(H)`; that the sum over `k`
is direct is not proved here (that it spans is `FreeLieAlgebra.iSup_degreePart_eq_top`). For
`k = 0` it is the zero subspace, as no Lie monomial has degree `0`
(`FreeLieAlgebra.degreePart_zero`).

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14;
also §A.3.2, pdf pp. 486–487, of a second reference.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
noncomputable def degreePart (k : ℕ) : Submodule R (FreeLieAlgebra R X) :=
  Submodule.span R {z | ∃ m : FreeMagma X, m.length = k ∧ lieMonomial R m = z}

/-- The degree-`0` part of the free Lie algebra is zero: no Lie monomial has degree `0`.


See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 486.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem degreePart_zero : degreePart R X 0 = ⊥ := by
  rw [degreePart, Submodule.span_eq_bot]
  rintro _ ⟨m, hm, rfl⟩
  exact absurd hm (FreeMagma.length_pos m).ne'

variable {R X}

/-- The value of a Lie monomial lies in the part of the free Lie algebra of its degree.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14;
also §A.3.2, pdf pp. 486–487, of a second reference.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem lieMonomial_mem_degreePart (m : FreeMagma X) :
    lieMonomial R m ∈ degreePart R X m.length :=
  Submodule.subset_span ⟨m, rfl, rfl⟩

/-- A generator of the free Lie algebra lies in its degree-`1` part.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14;
also §A.3.2, pdf p. 486, of a second reference.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem of_mem_degreePart_one (x : X) : of R x ∈ degreePart R X 1 :=
  lieMonomial_mem_degreePart (FreeMagma.of x)

/-- The bracket of an element of degree `m` and an element of degree `n` has degree `m + n`.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14;
also §A.3.2, pdf p. 486, of a second reference.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem lie_mem_degreePart {m n : ℕ} {a b : FreeLieAlgebra R X}
    (ha : a ∈ degreePart R X m) (hb : b ∈ degreePart R X n) :
    ⁅a, b⁆ ∈ degreePart R X (m + n) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s, rfl, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨t, rfl, rfl⟩ := hb
      exact lieMonomial_mem_degreePart (s * t)
    | zero => simp
    | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
    | smul r x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ r hx

/-- An element `h` of `H`, a linear combination of the generators, lies in the degree-`1` part
of the free Lie algebra once sent into it.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14;
§A.3.2, pdf p. 486.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem linearCombination_mem_degreePart_one (h : X →₀ R) :
    Finsupp.linearCombination R (of R) h ∈ degreePart R X 1 := by
  have hle : Submodule.span R (Set.range (of R : X → FreeLieAlgebra R X)) ≤
      degreePart R X 1 := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact of_mem_degreePart_one x
  apply hle
  rw [← Finsupp.range_linearCombination]
  exact LinearMap.mem_range_self _ h

/-- The degree-`1` part of the free Lie algebra is the image of `H`, the linear combinations of
the generators (the map is injective: `linearCombination_of_injective`).


See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 486.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem degreePart_one_eq_range :
    degreePart R X 1 = LinearMap.range (Finsupp.linearCombination R (of R)) := by
  apply le_antisymm
  · rw [Finsupp.range_linearCombination, degreePart, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    cases m with
    | of x => exact Submodule.subset_span ⟨x, rfl⟩
    | mul a b =>
      have ha := FreeMagma.length_pos a
      have hb := FreeMagma.length_pos b
      change a.length + b.length = 1 at hm
      omega
  · rintro _ ⟨h, rfl⟩
    exact linearCombination_mem_degreePart_one h

section Injective

attribute [local instance] LieRing.ofAssociativeRing

/-- `H` maps injectively into the free Lie algebra: the Lie algebra map to the square-zero
extension `R ⊕ H` (commutative, hence with zero bracket) sending each generator `x` to `α_x`
recovers every linear combination of generators.


See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 486.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem linearCombination_of_injective :
    Function.Injective (Finsupp.linearCombination R (of R : X → FreeLieAlgebra R X)) := by
  let F := FreeLieAlgebra.lift R
    (fun x => (TrivSqZeroExt.inr (Finsupp.single x 1) : TrivSqZeroExt R (X →₀ R)))
  have key : ∀ h : X →₀ R, (F (Finsupp.linearCombination R (of R) h)).snd = h := by
    intro h
    induction h using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single x r => simp [F]
  intro a b hab
  rw [← key a, ← key b, hab]

end Injective

/-- The bracket of two elements of the sum of the parts `L_k(H)` lies in that sum.


See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 486.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem lie_mem_iSup_degreePart {a b : FreeLieAlgebra R X}
    (ha : a ∈ ⨆ k, degreePart R X k) (hb : b ∈ ⨆ k, degreePart R X k) :
    ⁅a, b⁆ ∈ ⨆ k, degreePart R X k := by
  refine Submodule.iSup_induction (degreePart R X)
    (motive := fun a => ⁅a, b⁆ ∈ ⨆ k, degreePart R X k) ha ?_ (by simp) ?_
  · intro m a ha
    refine Submodule.iSup_induction (degreePart R X)
      (motive := fun b => ⁅a, b⁆ ∈ ⨆ k, degreePart R X k) hb ?_ (by simp) ?_
    · intro n b hb
      exact Submodule.mem_iSup_of_mem (m + n) (lie_mem_degreePart ha hb)
    · intro x y hx hy
      rw [lie_add]
      exact add_mem hx hy
  · intro x y hx hy
    rw [add_lie]
    exact add_mem hx hy

/-- The parts `L_k(H)` together span the free Lie algebra: their sum is a Lie subalgebra holding
the generators, hence everything.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14;
§A.3.2, pdf pp. 486–487.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem iSup_degreePart_eq_top : ⨆ k, degreePart R X k = ⊤ := by
  let K : LieSubalgebra R (FreeLieAlgebra R X) :=
    { (⨆ k, degreePart R X k) with lie_mem' := fun ha hb => lie_mem_iSup_degreePart ha hb }
  let F := FreeLieAlgebra.lift R
    (fun x => (⟨of R x, Submodule.mem_iSup_of_mem 1 (of_mem_degreePart_one x)⟩ : K))
  have hF : K.incl.comp F = LieHom.id := hom_ext (fun x => by simp [F])
  rw [eq_top_iff]
  intro z _
  have hz : K.incl (F z) = z := by
    change (K.incl.comp F) z = z
    rw [hF]
    rfl
  rw [← hz]
  exact (F z).2

variable (R X)

/-- The Lie bracket map `H ⊗ L_k(H) → L_{k+1}(H)`, where `H` is the free module on the
generators, sent into the free Lie algebra as its linear combinations of generators. The passage
does not write the map out; it is read as `h ⊗ x ↦ [h, x]` (the sign `[x, h]` gives the same
kernel).


See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
noncomputable def bracketMap (k : ℕ) :
    (X →₀ R) ⊗[R] degreePart R X k →ₗ[R] degreePart R X (k + 1) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun h x => ⟨⁅Finsupp.linearCombination R (of R) h, (x : FreeLieAlgebra R X)⁆, by
      rw [add_comm]
      exact lie_mem_degreePart (linearCombination_mem_degreePart_one h) x.2⟩)
    (fun h₁ h₂ x => Subtype.ext (by simp [add_lie]))
    (fun r h x => Subtype.ext (by simp [smul_lie]))
    (fun h x₁ x₂ => Subtype.ext (by simp [lie_add]))
    (fun r h x => Subtype.ext (by simp [lie_smul]))

/-- The Lie bracket map sends `h ⊗ x` to the bracket `[h, x]` in the free Lie algebra.


See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
@[simp]
theorem coe_bracketMap_tmul (k : ℕ) (h : X →₀ R) (x : degreePart R X k) :
    (bracketMap R X k (h ⊗ₜ x) : FreeLieAlgebra R X) =
      ⁅Finsupp.linearCombination R (of R) h, (x : FreeLieAlgebra R X)⁆ :=
  rfl

/-- `D_k(H)`: the kernel of the Lie bracket map `H ⊗ L_k(H) → L_{k+1}(H)`, where `H` is the
abelianization of the free group `F_l` (rendered rationally as the free module on the generators;
that identification is not proved) and `L(H)` is the free Lie algebra on `H`, with `L_k(H)` its
degree-`k` part (that the sum over `k` is direct is not proved in this file). The source works
over `ℚ` with `l` generators; here any commutative ring `R` and any type `X` of generators. At
`k = 0`, where the source says nothing, `L_0(H)` is zero and `D_0(H)` is the whole (zero) space.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
noncomputable def bracketKernel (k : ℕ) : Submodule R ((X →₀ R) ⊗[R] degreePart R X k) :=
  LinearMap.ker (bracketMap R X k)

/-- An element of `H ⊗ L_k(H)` lies in `D_k(H)` exactly when the bracket map kills it.


See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem mem_bracketKernel_iff {k : ℕ} (t : (X →₀ R) ⊗[R] degreePart R X k) :
    t ∈ bracketKernel R X k ↔ bracketMap R X k t = 0 :=
  LinearMap.mem_ker

end FreeLieAlgebra
