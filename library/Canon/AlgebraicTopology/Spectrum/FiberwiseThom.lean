import Mathlib.Topology.FiberBundle.Basic

open Bundle Set Filter Topology

namespace Bundle

/-- The underlying set `E ⊔ X` of the *fibrewise one-point compactification* `E^∞` of a bundle
with fibres `E x` over `X = B` and model fibre `F`: the points of the total space, and for each
`x ∈ X` the point `∞_x` at infinity of the fibre `E_x`. Its topology is
`Bundle.FiberwiseOnePoint.instTopologicalSpace`.
See more: Schommer-Pries, Invertible topological field theories, §3.2, prose (unnumbered, p. 25).
Catalogue: qt-def-fiberwise-one-point-compactification. -/
def FiberwiseOnePoint {B : Type*} (F : Type*) (E : B → Type*) : Type _ :=
  TotalSpace F E ⊕ B

namespace FiberwiseOnePoint

variable {B : Type*} (F : Type*) (E : B → Type*)

/-- A point of the total space `E`, as a point of `E^∞`.
See more: Schommer-Pries, Invertible topological field theories, §3.2, prose (unnumbered, p. 25).
Catalogue: qt-def-fiberwise-one-point-compactification. -/
def ofTotalSpace : TotalSpace F E → FiberwiseOnePoint F E := Sum.inl

/-- The point `∞_x ∈ E^∞` at infinity of the fibre `E_x`; `x ↦ ∞_x` is the section at infinity.
See more: Schommer-Pries, Invertible topological field theories, §3.2, prose (unnumbered, p. 25).
Catalogue: qt-def-fiberwise-one-point-compactification. -/
def infty : B → FiberwiseOnePoint F E := Sum.inr

/-- The projection `E^∞ → X`, `e ↦ π e`, `∞_x ↦ x`, exhibiting `E^∞` as a space over `X` whose
fibre over `x` is the one-point compactification of `E_x`.
See more: Schommer-Pries, Invertible topological field theories, §3.2, prose (unnumbered, p. 25).
Catalogue: qt-def-fiberwise-one-point-compactification. -/
def proj : FiberwiseOnePoint F E → B := Sum.elim TotalSpace.proj id

variable [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The topology of `E^∞`: `V` is open iff its trace on `E` is open in `E`, the set
`{x | ∞_x ∈ V}` is open in `X`, and every `x` with `∞_x ∈ V` has a neighbourhood `W` and a
compact `K` in the model fibre such that every point of `E \ V` over `W` has its fibre
coordinate (trivialization at `x`) in `K`.
Over a point this is the one-point compactification of the fibre.
The second clause of the printed definition (Schommer-Pries, §3.2, p. 25) is NOT taken
literally. Read literally it makes every set `{∞_x}` open (its trace on `E` is empty, and the
empty set is compact), against the printed sentence that follows it. It is replaced here by
the two clauses stated above: the set `{x | ∞_x ∈ V}` is open in `X`, and it is the COMPLEMENT
of `V` in the fibres over a neighbourhood of `x` that is bounded, by one compact set of the
model fibre for the whole neighbourhood. Why compactness of `E_x \ V` for each `x` separately
is not enough is said in the header of this file. The printed bundle is a vector bundle
(p. 25); here it is any fibre bundle with model fibre `F`.
See more: Schommer-Pries, Invertible topological field theories, §3.2, prose (unnumbered, p. 25).
Catalogue: qt-def-fiberwise-one-point-compactification. -/
instance instTopologicalSpace : TopologicalSpace (FiberwiseOnePoint F E) where
  IsOpen V := IsOpen (ofTotalSpace F E ⁻¹' V) ∧ IsOpen (infty F E ⁻¹' V) ∧
    ∀ b ∈ infty F E ⁻¹' V, ∃ W ∈ 𝓝 b, ∃ K : Set F, IsCompact K ∧
      ∀ x ∉ ofTotalSpace F E ⁻¹' V, x.proj ∈ W → (trivializationAt F E b x).2 ∈ K
  isOpen_univ := ⟨isOpen_univ, isOpen_univ, fun _ _ => ⟨univ, univ_mem, ∅, isCompact_empty,
    fun _ hx _ => (hx trivial).elim⟩⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, hU.2.1.inter hV.2.1, fun b hb => by
    obtain ⟨W₁, h₁, K₁, hK₁, hC₁⟩ := hU.2.2 b hb.1
    obtain ⟨W₂, h₂, K₂, hK₂, hC₂⟩ := hV.2.2 b hb.2
    refine ⟨W₁ ∩ W₂, inter_mem h₁ h₂, K₁ ∪ K₂, hK₁.union hK₂, fun x hx hW => ?_⟩
    by_cases hxU : ofTotalSpace F E x ∈ U
    · exact Or.inr (hC₂ x (fun hxV => hx ⟨hxU, hxV⟩) hW.2)
    · exact Or.inl (hC₁ x hxU hW.1)⟩
  isOpen_sUnion S hS := ⟨by rw [preimage_sUnion]; exact isOpen_biUnion fun U hU => (hS U hU).1,
    by rw [preimage_sUnion]; exact isOpen_biUnion fun U hU => (hS U hU).2.1,
    fun b hb => by
      obtain ⟨U, hUS, hU⟩ := mem_sUnion.1 (mem_preimage.1 hb)
      obtain ⟨W, hW, K, hK, hC⟩ := (hS U hUS).2.2 b hU
      exact ⟨W, hW, K, hK, fun x hx => hC x fun hxU => hx (mem_sUnion.2 ⟨U, hUS, hxU⟩)⟩⟩

/-- Unfolding of the topology of the fibrewise one-point compactification.
See more: Schommer-Pries, Invertible topological field theories, §3.2, prose (unnumbered, p. 25).
Catalogue: qt-def-fiberwise-one-point-compactification. -/
@[simp]
theorem isOpen_iff (V : Set (FiberwiseOnePoint F E)) :
    IsOpen V ↔ IsOpen (ofTotalSpace F E ⁻¹' V) ∧ IsOpen (infty F E ⁻¹' V) ∧
      ∀ b ∈ infty F E ⁻¹' V, ∃ W ∈ 𝓝 b, ∃ K : Set F, IsCompact K ∧
        ∀ x ∉ ofTotalSpace F E ⁻¹' V, x.proj ∈ W → (trivializationAt F E b x).2 ∈ K :=
  Iff.rfl

end FiberwiseOnePoint

section FiberwiseThomSpace

variable {B M : Type*} (F : Type*) (E : B → Type*) (p : B → M)

/-- The map `E^∞ ⊔ M → E ⊔ M` collapsing `∞_x` to `p x` (and `∞_m` to `m`), the identity on `E`;
its fibres are the classes of the pushout `E^∞ ⊔_X M`, i.e. the identifications
`∞_x ∼ ∞_{x'} ∼ ∞_m` whenever `p x = p x' = m`.
See more: Schommer-Pries, Invertible topological field theories, Definition 3.6 (p. 25).
Catalogue: qt-def-fiberwise-thom-space. -/
def FiberwiseThomSpace.collapse : FiberwiseOnePoint F E ⊕ M → TotalSpace F E ⊕ M :=
  Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ p)) Sum.inr

/-- The *fibrewise Thom space* `Th^{f.w.}_M(E)` of a bundle `E` over `X = B` along `p : X → M`:
the pushout `E^∞ ⊔_X M` of the section at infinity `X → E^∞` along `p`, i.e. the quotient of
`E^∞ ⊔ M` by `∞_x ∼ p x`. When `p` is a surjective quotient map (e.g. an open continuous
surjection such as a bundle projection) it is `E^∞ / (∞_x ∼ ∞_{x'} ⇔ p x = p x')`; in general
the pushout topology is coarser, and it is kept deliberately. For `M = pt` it is the Thom space
`Tξ`; for `X = ∅` it is `M`.
In Schommer-Pries (Definition 3.6, p. 25) the printed space is a quotient of `E^∞` ALONE;
this declaration is NOT that quotient but the pushout described above. It has a point `∞_m` for
EVERY `m` of `M` (`FiberwiseThomSpace.infty`), and a set `U` of it is open only if its set of
points at infinity `{m | ∞_m ∈ U}` is open in `M`. It differs from the printed quotient in two
cases. When `p` is not onto, the points `∞_m` with `m` outside `p(X)` are not points of the
printed quotient (for `X = ∅` the printed quotient is empty and this space is `M`). When `p` is
onto and not a quotient map, the two have the same points. Remark (an example in words, not a
proved fact of this library): the topology here can then be strictly coarser. Take the zero
bundle over a discrete space `X`, for `M` the same set with a topology that is not discrete, and
for `p` the identity map: the printed quotient is discrete, while here a set is open only if its
set of points at infinity is open in `M`. The pushout is taken so that the family has a member
over every `m` of `M` (p. 25), a single point over an `m` outside `p(X)`, and so that the printed
sentence on `M = pt` holds for every `X`, the empty one included.
See more: Schommer-Pries, Invertible topological field theories, Definition 3.6 (p. 25).
Catalogue: qt-def-fiberwise-thom-space. -/
def FiberwiseThomSpace : Type _ :=
  Quotient (Setoid.ker (FiberwiseThomSpace.collapse F E p))

/-- The quotient map `E^∞ ⊔ M → Th^{f.w.}_M(E)`.
See more: Schommer-Pries, Invertible topological field theories, Definition 3.6 (p. 25).
Catalogue: qt-def-fiberwise-thom-space. -/
def FiberwiseThomSpace.mk : FiberwiseOnePoint F E ⊕ M → FiberwiseThomSpace F E p :=
  Quotient.mk _

/-- The section at infinity `M → Th^{f.w.}_M(E)`, `m ↦ ∞_m`, the basepoint of the fibre over `m`
(the common image of the `∞_x` with `p x = m`).
See more: Schommer-Pries, Invertible topological field theories, Definition 3.6 (p. 25).
Catalogue: qt-def-fiberwise-thom-space. -/
def FiberwiseThomSpace.infty (m : M) : FiberwiseThomSpace F E p :=
  FiberwiseThomSpace.mk F E p (Sum.inr m)

variable [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The topology of `Th^{f.w.}_M(E)`: the quotient topology from `E^∞ ⊔ M`, so that it is the
pushout `E^∞ ⊔_X M` in topological spaces.
See more: Schommer-Pries, Invertible topological field theories, Definition 3.6 (p. 25).
Catalogue: qt-def-fiberwise-thom-space. -/
instance FiberwiseThomSpace.instTopologicalSpace :
    TopologicalSpace (FiberwiseThomSpace F E p) :=
  instTopologicalSpaceQuotient

end FiberwiseThomSpace

end Bundle
