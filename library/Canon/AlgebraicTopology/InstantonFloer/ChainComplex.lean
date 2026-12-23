import Canon.AlgebraicTopology.InstantonFloer.Setup
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Topology.Homotopy.Path
/-!
# The instanton chain complex

Chain groups on critical points with orientation sets, the maps of trajectories, the differential
and its homology, and the grading of the chains modulo two.
-/

open DirectSum

namespace InstantonFloer

/-- `ℤΛ`, the group belonging to the orientation set `Λ`: the functions `f : Λ → ℤ` with
`f (-o) = -f o`. The generator attached to `o` takes the value `1` at `o` and `-1` at `-o`. Defined
for every type with an involutive negation, which is wider than the source, where `Λ` is a
two-element set and `-o` is its other element. Under those conditions (`Nat.card Λ = 2` and `-o ≠ o`
for all `o`) the group is infinite cyclic. In general it is a product of one copy of `ℤ` for each
pair `{o, -o}` with `-o ≠ o`, and where `-o = o` every member vanishes at `o`. `FloerData` carries
both conditions (its fields `card_orientation` and `neg_ne`); `oddFunctions` itself does not ask
them.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-infinite-cyclic-group-z-and-the-trajectory-isomorphism-a-che. -/
def oddFunctions (Λ : Type) [InvolutiveNeg Λ] : AddSubgroup (Λ → ℤ) where
  carrier := {f | Function.Odd f}
  zero_mem' := Function.Odd.zero
  add_mem' hf hg := Function.Odd.add hf hg
  neg_mem' {f} hf o := by
    simp only [Pi.neg_apply]
    rw [hf o]

/-- The isomorphism `[Ǎ] : ℤΛ(β₁) → ℤΛ(β₀)` induced by a bijection `e : Λ(β₁) → Λ(β₀)` of
orientation sets commuting with orientation reversal (the bijection a translation-oriented
one-dimensional component `[Ǎ]` of `M(β₁, β₀)₁` determines): the generator of `o` goes to the
generator of `e o`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-infinite-cyclic-group-z-and-the-trajectory-isomorphism-a-che. -/
def oddFunctions.map {Λ₁ Λ₂ : Type} [InvolutiveNeg Λ₁] [InvolutiveNeg Λ₂] (e : Λ₁ ≃ Λ₂)
    (he : ∀ o, e (-o) = -e o) : oddFunctions Λ₁ ≃+ oddFunctions Λ₂ where
  toFun f := ⟨(f : Λ₁ → ℤ) ∘ e.symm, fun o => by
    simp only [Function.comp_apply]
    rw [← f.2 (e.symm o)]
    exact congrArg _ (e.injective (by rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]))⟩
  invFun g := ⟨(g : Λ₂ → ℤ) ∘ e, fun o => by
    simp only [Function.comp_apply]
    rw [← g.2 (e o), he]⟩
  left_inv f := Subtype.ext (funext fun x => congrArg (f : Λ₁ → ℤ) (e.symm_apply_apply x))
  right_inv g := Subtype.ext (funext fun x => congrArg (g : Λ₂ → ℤ) (e.apply_symm_apply x))
  map_add' _ _ := rfl

variable {Cr M : Type} [DecidableEq Cr] [Fintype M]

/-- The Floer chain group `C_*(Y, K, P) = ⨁_{β ∈ C_π} ℤΛ(β)`, for critical points `β : Cr` with
orientation sets `Λ β` (relative to the basepoint `θ`). `Cr` is not asked finite.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (13)-(14), §3.6.
Catalogue: qt-con-floer-chain-complex. -/
abbrev FloerChainGroup (Λ : Cr → Type) [∀ β, InvolutiveNeg (Λ β)] : Type :=
  ⨁ β, oddFunctions (Λ β)

variable {Λ : Cr → Type} [∀ β, InvolutiveNeg (Λ β)]

/-- The summand `[Ǎ]` of `∂` for one component from `β₁` to `β₀` inducing `e : Λ(β₁) → Λ(β₀)`, as
an endomorphism of `C_*`: take the `ℤΛ(β₁)` component, apply `[Ǎ]`, place it in `ℤΛ(β₀)`.
This is the source's `ε[Ă]`, extended by zero to `C_*`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (13)-(14), §3.6.
Catalogue: qt-con-floer-chain-complex. -/
def trajectoryMap {β₁ β₀ : Cr} (e : Λ β₁ ≃ Λ β₀) (he : ∀ o, e (-o) = -e o) :
    FloerChainGroup Λ →+ FloerChainGroup Λ :=
  (DirectSum.of (fun β => oddFunctions (Λ β)) β₀).comp
    ((oddFunctions.map e he).toAddMonoidHom.comp (DFinsupp.evalAddMonoidHom β₁))

/-- The Floer data from which `(C_*, ∂)` is built, for critical points `Cr` with orientation sets
`Λ β`, lying in the configuration space `B` by `ι`, with the path-dependent grading `gr_z`. `M`,
`e`, `gr`, `z`, `ι` are inputs tied to no `(Y, K, P)`; `M` need not be all components, nor `ι`
injective; §3.6 prints no pairing. Each orientation set `Λ β` has two elements, exchanged by
`-` (p. 36: `Λ(β)` is a two-element set, `ℤΛ(β)` infinite cyclic).
So these data are the algebra of a Floer complex and not the complex of `(Y, K, P)`. For a link with
an arc in the 3-sphere this complex is defined by `SingularInstanton.AuxData`.
The composable pairs of components (broken trajectories from `β₂` through `β₁` to `β₀`) are
matched by a fixed-point-free involution `pairing` that preserves the endpoints and reverses the
sign of `[Ǎ₂] ∘ [Ǎ₁]`: the two ends of a component of the compactified `M(β₂, β₀)₂`, whose boundary
consists of broken trajectories. This is asked here, so that `∂ ∘ ∂ = 0`; the source proves it.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (13)-(14), §3.6.
Catalogue: qt-con-floer-chain-complex. -/
structure FloerData (Λ : Cr → Type) [∀ β, InvolutiveNeg (Λ β)] (M B : Type)
    [TopologicalSpace B] where
  /-- The critical point `β₁` at which a component starts. -/
  src : M → Cr
  /-- The critical point `β₀` at which a component ends. -/
  tgt : M → Cr
  /-- The bijection `Λ(β₁) → Λ(β₀)` a component induces. -/
  e : ∀ m, Λ (src m) ≃ Λ (tgt m)
  /-- The bijection `e m` commutes with orientation reversal. -/
  he : ∀ m o, e m (-o) = -e m o
  /-- Each orientation set `Λ(β)` has exactly two elements. -/
  card_orientation : ∀ β, Nat.card (Λ β) = 2
  /-- `-o` is the other orientation: negation has no fixed point on `Λ(β)`. -/
  neg_ne : ∀ β (o : Λ β), -o ≠ o
  /-- The critical points as points of the configuration space `B`. -/
  ι : Cr → B
  /-- The relative grading `gr_z(β₁, β₀)` of a homotopy class `z` of paths from `β₁` to `β₀`. -/
  gr : ∀ β₁ β₀ : B, Path.Homotopic.Quotient β₁ β₀ → ℤ
  /-- The homotopy class `z` of paths in `B` in which a component lies. -/
  z : ∀ m, Path.Homotopic.Quotient (ι (src m)) (ι (tgt m))
  /-- Every component summed in `∂` has `gr_z(β₁, β₀) = 1`. -/
  gr_z : ∀ m, gr _ _ (z m) = 1
  /-- The matching of broken trajectories: the other end of a component of `M(β₂, β₀)₂`. -/
  pairing : {p : M × M // tgt p.1 = src p.2} → {p : M × M // tgt p.1 = src p.2}
  /-- `pairing` is an involution. -/
  pairing_involutive : Function.Involutive pairing
  /-- `pairing` has no fixed point. -/
  pairing_ne : ∀ p, pairing p ≠ p
  /-- `pairing` preserves the initial point `β₂`. -/
  src_pairing : ∀ p, src (pairing p).1.1 = src p.1.1
  /-- `pairing` preserves the final point `β₀`. -/
  tgt_pairing : ∀ p, tgt (pairing p).1.2 = tgt p.1.2
  /-- Matched broken trajectories have opposite signs: `[Ǎ'₂] ∘ [Ǎ'₁] = -[Ǎ₂] ∘ [Ǎ₁]`. -/
  trajectoryMap_pairing : ∀ p,
    (trajectoryMap (e (pairing p).1.2) (he _)).comp (trajectoryMap (e (pairing p).1.1) (he _)) =
      -(trajectoryMap (e p.1.2) (he _)).comp (trajectoryMap (e p.1.1) (he _))

variable {B : Type} [TopologicalSpace B]

/-- The Floer differential `∂ = Σ_{[Ǎ]} [Ǎ]` of Floer data `D`: the sum over the components
`[Ǎ] ∈ M` of the maps `ℤΛ(β₁) → ℤΛ(β₀)` they induce. It is `0` for empty `M`.
In the source the components are those of the moduli spaces `M(β₁, β₀)₁` in classes `z` with
`gr_z(β₁, β₀) = 1`, which are finitely many by the compactness theorem; (14)'s `M(β₁, β₀)₁` is read
per class `z`. Here `M` is any finite type, tied to no moduli space. The sum over trajectories is
`SingularInstanton.floerDifferential`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (13)-(14), §3.6.
Catalogue: qt-con-floer-chain-complex. -/
def floerDifferential (D : FloerData Λ M B) : FloerChainGroup Λ →+ FloerChainGroup Λ :=
  ∑ m, trajectoryMap (D.e m) (D.he m)

/-- The homology `ker ∂ / im ∂` of the complex `(C_*, ∂)` of Floer data `D`. It is taken as
`ker ∂ / (im ∂ ∩ ker ∂)`, which is `ker ∂ / im ∂` since `∂ ∘ ∂ = 0`, by the pairing of broken
trajectories in `D`.
The instanton Floer homology `I(Y, K, P)` of the source has this form, but `D` is tied to no
`(Y, K, P)`. For a link with an arc in the 3-sphere the group is `SingularInstanton.FloerHomology`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Definition 3.7.
Catalogue: qt-def-instanton-floer-homology-2. -/
abbrev InstantonFloerHomology (D : FloerData Λ M B) : Type :=
  ↥(floerDifferential D).ker ⧸ (floerDifferential D).range.addSubgroupOf (floerDifferential D).ker

/-- The mod 2 degree of the generator of a critical point `β̄`: the parity of the index `ind β̄`
of the operator whose determinant line is `Λ̄(β̄)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.1, unnumbered.
Catalogue: qt-def-canonical-mod-2-grading-on-i-y-k-p. -/
def mod2Degree (ind : Cr → ℤ) (β : Cr) : ZMod 2 := ind β

/-- The degree-`p` part of the chain group for the canonical mod 2 grading: the chains supported
on the critical points of mod 2 degree `p`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.1, unnumbered.
Catalogue: qt-def-canonical-mod-2-grading-on-i-y-k-p. -/
def FloerChainGroup.mod2Piece (Λ : Cr → Type) [∀ β, InvolutiveNeg (Λ β)] (ind : Cr → ℤ)
    (p : ZMod 2) : AddSubgroup (FloerChainGroup Λ) where
  carrier := {x | ∀ β, mod2Degree ind β ≠ p → x β = 0}
  zero_mem' β _ := DirectSum.zero_apply β
  add_mem' {x y} hx hy β h := by rw [DirectSum.add_apply, hx β h, hy β h, add_zero]
  neg_mem' {x} hx β h := by
    rw [← zero_sub, DirectSum.sub_apply, DirectSum.zero_apply, hx β h, sub_zero]

/-- The degree-`p` part of the homology: the classes of cycles of degree `p`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.1, unnumbered.
Catalogue: qt-def-canonical-mod-2-grading-on-i-y-k-p. -/
def InstantonFloerHomology.mod2Piece (D : FloerData Λ M B) (ind : Cr → ℤ) (p : ZMod 2) :
    AddSubgroup (InstantonFloerHomology D) :=
  ((FloerChainGroup.mod2Piece Λ ind p).addSubgroupOf (floerDifferential D).ker).map
    (QuotientAddGroup.mk' _)

/-- The path-independent relative grading `ḡr(β₁, β₀) ∈ ℤ/4`: the reduction mod 4 of
`gr_z(β₁, β₀)` for a homotopy class `z` of paths from `β₁` to `β₀` in the (path-connected)
configuration space `B`. Here `gr` is a free input, and the value is read at the class of
`PathConnectedSpace.somePath β₁ β₀`. The source says any two classes give the same residue
(§4.5, p. 60). That is not checked here: the caller must supply independence mod 4 of `gr`.
Otherwise the value depends on the class that `somePath` picks.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.5, unnumbered, prose.
Catalogue: qt-def-path-independent-z-4-relative-grading-r. -/
noncomputable def relativeGradingMod4 {B : Type} [TopologicalSpace B] [PathConnectedSpace B]
    (gr : ∀ β₁ β₀ : B, Path.Homotopic.Quotient β₁ β₀ → ℤ) (β₁ β₀ : B) : ZMod 4 :=
  gr β₁ β₀ (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath β₁ β₀))

variable {G 𝒞 : Type} [AddGroup G] [AddAction G 𝒞]

/-- The critical points `β̄` of the quotient `B̄ = B(Y, K, P)/φ`: the classes of critical points.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.1, unnumbered.
Catalogue: qt-def-floer-complex-and-homology-i-y-k-p. -/
def quotientCriticalSet (φ : AddSubgroup G) (crit : Set 𝒞) :
    Set (QuotientConfigurationSpace 𝒞 φ) :=
  Quotient.mk _ '' crit

/-- The `φ`-quotient Floer homology `I(Y, K, P)^φ`, the homology of
`C(Y, K, P)^φ = ⨁_{β̄} ℤΛ̄(β̄)` over the critical points `β̄` of `B̄`, with orientation sets `Λ̄`
and Floer data `D` (the index-1 trajectory components of `B̄`) as inputs.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.1, unnumbered.
Catalogue: qt-def-floer-complex-and-homology-i-y-k-p. -/
abbrev QuotientFloerHomology (φ : AddSubgroup G) (crit : Set 𝒞)
    [DecidableEq (quotientCriticalSet φ crit)]
    (Λ : quotientCriticalSet φ crit → Type) [∀ β, InvolutiveNeg (Λ β)]
    (D : FloerData Λ M B) : Type :=
  InstantonFloerHomology D

variable {ι : Type} {Gs 𝒞s : ι → Type} [∀ i, AddGroup (Gs i)] [∀ i, AddAction (Gs i) (𝒞s i)]

/-- For `Y = ⊔ᵢ Yᵢ`, the critical points of `B(Y, K, P)/φ`, where `B(Y, K, P) = ∏ᵢ B(Yᵢ)` is
acted on by `H¹(Y; ℤ/2) = ∏ᵢ H¹(Yᵢ; ℤ/2)`: the classes of tuples of critical points. For `Y`
empty there is exactly one, the class of the empty tuple.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.2, unnumbered.
Catalogue: qt-def-quotient-floer-homology-for-disconnected-3-manifolds. -/
abbrev disconnectedCriticalSet (φ : AddSubgroup (∀ i, Gs i)) (crit : ∀ i, Set (𝒞s i)) :
    Set (QuotientConfigurationSpace (∀ i, 𝒞s i) φ) :=
  quotientCriticalSet φ (Set.univ.pi crit)

/-- The `φ`-quotient Floer homology `I(Y, K, P)^φ` of a possibly disconnected (possibly empty)
`Y = ⊔ᵢ Yᵢ`: the construction of the connected case on `∏ᵢ B(Yᵢ)`. For `Y` empty the source
says the homology is `ℤ` (§5.2, p. 66); by our reading, not on the cited pages, there is one
generator, with orientation set that of `ℝ`, and no trajectory.
Wider than the print: `D` is any Floer data. `FloerData` carries both conditions on the
orientation sets (`Nat.card (Λ β) = 2` and `-o ≠ o`), so the group `ℤΛ` of that one critical
point is `ℤ`. The absence of trajectories (`M` empty) is carried by no declaration.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.2, unnumbered.
Catalogue: qt-def-quotient-floer-homology-for-disconnected-3-manifolds. -/
abbrev DisconnectedFloerHomology (φ : AddSubgroup (∀ i, Gs i)) (crit : ∀ i, Set (𝒞s i))
    [DecidableEq (disconnectedCriticalSet φ crit)]
    (Λ : disconnectedCriticalSet φ crit → Type) [∀ β, InvolutiveNeg (Λ β)]
    (D : FloerData Λ M B) : Type :=
  InstantonFloerHomology D

end InstantonFloer
