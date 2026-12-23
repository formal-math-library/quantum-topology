import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.CodiscreteCategory

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- `E(I)`, the nerve of the codiscrete category of enumerations `Fin n ≃ I`, `n ≥ 1`.
See more: Lurie, Higher Algebra, Remark 6.3.0.4.
Catalogue: qt-con-description-of-a-symmetric-sequence-as-a-functorial-family-f. -/
abbrev enumerations (I : Type u) : SSet.{u} := nerve (Codiscrete (Σ n : ℕ+, Fin n ≃ I))

/-- A bijection `σ : I ≃ J` acting on enumerations, `e ↦ σ ∘ e`.
See more: Lurie, Higher Algebra, Remark 6.3.0.4.
Catalogue: qt-con-description-of-a-symmetric-sequence-as-a-functorial-family-f. -/
def enumerationsMap {I J : Type u} (σ : I ≃ J) : enumerations I ⟶ enumerations J :=
  nerveMap (Codiscrete.functorOfFun fun e ↦ ⟨e.1, e.2.trans σ⟩)

/-- A symmetric sequence from `C` to `D` as a functorial family `F_I : C^I ⟶ D`, exact in each
variable, over nonempty finite sets `I`, coherently natural in bijections.
See more: Lurie, Higher Algebra, Remark 6.3.0.4.
Catalogue: qt-con-description-of-a-symmetric-sequence-as-a-functorial-family-f. -/
structure SymmetricFamily (C D : SSet.{u}) where
  /-- `F_I`, parametrised by the contractible `E(I)`. -/
  obj (I : Type u) : enumerations I ⊗ (∏ᶜ fun _ : I ↦ C) ⟶ D
  natural {I J : Type u} (σ : I ≃ J) : enumerationsMap σ ▷ _ ≫ obj J =
    enumerations I ◁ Pi.lift (fun i ↦ Pi.π (fun _ : J ↦ C) (σ i)) ≫ obj I
  multilinear (I : Type u) (e : (enumerations I) _⦋0⦌) :
    IsReducedInEachVariable (fun _ : I ↦ C) (lift (const e) (𝟙 _) ≫ obj I) ∧
      IsExcisiveInEachVariable (fun _ : I ↦ C) (fun _ ↦ 1) (lift (const e) (𝟙 _) ≫ obj I)

/-- `F_* = {F(n)}_{n ≥ 1}`: `F(n)` is `F_{⟨n⟩}`, `Σₙ`-equivariant through `E(⟨n⟩) ≅ EΣₙ`.
See more: Lurie, Higher Algebra, Remark 6.3.0.3.
Catalogue: qt-not-shorthand-notation-f-for-a-symmetric-sequence. -/
noncomputable def SymmetricFamily.seq {C D : SSet.{u}} (F : SymmetricFamily C D) (n : ℕ+) :
    enumerations (ULift.{u} (Fin n)) ⊗ (∏ᶜ fun _ : ULift.{u} (Fin n) ↦ C) ⟶ D :=
  F.obj (ULift.{u} (Fin n))

/-- Restriction `∏_{s ∈ S} K_s ⟶ ∏_{s ∈ q⁻¹{t}} K_s` to a fibre of `q : S → T`.
See more: Lurie, Higher Algebra, Construction 6.2.1.14.
Catalogue: qt-con-the-functors-f-and-f-attached-to-a-surjection-of-finite-inde. -/
noncomputable def fiberRestrict {S T : Type u} (q : S → T) (K : S → SSet.{u}) (t : T) :
    ∏ᶜ K ⟶ ∏ᶜ fun s : {s // q s = t} ↦ K s.1 :=
  Pi.lift fun s ↦ Pi.π K s.1

/-- `F⁺ : ∏_t Fun(∏_{S_t} K_s, C_t) ⟶ Fun(∏_S K_s, D)`, `{X_t} ↦ F ∘ ∏_t X_t` (any `K`, `q`).
See more: Lurie, Higher Algebra, Construction 6.2.1.14.
Catalogue: qt-con-the-functors-f-and-f-attached-to-a-surjection-of-finite-inde. -/
noncomputable def fiberwisePostcomp {S T : Type u} (q : S → T) (K : S → SSet.{u})
    (C : T → SSet.{u}) {D : SSet.{u}} (F : ∏ᶜ C ⟶ D) :
    (∏ᶜ fun t ↦ (ihom (∏ᶜ fun s : {s // q s = t} ↦ K s.1)).obj (C t)) ⟶ (ihom (∏ᶜ K)).obj D :=
  curry (Pi.lift (fun t ↦ lift (fst _ _ ≫ fiberRestrict q K t)
    (snd _ _ ≫ Pi.π (fun t ↦ (ihom (∏ᶜ fun s : {s // q s = t} ↦ K s.1)).obj (C t)) t) ≫
      (ihom.ev _).app (C t)) ≫ F)

/-- `outer ∘ ∏_{j ∈ J} inner_j : O^I ⟶ O''`, `inner_j` on the fibre `I_j = α⁻¹{j}`.
See more: Lurie, Higher Algebra, Remark 6.2.4.8.
Catalogue: qt-con-natural-comparison-transformation-v-alpha-for-a-map-of-finit. -/
noncomputable def fiberwiseComposite {I J : Type u} (α : I → J) {O O' O'' : SSet.{u}}
    (inner : ∀ j, (∏ᶜ fun _ : {i // α i = j} ↦ O) ⟶ O') (outer : (∏ᶜ fun _ : J ↦ O') ⟶ O'') :
    (∏ᶜ fun _ : I ↦ O) ⟶ O'' :=
  Pi.lift (fun j ↦ fiberRestrict α (fun _ ↦ O) j ≫ inner j) ≫ outer

/-- The type of natural transformations `⊗_I ⟶ ⊗_J ∘ ∏_j ⊗_{I_j}` of functors
`O^I ⟶ O`, in which `v_α` lives (the canonical `v_α` is not constructed here).
See more: Lurie, Higher Algebra, Remark 6.2.4.8.
Catalogue: qt-con-natural-comparison-transformation-v-alpha-for-a-map-of-finit. -/
abbrev TensorComparison {O : SSet.{u}} (tensor : ∀ (I : Type u) [Finite I], (∏ᶜ fun _ : I ↦ O) ⟶ O)
    {I J : Type u} [Finite I] [Finite J] (α : I → J) : Type u :=
  SSet.Homotopy (tensor I) (fiberwiseComposite α (fun j ↦ tensor {i // α i = j}) (tensor J))

/-- The type of natural transformations `H^I ⟶ G^{I/E} ∘ ∏_{J ∈ I/E} F^J`, `E` an
equivalence relation on `I` (the canonical transformation is not constructed here).
See more: Lurie, Higher Algebra, §6.3.2, unnumbered (p. 1149).
Catalogue: qt-con-natural-transformation-attached-to-an-equivalence-relation-o. -/
abbrev EquivRelationTransformation {O₀ O₁ O₂ : SSet.{u}}
    (F : ∀ (I : Type u) [Finite I], (∏ᶜ fun _ : I ↦ O₀) ⟶ O₁)
    (G : ∀ (I : Type u) [Finite I], (∏ᶜ fun _ : I ↦ O₁) ⟶ O₂)
    (H : ∀ (I : Type u) [Finite I], (∏ᶜ fun _ : I ↦ O₀) ⟶ O₂) {I : Type u} [Finite I]
    (E : Setoid I) : Type u :=
  SSet.Homotopy (H I)
    (fiberwiseComposite (Quotient.mk E) (fun J ↦ F {i // Quotient.mk E i = J}) (G (Quotient E)))

/-- `{X_s} ↦ {X_s^T}`, `X_s^T = X_s` for `s ∈ T` and the final `*_s` otherwise.
See more: Lurie, Higher Algebra, Construction 6.3.3.12.
Catalogue: qt-con-the-functors-f-e-attached-to-an-equivalence-relation-organiz. -/
noncomputable def blockRestriction {S : Type u} (C : S → SSet.{u})
    (pt : ∀ s, {x : (C s) _⦋0⦌ // IsHomTerminal (C s) x}) (T : Set S) : ∏ᶜ C ⟶ ∏ᶜ C :=
  by classical exact Pi.lift fun s ↦ if s ∈ T then Pi.π C s else const (pt s).1

/-- The discrete diagram `{F^T}_{T ∈ S/E}` in `Fun(∏ C_s, D)`, `F^T = F ∘ (−)^T`.
See more: Lurie, Higher Algebra, Construction 6.3.3.12.
Catalogue: qt-con-the-functors-f-e-attached-to-an-equivalence-relation-organiz. -/
noncomputable def blockDiagram {S : Type u} (C : S → SSet.{u}) {D : SSet.{u}}
    (pt : ∀ s, {x : (C s) _⦋0⦌ // IsHomTerminal (C s) x}) (E : Setoid S) (F : ∏ᶜ C ⟶ D) :
    ∐ (fun _ : Quotient E ↦ Δ[0]) ⟶ (ihom (∏ᶜ C)).obj D :=
  Sigma.desc fun T ↦
    yonedaEquiv.symm (diagramVertex (blockRestriction C pt {s | Quotient.mk E s = T} ≫ F))

/-- `c` exhibits its apex as `F^E = ∏_{T ∈ S/E} F^T`: a limit cone over `blockDiagram`.
See more: Lurie, Higher Algebra, Construction 6.3.3.12.
Catalogue: qt-con-the-functors-f-e-attached-to-an-equivalence-relation-organiz. -/
def IsBlockProductCone {S : Type u} (C : S → SSet.{u}) {D : SSet.{u}}
    (pt : ∀ s, {x : (C s) _⦋0⦌ // IsHomTerminal (C s) x}) (E : Setoid S) (F : ∏ᶜ C ⟶ D)
    (c : (coneSpace (blockDiagram C pt E F)) _⦋0⦌) : Prop :=
  IsLimitCone c

/-- `Equiv‾(S)`: pairs `(T, E)` of a subset `T ⊆ S` and an equivalence relation `E` on `T`.
See more: Lurie, Higher Algebra, Construction 6.3.3.12.
Catalogue: qt-con-the-functors-f-e-attached-to-an-equivalence-relation-organiz. -/
structure PartialSetoid (S : Type u) : Type u where
  /-- The subset `T ⊆ S`. -/
  carrier : Set S
  /-- The equivalence relation `E` on `T`. -/
  setoid : Setoid carrier

/-- `(T, E) ≤ (T', E')` iff `T ⊆ T'` and `x E y` implies `x E' y` for `x, y ∈ T`.
See more: Lurie, Higher Algebra, Construction 6.3.3.12.
Catalogue: qt-con-the-functors-f-e-attached-to-an-equivalence-relation-organiz. -/
instance (S : Type u) : PartialOrder (PartialSetoid S) where
  le p p' := ∃ h : p.carrier ⊆ p'.carrier, p.setoid ≤ p'.setoid.comap (Set.inclusion h)
  le_refl _ := ⟨subset_rfl, le_rfl⟩
  le_trans _ _ _ := fun ⟨h, hE⟩ ⟨h', hE'⟩ ↦ ⟨h.trans h', fun _ _ hab ↦ hE' (hE hab)⟩
  le_antisymm := by
    rintro ⟨T, E⟩ ⟨T', E'⟩ ⟨h, hE⟩ ⟨h', hE'⟩
    obtain rfl : T = T' := h.antisymm h'
    exact congrArg _ (le_antisymm hE hE')

/-- `Equiv‾₀(S) ⊆ Equiv‾(S)`: the pairs `(T, E)` with `E` the trivial relation on `T`, for which all
of `T` is one block: `T` is nonempty and any two of its elements are related. These pairs
correspond to the nonempty subsets `T` of `S`, and the right Kan extension of `T ↦ F^T` from them
has at `(T, E)` the product of the `F^B` over the blocks `B` of `E`.

The source does not say whether the empty `T` counts. It is left out: with it, the Kan extension
would be the fibre product of the `F^B` over `F(∗)`, which is the product that the source names only
if `F(∗)` is final. The name `discrete` is older than this definition; `E` is the indiscrete relation.
See more: Lurie, Higher Algebra, Construction 6.3.3.12.
Catalogue: qt-con-the-functors-f-e-attached-to-an-equivalence-relation-organiz. -/
def PartialSetoid.discrete (S : Type u) : Set (PartialSetoid S) :=
  {p | p.carrier.Nonempty ∧ p.setoid = ⊤}

/-- `Part(S)`: chains in `Equiv(S)` (Mathlib's `Setoid S`, refinement order), by inclusion.
See more: Lurie, Higher Algebra, Notation 6.3.2.11.
Catalogue: qt-def-order-complex-of-the-partition-lattice-chains-construction. -/
abbrev PartitionChains (S : Type u) : Type u := {c : Set (Setoid S) // IsChain (· ≤ ·) c}

/-- `Part₀(S) ⊆ Part(S)`: the nonempty chains.
See more: Lurie, Higher Algebra, Notation 6.3.2.11.
Catalogue: qt-def-order-complex-of-the-partition-lattice-chains-construction. -/
def PartitionChains.nonemptyChains (S : Type u) : Set (PartitionChains S) := {c | c.1.Nonempty}

/-- The blocks at a vertex: `S` at `⊥`, `S/E` at `E`, one point at `⊤`.
See more: Lurie, Higher Algebra, Notation 6.3.2.11.
Catalogue: qt-def-order-complex-of-the-partition-lattice-chains-construction. -/
def chainBlocks (S : Type u) : WithBot (WithTop (Setoid S)) → Type u
  | none => S
  | some none => PUnit
  | some (some E) => Quotient E

/-- The quotient maps between blocks.
See more: Lurie, Higher Algebra, Notation 6.3.2.11.
Catalogue: qt-def-order-complex-of-the-partition-lattice-chains-construction. -/
def chainBlocksMap {S : Type u} :
    ∀ v w : WithBot (WithTop (Setoid S)), v ≤ w → chainBlocks S v → chainBlocks S w
  | none, none, _ => id
  | none, some none, _ => fun _ ↦ PUnit.unit
  | none, some (some E), _ => Quotient.mk E
  | some none, some none, _ => id
  | some (some _), some none, _ => fun _ ↦ PUnit.unit
  | some (some _), some (some _), h =>
    Quotient.map' id fun _ _ hab ↦
      Setoid.le_def.1 (WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 h)) hab
  | some _, none, h => absurd h (WithBot.not_coe_le_bot _)
  | some none, some (some E), h => absurd (WithBot.coe_le_coe.1 h) (WithTop.not_top_le_coe E)

/-- `v ↦ (S/v)_*` as a functor to pointed sets; every edge is active.
See more: Lurie, Higher Algebra, Notation 6.3.2.11.
Catalogue: qt-def-order-complex-of-the-partition-lattice-chains-construction. -/
def chainBlocksFunctor (S : Type u) : WithBot (WithTop (Setoid S)) ⥤ Pointed.{u} where
  obj v := Pointed.of (none : Option (chainBlocks S v))
  map f := ⟨Option.map (chainBlocksMap _ _ (leOfHom f)), rfl⟩
  map_id v := by
    apply Pointed.Hom.ext; funext x
    rcases v with _ | _ | E <;> rcases x with _ | x <;>
      first | rfl | exact Quotient.inductionOn x fun _ ↦ rfl
  map_comp {u v w} f g := by
    have hf := leOfHom f; have hg := leOfHom g
    apply Pointed.Hom.ext; funext x
    rcases u with _ | _ | E <;> rcases v with _ | _ | E' <;> rcases w with _ | _ | E'' <;>
      rcases x with _ | x <;> first
        | rfl | exact Quotient.inductionOn x fun _ ↦ rfl
        | exact absurd hf (WithBot.not_coe_le_bot _) | exact absurd hg (WithBot.not_coe_le_bot _)
        | exact absurd (WithBot.coe_le_coe.1 hf) (WithTop.not_top_le_coe _)
        | exact absurd (WithBot.coe_le_coe.1 hg) (WithTop.not_top_le_coe _)

/-- `χ(c)` for `c = (E₁ ⊆ ⋯ ⊆ E_k)`: the simplex `(0, S_*) → (1, (S/E₁)_*) → ⋯ → (2, ⟨1⟩)` of
`Δ² × N(Fin_*)`, as a functor out of `c` with bottom and top adjoined (`≅ [k + 1]`); the
`Δ²`-coordinate is `⊥ ↦ 0`, chain elements `↦ 1`, `⊤ ↦ 2`.
See more: Lurie, Higher Algebra, Notation 6.3.2.11.
Catalogue: qt-def-order-complex-of-the-partition-lattice-chains-construction. -/
def PartitionChains.simplex {S : Type u} (c : PartitionChains S) :
    WithBot (WithTop c.1) ⥤ Fin 3 × Pointed.{u} :=
  Functor.prod'
    (Monotone.functor (f := fun v ↦ Option.elim v (0 : Fin 3) (Option.elim · 2 fun _ ↦ 1))
      (by rintro (_ | _ | a) (_ | _ | b) h <;> first
        | exact Fin.zero_le _ | exact le_rfl | exact (show (1 : Fin 3) ≤ 2 by decide)
        | exact absurd h (WithBot.not_coe_le_bot _)
        | exact absurd (WithBot.coe_le_coe.1 h) (WithTop.not_top_le_coe _)))
    ((WithBot.monotone_map_iff.2 (WithTop.monotone_map_iff.2 (Subtype.mono_coe _))).functor ⋙
      chainBlocksFunctor S)

end SSet
