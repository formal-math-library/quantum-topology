import Canon.RepresentationTheory.GeometricLanglands.Satake.Fusion
import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld
import Canon.RepresentationTheory.FiniteReductive.Automorphism
import Canon.RingTheory.HopfAlgebra.Center
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.RingTheory.PicardGroup

universe w u

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra
open scoped AlgebraicGeometry.BeilinsonDrinfeld TensorProduct

/-- The functor `M ↦ M^{⊗N}` (`M^{⊗0} = 𝟙`, `M^{⊗(n+1)} = M^{⊗n} ⊗ M`).
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 171, prose.
Catalogue: nt-con-n-gerbe-on-the-metaplectic-hecke-stack-pulled-back-from-the. -/
def CategoryTheory.MonoidalCategory.tensorPowFunctor (D : Type*) [Category D]
    [MonoidalCategory D] : ℕ → D ⥤ D
  | 0 => (Functor.const D).obj (𝟙_ D)
  | n + 1 => (tensorPowFunctor D n).prod' (𝟭 D) ⋙ tensor D

/-- The map `[X/M] → [Y/M']` of quotient stacks of `f : X → Y`, equivariant along `φ : M →* M'`.
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 170.
Catalogue: nt-def-factorization-structure-on-a-line-bundle-beilinson-drinfeld. -/
def CategoryTheory.ActionCategory.functorOfEquivariant {M M' X Y : Type*} [Monoid M] [Monoid M']
    [MulAction M X] [MulAction M' Y] (φ : M →* M') (f : X → Y)
    (hf : ∀ (m : M) (a : X), f (m • a) = φ m • f a) :
    ActionCategory M X ⥤ ActionCategory M' Y where
  obj a := (f a.back : ActionCategory M' Y)
  map {a b} g := ⟨φ g.1, by change φ g.1 • f a.back = f b.back; rw [← hf]; exact congrArg f g.2⟩
  map_id _ := Subtype.ext (map_one φ)
  map_comp _ _ := Subtype.ext (map_mul φ _ _)

namespace AlgebraicGeometry

namespace BeilinsonDrinfeld

variable (k : Type u) [CommRing k]

variable (H : Type u) [CommRing H] [HopfAlgebra k H] {C : Type u}

/-- `Gr_I^{(I)}/G_{∞x}` at `x` with `x(I) = S`, as `G(K)^S \ (Gr × Gr)^S`.
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 170.
Catalogue: nt-def-factorization-structure-on-a-line-bundle-beilinson-drinfeld. -/
abbrev PairStack (S : Set C) :=
  ActionCategory (S → LoopGroup k H k) (S → AffineGrassmannian k H k × AffineGrassmannian k H k)

/-- The restriction `PairStack S → PairStack T` for `T ⊆ S` (the fusion map `Δ_ζ`).
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 170.
Catalogue: nt-def-factorization-structure-on-a-line-bundle-beilinson-drinfeld. -/
def PairStack.restrict {S T : Set C} (h : T ⊆ S) : PairStack k H S ⥤ PairStack k H T :=
  ActionCategory.functorOfEquivariant
    { toFun := fun g t => g (Set.inclusion h t), map_one' := rfl, map_mul' := fun _ _ => rfl }
    (fun c t => c (Set.inclusion h t)) fun _ _ => rfl

/-- `Gr ↦ PairStack T`, `c ↦ (c, e)` at every point (the unit `B = B_{{1}}`).
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 170.
Catalogue: nt-def-factorization-structure-on-a-line-bundle-beilinson-drinfeld. -/
def unitPair (T : Set C) :
    ActionCategory (ArcGroup k H k) (AffineGrassmannian k H k) ⥤ PairStack k H T :=
  ActionCategory.functorOfEquivariant
    { toFun := fun g _ => ArcGroup.toLoopGroup k H k g, map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
    (fun c _ => (c, QuotientGroup.mk 1)) fun g _ => funext fun _ => Prod.ext rfl
      (QuotientGroup.eq.mpr ⟨g, by simp only [inv_one, one_mul, mul_one, smul_eq_mul]; rfl⟩)

/-- The point of `PairStack S` given by two families `y`, `y'` of points of `Gr`, one for every
point of the curve: the pairs `(y_s, y'_s)` at the points `s ∈ S`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.pairAt (S : Set C) (y y' : C → AffineGrassmannian k H k) :
    PairStack k H S :=
  ((fun s => (y s, y' s) : S → AffineGrassmannian k H k × AffineGrassmannian k H k) :
    ActionCategory _ _)

open ComplementaryLemmas.BeilinsonDrinfeld

/-- `Gr_I^{(I₁,…,I_n)}/G_{∞x}` at the legs `x : I → C`, `I_j = p⁻¹ j`: chains `(y₀, …, y_n)` of
points of `Gr` at every point of `x(I)`, step `j` trivial at the points outside `x(I_j)`, modulo
`G(K)^{x(I)}`.
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 170.
Catalogue: nt-def-factorization-structure-on-a-line-bundle-beilinson-drinfeld. -/
abbrev ChainStack {I : Type u} (x : I → C) {n : ℕ} (p : I → Fin n) :=
  ObjectProperty.FullSubcategory fun c : ActionCategory (Set.range x → LoopGroup k H k)
    (Set.range x → Fin (n + 1) → AffineGrassmannian k H k) =>
      ∀ (s : Set.range x) (j : Fin n), s.1 ∉ x '' (p ⁻¹' {j}) →
        c.back s j.castSucc = c.back s j.succ

/-- `(y₀, …, y_n) ↦ (y_a, y_b)` at the points of `T ⊆ x(I)`.
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 170.
Catalogue: nt-def-factorization-structure-on-a-line-bundle-beilinson-drinfeld. -/
def chainPair {I : Type u} (x : I → C) {n : ℕ} (p : I → Fin n) {T : Set C} (h : T ⊆ Set.range x)
    (a b : Fin (n + 1)) : ChainStack k H x p ⥤ PairStack k H T :=
  ObjectProperty.ι _ ⋙ ActionCategory.functorOfEquivariant
    { toFun := fun g t => g (Set.inclusion h t), map_one' := rfl, map_mul' := fun _ _ => rfl }
    (fun c t => (c (Set.inclusion h t) a, c (Set.inclusion h t) b)) fun _ _ => rfl

/-- The partition of `I ⊔ J` in the two parts `I` and `J`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.cut (I J : Type u) : I ⊕ J → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- The chain at the legs `x : I ⊔ J → C` given by a modification of `y₀` into `y₁` at `x(I)`,
followed by one of `y₁` into `y₂` at `x(J)`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.cutChain {I J : Type u} (x : I ⊕ J → C)
    {y₀ y₁ y₂ : C → AffineGrassmannian k H k} (h₁ : Set.EqOn y₀ y₁ (Set.range (x ∘ Sum.inl))ᶜ)
    (h₂ : Set.EqOn y₁ y₂ (Set.range (x ∘ Sum.inr))ᶜ) : ChainStack k H x (cut I J) :=
  ⟨((fun s => ![y₀ s, y₁ s, y₂ s] : Set.range x → Fin 3 → AffineGrassmannian k H k) :
      ActionCategory _ _), fun _ => Fin.forall_fin_two.2
    ⟨fun hs => h₁ fun ⟨i, hi⟩ => hs ⟨Sum.inl i, rfl, hi⟩,
      fun hs => h₂ fun ⟨j, hj⟩ => hs ⟨Sum.inr j, rfl, hj⟩⟩⟩

/-- A modification at the points `x(I)` followed by one at the points `x(J)` is a modification at
the points `x(I ⊔ J)`: outside them nothing changes. -/
lemma _root_.ComplementaryLemmas.BeilinsonDrinfeld.eqOn_trans {C I J α : Type*} {x : I ⊕ J → C}
    {y₀ y₁ y₂ : C → α} (h₁ : Set.EqOn y₀ y₁ (Set.range (x ∘ Sum.inl))ᶜ)
    (h₂ : Set.EqOn y₁ y₂ (Set.range (x ∘ Sum.inr))ᶜ) : Set.EqOn y₀ y₂ (Set.range x)ᶜ :=
  fun _ hc => (h₁ fun ⟨_, hi⟩ => hc ⟨_, hi⟩).trans (h₂ fun ⟨_, hj⟩ => hc ⟨_, hj⟩)

section Hecke

variable {A : Type u} [CommRing A] [Algebra k A] (e : C → A →ₐ[k] LaurentSeries k)

/-- The families of loops, one for every `c ∈ C`, that are the expansions at the points `c` of one
element of `G(A)`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.outerLoops : Subgroup (C → LoopGroup k H k) :=
  (MonoidHom.pi fun c => pointsMap k H (e c)).range

/-- The groupoid `Bun_G(k)`, uniformised: a `G`-bundle is a family `L` of points of `Gr`, one for
every `c ∈ C`, almost all of them the base point, and an isomorphism is an element of `G(A)`. Here
`A` is the ring of functions on the curve without the points of `C`, and `e c` is the expansion at
`c`. These are the `G`-bundles that are trivial outside `C` and near every point of `C`; if `k` is
algebraically closed, `G` connected and `C` the set of all closed points, so that `A` is the field
of functions, they are all `G`-bundles. -/
abbrev _root_.ComplementaryLemmas.BeilinsonDrinfeld.BunStack :=
  ObjectProperty.FullSubcategory fun L : ActionCategory (outerLoops k H e)
    (C → AffineGrassmannian k H k) => {c | L.back c ≠ QuotientGroup.mk 1}.Finite

variable {I : Type u} (x : I → C) {n : ℕ} (p : I → Fin n)

/-- The Hecke stack `Hecke_I^{(I₁,…,I_n)}` at the legs `x : I → C`, `I_j = p⁻¹ j`: the groupoid of
all chains `L₀, …, L_n` of `G`-bundles (`BunStack`) in which `L_j` and `L_{j+1}` agree outside the
points `x(I_j)`, modulo `G(A)`.
See more: lafforgue-v-chtoucas, §14, unnumbered.
Catalogue: nt-def-metaplectic-datum-a-b. -/
abbrev HeckeStacks :=
  ObjectProperty.FullSubcategory fun L : ActionCategory (outerLoops k H e)
    (Fin (n + 1) → C → AffineGrassmannian k H k) =>
      (∀ j, {c | L.back j c ≠ QuotientGroup.mk 1}.Finite) ∧
        ∀ j : Fin n, Set.EqOn (L.back j.castSucc) (L.back j.succ) (x '' (p ⁻¹' {j}))ᶜ

/-- The bundle `L_j` of a chain.
See more: lafforgue-v-chtoucas, §14, unnumbered.
Catalogue: nt-def-metaplectic-datum-a-b. -/
def HeckeStacks.bun (j : Fin (n + 1)) : HeckeStacks k H e x p ⥤ BunStack k H e :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
    ActionCategory.functorOfEquivariant (MonoidHom.id _) (fun L => L j) fun _ _ => rfl)
      fun L => L.property.1 j

/-- The map `Hecke_I^{(I₁,…,I_n)} → Gr_I^{(I₁,…,I_n)}/G_{∞x}`: the chain near the points `x(I)`.
See more: lafforgue-v-chtoucas, §14, unnumbered.
Catalogue: nt-def-metaplectic-datum-a-b. -/
def HeckeStacks.toGr : HeckeStacks k H e x p ⥤ ChainStack k H x p :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ActionCategory.functorOfEquivariant
    { toFun := fun g s => g.1 s, map_one' := rfl, map_mul' := fun _ _ => rfl }
    (fun L s j => L j s) fun _ _ => rfl) fun L _ j hs => L.property.2 j hs

/-- The point of the Hecke stack given by a modification of `L` into `L'` at the legs `x`, in one
step. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.HeckeStacks.ofStep (L L' : BunStack k H e)
    (h : Set.EqOn L.obj.back L'.obj.back (Set.range x)ᶜ) :
    HeckeStacks k H e x fun _ => (0 : Fin 1) :=
  ⟨((Fin.cons L.obj.back fun _ => L'.obj.back : Fin 2 → C → AffineGrassmannian k H k) :
      ActionCategory _ _), Fin.cases L.property fun _ => L'.property,
    Fin.forall_fin_one.2 fun _ hc => h fun ⟨i, hi⟩ => hc ⟨i, rfl, hi⟩⟩

end Hecke

/-- Condition (14.1) on the weights `m : X*(T) →₀ ℤ` of a virtual representation `W`:
`∑_α m(α) α ⊗ α ∈ 2 X*(T) ⊗ X*(T)`.
See more: lafforgue-v-chtoucas, equation (14.1).
Catalogue: nt-con-metaplectic-datum-from-a-representation-via-determinant-of-c. -/
def IsEvenWeights {X : Type*} [AddCommGroup X] (m : X →₀ ℤ) : Prop :=
  ∃ t : X ⊗[ℤ] X, (m.sum fun α c => c • (α ⊗ₜ[ℤ] α)) = 2 • t

section Legs

variable (C)

/-- `Gr_I^{(I₁,…,I_n)}/G_{∞x}` over all positions of the legs: the points are pairs `(x, c)` of legs
`x : I → C` and a chain `c` at `x`. -/
abbrev _root_.ComplementaryLemmas.BeilinsonDrinfeld.LegStack {I : Type u} {n : ℕ} (p : I → Fin n) :=
  Σ x : I → C, ChainStack k H x p

variable {C} {I I' J : Type u} {n n' m : ℕ}

/-- The partition `I₁, …, I_n, J₁, …, J_m` of `I ⊔ J`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.glue (p : I → Fin n) (q : J → Fin m) :
    I ⊕ J → Fin (n + m) :=
  Sum.elim (Fin.castAdd m ∘ p) (Fin.natAdd n ∘ q)

/-- A chain is constant between two of its terms if all steps between them are trivial. -/
lemma _root_.ComplementaryLemmas.BeilinsonDrinfeld.eq_of_steps {α : Type*} (c : Fin (n + 1) → α)
    {a b : Fin (n + 1)} (hab : a ≤ b)
    (h : ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → c i.castSucc = c i.succ) : c a = c b := by
  induction b using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 hab]
  | succ i ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    · have hi : a ≤ i.castSucc := Fin.le_castSucc_iff.2 hlt
      exact (ih hi fun i' h₁ h₂ => h i' h₁ (h₂.trans i.castSucc_lt_succ.le)).trans (h i hi le_rfl)

/-- The map of stacks of chains `(y₀, …, y_n) ↦ (y_{θ 0}, …, y_{θ n'})`, from the points `x(I)` to
the points `x'(I') ⊆ x(I)`. Every leg `i ∈ I` that takes part in a step between `θ j` and
`θ (j + 1)` and sits at a point of `x'(I')` must sit at a point of `x'(I'_j)`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.chainMap {x : I → C} {x' : I' → C} {p : I → Fin n}
    {p' : I' → Fin n'} (h : Set.range x' ⊆ Set.range x) (θ : Fin (n' + 1) → Fin (n + 1))
    (hθ : ∀ j : Fin n', θ j.castSucc ≤ θ j.succ)
    (hx : ∀ (j : Fin n') (i : I), θ j.castSucc ≤ (p i).castSucc → (p i).succ ≤ θ j.succ →
      x i ∈ Set.range x' → x i ∈ x' '' (p' ⁻¹' {j})) :
    ChainStack k H x p ⥤ ChainStack k H x' p' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ActionCategory.functorOfEquivariant
    { toFun := fun g t => g (Set.inclusion h t), map_one' := rfl, map_mul' := fun _ _ => rfl }
    (fun c t i => c (Set.inclusion h t) (θ i)) fun _ _ => rfl)
    fun c s j hs => eq_of_steps (c.obj.back (Set.inclusion h s)) (hθ j) fun i h₁ h₂ =>
      c.property (Set.inclusion h s) i fun ⟨i', hi', hs'⟩ => hs <| by
        obtain rfl : p i' = i := hi'
        have := hx j i' h₁ h₂ (hs' ▸ s.2)
        rwa [hs'] at this

/-- The fusion map `Gr_J^{(J₁,…,J_n)} → Gr_I^{(I₁,…,I_n)}` over `Δ_ζ : C^J → C^I`, `x ↦ x ∘ ζ`, for
a surjection `ζ : I → J`, `I_j = ζ⁻¹ J_j`: a chain at `x(J) = x(ζ(I))` read as a chain at `x ∘ ζ`.
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 170.
Catalogue: nt-def-factorization-structure-on-a-line-bundle-beilinson-drinfeld. -/
def chainRestrict (ζ : I → J) (hζ : ζ.Surjective) (p : J → Fin n) :
    LegStack k H C p ⥤ LegStack k H C (p ∘ ζ) :=
  Sigma.desc fun x => chainMap k H (Set.range_comp_subset_range ζ x) id
    (fun j => j.castSucc_lt_succ.le) (fun j i h₁ h₂ _ => by
      obtain ⟨i, rfl⟩ := hζ i
      exact ⟨i, le_antisymm (Fin.succ_le_succ_iff.1 h₂) h₁, rfl⟩) ⋙
    Sigma.incl (C := fun x : I → C => ChainStack k H x (p ∘ ζ)) (x ∘ ζ)

/-- The forgetful map `π : Gr_I^{(I₁,…,I_n)} → Gr_I^{(I)}`, `(y₀, …, y_n) ↦ (y₀, y_n)`.
See more: lafforgue-v-chtoucas, §14, unnumbered, pp. 171-172, prose.
Catalogue: nt-def-metaplectic-langlands-dual-group. -/
def chainEnds (p : I → Fin n) : LegStack k H C p ⥤ LegStack k H C fun _ : I => (0 : Fin 1) :=
  Sigma.Functor.sigma fun _ => chainMap k H subset_rfl ![0, Fin.last n]
    (Fin.forall_fin_one.2 (Fin.zero_le _)) fun _ i _ _ _ => ⟨i, Subsingleton.elim _ _, rfl⟩

variable (p : I → Fin n) (q : J → Fin m)

/-- The first steps `(y₀, …, y_n)` of a chain for the partition `I₁, …, I_n, J₁, …, J_m`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.chainFst :
    LegStack k H C (glue p q) ⥤ LegStack k H C p :=
  Sigma.desc fun x => chainMap k H (Set.range_comp_subset_range Sum.inl x)
    (Fin.castLE (Nat.add_le_add_right (Nat.le_add_right n m) 1))
    (fun j => j.castSucc_lt_succ.le) (fun j i h₁ h₂ _ => by
      rcases i with i | i
      · exact ⟨i, Fin.ext (le_antisymm (Nat.le_of_succ_le_succ h₂) h₁), rfl⟩
      · have : n + (q i : ℕ) + 1 ≤ j + 1 := h₂
        omega) ⋙
    Sigma.incl (C := fun x : I → C => ChainStack k H x p) (x ∘ Sum.inl)

/-- The last steps `(y_n, …, y_{n+m})` of a chain for the partition `I₁, …, I_n, J₁, …, J_m`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.chainSnd :
    LegStack k H C (glue p q) ⥤ LegStack k H C q :=
  Sigma.desc fun x => chainMap k H (Set.range_comp_subset_range Sum.inr x) (Fin.natAdd n)
    (fun j => Nat.add_le_add_left j.castSucc_lt_succ.le n) (fun j i h₁ h₂ _ => by
      rcases i with i | i
      · have : n + (j : ℕ) ≤ p i := h₁
        omega
      · exact ⟨i, Fin.ext (le_antisymm (by
          have : n + (q i : ℕ) + 1 ≤ n + (j + 1) := h₂
          omega) (by
          have : n + (j : ℕ) ≤ n + q i := h₁
          omega)), rfl⟩) ⋙
    Sigma.incl (C := fun x : J → C => ChainStack k H x q) (x ∘ Sum.inr)

/-- The chain `(y₀, y_n, y_{n+m})` of two steps, for the partition `I₁, …, I_n, J₁, …, J_m`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.chainCut (x : I ⊕ J → C) :
    ChainStack k H x (glue p q) ⥤ ChainStack k H x (cut I J) :=
  chainMap k H subset_rfl ![0, Fin.natAdd n (0 : Fin (m + 1)), Fin.last (n + m)]
    (Fin.forall_fin_two.2 ⟨Fin.zero_le _, Fin.le_last _⟩) (Fin.forall_fin_two.2
      ⟨fun i _ h₂ _ => ⟨i, by
        rcases i with i | i
        · rfl
        · have : n + (q i : ℕ) + 1 ≤ n + 0 := h₂
          omega, rfl⟩, fun i h₁ _ _ => ⟨i, by
        rcases i with i | i
        · have : n + 0 ≤ (p i : ℕ) := h₁
          omega
        · rfl, rfl⟩⟩)

end Legs

/-- `M^{⊗N} ⊗ M'^{⊗N} ≅ (M ⊗ M')^{⊗N}`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.tensorPowMul (D : Type*) [Category D]
    [MonoidalCategory D] [BraidedCategory D] : ∀ N : ℕ,
    (tensorPowFunctor D N).prod (tensorPowFunctor D N) ⋙ tensor D ≅ tensor D ⋙ tensorPowFunctor D N
  | 0 => NatIso.ofComponents (fun _ => λ_ (𝟙_ D)) fun _ => by
      change (𝟙 (𝟙_ D) ⊗ₘ 𝟙 (𝟙_ D)) ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D)
      rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
  | N + 1 => NatIso.ofComponents (fun X => Functor.Monoidal.μIso (tensor D)
      ((tensorPowFunctor D N).obj X.1, X.1) ((tensorPowFunctor D N).obj X.2, X.2) ≪≫
        tensorIso ((tensorPowMul D N).app X) (Iso.refl _)) fun {X Y} f => by
      have h : ((tensorPowFunctor D N).map f.1 ⊗ₘ (tensorPowFunctor D N).map f.2) ≫
          (tensorPowMul D N).hom.app Y =
            (tensorPowMul D N).hom.app X ≫ (tensorPowFunctor D N).map (f.1 ⊗ₘ f.2) :=
        (tensorPowMul D N).hom.naturality f
      change (((tensorPowFunctor D N).map f.1 ⊗ₘ f.1) ⊗ₘ ((tensorPowFunctor D N).map f.2 ⊗ₘ f.2)) ≫
        tensorμ _ _ _ _ ≫ ((tensorPowMul D N).hom.app Y ⊗ₘ 𝟙 _) =
          (tensorμ _ _ _ _ ≫ ((tensorPowMul D N).hom.app X ⊗ₘ 𝟙 _)) ≫
            ((tensorPowFunctor D N).map (f.1 ⊗ₘ f.2) ⊗ₘ (f.1 ⊗ₘ f.2))
      rw [← Category.assoc, tensorμ_natural, Category.assoc, Category.assoc,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, Category.id_comp, Category.comp_id]
      rfl

/-- Maps `l`, `l₁`, `l₂` that are compatible with `κ : X → A₁ ⊗ A₂`, with `u`, `v` and with the
product `m` are compatible with the composite. -/
lemma _root_.ComplementaryLemmas.BeilinsonDrinfeld.comp_tensor_comp {D : Type*} [Category D]
    [MonoidalCategory D] {X X' A A' B B' P P' Q Q' R R' : D} {κ : X ⟶ A ⊗ B} {κ' : X' ⟶ A' ⊗ B'}
    {l : X ⟶ X'} {l₁ : A ⟶ A'} {l₂ : B ⟶ B'} {u : A ⟶ P} {u' : A' ⟶ P'} {v : B ⟶ Q} {v' : B' ⟶ Q'}
    {t₁ : P ⟶ P'} {t₂ : Q ⟶ Q'} {m : P ⊗ Q ⟶ R} {m' : P' ⊗ Q' ⟶ R'} {t : R ⟶ R'}
    (h : l ≫ κ' = κ ≫ (l₁ ⊗ₘ l₂)) (h₁ : l₁ ≫ u' = u ≫ t₁) (h₂ : l₂ ≫ v' = v ≫ t₂)
    (hm : (t₁ ⊗ₘ t₂) ≫ m' = m ≫ t) :
    l ≫ κ' ≫ (u' ⊗ₘ v') ≫ m' = (κ ≫ (u ⊗ₘ v) ≫ m) ≫ t := by
  rw [reassoc_of% h, tensorHom_comp_tensorHom_assoc, h₁, h₂, ← tensorHom_comp_tensorHom_assoc, hm,
    Category.assoc, Category.assoc]

/-- The restriction `W ↦ W^ζ` of representations along `Γ^J → Γ^I`, `g ↦ g ∘ ζ`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.legRes (E : Type u) [Field E] (Γ : Type u) [Group Γ]
    {I J : Type u} (ζ : I → J) : FDRep E (I → Γ) ⥤ FDRep E (J → Γ) :=
  Action.res _ (MonoidHom.pi fun i => Pi.evalMonoidHom (fun _ => Γ) (ζ i))

/-- A class of admissible finite-dimensional `E`-representations of the powers `Γ^I` of a group,
closed under the operations with legs: it contains the trivial representations, and it is closed
under restriction along `Γ^J → Γ^I` for maps `I → J`, under external products and under duals; a
representation of `Γ^I` is admissible if it is so on each factor. The algebraic and continuous
representations are meant; all representations of the abstract group `Γ` would be far too many. -/
structure _root_.ComplementaryLemmas.BeilinsonDrinfeld.AdmissibleReps (E : Type u) [Field E] (Γ : Type u)
    [Group Γ] where
  /-- The admissible representations of `Γ^I`. -/
  admissible (I : Type u) [Finite I] : ObjectProperty (FDRep E (I → Γ))
  /-- The trivial representation `E` is admissible. -/
  admissible_trivial (I : Type u) [Finite I] :
    admissible I (FDRep.of (Representation.trivial E (I → Γ) E))
  /-- Restriction along `Γ^J → Γ^I` preserves admissibility. -/
  admissible_res {I J : Type u} [Finite I] [Finite J] (ζ : I → J) (W : FDRep E (I → Γ))
    (hW : admissible I W) : admissible J ((legRes E Γ ζ).obj W)
  /-- `W` is admissible if and only if its restriction along each leg `Γ → Γ^I` is admissible. -/
  admissible_iff (I : Type u) [Finite I] [DecidableEq I] (W : FDRep E (I → Γ)) :
    admissible I W ↔ ∀ i : I, admissible PUnit ((Action.res _
      ((MonoidHom.mulSingle (fun _ => Γ) i).comp
        (Pi.evalMonoidHom (fun _ : PUnit.{u + 1} => Γ) PUnit.unit))).obj W)
  /-- External products of admissible representations are admissible. -/
  admissible_box {I J : Type u} [Finite I] [Finite J] (V : FDRep E (I → Γ)) (W : FDRep E (J → Γ))
    (hV : admissible I V) (hW : admissible J W) :
    admissible (I ⊕ J) ((legRes E Γ Sum.inl).obj V ⊗ (legRes E Γ Sum.inr).obj W)
  /-- At one leg, admissibility is closed under duals (for the `W ⊠ W*` of excursion operators). -/
  admissible_dual (V : FDRep E (PUnit.{u + 1} → Γ)) (hV : admissible PUnit V) :
    admissible PUnit Vᘁ

section Reps

variable {E : Type u} [Field E] {Γ : Type u} [Group Γ] (R : AdmissibleReps E Γ)

/-- The category of admissible representations of `Γ^I`. -/
abbrev _root_.ComplementaryLemmas.BeilinsonDrinfeld.AdmissibleReps.Rep (I : Type u) [Finite I] :=
  (R.admissible I).FullSubcategory

/-- The restriction `W ↦ W^ζ` of admissible representations along `Γ^J → Γ^I`. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.AdmissibleReps.res {I J : Type u} [Finite I] [Finite J]
    (ζ : I → J) : R.Rep I ⥤ R.Rep J :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ legRes E Γ ζ) fun W => R.admissible_res ζ W.obj W.2

/-- The external product `(V, W) ↦ V ⊠ W` of admissible representations. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.AdmissibleReps.box (I J : Type u) [Finite I]
    [Finite J] : R.Rep I × R.Rep J ⥤ R.Rep (I ⊕ J) :=
  ObjectProperty.lift _ ((ObjectProperty.ι _ ⋙ legRes E Γ Sum.inl).prod
    (ObjectProperty.ι _ ⋙ legRes E Γ Sum.inr) ⋙ tensor _)
      fun W => R.admissible_box W.1.obj W.2.obj W.1.2 W.2.2

end Reps

end BeilinsonDrinfeld

end AlgebraicGeometry

namespace CategoryTheory.ShriekSheafFormalism

variable {𝒞 : Type*} [Category 𝒞] (F : ShriekSheafFormalism.{w} 𝒞) {Cht Q Grt A : 𝒞}
  (q : Cht ⟶ Q) (act pr : A ⟶ Cht) (hq : act ≫ q = pr ≫ q) (ℓ : Cht ⟶ Grt) (S : F.D Grt)
  (ε : (F.pull act).obj ((F.pull ℓ).obj S) ≅ (F.pull pr).obj ((F.pull ℓ).obj S))

/-- `F_{N,I,W,Ξ,E}`: the descent along `q : Cht → Cht/Ξ` of `ℓ^*S_{I,W,E}` with its
`Ξ`-equivariant structure `ε` (`act, pr : Ξ × Cht → Cht`): `F` on `Cht/Ξ` with `q^*F ≅ ℓ^*S`
intertwining `ε` with the canonical structure of `q^*F`.
See more: lafforgue-v-chtoucas, §14, unnumbered, p. 172, prose.
Catalogue: nt-con-equivariant-descended-metaplectic-satake-sheaf-f-n-i-w-e. -/
structure DescendedSheaf where
  /-- `F_{N,I,W,Ξ,E}`. -/
  obj : F.D Q
  /-- `q^*F ≅ ℓ^*S`. -/
  iso : (F.pull q).obj obj ≅ (F.pull ℓ).obj S
  /-- Compatibility with `ε`. -/
  compat : (F.pull act).map iso.hom ≫ ε.hom = (F.pullComp act q).inv.app obj ≫
    eqToHom (congrArg (fun f => (F.pull f).obj obj) hq) ≫ (F.pullComp pr q).hom.app obj ≫
      (F.pull pr).map iso.hom

end CategoryTheory.ShriekSheafFormalism
