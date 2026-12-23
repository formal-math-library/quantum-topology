import Canon.AlgebraicTopology.Quasicategory.Operad.ApproximationTheory

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

variable {C D E : SSet.{u}}

set_option quotPrecheck false in
local notation "edgeMap[" σ ", " k "]" =>
  (RelativeSections.Simplex.base σ).down.map' (k : ℕ) ((k : ℕ) + 1) (Nat.le_succ _) (Fin.isLt k)

/-- The wreath product `C^⊗ ≀ D^⊗ = C^⊗ ×_{N(Fin∗)} (D^⊗)^⊔`; an edge is `(h, g)` over one `α`.
See more: Lurie, Higher Algebra, §2.4.4, unnumbered (p. 305).
Catalogue: ht-con-wreath-product-of-operads. -/
abbrev wreathProduct (pC : C ⟶ finPointedNerve.{u}) (D : SSet.{u}) : SSet.{u} :=
  pullback pC (coproductOperad.proj D)

/-- For an edge `g` of `(D^⊗)^⊔` and `i` at vertex `k` of colour `Dᵢ`: `l` with `p_D(Dᵢ) = ⟨l⟩`.
See more: Lurie, Higher Algebra, §2.4.4, unnumbered (p. 305).
Catalogue: ht-con-wreath-product-of-operads. -/
def coproductOperad.colourCard (pD : D ⟶ finPointedNerve.{u}) (g : (coproductOperad D) _⦋1⦌)
    (k : Fin 2) (i : Fin ((RelativeSections.Simplex.base g).down.obj k)) : ℕ :=
  (RelativeSections.Simplex.sec g ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)
    (ULift.up (ComposableArrows.mk₀ (⟨_, i⟩ : FinPointed.Marked)))).elim 0
    fun d => ((pD.app _ d).down.obj 0 : ℕ)

/-- `Φ` of the `p_D`-image of an edge `g : (D₁, …, D_m) → (D''₁, …, D''_n)` of `(D^⊗)^⊔` over `α`:
`⟨Σ lᵢ⟩ → ⟨Σ l''ⱼ⟩`, `(i, a) ↦ (j, p_D(gᵢ)(a))` if `α(i) = j` and `p_D(gᵢ)(a) ≠ ∗`, else `∗`.
See more: Lurie, Higher Algebra, §2.4.4, unnumbered (p. 305).
Catalogue: ht-con-wreath-product-of-operads. -/
def coproductOperad.edgeSumMap (pD : D ⟶ finPointedNerve.{u}) (g : (coproductOperad D) _⦋1⦌) :
    Fin (∑ i, colourCard pD g 0 i) → Option (Fin (∑ j, colourCard pD g 1 j)) := fun x =>
  let α := (RelativeSections.Simplex.base g).down; let q := finSigmaFinEquiv.symm x
  match h : α.hom.hom.toFun (some q.1) with
  | none => none
  | some j => (RelativeSections.Simplex.sec g ⦋1⦌ (𝟙 _) (ULift.up (ComposableArrows.mk₁
      (⟨α.hom, h⟩ : (⟨α.left, q.1⟩ : FinPointed.Marked) ⟶ ⟨α.right, j⟩)))).bind fun e =>
    ((pD.app _ e).down.hom.hom.toFun (if hb : (q.2 : ℕ) < (show ℕ from (pD.app _ e).down.left)
      then some ⟨q.2, hb⟩ else none)).bind fun b =>
        if hb : (b : ℕ) < colourCard pD g 1 j then some (finSigmaFinEquiv ⟨j, ⟨b, hb⟩⟩) else none

/-- `π : C^⊗ ≀ D^⊗ → (D^⊗)^⊔ → N(Fin∗)^⊔ →Φ N(Fin∗)`, with its value on edges as a law.
See more: Lurie, Higher Algebra, §2.4.4, unnumbered (p. 305).
Catalogue: ht-con-wreath-product-of-operads. -/
structure WreathProjection (pC : C ⟶ finPointedNerve.{u}) (pD : D ⟶ finPointedNerve.{u}) where
  /-- The map `π`. -/
  toHom : wreathProduct pC D ⟶ finPointedNerve.{u}
  /-- `π` on an edge `(h, g)` is `Φ` of the `p_D`-image of `g`. -/
  app_one (w : (wreathProduct pC D) _⦋1⦌) : toHom.app _ w =
    finStarEdge (FinPointed.ofPartial
      (coproductOperad.edgeSumMap pD ((pullback.snd pC (coproductOperad.proj D)).app _ w)))

/-- An edge `(h, g)` over `α` is *inert*: `h` inert in `C^⊗`, each `gᵢ : Dᵢ → D''_{α(i)}` in `D^⊗`.
See more: Lurie, Higher Algebra, §2.4.4, unnumbered (p. 305).
Catalogue: ht-def-inert-morphisms-of-the-wreath-product-c-d. -/
def IsWreathInert (pC : C ⟶ finPointedNerve.{u}) (pD : D ⟶ finPointedNerve.{u})
    (w : (wreathProduct pC D) _⦋1⦌) : Prop :=
  IsInertOver pC ((pullback.fst pC (coproductOperad.proj D)).app _ w) ∧
    let g := (pullback.snd pC (coproductOperad.proj D)).app _ w
    let α := (RelativeSections.Simplex.base g).down
    ∀ (i : Fin α.left) (j : Fin α.right) (h : α.hom.hom.toFun (some i) = some j) (e : D _⦋1⦌),
      RelativeSections.Simplex.sec g ⦋1⦌ (𝟙 _) (ULift.up (ComposableArrows.mk₁
        (⟨α.hom, h⟩ : (⟨α.left, i⟩ : FinPointed.Marked) ⟶ ⟨α.right, j⟩))) = some e →
      IsInertOver pD e

/-- An `n`-simplex of `(D^⊗)^⊔` over `⟨k₀⟩ → ⋯ → ⟨kₙ⟩` is *closed* if `kₙ = 1` (*open* otherwise).
See more: Lurie, Higher Algebra, p. 309, prose (proof of Theorem 2.4.4.3).
See more: Lurie, Higher Algebra, proof of Theorem 2.4.4.3, p. 309.
Catalogue: ht-def-closed-and-open-simplices-of-d. -/
def coproductOperad.IsClosedSimplex {n : ℕ} (σ : (coproductOperad D) _⦋n⦌) : Prop :=
  (show ℕ from (RelativeSections.Simplex.base σ).down.obj (Fin.last n)) = 1

open Classical in
/-- The *tail length* `t(σ)`: the largest `m ≤ n` with `α(k)` an isomorphism for `n - m < k ≤ n`.
See more: Lurie, Higher Algebra, p. 309, prose (proof of Theorem 2.4.4.3).
See more: Lurie, Higher Algebra, proof of Theorem 2.4.4.3, p. 309.
Catalogue: ht-def-tail-length-t-of-a-closed-simplex. -/
def coproductOperad.tailLength {n : ℕ} (σ : (coproductOperad D) _⦋n⦌) : ℕ :=
  Nat.findGreatest (fun m => ∀ k : Fin n, n ≤ (k : ℕ) + m → IsIso edgeMap[σ, k]) n

/-- The *break point* `b(σ)`: least `m`: `σ` quasidegenerate at, active on `α(k)`, `m < k ≤ n - t`.
See more: Lurie, Higher Algebra, p. 309-310, prose (proof of Theorem 2.4.4.3).
See more: Lurie, Higher Algebra, proof of Theorem 2.4.4.3, pp. 309-310.
Catalogue: ht-def-break-point-b-of-a-closed-simplex. -/
def coproductOperad.breakPoint {n : ℕ} (σ : (coproductOperad D) _⦋n⦌) : ℕ :=
  sInf {m | ∀ k : Fin n, m ≤ (k : ℕ) → (k : ℕ) + 1 + tailLength σ ≤ n →
    IsQuasidegenerateAt σ k ∧ FinPointed.IsActive edgeMap[σ, k]}

open Classical in
/-- The image of `(c, τ)` under `D × N(Fin∗) → D^⊔` (HA 2.4.3.5): every thread goes to `c`.
See more: Lurie, Higher Algebra, p. 310, prose (proof of Theorem 2.4.4.3).
Catalogue: ht-def-flat-simplex-of-d. -/
def coproductOperad.constSimplex {n : ℕ} (c : D _⦋n⦌) (τ : finPointedNerve.{u} _⦋n⦌) :
    (coproductOperad D) _⦋n⦌ :=
  ({ base := τ
     sec := fun m a x => if markedNerveProj.app (op m) x = finPointedNerve.map a.op τ
       then some (D.map a.op c) else none
     isSome_sec_iff := fun m a x => by
       split_ifs with h <;>
         simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, h]
     p_sec := fun _ _ _ _ _ => rfl
     sec_map := fun m m' b a x c' h => by
       split_ifs at h with hc; cases h
       rw [if_pos (by rw [NatTrans.naturality_apply, hc, op_comp, Functor.map_comp_apply]),
         op_comp, Functor.map_comp_apply] } :
    RelativeSections.Simplex markedNerveProj (toUnit _) (toUnit D) ⦋n⦌)

/-- A simplex of `(D^⊗)^⊔` is *flat* if it lies in the image of the map
`N(Fin∗) × D^⊗ → (D^⊗)^⊔`, i.e. it is `constSimplex c τ` for some simplex `c` of `D` and some
simplex `τ` of `N(Fin∗)`.
See more: Lurie, Higher Algebra, p. 310, prose (proof of Theorem 2.4.4.3).
Catalogue: ht-def-flat-simplex-of-d. -/
def coproductOperad.IsFlat {n : ℕ} (σ : (coproductOperad D) _⦋n⦌) : Prop :=
  ∃ (c : D _⦋n⦌) (τ : finPointedNerve.{u} _⦋n⦌), coproductOperad.constSimplex c τ = σ

/-- The *complexity* `c(σ) = 2l - r`, `l` and `r` the numbers of leaves and roots of `σ`.
See more: Lurie, Higher Algebra, p. 310, prose (proof of Theorem 2.4.4.3).
See more: Lurie, Higher Algebra, proof of Theorem 2.4.4.3, p. 310.
Catalogue: ht-def-complexity-c-of-a-simplex-of-d. -/
def coproductOperad.complexity {n : ℕ} (σ : (coproductOperad D) _⦋n⦌) : ℤ :=
  let τ := (RelativeSections.Simplex.base σ).down
  2 * (Nat.card {p : Σ i : Fin (n + 1), Fin (τ.obj i) // FinPointed.IsLeaf τ p.1 p.2} : ℤ) -
    Nat.card {p : Σ i : Fin (n + 1), Fin (τ.obj i) // FinPointed.IsRoot τ p.1 p.2}

/-- The labels `A, A', B, B', C, C'` of the classes of nondegenerate nonflat simplices.
See more: Lurie, Higher Algebra, p. 310, prose (proof of Theorem 2.4.4.3).
See more: Lurie, Higher Algebra, proof of Theorem 2.4.4.3, p. 310.
Catalogue: ht-def-the-six-classes-a-a-b-b-c-c-of-nondegenerate-nonflat-simplic. -/
inductive coproductOperad.SimplexClass | a | a' | b | b' | c | c'

/-- `σ` is nondegenerate, nonflat and in the class: (A) closed, `α(b)` not inert; (A') closed,
`b < n - t`, `α(b)` inert; (B) closed, `b = n - t`, `α(b)` inert, `σ` not quasidegenerate at `α(b)`;
(B') as (B) but `n - t < n` and quasidegenerate; (C) open; (C') as (B') but `b = n - t = n`.
See more: Lurie, Higher Algebra, p. 310, prose (proof of Theorem 2.4.4.3).
See more: Lurie, Higher Algebra, proof of Theorem 2.4.4.3, p. 310.
Catalogue: ht-def-the-six-classes-a-a-b-b-c-c-of-nondegenerate-nonflat-simplic. -/
def coproductOperad.IsOfClass {n : ℕ} (σ : (coproductOperad D) _⦋n⦌) (κ : SimplexClass) : Prop :=
  σ ∈ (coproductOperad D).nonDegenerate n ∧ ¬ IsFlat σ ∧
    let b := breakPoint σ; let t := tailLength σ
    let inertAt (Q : Prop → Prop) : Prop := ∃ k : Fin n, (k : ℕ) + 1 = b ∧
      FinPointed.inert edgeMap[σ, k] ∧ Q (IsQuasidegenerateAt σ k)
    match κ with
    | .a => IsClosedSimplex σ ∧ ∃ k : Fin n, (k : ℕ) + 1 = b ∧ ¬ FinPointed.inert edgeMap[σ, k]
    | .a' => IsClosedSimplex σ ∧ b + t < n ∧ inertAt fun _ => True
    | .b => IsClosedSimplex σ ∧ b + t = n ∧ inertAt Not
    | .b' => IsClosedSimplex σ ∧ b + t = n ∧ t ≠ 0 ∧ inertAt id
    | .c => ¬ IsClosedSimplex σ
    | .c' => IsClosedSimplex σ ∧ b = n ∧ t = 0 ∧ inertAt id

/-- The *associate* `a(σ)`: the face opposite vertex `b(σ)` (for `σ ∈ A', B', C'`, an associate).
See more: Lurie, Higher Algebra, p. 310, prose (proof of Theorem 2.4.4.3).
Catalogue: ht-def-associate-a-of-a-simplex-of-d-in-class-a-b-or-c. -/
def coproductOperad.associate {n : ℕ} (σ : (coproductOperad D) _⦋n + 1⦌) :
    (coproductOperad D) _⦋n⦌ :=
  (coproductOperad D).δ ⟨breakPoint σ, by
    have h : breakPoint σ ≤ n + 1 - tailLength σ := Nat.sInf_le fun k h₁ h₂ => absurd h₂ (by omega)
    omega⟩ σ

/-- `K(n) ⊆ (D^⊗)^⊔`: generated by flat simplices, dim `≤ n`, `(n+1)`-simplices of `A', B', C'`.
See more: Lurie, Higher Algebra, p. 310, prose (proof of Theorem 2.4.4.3).
See more: Lurie, Higher Algebra, proof of Theorem 2.4.4.3, p. 310.
Catalogue: ht-con-the-filtration-k-n-of-d-by-simplicial-subsets. -/
def coproductOperad.filtration (D : SSet.{u}) (n : ℕ) : (coproductOperad D).Subcomplex :=
  (⨆ (d : ℕ) (σ : (coproductOperad D) _⦋d⦌) (_ : IsFlat σ ∨ d ≤ n), Subcomplex.ofSimplex σ) ⊔
    ⨆ (σ : (coproductOperad D) _⦋n + 1⦌) (_ : IsOfClass σ .a' ∨ IsOfClass σ .b' ∨
      IsOfClass σ .c'), Subcomplex.ofSimplex σ

/-- `X(n) ⊆ Map_{N(Fin∗)}(C^⊗ ×_{N(Fin∗)} K(n), E^⊗)`, full on the `F`: (i) `F|C^⊗ × D^⊗ ∈ Y`
(inert on pairs of inert edges), (ii) `F(f)` inert if `f ↦` inert in `C^⊗` and class `C'` in `K(0)`.
See more: Lurie, Higher Algebra, p. 310, prose (proof of Theorem 2.4.4.3).
See more: Lurie, Higher Algebra, proof of Theorem 2.4.4.3, p. 310.
Catalogue: ht-con-the-full-subcategory-x-n-of-maps-out-of-c-n-fin-k-n. -/
def wreathFiltrationMaps {pC : C ⟶ finPointedNerve.{u}} {pD : D ⟶ finPointedNerve.{u}}
    (P : WreathProjection pC pD) (qE : E ⟶ finPointedNerve.{u}) (n : ℕ) :
    (relativeFunctorSpace (pullback.map pC ((coproductOperad.filtration D n).ι ≫
      coproductOperad.proj D) pC (coproductOperad.proj D) (𝟙 _) (coproductOperad.filtration D n).ι
      (𝟙 _) (by simp only [Category.comp_id, Category.id_comp]) (by simp only [Category.comp_id]) ≫
      P.toHom) qE).Subcomplex :=
  let f := (coproductOperad.filtration D n).ι ≫ coproductOperad.proj D
  Subcomplex.largestWith _ 0 fun v =>
    (∀ (w : (pullback pC f) _⦋1⦌) (d : D _⦋1⦌), ((pullback.snd pC f).app _ w).1 =
        coproductOperad.constSimplex d (pC.app _ ((pullback.fst pC f).app _ w)) →
      IsInertOver pC ((pullback.fst pC f).app _ w) → IsInertOver pD d →
        IsInertOver qE ((relativeFunctorSpace.toHom v).app _ w)) ∧
    ∀ w : (pullback pC f) _⦋1⦌, IsInertOver pC ((pullback.fst pC f).app _ w) →
      coproductOperad.IsOfClass ((pullback.snd pC f).app _ w).1 .c' →
        IsInertOver qE ((relativeFunctorSpace.toHom v).app _ w)

end SSet
