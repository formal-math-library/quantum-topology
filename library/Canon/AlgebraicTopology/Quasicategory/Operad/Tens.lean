import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule
import Mathlib.Order.Interval.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace CategoryTheory.FinPointed

/-- `α = (α₀, e ≤ e')` in `N(Fin∗) × Δ^{1,…,n}` is *active*: `α₀` is active.
See more: Lurie, Higher Algebra, p. 334, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-def-active-strongly-inert-and-neutral-morphisms-in-n-fin-1-n. -/
def prodActive (n : ℕ) : MorphismProperty (FinPointed × Fin n) := fun _ _ α => IsActive α.1

/-- `α = (α₀, e ≤ e')` is *strongly inert*: `α₀` is inert, `e = e'`, and `α₀⁻¹ : ⟨m'⟩° → ⟨m⟩°`
preserves order.
See more: Lurie, Higher Algebra, p. 334, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-def-active-strongly-inert-and-neutral-morphisms-in-n-fin-1-n. -/
def prodStronglyInert (n : ℕ) : MorphismProperty (FinPointed × Fin n) := fun a b α =>
  inert α.1 ∧ a.2 = b.2 ∧ ∀ (i i' : Fin a.1) (j j' : Fin b.1), α.1.hom.toFun (some i) = some j →
    α.1.hom.toFun (some i') = some j' → j < j' → i < i'

/-- `α` is *neutral*: neither active nor strongly inert.
See more: Lurie, Higher Algebra, p. 334, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-def-active-strongly-inert-and-neutral-morphisms-in-n-fin-1-n. -/
def prodNeutral (n : ℕ) : MorphismProperty (FinPointed × Fin n) := fun _ _ α =>
  ¬ prodActive n α ∧ ¬ prodStronglyInert n α

variable {n m : ℕ}

/-- An `m`-simplex `(⟨k₀⟩, e₀) → ⋯ → (⟨k_m⟩, e_m)` of `N(Fin∗) × Δ^{1,…,n}` is *closed*: `k_m = 1`.
See more: Lurie, Higher Algebra, p. 334, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-def-closed-open-and-new-simplices-of-n-fin-1-n. -/
def IsClosedSimplex (σ : ComposableArrows (FinPointed × Fin n) m) : Prop :=
  (σ.obj (Fin.last m)).1 = FinPointed.of 1

/-- A simplex is *open*: it is not closed.
See more: Lurie, Higher Algebra, p. 334, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-def-closed-open-and-new-simplices-of-n-fin-1-n. -/
def IsOpenSimplex (σ : ComposableArrows (FinPointed × Fin n) m) : Prop := ¬ IsClosedSimplex σ

/-- A simplex is *new*: its projection to `Δ^{1,…,n}` is surjective on vertices.
See more: Lurie, Higher Algebra, p. 334, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-def-closed-open-and-new-simplices-of-n-fin-1-n. -/
def IsNewSimplex (σ : ComposableArrows (FinPointed × Fin n) m) : Prop := ∀ e, ∃ t, (σ.obj t).2 = e

end CategoryTheory.FinPointed

namespace CategoryTheory.Tens

/-- `a_i = (⟨1⟩, [k], c₋ = c₊ = i) ∈ Tens[k]`, the image of `⟨1⟩` under `ι_i : Assoc⊗ → Tens⊗_[k]`.
See more: Lurie, Higher Algebra, Notation 4.4.1.9.
Catalogue: qt-not-the-elements-a-i-and-m-i-j-of-tens-k. -/
def algObj (k : ℕ) (i : Fin (k + 1)) : Tens :=
  ⟨1, k, fun _ => i, fun _ => i, fun _ => le_rfl, fun _ => Nat.le_succ _⟩

/-- `m_{i,i+1} = (⟨1⟩, [k], c₋(1) = i, c₊(1) = i + 1) ∈ Tens[k]`, for `0 ≤ i < k`.
See more: Lurie, Higher Algebra, Notation 4.4.1.9.
Catalogue: qt-not-the-elements-a-i-and-m-i-j-of-tens-k. -/
def bimodObj (k : ℕ) (i : Fin k) : Tens :=
  ⟨1, k, fun _ => i.castSucc, fun _ => i.succ, fun _ => i.castSucc_lt_succ.le,
    fun _ => by simp only [Fin.val_succ, Fin.val_castSucc, Std.le_refl]⟩

end CategoryTheory.Tens

namespace SimplexCategory

/-- `Po`: objects `([n], i, j)` with `0 ≤ i ≤ j ≤ n`, the interval `[i, j]` as `iv`.
See more: Lurie, Higher Algebra, Notation 4.7.1.14.
Catalogue: qt-not-the-category-po. -/
structure Po : Type where
  /-- `[n]`. -/ n : ℕ
  /-- `{i, …, j} ⊆ [n]`. -/ iv : NonemptyInterval (Fin (n + 1))

/-- A map `([n], i, j) → ([n'], i', j')` of `Po`: `α : [n] → [n']` with `i' ≤ α i ≤ α j ≤ j'`.
See more: Lurie, Higher Algebra, Notation 4.7.1.14.
Catalogue: qt-not-the-category-po. -/
instance : Category Po where
  Hom x y := {α : ⦋x.n⦌ ⟶ ⦋y.n⦌ //
    y.iv.fst ≤ α.toOrderHom x.iv.fst ∧ α.toOrderHom x.iv.snd ≤ y.iv.snd}
  id x := ⟨𝟙 _, by simp only [id_toOrderHom, OrderHom.id_coe, id_eq, Std.le_refl],
    by simp only [id_toOrderHom, OrderHom.id_coe, id_eq, Std.le_refl]⟩
  comp f g := ⟨f.1 ≫ g.1, g.2.1.trans (g.1.toOrderHom.monotone f.2.1),
    (g.1.toOrderHom.monotone f.2.2).trans g.2.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- `Po⁰ ⊆ Po`, the full subcategory on the objects `([n], i, i)`.
See more: Lurie, Higher Algebra, Notation 4.7.1.14.
Catalogue: qt-not-the-category-po. -/
def Po.IsPoint : ObjectProperty Po := fun x => x.iv.fst = x.iv.snd

/-- `Φ : Po → Δ`, `([n], i, j) ↦ [j - i] ≃ {i, …, j}`; `α ↦ (k ↦ α(i + k) - i')`.
See more: Lurie, Higher Algebra, Remark 4.7.1.16.
Catalogue: qt-con-the-functor-po. -/
def Po.intervalFunctor : Po ⥤ SimplexCategory where
  obj x := ⦋(x.iv.snd : ℕ) - x.iv.fst⦌
  map {x y} α := mkHom
    { toFun := fun k => ⟨(α.1.toOrderHom ⟨x.iv.fst + k, by
          have : (k : ℕ) < x.iv.snd - x.iv.fst + 1 := k.isLt
          have := x.iv.snd.isLt; have := Fin.le_iff_val_le_val.1 x.iv.fst_le_snd
          show (x.iv.fst : ℕ) + k < x.n + 1; omega⟩ : ℕ) -
            y.iv.fst, by
          have : (k : ℕ) < x.iv.snd - x.iv.fst + 1 := k.isLt
          have := Fin.le_iff_val_le_val.1 (α.1.toOrderHom.monotone (show (⟨x.iv.fst + k, by
            have := x.iv.snd.isLt; omega⟩ : Fin (x.n + 1)) ≤ x.iv.snd from
            Fin.le_iff_val_le_val.2 (by
              have := Fin.le_iff_val_le_val.1 x.iv.fst_le_snd
              show (x.iv.fst : ℕ) + k ≤ x.iv.snd; omega)))
          have := Fin.le_iff_val_le_val.1 α.2.2
          show _ < (y.iv.snd : ℕ) - y.iv.fst + 1; omega⟩
      monotone' := fun a b h => Fin.le_iff_val_le_val.2 (Nat.sub_le_sub_right
        (α.1.toOrderHom.monotone (Fin.le_iff_val_le_val.2
          (by simp only [add_le_add_iff_left, Fin.val_fin_le]; exact h))) _) }
  map_id x := Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => Fin.ext (Nat.add_sub_cancel_left _ _)))
  map_comp {x y z} α β := Hom.ext _ _ <| OrderHom.ext _ _ <| funext fun k => Fin.ext <| by
    have : (k : ℕ) < x.iv.snd - x.iv.fst + 1 := k.isLt
    have h₀ : (x.iv.fst : ℕ) + k < x.n + 1 := by
      have := x.iv.snd.isLt; have := Fin.le_iff_val_le_val.1 x.iv.fst_le_snd; omega
    have h₁ := Fin.le_iff_val_le_val.1 (α.2.1.trans (α.1.toOrderHom.monotone
      (show x.iv.fst ≤ ⟨_, h₀⟩ from Fin.le_iff_val_le_val.2 (Nat.le_add_right _ _))))
    refine congrArg (fun t => ((β.1.toOrderHom t : Fin _) : ℕ) - (z.iv.fst : ℕ)) (Fin.ext ?_)
    exact (Nat.add_sub_cancel' h₁).symm

/-- `Po_[n]`: the intervals `{i, …, j} ⊆ [n]`, ordered by inclusion (the fibre of `Po` over `[n]`).
See more: Lurie, Higher Algebra, Notation 4.7.1.5.
Catalogue: qt-not-the-poset-p-o-n-and-the-functor-n. -/
abbrev Po.Fibre (n : ℕ) : Type := NonemptyInterval (Fin (n + 1))

/-- The inclusion `Po_[n] → Po`, `I ↦ ([n], I)`, `I ⊆ J ↦ id_[n]`.
See more: Lurie, Higher Algebra, Notation 4.7.1.5.
Catalogue: qt-not-the-poset-p-o-n-and-the-functor-n. -/
def Po.fibreIncl (n : ℕ) : Po.Fibre n ⥤ Po where
  obj I := ⟨n, I⟩
  map h := ⟨𝟙 _, by
      simpa only [id_toOrderHom, OrderHom.id_coe, id_eq] using
        (NonemptyInterval.le_def.1 (leOfHom h)).1, by
      simpa only [id_toOrderHom, OrderHom.id_coe, id_eq] using
        (NonemptyInterval.le_def.1 (leOfHom h)).2⟩

/-- `Φ_[n] : Po_[n] → Δ`, `(i, j) ↦ [j - i]`, the restriction of `Φ`.
See more: Lurie, Higher Algebra, Notation 4.7.1.5.
Catalogue: qt-not-the-poset-p-o-n-and-the-functor-n. -/
def Po.fibreIntervalFunctor (n : ℕ) : Po.Fibre n ⥤ SimplexCategory :=
  Po.fibreIncl n ⋙ Po.intervalFunctor

/-- `Po_f : Po_[m] → Po_[n]`, `(i, j) ↦ (f i, f j)`, for `f : [m] → [n]`.
See more: Lurie, Higher Algebra, Remark 4.7.1.11.
Catalogue: qt-con-restriction-of-enriched-strings-along-an-inert-map-of-linear. -/
def Po.fibreMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : Po.Fibre m →o Po.Fibre n :=
  ⟨NonemptyInterval.map f.toOrderHom, fun _ _ h => NonemptyInterval.le_def.2
    ⟨f.toOrderHom.monotone (NonemptyInterval.le_def.1 h).1,
      f.toOrderHom.monotone (NonemptyInterval.le_def.1 h).2⟩⟩

end SimplexCategory

/-- `Δ_{-∞}`: objects `[k - 1] ∪ {-∞}` (`k ≥ 0`), maps the monotone maps fixing `-∞`.
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
structure NegInftySimplexCategory : Type where
  /-- `k`: the object `{-∞ < 0 < ⋯ < k - 1}`, as `Fin (k + 1)` with `-∞ = 0`. -/ len : ℕ

namespace NegInftySimplexCategory

/-- Maps of `Δ_{-∞}`: monotone, `-∞ ↦ -∞`.
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
instance : Category NegInftySimplexCategory where
  Hom a b := {f : Fin (a.len + 1) →o Fin (b.len + 1) // f 0 = 0}
  id _ := ⟨OrderHom.id, rfl⟩
  comp f g := ⟨g.1.comp f.1, by simp only [OrderHom.comp_coe, Function.comp_apply, f.2, g.2]⟩

/-- `Δ → Δ_{-∞}`, `[n] ↦ [n] ∪ {-∞}`, `f ↦ f ∪ {-∞ ↦ -∞}`.
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
def shift : SimplexCategory ⥤ NegInftySimplexCategory where
  obj x := ⟨x.len + 1⟩
  map f := ⟨⟨Fin.cases 0 fun i => (f.toOrderHom i).succ, fun a b hab => by
    induction a using Fin.cases with
    | zero => simp only [Fin.cases_zero, zero_le]
    | succ a => induction b using Fin.cases with
      | zero => simp only [nonpos_iff_eq_zero, Fin.succ_ne_zero] at hab
      | succ b => simpa only [Fin.cases_succ, Fin.succ_le_succ_iff] using
          f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab)⟩, rfl⟩
  map_id _ := Subtype.ext <| OrderHom.ext _ _ <| funext fun i => by
    induction i using Fin.cases <;> rfl
  map_comp _ _ := Subtype.ext <| OrderHom.ext _ _ <| funext fun i => by
    induction i using Fin.cases <;> rfl

/-- `j : Δ_+ → Δ_{-∞}`, `S ↦ S ∪ {-∞}`.
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
def incl : AugmentedSimplexCategory ⥤ NegInftySimplexCategory :=
  WithInitial.lift (Z := ⟨0⟩) shift (fun _ => ⟨⟨fun _ => 0, monotone_const⟩, rfl⟩)
    fun _ _ _ => Subtype.ext (OrderHom.ext _ _ rfl)

/-- `Δ_{-∞} → Δ_+`, forgetting that `-∞` is special.
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
def toAugmented : NegInftySimplexCategory ⥤ AugmentedSimplexCategory where
  obj k := AugmentedSimplexCategory.inclusion.obj ⦋k.len⦌
  map f := AugmentedSimplexCategory.inclusion.map (SimplexCategory.mkHom f.1)
  map_id _ := rfl
  map_comp _ _ := rfl

end NegInftySimplexCategory

namespace AugmentedSimplexCategory

open NegInftySimplexCategory in
/-- `ρ : Δ_+ → Δ_+`, `S ↦ [0] ⋆ S` (`ρ(∅) = [0]`, `ρ[n] = [n + 1]`).
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
def leftCone : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory := incl ⋙ toAugmented

/-- `α : id → ρ`, the inclusion `S → [0] ⋆ S` (`k ↦ k + 1` on `[n]`).
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
def toLeftCone : 𝟭 AugmentedSimplexCategory ⟶ leftCone where
  app X := match X with
    | .of _ => SimplexCategory.mkHom ⟨Fin.succ, Fin.strictMono_succ.monotone⟩
    | .star => WithInitial.starInitial.to _
  naturality := by
    intro X Y f
    match X, Y, f with
    | .of _, .of _, f => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    | .star, .of _, _ => rfl
    | .star, .star, _ => rfl

end AugmentedSimplexCategory

namespace NegInftySimplexCategory

/-- `[k] ∪ {-∞} → [k - 1] ∪ {-∞}` sending `0` to `-∞` and `i` to `i - 1` otherwise.
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
def collapseAux : toAugmented ⋙ incl ⟶ 𝟭 NegInftySimplexCategory where
  app k := ⟨⟨Fin.predAbove (0 : Fin (k.len + 1)), Fin.predAbove_right_monotone _⟩, by
    show Fin.predAbove (0 : Fin (k.len + 1)) 0 = 0; simp only [Fin.predAbove_right_zero]⟩
  naturality k l g := Subtype.ext <| OrderHom.ext _ _ <| funext fun (x : Fin (k.len + 2)) => by
    change Fin.predAbove (0 : Fin (l.len + 1)) (Fin.cases 0 (fun i => (g.1 i).succ) x) =
      g.1 (Fin.predAbove (0 : Fin (k.len + 1)) x)
    induction x using Fin.cases with
    | zero => simp only [Fin.predAbove_zero]; simp only [Fin.cases_zero, ↓reduceDIte, g.2]
    | succ x => simp only [Fin.cases_succ, Fin.predAbove_zero_succ]

/-- `β : jρ → j`, `f(0) = -∞`, `f(k) = k - 1` for `0 < k ≤ n + 1`.
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
def collapse : AugmentedSimplexCategory.leftCone ⋙ incl ⟶ incl :=
  Functor.whiskerLeft incl collapseAux

/-- `j ⟶ jρ ⟶ j` (`j(α)`, then `β`): the map `N(Δ_+) × Δ² → N(Δ_{-∞})`, curried: a composable
pair in `Fun(Δ_+, Δ_{-∞})`, equivalent to a functor `Δ_+ × [2] → Δ_{-∞}`.
See more: Lurie, Higher Algebra, p. 679, prose.
Catalogue: qt-con-the-functor-on-and-the-natural-transformations. -/
def leftConeTriangle : ComposableArrows (AugmentedSimplexCategory ⥤ NegInftySimplexCategory) 2 :=
  .mk₂ (Functor.whiskerRight AugmentedSimplexCategory.toLeftCone incl) collapse

end NegInftySimplexCategory

namespace SSet

open SimplexCategory

/-- The edge `I → J` of `N(Po_[n])ᵒᵖ` for `J ⊆ I`.
See more: Lurie, Higher Algebra, Definition 4.7.1.6.
Catalogue: qt-def-enriched-n-string. -/
abbrev poOpEdge {n : ℕ} {I J : Po.Fibre n} (h : J ≤ I) :
    (uliftFunctor.obj (nerve (Po.Fibre n)ᵒᵖ) : SSet.{u}) _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (homOfLE h).op)

/-- `N(Po_[n])ᵒᵖ → {0} × N(Δ)ᵒᵖ ⊆ Δ¹ × N(Δ)ᵒᵖ`, via `Φ_[n]`.
See more: Lurie, Higher Algebra, Definition 4.7.1.6.
Catalogue: qt-def-enriched-n-string. -/
def enrichedStringBase (n : ℕ) :
    (uliftFunctor.obj (nerve (Po.Fibre n)ᵒᵖ) : SSet.{u}) ⟶ Δ[1] ⊗ deltaOpNerve.{u} :=
  lift (SSet.const (stdSimplex.const 1 0 _))
    (uliftFunctor.map (nerveMap (Po.fibreIntervalFunctor n).op))

/-- An edge of `M` is *inert*: `p`-coCartesian over an inert map of `N(Δ)ᵒᵖ`.
See more: Lurie, Higher Algebra, Definition 4.7.1.6.
Catalogue: qt-def-enriched-n-string. -/
def IsEnrichedInertEdge {M : SSet.{u}} (p : M ⟶ Δ[1] ⊗ deltaOpNerve.{u}) (e : M _⦋1⦌) : Prop :=
  IsCocartesianEdge p e ∧ IsInertDeltaOpEdge ((p ≫ snd _ _).app _ e)

variable {M C : SSet.{u}} (p : M ⟶ Δ[1] ⊗ deltaOpNerve.{u}) (qC : C ⟶ deltaOpNerve.{u}) (L : M ⟶ C)

/-- An *enriched `n`-string*: `σ : N(Po_[n])ᵒᵖ → M` over `Δ¹ × N(Δ)ᵒᵖ` (via `Φ_[n]`, into `{0}`),
`σ(i, j) → σ(i', j)` inert in `M` and `Lσ(i, j) → Lσ(i', j')` inert in `C` for `[i', j'] ⊆ [i, j]`.
See more: Lurie, Higher Algebra, Definition 4.7.1.6.
Catalogue: qt-def-enriched-n-string. -/
def IsEnrichedString {n : ℕ} (σ : (uliftFunctor.obj (nerve (Po.Fibre n)ᵒᵖ) : SSet.{u}) ⟶ M) :
    Prop :=
  σ ≫ p = enrichedStringBase n ∧
    (∀ (I J : Po.Fibre n) (h : J ≤ I), J.snd = I.snd →
      IsEnrichedInertEdge p (σ.app _ (poOpEdge h))) ∧
    ∀ (I J : Po.Fibre n) (h : J ≤ I), IsPlanarInertEdge qC ((σ ≫ L).app _ (poOpEdge h))

/-- `Str^en_[n] ⊆ Fun_{Δ¹ × N(Δ)ᵒᵖ}(N(Po_[n])ᵒᵖ, M)`, the full subcategory of enriched `n`-strings.
See more: Lurie, Higher Algebra, Definition 4.7.1.6.
Catalogue: qt-def-enriched-n-string. -/
def enrichedStrings (n : ℕ) : (relativeFunctorSpace (enrichedStringBase.{u} n) p).Subcomplex :=
  fullSubcomplex _ fun v => IsEnrichedString p qC L (relativeFunctorSpace.toHom v)

/-- Restriction `σ ↦ σ ∘ Po_f` along `f : [m] → [n]` (for `f` inert, `Str^en_[n] → Str^en_[m]`).
See more: Lurie, Higher Algebra, Remark 4.7.1.11.
Catalogue: qt-con-restriction-of-enriched-strings-along-an-inert-map-of-linear. -/
def restrictEnrichedString {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (uliftFunctor.obj (nerve (Po.Fibre n)ᵒᵖ) : SSet.{u}) ⟶ M) :
    (uliftFunctor.obj (nerve (Po.Fibre m)ᵒᵖ) : SSet.{u}) ⟶ M :=
  uliftFunctor.map (nerveMap (Po.fibreMap f).monotone.functor.op) ≫ σ

/-- The restriction `Fun_{Δ¹ × N(Δ)ᵒᵖ}(N(Po_[n])ᵒᵖ, M) → Fun_{Δ¹ × N(Δ)ᵒᵖ}(N(Po_[m])ᵒᵖ, M)`,
composition with `Po_f` for an inert `f : [m] → [n]` (on `Str^en_[n]`, the functor
`Str^en_[n] → Str^en_[m]`); its action on vertices is `restrictEnrichedString f`.
See more: Lurie, Higher Algebra, Remark 4.7.1.11.
Catalogue: qt-con-restriction-of-enriched-strings-along-an-inert-map-of-linear. -/
def enrichedStringRestriction {m n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} (hf : IsInert f) :
    relativeFunctorSpace (enrichedStringBase.{u} n) p ⟶
      relativeFunctorSpace (enrichedStringBase.{u} m) p :=
  relativeFunctorSpace.precomp (uliftFunctor.map (nerveMap (Po.fibreMap f).monotone.functor.op))
    (by
      have hΦ : (Po.fibreMap f).monotone.functor ⋙ Po.fibreIntervalFunctor n =
          Po.fibreIntervalFunctor m := by
        obtain ⟨j, hj, rfl⟩ := hf
        refine CategoryTheory.Functor.ext (fun I => ?_) (fun I J h => ?_)
        · show ⦋(((I.snd : ℕ) + j : ℕ)) - ((I.fst : ℕ) + j)⦌ = ⦋(I.snd : ℕ) - I.fst⦌
          rw [Nat.add_sub_add_right]
        · refine Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => Fin.ext ?_))
          rw [comp_toOrderHom, comp_toOrderHom, OrderHom.comp_coe, OrderHom.comp_coe,
            Function.comp_apply, Function.comp_apply, eqToHom_toOrderHom, eqToHom_toOrderHom]
          change ((I.fst : ℕ) + j + k) - ((J.fst : ℕ) + j) = ((I.fst : ℕ) + k) - J.fst
          omega
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, enrichedStringBase, enrichedStringBase, lift_fst, lift_fst, comp_const]
      · rw [Category.assoc, enrichedStringBase, enrichedStringBase, lift_snd, lift_snd,
          ← Functor.map_comp, ← hΦ]
        rfl) p

/-- The subcomplex of `X` generated by the nondegenerate simplices `x` that are not new,
or are new of length `< m`, or of length `m` and `A x`, or of length `m + 1` and `B x`
(`N(J)_m`, `K(i)`).
See more: Lurie, Higher Algebra, p. 440, prose (proof of Theorem 3.4.4.3, Part 2).
Catalogue: qt-con-skeletal-filtration-used-to-construct-the-maps-f-m-in-the-pr. -/
def filtrationStage (X : SSet.{u}) (IsNew : ∀ k, X _⦋k⦌ → Prop) (len : ∀ k, X _⦋k⦌ → ℕ)
    (A B : ∀ k, X _⦋k⦌ → Prop) (m : ℕ) : X.Subcomplex :=
  ⨆ (k : ℕ) (x : X.nonDegenerate k) (_ : ¬ IsNew k x ∨ len k x < m ∨ (len k x = m ∧ A k x) ∨
    (len k x = m + 1 ∧ B k x)), Subcomplex.ofSimplex x.1

/-- The simplices of `X` whose intersection with `Y` (every face coming from `Y`) lies in `F`
(`F̄(m)`, `D(m)`).
See more: Lurie, Higher Algebra, p. 335-339, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-con-skeletal-filtration-of-m-used-in-the-inductive-construction. -/
def Subcomplex.ofTrace {X Y : SSet.{u}} (ι : Y ⟶ X) (F : Y.Subcomplex) : X.Subcomplex where
  obj d := {σ | ∀ (l : ℕ) (τ : Y _⦋l⦌) (g : ⦋l⦌ ⟶ d.unop), X.map g.op σ = ι.app _ τ → τ ∈ F.obj _}
  map {d e} h σ hσ := by
    intro l τ g hg
    exact hσ l τ (g ≫ h.unop) (by rw [op_comp, Functor.map_comp_apply]; exact hg)

/-- `N(Fin∗) × Δ^{1,…,n}`, the nerve of `FinPointed × Fin n`.
See more: Lurie, Higher Algebra, p. 335-339, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-con-skeletal-filtration-of-m-used-in-the-inductive-construction. -/
abbrev finPointedProdNerve (n : ℕ) : SSet.{u} := uliftFunctor.obj (nerve (FinPointed × Fin n))

/-- `F(m)`: spanned by the nondegenerate simplices in `N(Fin∗) × ∂Δ^{1,…,n}` (not new), of
dimension `< m`, or of dimension `m` in `G` (`G(2) ∪ G(3)`; `G ∪ G'(1)` at `m - 1` gives `F'(m)`).
See more: Lurie, Higher Algebra, p. 335-339, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-con-skeletal-filtration-of-m-used-in-the-inductive-construction. -/
def finPointedFiltration (n : ℕ) (G : ∀ k, (finPointedProdNerve.{u} n) _⦋k⦌ → Prop) (m : ℕ) :
    (finPointedProdNerve.{u} n).Subcomplex :=
  filtrationStage _ (fun _ x => FinPointed.IsNewSimplex x.down) (fun k _ => k) G
    (fun _ _ => False) m

/-- `F̄(m) ⊆ N(Fin∗) × Δ^n`: the simplices whose intersection with `N(Fin∗) × Δ^{1,…,n}` is in `F`.
See more: Lurie, Higher Algebra, p. 335-339, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-con-skeletal-filtration-of-m-used-in-the-inductive-construction. -/
def finPointedFiltrationBar (n : ℕ) (F : (finPointedProdNerve.{u} n).Subcomplex) :
    (finPointedProdNerve.{u} (n + 1)).Subcomplex :=
  Subcomplex.ofTrace (uliftFunctor.map (nerveMap ((𝟭 FinPointed).prod
    Fin.strictMono_succ.monotone.functor))) F

/-- `M⊗_(m)`: the inverse image of `F̄(m)` under `π : M⊗ → N(Fin∗) × Δ^n`.
See more: Lurie, Higher Algebra, p. 335-339, prose (proof of Theorem 3.1.2.3).
Catalogue: qt-con-skeletal-filtration-of-m-used-in-the-inductive-construction. -/
def operadFamilyFiltration {n : ℕ} (π : M ⟶ finPointedProdNerve.{u} (n + 1))
    (F : (finPointedProdNerve.{u} n).Subcomplex) : M.Subcomplex :=
  (finPointedFiltrationBar n F).preimage π

end SSet
