import Canon.AlgebraicTopology.Spectrum.LSpectrum.RingMonad
import Canon.AlgebraicTopology.Spectrum.LSpectrum.RingMonad.Sanity
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Data.List.Monad
import Mathlib.Data.List.ReduceOption

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.RingMonad

open CategoryTheory Limits MonoidalCategory

/-- Sets under the cartesian product, as a weak symmetric monoidal category (`λ` the projection
`PUnit × X → X`). -/
def typesW : WeakSymmetricMonoidalCategory (Type) :=
  WeakSymmetricMonoidalCategory.ofSymmetric (Type)

/-- The additive monoid `(ℕ, +, 0)` as a monoid of sets under `×`. -/
def natAddMon : typesW.Mon where
  X := ℕ
  one := TypeCat.ofHom fun _ => 0
  mul := TypeCat.ofHom fun p : ℕ × ℕ => p.1 + p.2
  mul_assoc := by
    ext ⟨⟨a, b⟩, c⟩
    change a + b + c = a + (b + c)
    exact Nat.add_assoc a b c
  one_mul := by
    ext ⟨_, a⟩
    change 0 + a = a
    exact Nat.zero_add a
  mul_one := by
    ext ⟨a, _⟩
    change a + 0 = a
    rfl

/-- Doubling `n ↦ 2 n`, a map of monoids `(ℕ, +, 0) → (ℕ, +, 0)`. -/
def natDouble : WeakSymmetricMonoidalCategory.Mon.Hom natAddMon natAddMon where
  hom := TypeCat.ofHom fun n : ℕ => 2 * n
  one_hom := by
    ext
    rfl
  mul_hom := by
    ext ⟨a, b⟩
    exact Nat.mul_add 2 a b

/-- The list (free monoid) monad `X ↦ List X` on sets. -/
abbrev listMonad : Monad (Type) := ofTypeMonad List

/-- The list monad as a `(List, List)`-bifunctor, with left and right actions `join`. -/
def listBimodule : listMonad.Bimodule listMonad :=
  Monad.selfBimodule listMonad

namespace ListAlgebra

variable (R : listMonad.Algebra)

/-- The structure map `ξ : List R → R` of an algebra over the list monad, as a function. -/
def act (L : List R.A) : R.A := R.a L

/-- The product `r s = ξ [r, s]` of an algebra over the list monad (a monoid). -/
def mul (r s : R.A) : R.A := act R [r, s]

/-- The unit `1 = ξ []` of an algebra over the list monad. -/
def one : R.A := act R []

theorem act_singleton (r : R.A) : act R [r] = r :=
  ConcreteCategory.congr_hom R.unit r

theorem act_map (L : List (List R.A)) : act R (L.map (act R)) = act R L.flatten := by
  have h : act R (joinM L) = act R (L.map (act R)) := ConcreteCategory.congr_hom R.assoc L
  rw [show joinM L = L.flatten by simp [joinM]] at h
  exact h.symm

theorem mul_assoc (r s t : R.A) : mul R (mul R r s) t = mul R r (mul R s t) := by
  have h1 := act_map R [[r, s], [t]]
  have h2 := act_map R [[r], [s, t]]
  simp only [List.map, act_singleton, List.flatten] at h1 h2
  exact h1.trans h2.symm

theorem one_mul (r : R.A) : mul R (one R) r = r := by
  have h := act_map R [[], [r]]
  simp only [List.map, act_singleton, List.flatten] at h
  exact h.trans (act_singleton R r)

theorem mul_one (r : R.A) : mul R r (one R) = r := by
  have h := act_map R [[r], []]
  simp only [List.map, act_singleton, List.flatten] at h
  exact h.trans (act_singleton R r)

variable {R} {R' : listMonad.Algebra} (f : R ⟶ R')

theorem map_mul (r s : R.A) : f.f (mul R r s) = mul R' (f.f r) (f.f s) :=
  (ConcreteCategory.congr_hom f.h ([r, s] : List R.A)).symm

theorem map_one : f.f (one R) = one R' :=
  (ConcreteCategory.congr_hom f.h ([] : List R.A)).symm

end ListAlgebra

/-- The free-module monad `(e; Y) ↦ (e; Φ(e) × Y)` on pairs, for `Φ e` a monoid (an algebra over
the list monad): the free left `Φ(e)`-set on `Y`, with unit `y ↦ (1, y)` and multiplication
`(r, s, y) ↦ (r s, y)`. -/
def freeSetMonad {E : Type*} [Category* E] (Φ : E ⥤ listMonad.Algebra) : Monad (E × Type) where
  obj P := (P.1, (Φ.obj P.1).A × P.2)
  map {P Q} g := (g.1, TypeCat.ofHom fun x => ((Φ.map g.1).f x.1, g.2 x.2))
  map_id P := by
    refine Prod.ext rfl (ConcreteCategory.hom_ext _ _ fun x => ?_)
    change ((Φ.map (𝟙 P.1)).f x.1, x.2) = x
    rw [Φ.map_id]
    rfl
  map_comp f g := by
    refine Prod.ext rfl (ConcreteCategory.hom_ext _ _ fun x => ?_)
    change ((Φ.map (f.1 ≫ g.1)).f x.1, g.2 (f.2 x.2)) =
      ((Φ.map g.1).f ((Φ.map f.1).f x.1), g.2 (f.2 x.2))
    rw [Φ.map_comp]
    rfl
  η :=
    { app P := (𝟙 P.1, TypeCat.ofHom fun y => (ListAlgebra.one (Φ.obj P.1), y))
      naturality P Q g := by
        refine Prod.ext ?_ (ConcreteCategory.hom_ext _ _ fun y => ?_)
        · change g.1 ≫ 𝟙 _ = 𝟙 _ ≫ g.1
          simp
        · change (ListAlgebra.one (Φ.obj Q.1), g.2 y) =
            ((Φ.map g.1).f (ListAlgebra.one (Φ.obj P.1)), g.2 y)
          rw [ListAlgebra.map_one] }
  μ :=
    { app P := (𝟙 P.1, TypeCat.ofHom fun x =>
        (ListAlgebra.mul (Φ.obj P.1) x.1 x.2.1, x.2.2))
      naturality P Q g := by
        refine Prod.ext ?_ (ConcreteCategory.hom_ext _ _ fun x => ?_)
        · change g.1 ≫ 𝟙 _ = 𝟙 _ ≫ g.1
          simp
        · change (ListAlgebra.mul (Φ.obj Q.1) ((Φ.map g.1).f x.1) ((Φ.map g.1).f x.2.1),
              g.2 x.2.2) = ((Φ.map g.1).f (ListAlgebra.mul (Φ.obj P.1) x.1 x.2.1), g.2 x.2.2)
          rw [ListAlgebra.map_mul] }
  assoc P := by
    refine Prod.ext rfl (ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (ListAlgebra.mul (Φ.obj P.1) ((Φ.map (𝟙 P.1)).f x.1)
        (ListAlgebra.mul (Φ.obj P.1) x.2.1 x.2.2.1), x.2.2.2) =
      (ListAlgebra.mul (Φ.obj P.1) (ListAlgebra.mul (Φ.obj P.1) x.1 x.2.1) x.2.2.1, x.2.2.2)
    rw [Φ.map_id, ListAlgebra.mul_assoc]
    rfl
  left_unit P := by
    refine Prod.ext (Category.id_comp _) (ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (ListAlgebra.mul (Φ.obj P.1) (ListAlgebra.one (Φ.obj P.1)) x.1, x.2) = x
    rw [ListAlgebra.one_mul]
    rfl
  right_unit P := by
    refine Prod.ext (Category.id_comp _) (ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (ListAlgebra.mul (Φ.obj P.1) ((Φ.map (𝟙 P.1)).f x.1)
      (ListAlgebra.one (Φ.obj P.1)), x.2) = x
    rw [Φ.map_id]
    exact congrArg (·, x.2) (ListAlgebra.mul_one _ x.1)

theorem freeSetMonad_fst_isIso {E : Type*} [Category* E] (Φ : E ⥤ listMonad.Algebra)
    (P : E × Type) : IsIso ((freeSetMonad Φ).η.app P).1 := by
  change IsIso (𝟙 P.1)
  infer_instance

/-- The pair-monad `S[1](X; Y) = (List X; List X × Y)` of the list (free monoid) monad: the free
module over the free monoid `List X` on the set `Y`. -/
def listPairMonad : listMonad.PairMonad (Type) where
  module := freeSetMonad (𝟭 _)
  fst_isIso := freeSetMonad_fst_isIso _

/-- The reduced pair-monad of `listPairMonad` along the self-reduction of the list monad: the
free-set monad `((R, 1); Y) ↦ ((R, 1); R × Y)` on pairs of an algebra over the identity monad on
monoids and a set, with `M̄[1] ∘ (List; id) = (List X; List X × Y) = M[1]`. -/
def listReducedPair :
    Monad.ReducedPairMonad (D := Type) (Adjunction.Reduction.self listMonad) listPairMonad where
  module := freeSetMonad (Adjunction.Reduction.self listMonad).reduced.forget
  fst_isIso := freeSetMonad_fst_isIso _
  iso := MonadIso.mk (Iso.refl _)
    (fun _ => Prod.ext rfl rfl)
    (fun _ => by
      erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact Prod.ext rfl rfl)

section Reduced

open scoped Classical

/-- Delete every occurrence of `b` from a list. -/
noncomputable def strip {α : Type} (b : α) (L : List α) : List α :=
  L.filter fun x => !decide (x = b)

theorem mem_strip {α : Type} {b x : α} {L : List α} (h : x ∈ strip b L) : x ≠ b := by
  simpa [strip] using (List.mem_filter.1 h).2

theorem strip_of_forall {α : Type} {b : α} {L : List α} (h : ∀ x ∈ L, x ≠ b) :
    strip b L = L :=
  List.filter_eq_self.2 fun x hx => by simpa using h x hx

theorem strip_map_strip {α β : Type} {b : α} {b' : β} (g : α → β) (hg : g b = b')
    (L : List α) : strip b' ((strip b L).map g) = strip b' (L.map g) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x = b
    · subst hx
      simp_all [strip]
    · simp only [strip, List.filter_cons, List.map_cons] at ih ⊢
      simp only [hx, decide_false, Bool.not_false, if_true, List.map_cons, List.filter_cons]
      rw [ih]

theorem flatten_strip_nil {α : Type} (L : List (List α)) : (strip [] L).flatten = L.flatten := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x = []
    · subst hx
      simp_all [strip]
    · simp_all [strip]

theorem map_val_strip {α : Type} {p : List α → Prop} (h : p []) (L : List (Subtype p)) :
    (strip ⟨[], h⟩ L).map Subtype.val = strip [] (L.map Subtype.val) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.1 = []
    · have : x = ⟨[], h⟩ := Subtype.ext hx
      subst this
      simp_all [strip]
    · have : x ≠ ⟨[], h⟩ := fun e => hx (congrArg Subtype.val e)
      simp_all [strip]

theorem flatten_map_strip_singleton {α : Type} {b : α} {L : List α} (h : ∀ x ∈ L, x ≠ b) :
    (L.map fun x => strip b [x]).flatten = L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hx := h x (by simp)
    simp only [List.map_cons, List.flatten_cons]
    rw [ih fun y hy => h y (by simp [hy]), strip_of_forall (by simpa using hx)]
    rfl

/-- The Option monad `U X = * ⨿ X` on sets (EKMM's `U X = S ⨿ X`, `S` a point); its algebras are
pointed sets. -/
abbrev optionMonad : Monad (Type) := ofTypeMonad Option

/-- The basepoint `ξ(*)` of an algebra over `U`. -/
def base (B : optionMonad.Algebra) : B.A := B.a (none : Option B.A)

theorem a_some (B : optionMonad.Algebra) (x : B.A) : B.a (some x) = x :=
  ConcreteCategory.congr_hom B.unit x

theorem map_base {B B' : optionMonad.Algebra} (g : B ⟶ B') : g.f (base B) = base B' :=
  (ConcreteCategory.congr_hom g.h (none : Option B.A)).symm

/-- `T̄ (A, a₀)`: the free monoid on a pointed set `A` with `a₀ = 1`, as words in `A` not containing
`a₀`, pointed by the empty word. -/
abbrev rdObj (B : optionMonad.Algebra) : optionMonad.Algebra where
  A := {L : List B.A // ∀ x ∈ L, x ≠ base B}
  a := TypeCat.ofHom fun o => o.getD ⟨[], by simp⟩
  unit := ConcreteCategory.hom_ext _ _ fun _ => rfl
  assoc := ConcreteCategory.hom_ext _ _ fun o => by rcases o with _ | _ | _ <;> rfl

/-- `T̄ g`: apply `g` letterwise and delete the basepoint. -/
noncomputable def rdMap {B B' : optionMonad.Algebra} (g : B ⟶ B') : rdObj B ⟶ rdObj B' where
  f := TypeCat.ofHom fun L => ⟨strip (base B') (L.1.map g.f), fun _ hx => mem_strip hx⟩
  h := ConcreteCategory.hom_ext _ _ fun o => by rcases o with _ | _ <;> rfl

/-- The unit `B → T̄ B`, `x ↦ [x]` (the empty word at the basepoint). -/
noncomputable def rdUnit (B : optionMonad.Algebra) : B ⟶ rdObj B where
  f := TypeCat.ofHom fun x => ⟨strip (base B) [x], fun _ hx => mem_strip hx⟩
  h := ConcreteCategory.hom_ext _ _ fun o => by
    rcases o with _ | x
    · refine Subtype.ext ?_
      change [] = strip (base B) [base B]
      simp [strip]
    · refine Subtype.ext ?_
      change strip (base B) [x] = strip (base B) [B.a (some x)]
      rw [a_some]

/-- The multiplication `T̄ T̄ B → T̄ B`, concatenation. -/
noncomputable def rdMul (B : optionMonad.Algebra) : rdObj (rdObj B) ⟶ rdObj B where
  f := TypeCat.ofHom fun L => ⟨(L.1.map Subtype.val).flatten, fun x hx => by
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hl
    exact m.2 x hxl⟩
  h := ConcreteCategory.hom_ext _ _ fun o => by rcases o with _ | _ <;> rfl

theorem algHom_ext {B B' : optionMonad.Algebra} {f g : B ⟶ rdObj B'}
    (h : ∀ L, (f.f L).1 = (g.f L).1) : f = g :=
  Monad.Algebra.Hom.ext (ConcreteCategory.hom_ext _ _ fun L => Subtype.ext (h L))

/-- The reduced free monoid monad `T̄` on pointed sets: `T̄ (A, a₀)` is the free monoid on `A` with
`a₀ = 1` (EKMM's `T̄` for `T X = ∐ Xʲ`, in sets). -/
noncomputable def rdMonad : Monad optionMonad.Algebra where
  obj := rdObj
  map := rdMap
  map_id B := algHom_ext fun L => by
    change strip (base B) (L.1.map id) = L.1
    rw [List.map_id]
    exact strip_of_forall L.2
  map_comp {B B' B''} f g := algHom_ext fun L => by
    change strip (base B'') (L.1.map fun x => g.f (f.f x)) =
      strip (base B'') ((strip (base B') (L.1.map f.f)).map g.f)
    rw [strip_map_strip g.f (map_base g), List.map_map]
    rfl
  η :=
    { app := rdUnit
      naturality B B' g := algHom_ext fun x => by
        change strip (base B') [g.f x] = strip (base B') ((strip (base B) [x]).map g.f)
        rw [strip_map_strip g.f (map_base g)]
        rfl }
  μ :=
    { app := rdMul
      naturality B B' g := algHom_ext fun LL => by
        change ((strip ⟨[], by simp⟩ (LL.1.map (rdMap g).f)).map Subtype.val).flatten =
          strip (base B') (((LL.1.map Subtype.val).flatten).map g.f)
        rw [map_val_strip, flatten_strip_nil]
        simp only [strip, List.map_flatten, List.filter_flatten, List.map_map]
        rfl }
  assoc B := algHom_ext fun LLL => by
    change ((strip ⟨[], by simp⟩ (LLL.1.map (rdMul B).f)).map Subtype.val).flatten =
      (((LLL.1.map Subtype.val).flatten).map Subtype.val).flatten
    rw [map_val_strip, flatten_strip_nil, List.map_flatten, List.flatten_flatten]
    simp only [List.map_map]
    rfl
  left_unit B := algHom_ext fun L => by
    change ((strip ⟨[], by simp⟩ [L]).map Subtype.val).flatten = L.1
    rw [map_val_strip, flatten_strip_nil]
    exact List.append_nil _
  right_unit B := algHom_ext fun L => by
    change ((strip ⟨[], by simp⟩ (L.1.map (rdUnit B).f)).map Subtype.val).flatten = L.1
    rw [map_val_strip, flatten_strip_nil, List.map_map]
    exact flatten_map_strip_singleton L.2

theorem map_some_reduceOption {X : Type} {L : List (Option X)} (h : ∀ x ∈ L, x ≠ none) :
    L.reduceOption.map some = L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 (h x (by simp))
    rw [List.reduceOption_cons_of_some, List.map_cons, ih fun y hy => h y (by simp [hy])]

/-- `T̄ (U X)`, the words in `X ⨿ *` without `*`, is `List X`. -/
noncomputable def rdIsoApp (X : Type) : (rdObj (optionMonad.free.obj X)).A ≅ List X where
  hom := TypeCat.ofHom fun L => L.1.reduceOption
  inv := TypeCat.ofHom fun L => ⟨L.map some, fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact Option.some_ne_none y⟩
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun L => Subtype.ext (map_some_reduceOption L.2)
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun L => by
    change (L.map some).reduceOption = L
    simp [List.reduceOption]

theorem base_free (X : Type) : base (optionMonad.free.obj X) = none := rfl

theorem rd_naturality {X Y : Type} (f : X → Y) (l : List (Option X)) (hl : ∀ x ∈ l, x ≠ none) :
    (strip none (l.map (Option.map f))).reduceOption = l.reduceOption.map f := by
  rw [strip_of_forall, List.reduceOption_map]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  simpa using hl y hy

theorem rd_unit {X : Type} (x : X) : (strip none [some x]).reduceOption = [x] := by
  simp [strip, List.reduceOption]

theorem rd_mul {X : Type} {p : List (Option X) → Prop} (h0 : p [])
    (φ : Option (Subtype p) → Subtype p) (hφ : ∀ w, φ (some w) = w)
    (ψ : Subtype p → Subtype p) (hψ : ∀ w, ψ w = w) (l : List (Option (Subtype p)))
    (hl : ∀ x ∈ l, x ≠ none) :
    ((strip ⟨[], h0⟩ ((strip ⟨[], h0⟩ (l.map φ)).map ψ)).map Subtype.val).flatten.reduceOption =
      joinM (strip none (l.map (Option.map fun w => w.1.reduceOption))).reduceOption := by
  obtain ⟨ws, rfl⟩ : ∃ ws, l = ws.map some := ⟨l.reduceOption, (map_some_reduceOption hl).symm⟩
  have e1 : (ws.map some).map φ = ws := by
    simp [List.map_map, Function.comp_def, hφ]
  have e2 : ∀ L : List (Subtype p), L.map ψ = L := fun L => by
    rw [show ψ = id from funext hψ, List.map_id]
  rw [e1, e2, strip_of_forall fun _ hx => mem_strip hx, map_val_strip, flatten_strip_nil]
  simp only [List.map_map, Function.comp_def, Option.map_some]
  rw [strip_of_forall fun x hx => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact Option.some_ne_none _]
  simp [joinM, List.reduceOption, List.filterMap_flatten]

/-- The list monad is reduced along `U X = * ⨿ X`: `T = G T̄ F` with `T̄` the free monoid on a
pointed set with basepoint `1` (EKMM Remark 4.9's `T̄`, in sets). -/
noncomputable def listReduction : optionMonad.adj.Reduction listMonad where
  reduced := rdMonad
  iso := MonadIso.mk (NatIso.ofComponents rdIsoApp fun {X Y} f =>
      ConcreteCategory.hom_ext _ _ fun L => rd_naturality f L.1 L.2)
    (fun X => ConcreteCategory.hom_ext _ _ fun x => rd_unit x)
    (fun X => ConcreteCategory.hom_ext _ _ fun z => by
      refine Eq.trans ?_ (Eq.trans
        (rd_mul (p := fun L => ∀ x ∈ L, x ≠ base (optionMonad.free.obj X)) (by simp) ?φ
          ?hφ ?ψ ?hψ z.1 z.2) ?_)
      all_goals first | rfl | (intro; rfl))

end Reduced

end HT.Witnesses.AlgebraicTopology.Spectrum.LSpectrum.RingMonad

