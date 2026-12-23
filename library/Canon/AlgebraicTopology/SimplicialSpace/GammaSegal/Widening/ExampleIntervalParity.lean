import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs

open CategoryTheory Limits MonoidalCategory Opposite Simplicial CategoryTheory.FinPointed

noncomputable section

namespace GammaSegalIntervalParity

/-- Isomorphisms of simplicial sets are weak equivalences.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition-for-objects. -/
theorem weakEquivalences_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    SSet.weakEquivalences f := by
  intro Z _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · simpa only [IsIso.hom_inv_id_assoc] using
      (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · have H' : SSet.Homotopy (inv f ≫ f ≫ h) (inv f ≫ f ≫ h') :=
      { h := inv f ▷ Δ[1] ≫ H.h
        h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
        h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
        rel := by
          ext n ⟨⟨x, hx⟩, _⟩
          simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx }
    simpa only [IsIso.inv_hom_id_assoc] using (⟨H'⟩ : Nonempty _)

/-- The sum along fibres: `f : ⟨m⟩ → ⟨n⟩` sends `x ∈ 𝔽₂ᵐ` to `y ∈ 𝔽₂ⁿ`,
`y j = ∑_{f i = j} x i`; coordinates sent to the basepoint are dropped.
The Γ-set of the abelian group `𝔽₂` is a standard example; no printed page of it is cited.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
def pushSum {a b : FinPointed} (f : a ⟶ b) (x : Fin a → ZMod 2) : Fin b → ZMod 2 :=
  fun j => ∑ i, if f.hom.toFun (some i) = some j then x i else 0

/-- The Γ-set `⟨n⟩ ↦ 𝔽₂ⁿ`, maps acting by sums along fibres.
The Γ-set of the abelian group `𝔽₂` is a standard example; no printed page of it is cited.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
def parityGammaSet : FinPointed ⥤ Type where
  obj n := Fin n → ZMod 2
  map f := ↾(pushSum f)
  map_id a := by
    ext x j
    simp [pushSum, Finset.sum_ite_eq']
  map_comp {a b c} f g := by
    ext x k
    change pushSum (f ≫ g) x k = pushSum g (pushSum f x) k
    simp only [pushSum]
    have e : ∀ j : Fin b, (if g.hom.toFun (some j) = some k then
        ∑ i : Fin a, (if f.hom.toFun (some i) = some j then x i else 0) else 0) =
        ∑ i : Fin a, if g.hom.toFun (some j) = some k then
          (if f.hom.toFun (some i) = some j then x i else 0) else 0 := fun j => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ∑ j : Fin b, _
    rcases hf : f.hom.toFun (some i) with _ | j0
    · have hg : g.hom.toFun none = none := g.hom.map_point
      simp [InducedCategory.comp_hom, hf, hg]
    · rw [Finset.sum_eq_single j0]
      · simp [InducedCategory.comp_hom, hf]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

/-- The Γ-space `⟨n⟩ ↦ 𝔽₂ⁿ`, each `𝔽₂ⁿ` a discrete simplicial set.
The Γ-set of the abelian group `𝔽₂` is a standard example; no printed page of it is cited.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
def parityGammaSpace : GammaObject SSet.{0} := parityGammaSet ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The pointed map of a partial map sends `i` to its value.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition-for-objects. -/
theorem ofPartial_some {m n : ℕ} (f : Fin m → Option (Fin n)) (i : Fin m) :
    (ofPartial f).hom.toFun (some i) = f i := rfl

/-- Collapsing the last `ℓ` coordinates keeps the first `κ`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
theorem pushSum_collapseLeft (k l : ℕ) (x : Fin (k + l) → ZMod 2) (j : Fin k) :
    pushSum (collapseLeft k l) x j = x (Fin.castAdd l j) := by
  simp [pushSum, collapseLeft, ofPartial_some, Fin.sum_univ_add]

/-- Collapsing the first `κ` coordinates keeps the last `ℓ`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
theorem pushSum_collapseRight (k l : ℕ) (x : Fin (k + l) → ZMod 2) (j : Fin l) :
    pushSum (collapseRight k l) x j = x (Fin.natAdd k j) := by
  simp [pushSum, collapseRight, ofPartial_some, Fin.sum_univ_add]

/-- The inverse of the Segal map `𝔽₂^{κ+ℓ} → 𝔽₂^κ × 𝔽₂^ℓ`: concatenation of the two vectors.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
def glue (k l : ℕ) :
    parityGammaSpace.obj (of k) ⨯ parityGammaSpace.obj (of l) ⟶ parityGammaSpace.obj (of (k + l))
    where
  app n := ↾fun z => Fin.append
    ((prod.fst : _ ⟶ parityGammaSpace.obj (of k)).app n z)
    ((prod.snd : _ ⟶ parityGammaSpace.obj (of l)).app n z)
  naturality n m θ := by
    ext z
    have h1 := NatTrans.naturality_apply (prod.fst : _ ⟶ parityGammaSpace.obj (of k)) θ z
    have h2 := NatTrans.naturality_apply (prod.snd : _ ⟶ parityGammaSpace.obj (of l)) θ z
    exact congrArg₂ (fun (a : Fin k → ZMod 2) (b : Fin l → ZMod 2) => Fin.append a b) h1 h2

/-- Splitting a vector of length `κ+ℓ` and concatenating the parts gives it back.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
theorem append_pushSum_collapse (k l : ℕ) (x : Fin (k + l) → ZMod 2) :
    Fin.append (pushSum (collapseLeft k l) x) (pushSum (collapseRight k l) x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact pushSum_collapseLeft k l x j
  · rw [Fin.append_right]
    exact pushSum_collapseRight k l x j

/-- The special Γ-condition holds for `⟨n⟩ ↦ 𝔽₂ⁿ`: every `X⟨κ+ℓ⟩ → X⟨κ⟩ × X⟨ℓ⟩` is an
isomorphism (splitting a vector in two) and `X⟨0⟩ = 𝔽₂⁰` is a point.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
theorem isSpecial_parityGammaSpace : GammaObject.IsSpecial parityGammaSpace := by
  refine ⟨fun k l => ?_, ?_⟩
  · have : IsIso (prod.lift (parityGammaSpace.map (collapseLeft k l))
        (parityGammaSpace.map (collapseRight k l))) := by
      refine ⟨⟨glue k l, ?_, ?_⟩⟩
      · ext n x
        have e1 := congrArg (fun φ => φ.app n x) (prod.lift_fst
          (parityGammaSpace.map (collapseLeft k l)) (parityGammaSpace.map (collapseRight k l)))
        have e2 := congrArg (fun φ => φ.app n x) (prod.lift_snd
          (parityGammaSpace.map (collapseLeft k l)) (parityGammaSpace.map (collapseRight k l)))
        exact (congrArg₂ (fun (a : Fin k → ZMod 2) (b : Fin l → ZMod 2) => Fin.append a b)
          e1 e2).trans (append_pushSum_collapse k l x)
      · refine prod.hom_ext ?_ ?_
        · rw [Category.assoc, prod.lift_fst, Category.id_comp]
          ext n z
          exact funext fun j => (pushSum_collapseLeft k l _ j).trans (Fin.append_left _ _ j)
        · rw [Category.assoc, prod.lift_snd, Category.id_comp]
          ext n z
          exact funext fun j => (pushSum_collapseRight k l _ j).trans (Fin.append_right _ _ j)
    exact weakEquivalences_of_isIso _
  · have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (parityGammaSpace.obj (of 0))) := by
      refine ⟨⟨{ app := fun _ => ↾fun _ => Fin.elim0 }, ?_,
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
      ext n x
      exact funext fun i => Fin.elim0 i
    exact weakEquivalences_of_isIso _

/-- The Segal map at `⟨1+1⟩` separates the two coordinates of `(1, 0) ∈ 𝔽₂²`: its two
components are `1` and `0`, so `X⟨1⟩` has two distinct points and the product clause is met by a
non-constant map.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
theorem collapse_one_one_ne :
    (parityGammaSpace.map (collapseLeft 1 1)).app (op ⦋0⦌) (![1, 0] : Fin 2 → ZMod 2) ≠
      (parityGammaSpace.map (collapseRight 1 1)).app (op ⦋0⦌) (![1, 0] : Fin 2 → ZMod 2) := by
  intro h
  have h0 := congrFun h 0
  change pushSum (collapseLeft 1 1) ![1, 0] 0 = pushSum (collapseRight 1 1) ![1, 0] 0 at h0
  rw [pushSum_collapseLeft, pushSum_collapseRight] at h0
  exact absurd h0 (by decide)

/-- The multiplication `X⟨2⟩ → X⟨1⟩` of `⟨n⟩ ↦ 𝔽₂ⁿ` is addition: `(1, 1) ↦ 1 + 1 = 0`.
See more: Grady–Pavlov, Extended field theories are local, §2.1.2.
Catalogue: qt-def-segal-condition-for-objects. -/
theorem multiplication_one_one :
    (parityGammaSpace.multiplication 2).app (op ⦋0⦌) (![1, 1] : Fin 2 → ZMod 2) =
      (![0] : Fin 1 → ZMod 2) := by
  funext j
  change pushSum (fold 2) ![1, 1] j = ![0] j
  simp [pushSum, fold, ofPartial_some, Fin.sum_univ_two, Fin.fin_one_eq_zero j]
  decide

/-- A simplicial set whose simplices are all constant in the simplicial direction.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition. -/
abbrev constSSet (T : Type) : SSet.{0} := (Functor.const _).obj T

/-- A map into a discrete simplicial set is constant along simplicial operators.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition. -/
theorem app_map_const {Y : SSet.{0}} {T : Type} (φ : Y ⟶ constSSet T) {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) (y : Y.obj m) : φ.app n (Y.map θ y) = φ.app m y :=
  NatTrans.naturality_apply φ θ y

/-- A map `Δ[m] ⟶ constSSet T` is constant, with value `yonedaEquiv φ`.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition. -/
theorem app_stdSimplex_const {m : ℕ} {T : Type} (φ : Δ[m] ⟶ constSSet T)
    {k : SimplexCategoryᵒᵖ} (y : Δ[m].obj k) : φ.app k y = SSet.yonedaEquiv φ := by
  have hy : y = Δ[m].map (SSet.stdSimplex.objEquiv y).op (SSet.yonedaEquiv (𝟙 Δ[m])) := by
    rw [SSet.stdSimplex.map_objEquiv_op_apply, Equiv.symm_apply_apply]; rfl
  rw [hy, app_map_const, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- Discrete simplicial sets are Kan complexes (every horn has constant faces).

See more: none; no printed notion.
Catalogue: qt-def-segal-condition. -/
theorem kanComplex_const (T : Type) : SSet.KanComplex (constSSet T) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨j, hj⟩ := exists_ne i
  have key : ∀ k (hk : k ≠ i), SSet.yonedaEquiv (f k hk) = SSet.yonedaEquiv (f j hj) := by
    intro k hk
    cases n with
    | zero => obtain rfl : k = j := by omega
              rfl
    | succ n =>
      have hδ : ∀ (a : Fin (n + 2)) (g : Δ[n + 1] ⟶ constSSet T),
          SSet.yonedaEquiv (SSet.stdSimplex.δ a ≫ g) = SSet.yonedaEquiv g := fun a g => by
        rw [SSet.yonedaEquiv_comp, app_stdSimplex_const]
      rcases lt_trichotomy k j with h | rfl | h
      · rw [← hδ (j.pred (Fin.ne_zero_of_lt h)) (f k hk),
          ← hδ (k.castPred (Fin.ne_last_of_lt h)) (f j hj), hf k j hk hj h]
      · rfl
      · rw [← hδ (j.castPred (Fin.ne_last_of_lt h)) (f k hk),
          ← hδ (k.pred (Fin.ne_zero_of_lt h)) (f j hj), hf j k hj hk h]
  refine ⟨SSet.yonedaEquiv.symm (show T from SSet.yonedaEquiv (f j hj)), fun k hk => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, app_stdSimplex_const, Equiv.apply_symm_apply, key k hk]

/-- The only endomorphism of `⦋0⦌` is the identity.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition. -/
theorem hom_zero_zero (θ : ⦋0⦌ ⟶ ⦋0⦌) : θ = 𝟙 _ :=
  have : Mono θ := (SimplexCategory.mono_iff_injective (f := θ)).2 fun _ _ _ =>
    Subsingleton.elim (α := Fin 1) _ _
  SimplexCategory.eq_id_of_mono θ

/-- Homotopic maps into a discrete simplicial set are equal.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition. -/
theorem eq_of_homotopy_const {A : SSet.{0}} {T : Type} {f g : A ⟶ constSSet T}
    (H : SSet.Homotopy f g) : f = g := by
  have h0 : ∀ a : A _⦋0⦌, f.app _ a = g.app _ a := by
    intro a
    let z : (A ⊗ Δ[1] : SSet.{0}) _⦋1⦌ :=
      (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, SSet.yonedaEquiv (𝟙 Δ[1]))
    have e0 : SSet.ι₀.app _ a = (A ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.δ 1).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, hom_zero_zero (_ ≫ _), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have e1 : SSet.ι₁.app _ a = (A ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.δ 0).op z := by
      refine Prod.ext ?_ ?_
      · change a = A.map _ (A.map _ a)
        rw [← Functor.map_comp_apply, ← op_comp, hom_zero_zero (_ ≫ _), op_id,
          Functor.map_id_apply]
      · ext j; fin_cases j; rfl
    have hf := congrArg (fun φ : A ⟶ constSSet T => φ.app (op ⦋0⦌) a) H.h₀
    have hg := congrArg (fun φ : A ⟶ constSSet T => φ.app (op ⦋0⦌) a) H.h₁
    refine hf.symm.trans (Eq.trans ?_ hg)
    change H.h.app _ (SSet.ι₀.app _ a) = H.h.app _ (SSet.ι₁.app _ a)
    rw [e0, e1, app_map_const, app_map_const]
  ext n a
  exact (app_map_const f (SimplexCategory.const ⦋0⦌ n.unop 0).op a).symm.trans
    ((h0 _).trans (app_map_const g _ a))

/-- A weak equivalence is cancellable against maps into a discrete simplicial set.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition. -/
theorem weakEquivalences_cancel_const {A B : SSet.{0}} {f : A ⟶ B} (hf : SSet.weakEquivalences f)
    {T : Type} {h h' : B ⟶ constSSet T} (e : f ≫ h = f ≫ h') : h = h' := by
  obtain ⟨H⟩ := (hf _ (kanComplex_const T)).2 h h'
    (e ▸ (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy (f ≫ h) (f ≫ h))))
  exact eq_of_homotopy_const H

/-- Maps into a discrete simplicial set extend along a weak equivalence.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition. -/
theorem weakEquivalences_extend_const {A B : SSet.{0}} {f : A ⟶ B} (hf : SSet.weakEquivalences f)
    {T : Type} (g : A ⟶ constSSet T) : ∃ h : B ⟶ constSSet T, f ≫ h = g := by
  obtain ⟨h, ⟨H⟩⟩ := (hf _ (kanComplex_const T)).1 g
  exact ⟨h, eq_of_homotopy_const H⟩

/-- Levelwise discrete Δ-spaces are injectively fibrant: a map from `A` extends along a levelwise
monic weak equivalence `A → B` degree by degree (maps into a discrete simplicial set see only
`π₀`), and the extensions are natural because they are unique.
See more: none printed; serves Definition 2.2.12.
Catalogue: qt-def-segal-condition. -/
theorem injectiveFibrations_discrete (K : SSet.{0}) :
    SimplicialPresheaf.injectiveFibrations _
      (terminal.from (SimplicialPresheaf.discrete.obj K)) := by
  intro A B i hi
  refine ⟨fun {f g} sq => ?_⟩
  have ex : ∀ n, ∃ hn : B.obj n ⟶ (SimplicialPresheaf.discrete.obj K).obj n,
      i.app n ≫ hn = f.app n := fun n =>
    weakEquivalences_extend_const (T := K.obj n) (hi.2 n) (f.app n)
  choose h hh using ex
  let l : B ⟶ SimplicialPresheaf.discrete.obj K :=
    { app := h
      naturality := by
        intro n m θ
        have e : i.app n ≫ B.map θ ≫ h m = i.app n ≫ h n ≫
            (SimplicialPresheaf.discrete.obj K).map θ := by
          rw [← Category.assoc, ← i.naturality, Category.assoc, hh m, f.naturality,
            ← Category.assoc, hh n]
        exact weakEquivalences_cancel_const (T := K.obj m) (hi.2 n) e }
  exact ⟨⟨{ l := l, fac_left := NatTrans.ext (funext hh), fac_right := terminal.hom_ext _ _ }⟩⟩

/-- The interval Δ-space: `[n] ↦ Δ[1]_n`, the `n`-simplices of the 1-simplex (monotone maps
`[n] → [1]`), each a discrete simplicial set: the nerve of the poset `{0 < 1}`, levelwise
discrete.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.12.
Catalogue: qt-def-segal-condition. -/
abbrev intervalDeltaSpace : SimplexCategoryᵒᵖ ⥤ SSet.{0} := SimplicialPresheaf.discrete.obj Δ[1]

/-- A simplex of `Δ[1]` glued from `x ∈ Δ[1]_a` and `y ∈ Δ[1]_b`: `x` on `0, …, a`, then
`max (x a) (y (i - a))`; when `x a = y 0` this is the simplex with spine `x` then `y`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def glueSimplex (a b : ℕ) (x : (Δ[1] : SSet.{0}) _⦋a⦌) (y : (Δ[1] : SSet.{0}) _⦋b⦌) :
    (Δ[1] : SSet.{0}) _⦋a + b⦌ :=
  SSet.stdSimplex.objMk
    { toFun := fun (i : Fin (a + b + 1)) => if hi : i.1 ≤ a then x ⟨i.1, by omega⟩
        else max (x (Fin.last a)) (y ⟨i.1 - a, by omega⟩)
      monotone' := fun i i' hii' => by
        have hv : i.1 ≤ i'.1 := hii'
        by_cases hi : i.1 ≤ a <;> by_cases hi' : i'.1 ≤ a
        · simp only [hi, hi', dif_pos]
          exact SSet.stdSimplex.monotone_apply x (Fin.mk_le_mk.2 hv)
        · simp only [hi, hi', dif_pos, dif_neg, not_false_eq_true]
          exact (SSet.stdSimplex.monotone_apply x (Fin.mk_le_mk.2 hi)).trans (le_max_left _ _)
        · omega
        · simp only [hi, hi', dif_neg, not_false_eq_true]
          exact max_le_max le_rfl
            (SSet.stdSimplex.monotone_apply y (Fin.mk_le_mk.2 (by omega))) }

/-- The values of a glued simplex.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem glueSimplex_apply (a b : ℕ) (x : (Δ[1] : SSet.{0}) _⦋a⦌) (y : (Δ[1] : SSet.{0}) _⦋b⦌)
    (i : Fin (a + b + 1)) : glueSimplex a b x y i = if hi : i.1 ≤ a then x ⟨i.1, by omega⟩
      else max (x (Fin.last a)) (y ⟨i.1 - a, by omega⟩) := rfl

/-- Restricting a simplex of `Δ[1]` along `θ` precomposes its values with `θ`.

See more: none; no printed notion.
Catalogue: qt-def-segal-condition. -/
theorem stdSimplex_map_apply {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (Δ[1] : SSet.{0}) _⦋n⦌)
    (i : Fin (m + 1)) : (Δ[1] : SSet.{0}).map θ.op x i = x (θ.toOrderHom i) := rfl

/-- The first `a` steps of a glued simplex are `x`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem restrict_left_glue (a b : ℕ) (x : (Δ[1] : SSet.{0}) _⦋a⦌) (y : (Δ[1] : SSet.{0}) _⦋b⦌) :
    (Δ[1] : SSet.{0}).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op
      (glueSimplex a b x y) = x := by
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  rw [stdSimplex_map_apply, glueSimplex_apply, dif_pos (by
    change i.1 + 0 ≤ a
    omega)]
  congr 1

/-- The last `b` steps of a glued simplex are `y`, when `x` ends where `y` starts.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem restrict_right_glue (a b : ℕ) (x : (Δ[1] : SSet.{0}) _⦋a⦌) (y : (Δ[1] : SSet.{0}) _⦋b⦌)
    (hxy : x (Fin.last a) = y 0) :
    (Δ[1] : SSet.{0}).map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op
      (glueSimplex a b x y) = y := by
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  rw [stdSimplex_map_apply, glueSimplex_apply]
  have hv : ((SimplexCategory.subinterval (n := a + b) a b le_rfl).toOrderHom i).1 = i.1 + a :=
    rfl
  split_ifs with h
  · have hi : i = 0 := Fin.ext (by
      rw [hv] at h
      show i.1 = 0
      omega)
    subst hi
    rw [← hxy]
    congr 1
    ext
    change ((SimplexCategory.subinterval (n := a + b) a b le_rfl).toOrderHom 0).1 = a
    rw [hv]
    simp
  · have e : y ⟨((SimplexCategory.subinterval (n := a + b) a b le_rfl).toOrderHom i).1 - a,
        by omega⟩ = y i := by
      congr 1
      ext
      change ((SimplexCategory.subinterval (n := a + b) a b le_rfl).toOrderHom i).1 - a = i.1
      omega
    rw [e, hxy]
    exact max_eq_right (SSet.stdSimplex.monotone_apply y (Fin.zero_le i))

/-- Gluing the two restrictions of a simplex of `Δ[1]` gives it back.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem glue_restrict (a b : ℕ) (z : (Δ[1] : SSet.{0}) _⦋a + b⦌) :
    glueSimplex a b
      ((Δ[1] : SSet.{0}).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op z)
      ((Δ[1] : SSet.{0}).map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op z) = z := by
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  rw [glueSimplex_apply]
  split_ifs with h
  · rw [stdSimplex_map_apply]
    congr 1
  · rw [stdSimplex_map_apply, stdSimplex_map_apply]
    have e : z ((SimplexCategory.subinterval (n := a + b) a b le_rfl).toOrderHom
        (⟨i.1 - a, by omega⟩ : Fin (b + 1))) = z i := by
      congr 1
      ext
      change i.1 - a + a = i.1
      omega
    rw [e]
    refine max_eq_right (SSet.stdSimplex.monotone_apply z ?_)
    change (Fin.last a).1 + 0 ≤ i.1
    simp only [Fin.val_last]
    omega

/-- The target of the Segal map of the interval Δ-space: `X_a ×_{X_0} X_b`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
abbrev segalBase (a b : ℕ) : SSet.{0} :=
  pullback (intervalDeltaSpace.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
    (intervalDeltaSpace.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op)

/-- A point of `X_a ×_{X_0} X_b`: the last vertex of the first simplex is the first of the second.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem segalBase_compat (a b : ℕ) {n : SimplexCategoryᵒᵖ} (p : (segalBase a b).obj n) :
    (show (Δ[1] : SSet.{0}) _⦋a⦌ from
        (pullback.fst _ _ : segalBase a b ⟶ intervalDeltaSpace.obj (op ⦋a⦌)).app n p)
      (Fin.last a) =
    (show (Δ[1] : SSet.{0}) _⦋b⦌ from
        (pullback.snd _ _ : segalBase a b ⟶ intervalDeltaSpace.obj (op ⦋b⦌)).app n p) 0 :=
  congrArg (fun s : (Δ[1] : SSet.{0}) _⦋0⦌ => s 0)
    (congrArg (fun φ => φ.app n p) (pullback.condition (f :=
      intervalDeltaSpace.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op) (g :=
      intervalDeltaSpace.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op)))

/-- The inverse of the Segal map of the interval Δ-space: glue two simplices at their common
vertex.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
def glueMap (a b : ℕ) : segalBase a b ⟶ intervalDeltaSpace.obj (op ⦋a + b⦌) where
  app n := ↾fun p => glueSimplex a b
    ((pullback.fst _ _ : segalBase a b ⟶ intervalDeltaSpace.obj (op ⦋a⦌)).app n p)
    ((pullback.snd _ _ : segalBase a b ⟶ intervalDeltaSpace.obj (op ⦋b⦌)).app n p)
  naturality n m θ := by
    ext p
    have h1 := NatTrans.naturality_apply
      (pullback.fst _ _ : segalBase a b ⟶ intervalDeltaSpace.obj (op ⦋a⦌)) θ p
    have h2 := NatTrans.naturality_apply
      (pullback.snd _ _ : segalBase a b ⟶ intervalDeltaSpace.obj (op ⦋b⦌)) θ p
    exact congrArg₂ (fun (x : (Δ[1] : SSet.{0}) _⦋a⦌) (y : (Δ[1] : SSet.{0}) _⦋b⦌) =>
      glueSimplex a b x y) h1 h2

/-- The first component of the Segal map restricts to the first `a` steps.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem deltaSegalMap_fst (a b : ℕ) :
    SimplicialPresheaf.deltaSegalMap intervalDeltaSpace a b ≫ pullback.fst _ _ =
      intervalDeltaSpace.map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op :=
  pullback.lift_fst _ _ _

/-- The second component of the Segal map restricts to the last `b` steps.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem deltaSegalMap_snd (a b : ℕ) :
    SimplicialPresheaf.deltaSegalMap intervalDeltaSpace a b ≫ pullback.snd _ _ =
      intervalDeltaSpace.map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op :=
  pullback.lift_snd _ _ _

/-- Every Segal map `X_{a+b} → X_a ×_{X_0} X_b` of the interval Δ-space is an isomorphism:
a simplex of the nerve of `{0 < 1}` is the same as two simplices meeting at a vertex.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem isIso_deltaSegalMap (a b : ℕ) :
    IsIso (SimplicialPresheaf.deltaSegalMap intervalDeltaSpace a b) := by
  refine ⟨⟨glueMap a b, ?_, ?_⟩⟩
  · ext n z
    have f1 := congrArg (fun φ => φ.app n z) (deltaSegalMap_fst a b)
    have f2 := congrArg (fun φ => φ.app n z) (deltaSegalMap_snd a b)
    exact (congrArg₂ (fun (x : (Δ[1] : SSet.{0}) _⦋a⦌) (y : (Δ[1] : SSet.{0}) _⦋b⦌) =>
      glueSimplex a b x y) f1 f2).trans (glue_restrict a b z)
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, deltaSegalMap_fst, Category.id_comp]
      ext n p
      exact restrict_left_glue a b _ _
    · rw [Category.assoc, deltaSegalMap_snd, Category.id_comp]
      ext n p
      exact restrict_right_glue a b _ _ (segalBase_compat a b p)

/-- The interval Δ-space `[n] ↦ Δ[1]_n` satisfies Segal's special Δ-condition: it is its own
injectively fibrant replacement, and its Segal maps are isomorphisms.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem isSegalSpecial_intervalDeltaSpace :
    SimplicialPresheaf.IsSegalSpecial intervalDeltaSpace :=
  ⟨intervalDeltaSpace, 𝟙 _, fun j => weakEquivalences_of_isIso (𝟙 (intervalDeltaSpace.obj j)),
    injectiveFibrations_discrete Δ[1], fun a b => by
      have := isIso_deltaSegalMap a b
      exact weakEquivalences_of_isIso _⟩

/-- The Segal map at `(1, 1)` sends the 2-simplex `0 ≤ 0 ≤ 1` of `Δ[1]` to the pair of edges
`(0 ≤ 0, 0 ≤ 1)`: the constant edge and the non-degenerate edge.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem deltaSegalMap_one_one :
    (pullback.fst _ _ : segalBase 1 1 ⟶ _).app (op ⦋0⦌)
        ((SimplicialPresheaf.deltaSegalMap intervalDeltaSpace 1 1).app (op ⦋0⦌)
          (SSet.stdSimplex.triangle (n := 1) 0 0 1 le_rfl (by decide))) =
        SSet.stdSimplex.edge 1 0 0 le_rfl ∧
    (pullback.snd _ _ : segalBase 1 1 ⟶ _).app (op ⦋0⦌)
        ((SimplicialPresheaf.deltaSegalMap intervalDeltaSpace 1 1).app (op ⦋0⦌)
          (SSet.stdSimplex.triangle (n := 1) 0 0 1 le_rfl (by decide))) =
        SSet.stdSimplex.edge 1 0 1 (by decide) := by
  have f1 := congrArg (fun φ => φ.app (op ⦋0⦌)
    (SSet.stdSimplex.triangle (n := 1) 0 0 1 le_rfl (by decide))) (deltaSegalMap_fst 1 1)
  have f2 := congrArg (fun φ => φ.app (op ⦋0⦌)
    (SSet.stdSimplex.triangle (n := 1) 0 0 1 le_rfl (by decide))) (deltaSegalMap_snd 1 1)
  refine ⟨f1.trans ?_, f2.trans ?_⟩
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl

/-- The two edges met by the Segal map at `(1, 1)` differ.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(i).
Catalogue: qt-def-segal-condition. -/
theorem edge_zero_zero_ne :
    SSet.stdSimplex.edge 1 0 0 le_rfl ≠ (SSet.stdSimplex.edge 1 0 1 (by decide) :
      (Δ[1] : SSet.{0}) _⦋1⦌) := by
  intro h
  have := congrArg (fun s : (Δ[1] : SSet.{0}) _⦋1⦌ => s 1) h
  exact absurd this (by decide)

/-- The representable Γ-space `Y_⟨1⟩`, `⟨n⟩ ↦ Hom(⟨1⟩, ⟨n⟩) ≅ ⟨n⟩`, levelwise discrete.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11.
Catalogue: qt-def-segal-condition-for-objects. -/
abbrev representableOne : GammaObject SSet.{0} := GammaObject.representable.obj (op (of 1))

/-- The value at `⟨0⟩` of `Y_⟨1⟩` is a point: `X⟨0⟩ → ∗` is a weak equivalence.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
theorem representableOne_zero :
    SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from (representableOne.obj (of 0))) := by
  have hu : ∀ g g' : of 1 ⟶ of 0, g = g' := fun g g' =>
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
      rcases g.hom.toFun o with _ | ⟨⟨_, ⟨⟩⟩⟩
      rcases g'.hom.toFun o with _ | ⟨⟨_, ⟨⟩⟩⟩
      rfl))
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (representableOne.obj (of 0))) := by
    refine ⟨⟨{ app := fun _ => ↾fun _ => (ofPartial fun _ => none : of 1 ⟶ of 0) }, ?_,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    ext n x
    exact hu _ _
  exact weakEquivalences_of_isIso _

/-- `Y_⟨1⟩` is not special: `Y⟨2⟩ → Y⟨1⟩ × Y⟨1⟩` misses the pair `(id, id)`, since a point of
`⟨2⟩` is kept by at most one of the two collapses; so on `π₀` it is `3 → 4`, not a bijection.
Only the product clause fails (`representableOne_zero`).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iii).
Catalogue: qt-def-segal-condition-for-objects. -/
theorem not_isSpecial_representableOne : ¬ GammaObject.IsSpecial representableOne := by
  rintro ⟨hprod, -⟩
  let F : (of 1 ⟶ of 1) → (of 1 ⟶ of 1) → Prop := fun u v =>
    u.hom.toFun (some 0) ≠ none ∧ v.hom.toFun (some 0) ≠ none
  let bad : representableOne.obj (of 1) ⨯ representableOne.obj (of 1) ⟶ constSSet Prop :=
    { app n := ↾fun z => F
        ((prod.fst : _ ⟶ representableOne.obj (of 1)).app n z : of 1 ⟶ of 1)
        ((prod.snd : _ ⟶ representableOne.obj (of 1)).app n z : of 1 ⟶ of 1)
      naturality n m θ := by
        ext z
        have h1 := NatTrans.naturality_apply (prod.fst : _ ⟶ representableOne.obj (of 1)) θ z
        have h2 := NatTrans.naturality_apply (prod.snd : _ ⟶ representableOne.obj (of 1)) θ z
        exact congrArg₂ F h1 h2 }
  let never : representableOne.obj (of 1) ⨯ representableOne.obj (of 1) ⟶ constSSet Prop :=
    { app n := ↾fun _ => False }
  have key : bad = never := by
    refine weakEquivalences_cancel_const (hprod 1 1) ?_
    ext n g
    have e1 := congrArg (fun φ => φ.app n g) (prod.lift_fst
      (representableOne.map (collapseLeft 1 1)) (representableOne.map (collapseRight 1 1)))
    have e2 := congrArg (fun φ => φ.app n g) (prod.lift_snd
      (representableOne.map (collapseLeft 1 1)) (representableOne.map (collapseRight 1 1)))
    have H : ¬ F ((g : of 1 ⟶ of 2) ≫ collapseLeft 1 1)
        ((g : of 1 ⟶ of 2) ≫ collapseRight 1 1) := by
      rintro ⟨h1, h2⟩
      change (collapseLeft 1 1).hom.toFun ((g : of 1 ⟶ of 2).hom.toFun (some 0)) ≠ none at h1
      change (collapseRight 1 1).hom.toFun ((g : of 1 ⟶ of 2).hom.toFun (some 0)) ≠ none at h2
      rcases hg : (g : of 1 ⟶ of 2).hom.toFun (some 0) with _ | j
      · rw [hg] at h1
        exact h1 rfl
      · rw [hg] at h1 h2
        fin_cases j
        · exact h2 rfl
        · exact h1 rfl
    apply eq_false
    intro h
    exact H ((congrArg₂ F e1 e2).mp h)
  let u : (representableOne.obj (of 1)) _⦋0⦌ := (𝟙 (of 1) : of 1 ⟶ of 1)
  let z := SSet.yonedaEquiv (prod.lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm u))
  have hz1 : (prod.fst : _ ⟶ representableOne.obj (of 1)).app _ z = u := by
    rw [← SSet.yonedaEquiv_comp, prod.lift_fst, Equiv.apply_symm_apply]
  have hz2 : (prod.snd : _ ⟶ representableOne.obj (of 1)).app _ z = u := by
    rw [← SSet.yonedaEquiv_comp, prod.lift_snd, Equiv.apply_symm_apply]
  have hk := congrArg (fun φ => φ.app (op ⦋0⦌) z) key
  exact hk.mp ((congrArg₂ F hz1 hz2).mpr ⟨Option.some_ne_none _, Option.some_ne_none _⟩)

end GammaSegalIntervalParity
