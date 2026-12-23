import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.BasedTensor

open CategoryTheory PointedTop

noncomputable section

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace WSpace

/-- The evaluation `P × (Y ∧ B) → Y' ∧ B`, `(n, y ∧ b) ↦ e(n, y) ∧ b`, of a jointly based
family `e : P → Y → Y'` is not continuous (product topology on `P × (Y ∧ B)`, quotient topology
on the smash products, as in Canon's `SmashProduct`) when: `g : Y' → ℝ` is continuous with
`g(y₀') = 0`; `h : B → ℝ` is continuous with `h(b₀) = 0` and takes positive values in every
neighbourhood of `b₀` (so `b₀` is not isolated); and at some `p`, every neighbourhood `N` of `p`
has a `y` with `n ↦ g(e(n, y))` unbounded above on `N` (for `e` continuous in `n` this forces
`P` not locally compact at `p`).
`B` may be compact: compactness does not rescue the evaluation. The open set that fails is the
image of `{(y', b) | g(y') h(b) < 1}`. This is how `smashBased X B` (levels `X(A) ∧ B`) can fail
to be a W-space in `Top` for `B` not of the form `K₊`: MMSS work in compactly generated
spaces, where the product is k-ified. Joint continuity of `e` is not needed for the failure.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, where the smash product `X ∧ B` of a W-space with a based space is defined levelwise; the
failure in `Top` is not printed there).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem not_continuous_smash_eval {P Y Y' B : Type} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace B] {y₀ : Y} {y₀' : Y'} {b₀ : B} (e : P → Y → Y')
    (he0 : ∀ p, e p y₀ = y₀') (g : Y' → ℝ) (hg : Continuous g) (hg0 : g y₀' = 0)
    (h : B → ℝ) (hh : Continuous h) (hh0 : h b₀ = 0) (hb : ∀ O ∈ nhds b₀, ∃ b ∈ O, 0 < h b)
    (p : P) (hunb : ∀ N ∈ nhds p, ∃ y, ∀ c : ℝ, ∃ n ∈ N, c ≤ g (e n y)) :
    ¬ Continuous fun q : P × SmashProduct y₀ b₀ =>
      (SmashProduct.map (e q.1) id (he0 q.1) rfl q.2 : SmashProduct y₀' b₀) := by
  intro hF
  set V : Set (Y' × B) := {z | g z.1 * h z.2 < 1} with hVdef
  have hV : IsOpen V :=
    isOpen_lt ((hg.comp continuous_fst).mul (hh.comp continuous_snd)) continuous_const
  have hwedge : ∀ z : Y' × B, (z.1 = y₀' ∨ z.2 = b₀) → z ∈ V := by
    rintro ⟨a, b⟩ (h1 | h1)
    · show g a * h b < 1
      rw [show a = y₀' from h1, hg0, zero_mul]; exact zero_lt_one
    · show g a * h b < 1
      rw [show b = b₀ from h1, hh0, mul_zero]; exact zero_lt_one
  set L : SmashProduct y₀' b₀ → Prop := Quot.lift (fun z => z ∈ V)
    (fun a c hac => propext ⟨fun _ => hwedge c hac.2, fun _ => hwedge a hac.1⟩) with hL
  set U : Set (SmashProduct y₀' b₀) := Quot.mk _ '' V with hUdef
  have hpre : ∀ z : Y' × B, (Quot.mk _ z : SmashProduct y₀' b₀) ∈ U → z ∈ V := by
    rintro z ⟨z', hz', e'⟩
    have := congrArg L e'
    exact cast this hz'
  have hU : IsOpen U := by
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    convert hV using 1
    exact Set.ext fun z => ⟨hpre z, fun hz => ⟨z, hz, rfl⟩⟩
  have hO := hU.preimage hF
  have hbase : (p, (Quot.mk _ (y₀, b₀) : SmashProduct y₀ b₀)) ∈
      (fun q : P × SmashProduct y₀ b₀ =>
        (SmashProduct.map (e q.1) id (he0 q.1) rfl q.2 : SmashProduct y₀' b₀)) ⁻¹' U :=
    ⟨(e p y₀, b₀), hwedge _ (Or.inr rfl), rfl⟩
  obtain ⟨N, W, hN, hW, hpN, hbW, hsub⟩ := isOpen_prod_iff.1 hO p _ hbase
  obtain ⟨y, hy⟩ := hunb N (hN.mem_nhds hpN)
  have hWy : IsOpen {b : B | (Quot.mk _ (y, b) : SmashProduct y₀ b₀) ∈ W} :=
    hW.preimage (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))
  have hb₀ : b₀ ∈ {b : B | (Quot.mk _ (y, b) : SmashProduct y₀ b₀) ∈ W} := by
    have hq : (Quot.mk _ (y, b₀) : SmashProduct y₀ b₀) = Quot.mk _ (y₀, b₀) :=
      Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩
    exact Eq.mpr (congrArg (fun w => w ∈ W) hq) hbW
  obtain ⟨b, hbW', hbpos⟩ := hb _ (hWy.mem_nhds hb₀)
  obtain ⟨n, hnN, hn⟩ := hy (1 / h b)
  have hin := hsub (Set.mk_mem_prod hnN hbW')
  have hV' : (e n y, b) ∈ V := hpre _ hin
  have h1 : 1 ≤ g (e n y) * h b := (div_le_iff₀ hbpos).1 hn
  exact absurd hV' (not_lt.2 h1)

/-- The obstruction at the W-space level: the evaluation
`W(A, A') × (X(A) ∧ B) → X(A') ∧ B`, `(n, x ∧ b) ↦ X(n)(x) ∧ b`, of the levels `smashBased X B`
is not continuous when a continuous `g : X(A') → ℝ` with `g(∗) = 0` is unbounded above along
`n ↦ X(n)(x)` on every neighbourhood of some `p ∈ W(A, A')` (for a suitable `x` depending on the
neighbourhood), and `B` has a continuous `h : B → ℝ`, `h(∗) = 0`, positive in every
neighbourhood of `∗`. Then `smashBased X B` is not the underlying functor of a W-space (the
field `continuous_map` fails); `B` may be compact Hausdorff.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, where `X ∧ B` is defined levelwise as a W-space; the failure in `Top` is not printed
there).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem not_continuous_smashBased_eval (X : WT) (B : PointedTop.{0}) {A A' : FiniteCW.{0}}
    (g : X.obj A' → ℝ) (hg : Continuous g) (hg0 : g (X.obj A').base = 0)
    (h : B → ℝ) (hh : Continuous h) (hh0 : h B.base = 0)
    (hb : ∀ O ∈ nhds B.base, ∃ b ∈ O, 0 < h b) (p : A.obj ⟶ A'.obj)
    (hunb : ∀ N ∈ nhds p, ∃ x : X.obj A, ∀ c : ℝ, ∃ n ∈ N,
      c ≤ g ((X.map (ObjectProperty.homMk n : A ⟶ A')).1 x)) :
    ¬ Continuous fun q : (A.obj ⟶ A'.obj) × (smashBased X B).obj A =>
      ((smashBased X B).map (ObjectProperty.homMk q.1 : A ⟶ A')).1 q.2 := by
  have key := not_continuous_smash_eval (y₀ := (X.obj A).base) (b₀ := B.base)
    (fun (n : A.obj ⟶ A'.obj) (x : X.obj A) => (X.map (ObjectProperty.homMk n : A ⟶ A')).1 x)
    (fun n => (X.map (ObjectProperty.homMk n : A ⟶ A')).2) g hg hg0 h hh hh0 hb p hunb
  intro hc
  refine key (hc.congr fun q => ?_)
  obtain ⟨n, w⟩ := q
  induction w using Quot.ind
  rfl

/-- The tensor `X ∧ B` in its based-space variable: `B ↦ smashBased X B` (levels `X(A) ∧ B`),
a based map `h : B → B'` going to `x ∧ b ↦ x ∧ h(b)` at every level; a functor from based spaces
to functors `W → T` (underlying functors only: the levels are not W-spaces in `Top` in
general, see `not_continuous_smash_eval`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, where the smash product `X ∧ B` of a W-space with a based space is defined levelwise).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashBasedFunctor (X : WT) : PointedTop.{0} ⥤ (FiniteCW.{0} ⥤ PointedTop.{0}) where
  obj B := smashBased X B
  map h :=
    { app := fun A => PointedTop.smashMap (𝟙 (X.obj A)) h
      naturality := fun _ _ _ => Subtype.ext (ContinuousMap.ext (Quot.ind fun _ => rfl)) }
  map_id _ := NatTrans.ext (funext fun _ => Subtype.ext (ContinuousMap.ext (Quot.ind fun _ => rfl)))
  map_comp _ _ :=
    NatTrans.ext (funext fun _ => Subtype.ext (ContinuousMap.ext (Quot.ind fun _ => rfl)))

/-- A natural family of pairings `X ∧ B → Y`: for each `C` in `W` a based, jointly continuous
`X(C) × B → Y(C)` killing `X(C) ∨ B`, natural in `C`: `Y(g)(φ_C(x, b)) = φ_{C'}(X(g)(x), b)`.
It is the uncurried form of a based map `B → DT(X, Y)`, with continuity read jointly on
`X(C) × B` (in `Top` this implies continuity into the compact-open topology of
`T(X(C), Y(C))`, and is equivalent to it when `X(C)` is locally compact).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, display (1.2)
(printed p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
structure NaturalPairing (X : WT) (B : PointedTop.{0}) (Y : WT) where
  /-- The pairing `X(C) ∧ B → Y(C)` at each level `C`. -/
  pair : ∀ C : FiniteCW.{0}, Pairing (X.obj C) B (Y.obj C)
  /-- Naturality in the level: `Y(g)(φ_C(x, b)) = φ_{C'}(X(g)(x), b)`. -/
  natural : ∀ {C C' : FiniteCW.{0}} (g : C ⟶ C') (x : X.obj C) (b : B),
    (Y.map g).1 ((pair C).toFun x b) = (pair C').toFun ((X.map g).1 x) b

/-- The bijection (1.2) `DT(X ∧ B, Y) ≅ T(B, DT(X, Y))` on underlying functors: a map
`X ∧ B → Y` of the functors `C ↦ X(C) ∧ B` and `Y` is the same as a natural family of pairings
`X(C) ∧ B → Y(C)`, `φ_C(x, b) = η_C(x ∧ b)`. The right side `T(B, DT(X, Y))` is read uncurried
(`NaturalPairing`): `DT(X, Y)` over `WT` has no topology here (`KWSpace.DT` topologises it over
k-spaces).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, display (1.2)
(printed p. 7, pdf p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashBasedHomEquiv (X : WT) (B : PointedTop.{0}) (Y : WT) :
    (smashBased X B ⟶ Y.toFunctor) ≃ NaturalPairing X B Y where
  toFun η :=
    { pair := fun C =>
        { toFun := fun x b => (η.app C).1 (SmashProduct.mk _ _ x b)
          continuous_toFun := (η.app C).1.continuous.comp continuous_quot_mk
          base_left := fun b =>
            (congrArg (η.app C).1 (Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)).trans (η.app C).2
          base_right := fun x =>
            (congrArg (η.app C).1 (Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩)).trans (η.app C).2 }
      natural := fun g x b =>
        (congrArg (fun f => f.1 (SmashProduct.mk _ _ x b)) (η.naturality g)).symm }
  invFun P :=
    { app := fun C =>
        ⟨⟨Quot.lift (fun z => (P.pair C).toFun z.1 z.2) (fun z z' ⟨hz, hz'⟩ => by
            have k : ∀ r : X.obj C × B, r.1 = (X.obj C).base ∨ r.2 = B.base →
                (P.pair C).toFun r.1 r.2 = (Y.obj C).base :=
              fun r hr => hr.elim (fun e => e ▸ (P.pair C).base_left r.2)
                (fun e => e ▸ (P.pair C).base_right r.1)
            exact (k z hz).trans (k z' hz').symm),
          continuous_quot_lift _ (P.pair C).continuous_toFun⟩, (P.pair C).base_left _⟩
      naturality := fun _ _ g =>
        Subtype.ext (ContinuousMap.ext (Quot.ind fun z => (P.natural g z.1 z.2).symm)) }
  left_inv η :=
    NatTrans.ext (funext fun _ => Subtype.ext (ContinuousMap.ext (Quot.ind fun _ => rfl)))
  right_inv _ := rfl

end WSpace
