import Canon.AlgebraicTopology.HomotopyHypothesis.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

universe u

open CategoryTheory CartesianMonoidalCategory Simplicial Topology Topology.Homotopy unitInterval

namespace TopCat

/-- The identity of any space is a weak homotopy equivalence (helper for the two `W`s below). -/
theorem isWeakHomotopyEquiv_id (X : Type u) [TopologicalSpace X] :
    (ContinuousMap.id X).IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩,
    fun k x => ⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩⟩
  · induction a
    induction b
    exact hab
  · induction a
    rfl
  · revert hab
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin k) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin k) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin k) x) a fun _ => rfl

/-- For `n ≥ 1`, distinct points of `X` stay distinct objects of `π≤n X`: no vertex is
identified with another. -/
theorem fundamentalNGroupoid_vertex_injective (n : ℕ) (hn : 0 < n) (X : TopCat.{u}) :
    Function.Injective fun x : X =>
      (Quot.mk _ (toSSetObj₀Equiv.symm x) : (fundamentalNGroupoid n X) _⦋0⦌) := by
  intro x y hxy
  refine toSSetObj₀Equiv.symm.injective ?_
  have h := Quot.eqvGen_exact hxy
  revert h
  generalize toSSetObj₀Equiv.symm x = a
  generalize toSSetObj₀Equiv.symm y = b
  intro h
  induction h with
  | rel a b hab =>
    obtain ⟨H, -, h₁, hs⟩ := hab
    have hH := hs 0 hn (𝟙 _)
    simp only [MonoidalCategory.id_whiskerRight, Category.id_comp] at hH
    rw [hH, ← Category.assoc, SSet.ι₁_fst, Category.id_comp] at h₁
    exact SSet.yonedaEquiv.symm.injective h₁
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For `n ≥ 2`, distinct paths stay distinct `1`-simplices of `π≤n X` under the quotient map
`Sing X ⟶ π≤n X`: paths are identified up to homotopy rel endpoints only in `π≤1 X`. -/
theorem fundamentalNGroupoid_path_injective (n : ℕ) (hn : 1 < n) (X : TopCat.{u}) :
    Function.Injective fun f : TopCat.I.{u} ⟶ X =>
      (fundamentalNGroupoid.π n X).app (Opposite.op ⦋1⦌) (toSSetObj₁Equiv.symm f) := by
  intro f g hfg
  refine toSSetObj₁Equiv.symm.injective ?_
  have h := Quot.eqvGen_exact hfg
  revert h
  generalize toSSetObj₁Equiv.symm f = a
  generalize toSSetObj₁Equiv.symm g = b
  intro h
  induction h with
  | rel a b hab =>
    obtain ⟨H, -, h₁, hs⟩ := hab
    have hH := hs 1 hn (𝟙 _)
    simp only [MonoidalCategory.id_whiskerRight, Category.id_comp] at hH
    rw [hH, ← Category.assoc, SSet.ι₁_fst, Category.id_comp] at h₁
    exact SSet.yonedaEquiv.symm.injective h₁
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In `π≤0 X` the two endpoints of any path are the same object: `π≤0 X` sees only
`π₀ X`. -/
theorem fundamentalNGroupoid_zero_path (X : TopCat.{u}) (f : TopCat.I.{u} ⟶ X) :
    (Quot.mk _ (toSSetObj₀Equiv.symm (f 0)) : (fundamentalNGroupoid 0 X) _⦋0⦌) =
      Quot.mk _ (toSSetObj₀Equiv.symm (f 1)) :=
  Quot.sound ⟨snd _ _ ≫ SSet.yonedaEquiv.symm (toSSetObj₁Equiv.symm f),
    by rw [← Category.assoc, SSet.ι₀_snd, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, δ_one_toSSetObj₁Equiv.symm],
    by rw [← Category.assoc, SSet.ι₁_snd, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, δ_zero_toSSetObj₁Equiv.symm],
    fun k hk => absurd hk (Nat.not_lt_zero k)⟩

end TopCat

namespace PointedTopCat

/-- The one-point pointed space is a `(k-1)`-connected `(n+k)`-type for all `n` and `k ≥ 1`. -/
theorem isConnectedNType_point (n k : ℕ) (hk : 0 < k) :
    IsConnectedNType n k (PointedTopCat.of PUnit.{u + 1} PUnit.unit) := by
  have hπ : ∀ (i : ℕ) (x : PUnit.{u + 1}), Subsingleton (π_ i PUnit.{u + 1} x) := fun i x =>
    ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin i) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin i) x) a b fun _ _ =>
        congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _))⟩
  exact ⟨⟨hk, { nonempty := ⟨PUnit.unit⟩
                joined := fun (x y : PUnit) => by cases x; cases y; exact Joined.refl _ }⟩,
    fun i _ _ x => hπ i x, fun i _ x => hπ i x⟩

/-- The pointed discrete two-point space `S⁰` is not `0`-connected, so not in `nHot_1`. -/
theorem not_isConnectedNType_bool (n : ℕ) :
    ¬ IsConnectedNType n 1 (PointedTopCat.of Bool false) := by
  rintro ⟨⟨-, h⟩, -, -⟩
  obtain ⟨γ⟩ := h.joined (true : Bool) false
  have : DiscreteTopology (PointedTopCat.of Bool false).right := ⟨rfl⟩
  have hc := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  rw [γ.source, γ.target] at hc
  exact Bool.noConfusion hc

/-- Identities of `nHot_k` are weak equivalences. -/
theorem ConnectedNType.weakEquivalences_id (n k : ℕ) (X : ConnectedNType.{u} n k) :
    ConnectedNType.weakEquivalences n k (𝟙 X) :=
  TopCat.isWeakHomotopyEquiv_id X.obj.right

/-- Agreement of `PointedTopCat.suspension` with Baez–Dolan's suspension `SX`: two points of
`X × [0, 1]` have the same image in `SX` exactly when they are equal or both lie among the
collapsed points `(∗, t)`, `(x, 0)`, `(x, 1)`.
Catalogue: qt-con-suspension-of-a-pointed-space. -/
theorem suspension_mk_eq_mk_iff (X : PointedTopCat.{u}) (p q : X.right × I) :
    (Quot.mk _ p : (suspension.obj X).right) = Quot.mk _ q ↔
      p = q ∨ ((p.1 = X.pt ∨ p.2 = 0 ∨ p.2 = 1) ∧ (q.1 = X.pt ∨ q.2 = 0 ∨ q.2 = 1)) := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact Or.inr ⟨hab.1, hab.2⟩
    | refl => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨h₁, h₂⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h₂, h₁⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨h₁, h₂⟩ <;> rcases ih₂ with rfl | ⟨h₃, h₄⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h₃, h₄⟩
      · exact Or.inr ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₁, h₄⟩
  · rintro (rfl | hpq)
    · rfl
    · exact Quot.sound hpq

/-- Agreement of `PointedTopCat.suspension` with Baez–Dolan's `SX`: the points `(x, 0)`, `(x, 1)`
and `(∗, t)` of `X × [0, 1]`, and only those, are sent to the basepoint of `SX`.
Catalogue: qt-con-suspension-of-a-pointed-space. -/
theorem suspension_mk_eq_pt_iff (X : PointedTopCat.{u}) (p : X.right × I) :
    (Quot.mk _ p : (suspension.obj X).right) = (suspension.obj X).pt ↔
      p.1 = X.pt ∨ p.2 = 0 ∨ p.2 = 1 := by
  change Quot.mk _ p = (Quot.mk _ (X.pt, 0) : (suspension.obj X).right) ↔ _
  rw [suspension_mk_eq_mk_iff]
  constructor
  · rintro (rfl | ⟨h, -⟩)
    · exact Or.inl rfl
    · exact h
  · intro h
    exact Or.inr ⟨h, Or.inl rfl⟩

end PointedTopCat

namespace SSet

/-- A `(k+1)`-tuply monoidal weak `n`-groupoid is connected (it has a single object). -/
theorem isConnected_of_isKTuplyMonoidalNGroupoid {n k : ℕ} {X : SSet.{u}}
    (h : IsKTuplyMonoidalNGroupoid n (k + 1) X) : X.IsConnected := by
  obtain ⟨e⟩ := h.unique_simplex 0 k.succ_pos
  refine (SSet.isConnected_iff X).2 ⟨⟨fun a b => ?_⟩, ⟨default⟩⟩
  obtain ⟨a, rfl⟩ := π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b
  rw [Subsingleton.elim a b]

/-- rt's categorical `n`-groups (`Canon.AlgebraicTopology.HigherGroupoid.Truncation`) are exactly
the `1`-tuply monoidal weak `n`-groupoids. -/
theorem isCategoricalGroup_iff_isKTuplyMonoidalNGroupoid_one (n : ℕ) (X : SSet.{u}) :
    IsCategoricalGroup n X ↔ IsKTuplyMonoidalNGroupoid n 1 X :=
  ⟨fun h => ⟨h.kanComplex, h.filler_unique, fun j hj => by
      obtain rfl : j = 0 := by omega
      exact h.vertex_unique⟩,
    fun h => ⟨h.kanComplex, h.filler_unique, h.unique_simplex 0 Nat.one_pos⟩⟩

/-- Identities of `nGpd_k` are weak equivalences. -/
theorem KTuplyMonoidalNGroupoid.weakEquivalences_id (n k : ℕ)
    (X : KTuplyMonoidalNGroupoid.{u} n k) :
    KTuplyMonoidalNGroupoid.weakEquivalences n k (𝟙 X) := by
  change (SSet.toTop.map (𝟙 X.obj)).hom.IsWeakHomotopyEquiv
  rw [SSet.toTop.map_id, TopCat.hom_id]
  exact TopCat.isWeakHomotopyEquiv_id _

/-- Baez–Dolan's delooping shift: the `(k+1)`-tuply monoidal weak `n`-groupoids are exactly the
`k`-tuply monoidal weak `(n+1)`-groupoids with a single `k`-simplex. -/
theorem isKTuplyMonoidalNGroupoid_succ_iff {n k : ℕ} {X : SSet.{u}} :
    IsKTuplyMonoidalNGroupoid n (k + 1) X ↔
      IsKTuplyMonoidalNGroupoid (n + 1) k X ∧ Nonempty (Unique (X _⦋k⦌)) := by
  constructor
  · intro h
    exact ⟨⟨h.kanComplex, fun m i s t hm => h.filler_unique m i s t (by omega),
      fun j hj => h.unique_simplex j (by omega)⟩, h.unique_simplex k k.lt_succ_self⟩
  · rintro ⟨h, hk⟩
    refine ⟨h.kanComplex, fun m i s t hm => h.filler_unique m i s t (by omega), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact h.unique_simplex j hj
    · exact hk

end SSet

section ThinHomotopy

open scoped Manifold ContDiff

/-- The constant homotopy between constant maps `ℝ → ℝ` is `0`-thin (its differential is
`0`). -/
theorem isThinHomotopy_const :
    IsThinHomotopy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ => 0)
      (fun _ => 0) :=
  ⟨contMDiff_const, fun _ => rfl, fun _ => rfl, fun p => by simp⟩

/-- The homotopy `(x, t) ↦ t` from the constant map `0` to the constant map `1` is not `0`-thin:
its differential has rank `1`. -/
theorem not_isThinHomotopy_snd :
    ¬ IsThinHomotopy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ => 1)
      Prod.snd := by
  rintro ⟨-, -, -, h⟩
  have h0 := h ((0 : ℝ), (0 : ℝ))
  rw [mfderiv_snd, LinearMap.rank, Nat.cast_zero, nonpos_iff_eq_zero] at h0
  have hx :=
    rank_zero_iff_forall_zero.1 h0 ⟨_, LinearMap.mem_range_self _ ((0 : ℝ), (1 : ℝ))⟩
  exact one_ne_zero (α := ℝ) (congrArg Subtype.val hx)

end ThinHomotopy

namespace SSet.HomotopyHypothesisSanity

/-- The constant simplicial set on `S` (helper: the discrete simplicial set). -/
abbrev constSSet (S : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj S

lemma constSSet_app {S : Type} {k : ℕ} (f : Δ[k] ⟶ constSSet S) {m : SimplexCategoryᵒᵖ}
    (t : Δ[k].obj m) : f.app m t = yonedaEquiv f := by
  have := yonedaEquiv_symm_app_objEquiv_symm (X := constSSet S) (yonedaEquiv f)
    (stdSimplex.objEquiv t)
  simpa using this

lemma constSSet_comp {S : Type} {k m : ℕ} (a : Δ[m] ⟶ Δ[k]) (f : Δ[k] ⟶ constSSet S) :
    yonedaEquiv (a ≫ f) = yonedaEquiv f := by
  rw [yonedaEquiv_comp]
  exact constSSet_app f _

lemma constSSet_kanComplex (S : Type) : KanComplex (constSSet S) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have key : ∀ j (hj : j ≠ i), yonedaEquiv (f j hj) = yonedaEquiv (f j₀ hj₀) := by
    cases n with
    | zero =>
      intro j hj
      have h1 := Fin.val_ne_of_ne hj
      have h2 := Fin.val_ne_of_ne hj₀
      have h3 := j.isLt
      have h4 := j₀.isLt
      have h5 := i.isLt
      obtain rfl : j = j₀ := Fin.ext (by omega)
      rfl
    | succ n =>
      have h2 : ∀ j k (hj : j ≠ i) (hk : k ≠ i), j < k →
          yonedaEquiv (f j hj) = yonedaEquiv (f k hk) := fun j k hj hk hjk => by
        have := congrArg yonedaEquiv (hf j k hj hk hjk)
        rwa [constSSet_comp, constSSet_comp] at this
      intro j hj
      rcases lt_trichotomy j j₀ with h | rfl | h
      · exact h2 _ _ _ _ h
      · rfl
      · exact (h2 _ _ _ _ h).symm
  obtain ⟨v, hv⟩ : ∃ v : S, yonedaEquiv (f j₀ hj₀) = v := ⟨_, rfl⟩
  rw [hv] at key
  refine ⟨(yonedaEquiv (X := constSSet S) (n := ⦋n + 1⦌)).symm v,
    fun j hj => yonedaEquiv.injective ?_⟩
  rw [constSSet_comp, Equiv.apply_symm_apply, key]

lemma constSSet_filler_unique (S : Type) (m : ℕ) (i : Fin (m + 2))
    (s t : Δ[m + 1] ⟶ constSSet S) (h : Λ[m + 1, i].ι ≫ s = Λ[m + 1, i].ι ≫ t) : s = t := by
  obtain ⟨j, hj⟩ := exists_ne i
  have e := congrArg (fun g => g.app _ ((horn.ι i j hj).app _ (stdSimplex.obj₀Equiv.symm 0))) h
  have e₁ := constSSet_app s
    (Λ[m + 1, i].ι.app _ ((horn.ι i j hj).app _ (stdSimplex.obj₀Equiv.symm 0)))
  have e₂ := constSSet_app t
    (Λ[m + 1, i].ι.app _ ((horn.ι i j hj).app _ (stdSimplex.obj₀Equiv.symm 0)))
  apply yonedaEquiv.injective
  rw [← e₁, ← e₂]
  exact e

/-- A set, i.e. the constant simplicial set on `S`, is a `0`-tuply monoidal weak `n`-groupoid
for every `n` (Baez–Dolan). -/
theorem isKTuplyMonoidalNGroupoid_constSSet (n : ℕ) (S : Type) :
    IsKTuplyMonoidalNGroupoid n 0 (constSSet S) where
  kanComplex := constSSet_kanComplex S
  filler_unique m i s t _ := constSSet_filler_unique S m i s t
  unique_simplex j hj := absurd hj (Nat.not_lt_zero j)

/-- MODEL. Baez–Dolan's `C_{0,0}`, the two-element set `{x, x∗}` (the free set with duals on one
object, §8, pdf p. 25), as a `0`-tuply monoidal weak `0`-groupoid: the discrete simplicial set on
`Bool`. Content: two vertices and two path components (`card_vertices_bool`,
`π₀_mk_true_ne_mk_false`); it is not `1`-tuply monoidal (`not_isKTuplyMonoidalNGroupoid_one_bool`).
The parameters `n = k = 0` are the definition's own (sets), not a degenerate choice. -/
theorem isKTuplyMonoidalNGroupoid_zero_zero_bool :
    IsKTuplyMonoidalNGroupoid 0 0 (constSSet Bool) :=
  isKTuplyMonoidalNGroupoid_constSSet 0 Bool

/-- The model has exactly two vertices (two objects). -/
theorem card_vertices_bool : Nat.card ((constSSet Bool) _⦋0⦌) = 2 := by
  change Nat.card Bool = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- An edge of a constant simplicial set joins a vertex to itself. -/
theorem constSSet_eq_of_edge {S : Type} {x₀ x₁ : (constSSet S) _⦋0⦌}
    (e : (constSSet S).Edge x₀ x₁) : x₀ = x₁ := by
  obtain ⟨edge, h₀, h₁⟩ := e
  exact h₀.symm.trans h₁

/-- The two vertices of the model lie in different path components, so `π₀` of the model
has two elements (rank two in `π₀`). -/
theorem π₀_mk_true_ne_mk_false : π₀.mk (X := constSSet Bool) true ≠ π₀.mk false := by
  intro h
  have h' := (π₀.mk_eq_mk_iff _ _).1 h
  have key : ∀ a b : (constSSet Bool) _⦋0⦌, Relation.EqvGen π₀Rel a b → a = b := by
    intro a b hab
    induction hab with
    | rel a b hab => exact constSSet_eq_of_edge hab.some
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact Bool.noConfusion (key _ _ h')

/-- The model is not connected, so it is not `1`-tuply monoidal for any `n` (Baez–Dolan's
`k = 1` row, monoids/groups, needs a single object). -/
theorem not_isKTuplyMonoidalNGroupoid_one_bool (n : ℕ) :
    ¬ IsKTuplyMonoidalNGroupoid n 1 (constSSet Bool) := by
  intro h
  obtain ⟨u⟩ := h.unique_simplex 0 Nat.one_pos
  have := (u.uniq true).trans (u.uniq false).symm
  cases this

/-- Degenerate: the point (the nerve of the trivial group) is a `k`-tuply monoidal weak
`n`-groupoid for every `n` and `k`. -/
theorem isKTuplyMonoidalNGroupoid_punit (n k : ℕ) :
    IsKTuplyMonoidalNGroupoid n k (constSSet PUnit) where
  kanComplex := constSSet_kanComplex PUnit
  filler_unique m i s t _ := constSSet_filler_unique PUnit m i s t
  unique_simplex _ _ := ⟨inferInstanceAs (Unique PUnit)⟩

theorem isKTuplyMonoidalNGroupoid_zero_one_punit :
    IsKTuplyMonoidalNGroupoid 0 1 (constSSet PUnit) :=
  isKTuplyMonoidalNGroupoid_punit 0 1

end SSet.HomotopyHypothesisSanity

namespace SSet

/-- Inhabitant (short name): Baez–Dolan's `C_{0,0}`, the two-element set
`{x, x∗}`, as the discrete simplicial set on `Bool`, a `0`-tuply monoidal weak `0`-groupoid with
two vertices in two path components (`HomotopyHypothesisSanity.π₀_mk_true_ne_mk_false`); it is
`HomotopyHypothesisSanity.isKTuplyMonoidalNGroupoid_zero_zero_bool`.
Catalogue: qt-not-ngpd-k-the-category-of-k-tuply-monoidal-weak-n-groupoids. -/
theorem isKTuplyMonoidalNGroupoid_bool :
    IsKTuplyMonoidalNGroupoid 0 0 (HomotopyHypothesisSanity.constSSet Bool) :=
  HomotopyHypothesisSanity.isKTuplyMonoidalNGroupoid_zero_zero_bool

end SSet

namespace TopCat

/-- Test object: the vertex of `π≤n X` at a point `x`, the class of the constant singular
`0`-simplex at `x`. -/
noncomputable def fundamentalNGroupoidVertex (n : ℕ) (X : TopCat.{u}) (x : X) :
    (fundamentalNGroupoid n X) _⦋0⦌ :=
  Quot.mk _ (toSSetObj₀Equiv.symm x)

/-- Test object: the negation map of the discrete two-point space. -/
def boolNot : TopCat.of Bool ⟶ TopCat.of Bool :=
  ofHom ⟨not, continuous_of_discreteTopology⟩

/-- `π≤n f` sends the vertex at `x` to the vertex at `f x`. -/
theorem fundamentalNGroupoid_map_vertex (n : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    (fundamentalNGroupoid.map n f).app (Opposite.op ⦋0⦌) (fundamentalNGroupoidVertex n X x) =
      fundamentalNGroupoidVertex n Y (f x) :=
  rfl

/-- Value of `π≤1` on the negation of the discrete space `Bool`: it swaps the two vertices
`true` and `false`, which are distinct objects of `π≤1 Bool`. This rules out the identity map and
every constant map as values of `fundamentalNGroupoid.map`.
Catalogue: qt-def-fundamental-n-groupoid. -/
theorem fundamentalNGroupoid_map_boolNot :
    (fundamentalNGroupoid.map 1 boolNot).app (Opposite.op ⦋0⦌)
        (fundamentalNGroupoidVertex 1 (TopCat.of Bool) true) =
      fundamentalNGroupoidVertex 1 (TopCat.of Bool) false ∧
    (fundamentalNGroupoid.map 1 boolNot).app (Opposite.op ⦋0⦌)
        (fundamentalNGroupoidVertex 1 (TopCat.of Bool) false) =
      fundamentalNGroupoidVertex 1 (TopCat.of Bool) true ∧
    fundamentalNGroupoidVertex 1 (TopCat.of Bool) true ≠
      fundamentalNGroupoidVertex 1 (TopCat.of Bool) false :=
  ⟨fundamentalNGroupoid_map_vertex 1 boolNot true,
    fundamentalNGroupoid_map_vertex 1 boolNot false,
    fun h => Bool.noConfusion (fundamentalNGroupoid_vertex_injective 1 Nat.one_pos _ h)⟩

/-- Value of the functor `π≤1` on the negation of `Bool`: its action swaps the two distinct
vertices `true` and `false`; the identity functor's action or a constant functor's would not.
Catalogue: qt-def-fundamental-n-groupoid. -/
theorem fundamentalNGroupoidFunctor_map_boolNot :
    ((fundamentalNGroupoidFunctor 1).map boolNot).app (Opposite.op ⦋0⦌)
        (fundamentalNGroupoidVertex 1 (TopCat.of Bool) true) =
      fundamentalNGroupoidVertex 1 (TopCat.of Bool) false ∧
    ((fundamentalNGroupoidFunctor 1).map boolNot).app (Opposite.op ⦋0⦌)
        (fundamentalNGroupoidVertex 1 (TopCat.of Bool) false) =
      fundamentalNGroupoidVertex 1 (TopCat.of Bool) true ∧
    fundamentalNGroupoidVertex 1 (TopCat.of Bool) true ≠
      fundamentalNGroupoidVertex 1 (TopCat.of Bool) false :=
  fundamentalNGroupoid_map_boolNot

end TopCat

namespace PointedTopCat

/-- Test carrier: a two-point type with the indiscrete topology, so that every map into it is
continuous. -/
def IndiscreteBool : Type := Bool

instance : TopologicalSpace IndiscreteBool := ⊤

/-- The indiscrete two-point space, pointed at `false`, is a `(k-1)`-connected `(n+k)`-type for
all `n` and `k ≥ 1`: it is path-connected and all its homotopy groups vanish, since any two maps
into it are homotopic rel any subset. -/
theorem isConnectedNType_indiscreteBool (n k : ℕ) (hk : 0 < k) :
    IsConnectedNType n k (PointedTopCat.of IndiscreteBool (false : IndiscreteBool)) := by
  have hπ : ∀ (i : ℕ) (x : IndiscreteBool), Subsingleton (π_ i IndiscreteBool x) := fun i x =>
    ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin i) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin i) x) a b fun p q => Quotient.sound
        ⟨{ toFun := fun ty => if (ty.1 : ℝ) = 1 then q.1 ty.2 else p.1 ty.2
           continuous_toFun := continuous_top
           map_zero_left := fun y => by simp
           map_one_left := fun y => by simp
           prop' := fun t y hy => by
             simp only [ContinuousMap.coe_mk]
             split_ifs
             · exact (q.2 y hy).trans (p.2 y hy).symm
             · rfl }⟩⟩
  refine ⟨⟨hk, { nonempty := ⟨(false : IndiscreteBool)⟩
                 joined := fun x y => ⟨{ toFun := fun t => if (t : ℝ) = 1 then y else x
                                         continuous_toFun := continuous_top
                                         source' := by simp
                                         target' := by simp }⟩ }⟩,
    fun i _ _ x => hπ i x, fun i _ x => hπ i x⟩

/-- Test object: the indiscrete two-point space as an object of `nHot_{k+1}`. -/
def indiscreteConnectedNType (n k : ℕ) : ConnectedNType.{0} n (k + 1) :=
  ⟨PointedTopCat.of IndiscreteBool (false : IndiscreteBool),
    isConnectedNType_indiscreteBool n (k + 1) k.succ_pos⟩

/-- At `k = 0` the predicate is not Baez–Dolan's `nHot_0`: the discrete two-point space `S⁰` is
a homotopy `n`-type, an object of `TopCat.NType n`, yet pointed at `false` it is not in
`IsConnectedNType n 0`, which holds of no pointed space.
Catalogue: qt-def-the-category-nhot-k-of-k-1-connected-homotopy-n-k-types. -/
theorem isNType_bool_and_not_isConnectedNType_zero (n : ℕ) :
    TopCat.IsNType (n : ℕ∞) (TopCat.of Bool) ∧
      ¬ IsConnectedNType n 0 (PointedTopCat.of Bool false) := by
  refine ⟨?_, fun ⟨⟨h, _⟩, _⟩ => lt_irrefl 0 h⟩
  have : DiscreteTopology (TopCat.of Bool) := ⟨rfl⟩
  intro i hi x
  have hi' : 0 < i := by exact_mod_cast lt_of_le_of_lt zero_le hi
  have hc : ∀ p : Ω^ (Fin i) (TopCat.of Bool) x, ∀ y, p.1 y = x :=
    fun p y => (PreconnectedSpace.constant inferInstance p.1.continuous).trans
      (p.2 (fun _ => 0) ⟨⟨0, hi'⟩, Or.inl rfl⟩)
  exact ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin i) x)
    (s₂ := GenLoop.Homotopic.setoid (Fin i) x) a b fun p q =>
      congrArg _ (Subtype.ext (ContinuousMap.ext fun y => (hc p y).trans (hc q y).symm))⟩

/-- The one-point pointed space meets every clause of `IsConnectedNType n 0` but `0 < k`: it is
path-connected with trivial homotopy groups, and is still not in it.
Catalogue: qt-def-the-category-nhot-k-of-k-1-connected-homotopy-n-k-types. -/
theorem not_isConnectedNType_zero_point (n : ℕ) :
    ¬ IsConnectedNType n 0 (PointedTopCat.of PUnit.{u + 1} PUnit.unit) :=
  fun ⟨⟨h, _⟩, _⟩ => lt_irrefl 0 h

/-- No pointed space is in `IsConnectedNType n 0`: its first conjunct `0 < k` fails at `k = 0`, so
`ConnectedNType n 0` is empty.
Catalogue: qt-def-the-category-nhot-k-of-k-1-connected-homotopy-n-k-types. -/
theorem not_isConnectedNType_zero (n : ℕ) (X : PointedTopCat.{u}) : ¬ IsConnectedNType n 0 X :=
  fun ⟨⟨h, _⟩, _⟩ => lt_irrefl 0 h

/-- Test object: the one-point pointed space as an object of `nHot_{k+1}`. -/
def pointConnectedNType (n k : ℕ) : ConnectedNType.{u} n (k + 1) :=
  ⟨PointedTopCat.of PUnit.{u + 1} PUnit.unit, isConnectedNType_point n (k + 1) k.succ_pos⟩

/-- Value of the weak equivalences of `nHot_{k+1}` on an explicit map: the identity of the point
is one; this rules out the junk value ⸤always False⸥ (the junk value ⸤always True⸥ is not
excluded here: every object of `nHot_{k+1}` built in this file has trivial homotopy groups).
Catalogue: qt-def-the-category-nhot-k-of-k-1-connected-homotopy-n-k-types. -/
theorem connectedNType_weakEquivalences_test (n k : ℕ) :
    ConnectedNType.weakEquivalences n (k + 1) (𝟙 (pointConnectedNType.{0} n k)) :=
  ConnectedNType.weakEquivalences_id n (k + 1) _

end PointedTopCat

namespace SSet

/-- Value of the weak equivalences of `nGpd_0` on an explicit map: the identity of Baez–Dolan's
`C_{0,0}` (the discrete simplicial set on `Bool`) is one; this rules out the junk value
⸤always False⸥ (the junk value ⸤always True⸥ is not excluded here).
Catalogue: qt-not-ngpd-k-the-category-of-k-tuply-monoidal-weak-n-groupoids. -/
theorem nGpd_weakEquivalences_id_bool :
    KTuplyMonoidalNGroupoid.weakEquivalences 0 0
      (𝟙 (⟨HomotopyHypothesisSanity.constSSet Bool, isKTuplyMonoidalNGroupoid_bool⟩ :
        KTuplyMonoidalNGroupoid.{0} 0 0)) :=
  KTuplyMonoidalNGroupoid.weakEquivalences_id 0 0 _

end SSet

namespace TopCat

/-- Test for `π≤n X` at `n = 1`, `X` the indiscrete two-point space: `π≤1 X` has exactly two
vertices (objects). (Lurie, Example 1.3.1: the objects of `π≤n X` are the points of
`X`): `X` has two points, and for `n ≥ 1` no two points are identified, although here they are
joined by a path. A constant or one-point simplicial set has one vertex, and the quotient by free
homotopy (no condition rel the skeleton, i.e. `π₀`) glues the two points into one.
Catalogue: qt-def-fundamental-n-groupoid. -/
theorem fundamentalNGroupoid_one_indiscreteBool_card :
    Nat.card ((fundamentalNGroupoid.{0} 1 (TopCat.of PointedTopCat.IndiscreteBool)) _⦋0⦌) = 2 := by
  have hbij : Function.Bijective fun x : PointedTopCat.IndiscreteBool =>
      (Quot.mk _ (toSSetObj₀Equiv.symm x) :
        (fundamentalNGroupoid 1 (TopCat.of PointedTopCat.IndiscreteBool)) _⦋0⦌) :=
    ⟨fundamentalNGroupoid_vertex_injective 1 Nat.one_pos (TopCat.of PointedTopCat.IndiscreteBool),
      fun a => Quot.inductionOn a fun s => ⟨toSSetObj₀Equiv s, by simp⟩⟩
  refine (Nat.card_eq_of_bijective _ hbij).symm.trans ?_
  change Nat.card Bool = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Test for the quotient map `Sing X ⟶ π≤n X` at `n = 2`, `X` the indiscrete two-point space,
on two explicit `1`-simplices: the constant path at `false`, and the path that is `false` except
at `t = 1/2`, where it is `true`. Both run from `false` to `false` and are homotopic rel their
endpoints; yet in `π≤2 X` the `1`-morphisms are the singular paths themselves (a homotopy there is
constant on every simplex of dimension `< 2`, so on the path itself), so their images differ.
A constant map, or a quotient that identifies paths up to homotopy, rel endpoints or freely,
sends both to one class.
Catalogue: qt-def-fundamental-n-groupoid. -/
theorem fundamentalNGroupoid_π_two_indiscreteBool_paths_ne :
    (fundamentalNGroupoid.π 2 (TopCat.of PointedTopCat.IndiscreteBool)).app (Opposite.op ⦋1⦌)
        (toSSetObj₁Equiv.symm (TopCat.ofHom ⟨fun _ => false, continuous_top⟩)) ≠
      (fundamentalNGroupoid.π 2 (TopCat.of PointedTopCat.IndiscreteBool)).app (Opposite.op ⦋1⦌)
        (toSSetObj₁Equiv.symm
          (TopCat.ofHom ⟨fun t => decide ((t.down : ℝ) = 1 / 2), continuous_top⟩)) := by
  intro h
  have hpath := fundamentalNGroupoid_path_injective 2 one_lt_two _ h
  have := congrArg (fun g : TopCat.I.{0} ⟶ TopCat.of PointedTopCat.IndiscreteBool =>
    g ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩) hpath
  change false = decide ((1 / 2 : ℝ) = 1 / 2) at this
  simp at this

end TopCat

namespace PointedTopCat

/-- Test for `nHot_k` at `n = k = 1`: the indiscrete two-point space pointed at `false`
(path-connected, every homotopy group trivial) is an object of `ConnectedNType 1 1`, while `S⁰`,
the discrete two-point space pointed at `false`, is none (not proved here): it has two path components, so
it is not `0`-connected. An empty type fails the first half; all of `PointedTopCat`, or a
predicate without path-connectedness, fails the second.
Catalogue: qt-def-the-category-nhot-k-of-k-1-connected-homotopy-n-k-types. -/
theorem connectedNType_one_one_indiscreteBool_not_bool :
    (∃ X : ConnectedNType.{0} 1 1, X.obj = PointedTopCat.of IndiscreteBool (false : IndiscreteBool))
      ∧ ¬ ∃ X : ConnectedNType.{0} 1 1, X.obj = PointedTopCat.of Bool false :=
  ⟨⟨indiscreteConnectedNType 1 0, rfl⟩,
    fun ⟨X, hX⟩ => not_isConnectedNType_bool 1 (hX ▸ X.property)⟩

end PointedTopCat

namespace TopCat

/-- A path-connected space has a single path component. -/
theorem subsingleton_zerothHomotopy_of_pathConnected (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : Subsingleton (ZerothHomotopy X) :=
  ⟨fun a b => Quotient.inductionOn₂ (s₁ := pathSetoid X) (s₂ := pathSetoid X) a b
    fun x y => Quotient.sound (PathConnectedSpace.joined x y)⟩

end TopCat
