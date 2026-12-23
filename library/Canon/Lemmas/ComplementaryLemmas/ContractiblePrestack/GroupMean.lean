import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Maps from the nerve of a finite group to a simplicial abelian group

Let `A` be a simplicial abelian group in which one can divide by the order of a finite group `G`.
Then every family over the nerve of `G` with values in `A` is homotopic to a constant one, by taking
averages over `G`.  So the constant maps from the nerve of `G` to `A` are a weak equivalence.

## Main definitions and results

* `ComplementaryLemmas.ContractiblePrestack.Mean`: averages of the families of simplices indexed by `G`.
* `ComplementaryLemmas.ContractiblePrestack.nonempty_mean`: division by the order of `G` gives averages.
* `ComplementaryLemmas.ContractiblePrestack.isWeakEquivalence_constFunctor`
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

/-- An average of the families of simplices of `A` that are indexed by `G`, natural in the simplices
and independent of their order. -/
structure Mean (G : Type w) (A : SSet.{w}) where
  /-- The average. -/
  mean {d : SimplexCategoryᵒᵖ} (a : G → A.obj d) : A.obj d
  map_mean {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (a : G → A.obj d) :
    A.map θ (mean a) = mean fun x => A.map θ (a x)
  mean_perm {d : SimplexCategoryᵒᵖ} (σ : G ≃ G) (a : G → A.obj d) : mean (fun x => a (σ x)) = mean a
  mean_const {d : SimplexCategoryᵒᵖ} (a : A.obj d) : mean (fun _ => a) = a

/-- A simplicial abelian group in which one can divide by the order of `G` has averages. -/
theorem nonempty_mean {G : Type w} [Finite G] {A : SSet.{w}}
    (P : SimplicialObject AddCommGrpCat.{v}) (e : ∀ d, A.obj d ≃ P.obj d)
    (he : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (a : A.obj d),
      e d' (A.map θ a) = P.map θ (e d a))
    (hP : ∀ d, Function.Bijective fun a : P.obj d => Nat.card G • a) : Nonempty (Mean G A) := by
  have := Fintype.ofFinite G
  have key {d : SimplexCategoryᵒᵖ} (a : G → A.obj d) :
      ∃ b, Nat.card G • e d b = ∑ x, e d (a x) := by
    obtain ⟨b, hb⟩ := (hP d).2 (∑ x, e d (a x))
    exact ⟨(e d).symm b, by rwa [Equiv.apply_symm_apply]⟩
  choose m hm using @key
  have hu {d : SimplexCategoryᵒᵖ} {a : G → A.obj d} {b : A.obj d}
      (h : Nat.card G • e d b = ∑ x, e d (a x)) : m a = b :=
    (e d).injective ((hP d).1 ((hm a).trans h.symm))
  refine ⟨⟨m, fun θ a => (hu ?_).symm, fun σ a => hu ?_, fun a => hu ?_⟩⟩
  · rw [he, ← map_nsmul (P.map θ).hom, hm, map_sum]
    exact Finset.sum_congr rfl fun x _ => (he θ _).symm
  · rw [hm]
    exact (σ.sum_comp fun x => e _ (a x)).symm
  · rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

variable {G : Type w} [Group G] {A L : SSet.{w}}

/-- The simplex of the nerve of a group whose edge from `i` to `j` is `p j * (p i)⁻¹`. -/
def simplexThrough {n : ℕ} (p : Fin (n + 1) → G) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {i j} _ := (p j * (p i)⁻¹ : G)
  map_id i := mul_inv_cancel (p i)
  map_comp {i j l} _ _ := by
    change _ = (p l * (p j)⁻¹) * (p j * (p i)⁻¹)
    group

/-- The element that a simplex of the nerve of a group reaches from `x` at its vertex `i`. -/
def reached {n : ℕ} (s : ComposableArrows (SingleObj G) n) (x : G) (i : Fin (n + 1)) : G :=
  (s.map (homOfLE (Fin.zero_le i)) : G) * x

/-- The edge from `i` to `j` after that from `0` to `i` is that from `0` to `j`. -/
theorem map_mul_map_zero {n : ℕ} (s : ComposableArrows (SingleObj G) n) {i j : Fin (n + 1)}
    (f : i ⟶ j) : (s.map f : G) * (s.map (homOfLE (Fin.zero_le i)) : G) =
      (s.map (homOfLE (Fin.zero_le j)) : G) :=
  (s.map_comp (homOfLE (Fin.zero_le i)) f).symm

/-- A simplex goes through the elements that it reaches. -/
theorem simplexThrough_reached {n : ℕ} (s : ComposableArrows (SingleObj G) n) (x : G) :
    simplexThrough (reached s x) = s := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change reached s x j * (reached s x i)⁻¹ = s.map f
  rw [reached, reached, ← map_mul_map_zero s f, mul_assoc (s.map f : G), mul_inv_cancel_right]

variable (G) in
/-- The vertex of the nerve of a group. -/
abbrev baseVertex : (nerve (SingleObj G) : SSet.{w}) _⦋0⦌ := nerveEquiv.symm (SingleObj.star G)

/-- The simplex that stays at the unit is degenerate. -/
theorem simplexThrough_one {d : SimplexCategoryᵒᵖ} :
    simplexThrough (fun _ : Fin (d.unop.len + 1) => (1 : G)) =
      (nerve (SingleObj G)).map (d.unop.const ⦋0⦌ 0).op (baseVertex G) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (1 : G) * 1⁻¹ = _
  rw [mul_inv_cancel]
  rfl

/-- The elements that a simplex reaches from `x` where the interval is at `1`, and the unit where it
is at `0`. -/
def partReached {d : SimplexCategoryᵒᵖ} (s : (nerve (SingleObj G)).obj d)
    (t : (Δ[1] : SSet.{w}).obj d) (x : G) (i : Fin (d.unop.len + 1)) : G :=
  if stdSimplex.asOrderHom t i = 0 then 1 else reached s x i

/-- **A map out of a product with the nerve of a group is homotopic to one that is constant on the
nerve** if the target has averages. -/
def averageHomotopy (m : Mean G A) (φ : nerve (SingleObj G) ⊗ L ⟶ A) :
    (nerve (SingleObj G) ⊗ L) ⊗ Δ[1] ⟶ A where
  app d := ↾fun z => m.mean fun x => φ.app d (simplexThrough (partReached z.1.1 z.2 x), z.1.2)
  naturality d e θ := by
    ext z
    refine Eq.trans ?_ (m.map_mean θ _).symm
    let σ : G ≃ G := Equiv.mulLeft ((show ComposableArrows (SingleObj G) d.unop.len from z.1.1).map
      (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) : G)
    refine (m.mean_perm σ _).symm.trans (congrArg m.mean (funext fun x => ?_))
    refine Eq.trans ?_ (NatTrans.naturality_apply φ θ _)
    refine congrArg (φ.app e) (Prod.ext ?_ rfl)
    refine congrArg simplexThrough (funext fun i => ?_ : _ = fun i =>
      partReached z.1.1 z.2 x (θ.unop.toOrderHom i))
    refine if_congr Iff.rfl rfl ?_
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * x)
      (map_mul_map_zero (show ComposableArrows (SingleObj G) d.unop.len from z.1.1)
        (homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le i)))))

/-- The homotopy starts at a map that is constant on the nerve. -/
theorem ι₀_averageHomotopy (m : Mean G A) (φ : nerve (SingleObj G) ⊗ L ⟶ A) :
    ι₀ ≫ averageHomotopy m φ = snd _ _ ≫ lift (SSet.const (baseVertex G)) (𝟙 L) ≫ φ := by
  ext d z
  refine (congrArg m.mean (funext fun x => ?_)).trans (m.mean_const _)
  refine congrArg (φ.app d) (Prod.ext ?_ rfl)
  exact simplexThrough_one

/-- The homotopy ends at the given map. -/
theorem ι₁_averageHomotopy (m : Mean G A) (φ : nerve (SingleObj G) ⊗ L ⟶ A) :
    ι₁ ≫ averageHomotopy m φ = φ := by
  ext d z
  refine (congrArg m.mean (funext fun x => ?_)).trans (m.mean_const _)
  refine congrArg (φ.app d) (Prod.ext ?_ rfl)
  exact simplexThrough_reached _ _

/-- **Constant maps from the nerve of a group are a weak equivalence** if the target has
averages. -/
theorem isWeakEquivalence_constFunctor (m : Mean G A) :
    HigherCat.IsWeakEquivalence (constFunctor (nerve (SingleObj G)) A) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (evalAt A (baseVertex G)) ?_ ?_
  · rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds
      (MonoidalClosed.curry ((α_ _ _ _).inv ≫ averageHomotopy m ((ihom.ev _).app A))) ?_ ?_))
    · refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd]
      exact ι₀_averageHomotopy m _
    · refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact ι₁_averageHomotopy m _

end ComplementaryLemmas.ContractiblePrestack

end
