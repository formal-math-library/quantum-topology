import Canon.Cluster.FeedTransformation
import Canon.Cluster.SaturatedModularGroup
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the saturated cluster modular groupoid and group

Feed isomorphisms and mutations compose as the identifications say, mutation is an involution,
and every morphism of the groupoid is invertible. Morphisms keep the multipliers, so the
one-point feeds with multipliers `1` and `2` are not joined. On the one-point feed the mutation
is an involution different from the identity, every morphism is the class of one letter, and the
group has exactly two elements. The linear feed of type `A₃` mutates to the oriented triangle.
The feed of type `A₂` carries the pentagon relation, and its pentagon element has order exactly
five, in the groupoid and in the group. The polygon relations hold through any feeds: the
pentagon of the linear feed of type `A₃` passes through other feeds before it comes back, and
the hexagon and the octagon of the feeds of types `B₂` and `G₂`, whose multipliers are not all
equal, pass through two feeds.
-/

namespace Cluster

namespace SaturatedTests

universe u

open CategoryTheory

/-- The arrows of the quiver of feeds are the letters, a type in the universe of the index sets:
`Quiver.{v}` puts its arrows in `Type v`. -/
theorem quiver_hom_eq (f g : IndexedFeed.{u}) : ((f ⟶ g : Type u)) = FeedStep f g :=
  rfl

section Letters

variable {I I' I'' : Type u} [Finite I] [Finite I'] [Finite I'']

/-- The identity bijection is a feed isomorphism of a feed with itself. -/
theorem isIsomorphism_refl (f : RationalFeed I) : f.IsIsomorphism f (Equiv.refl I) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The inverse of a feed isomorphism is a feed isomorphism. -/
theorem isIsomorphism_symm {f : RationalFeed I} {g : RationalFeed I'} {σ : I ≃ I'}
    (h : f.IsIsomorphism g σ) : g.IsIsomorphism f σ.symm :=
  ⟨fun a b => by rw [← h.1, σ.apply_symm_apply, σ.apply_symm_apply],
    fun a => by rw [← h.2, σ.apply_symm_apply]⟩

/-- The composite of two feed isomorphisms is a feed isomorphism. -/
theorem isIsomorphism_trans {f : RationalFeed I} {g : RationalFeed I'} {l : RationalFeed I''}
    {σ : I ≃ I'} {τ : I' ≃ I''} (hσ : f.IsIsomorphism g σ) (hτ : g.IsIsomorphism l τ) :
    f.IsIsomorphism l (σ.trans τ) :=
  ⟨fun a b => by rw [Equiv.trans_apply, Equiv.trans_apply, hτ.1, hσ.1],
    fun a => by rw [Equiv.trans_apply, hτ.2, hσ.2]⟩

/-- The diagonal of the matrix of a feed is zero. -/
theorem ε_self (f : RationalFeed I) (i : I) : f.ε i i = 0 := by
  have h := f.skew i i
  have hd := (f.d_pos i).ne'
  have h0 : (f.ε i i : ℚ) / f.d i = 0 := by linarith
  rcases div_eq_zero_iff.1 h0 with h1 | h1
  · exact_mod_cast h1
  · exact absurd h1 hd

/-- Mutation is an involution: if `μ` is a mutation of `f` in the direction `k` with value `g`,
then the inverse bijection is a mutation of `g` in the direction `μ k` with value `f`. -/
theorem isMutation_symm {f : RationalFeed I} {g : RationalFeed I'} {k : I} {μ : I ≃ I'}
    (h : f.IsMutation g k μ) : g.IsMutation f (μ k) μ.symm := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : ∀ a b, (a = μ k ∨ b = μ k) → g.ε a b = -f.ε (μ.symm a) (μ.symm b) := by
    intro a b hab
    have := h2 (μ.symm a) (μ.symm b) (by
      rcases hab with rfl | rfl
      · exact Or.inl (μ.symm_apply_apply k)
      · exact Or.inr (μ.symm_apply_apply k))
    rwa [μ.apply_symm_apply, μ.apply_symm_apply] at this
  refine ⟨fun a => by rw [← h1, μ.apply_symm_apply], fun a b hab => by rw [e a b hab, neg_neg],
    fun a b ha hb hab => ?_, fun a b ha hb hab => ?_⟩
  · have ha' : μ.symm a ≠ k := fun h => ha (by rw [← h, μ.apply_symm_apply])
    have hb' : μ.symm b ≠ k := fun h => hb (by rw [← h, μ.apply_symm_apply])
    rw [e a (μ k) (Or.inr rfl), e (μ k) b (Or.inl rfl), μ.symm_apply_apply] at hab
    have := h3 (μ.symm a) (μ.symm b) ha' hb' (by linarith)
    rw [μ.apply_symm_apply, μ.apply_symm_apply] at this
    exact this.symm
  · have ha' : μ.symm a ≠ k := fun h => ha (by rw [← h, μ.apply_symm_apply])
    have hb' : μ.symm b ≠ k := fun h => hb (by rw [← h, μ.apply_symm_apply])
    rw [e a (μ k) (Or.inr rfl), e (μ k) b (Or.inl rfl), μ.symm_apply_apply] at hab ⊢
    have := h4 (μ.symm a) (μ.symm b) ha' hb' (by linarith)
    rw [μ.apply_symm_apply, μ.apply_symm_apply] at this
    rw [this, abs_neg]
    ring

/-- A feed isomorphism followed by a mutation is a mutation, given by the composite bijection. -/
theorem isMutation_of_isIsomorphism_of_isMutation {f : RationalFeed I} {g : RationalFeed I'}
    {l : RationalFeed I''} {σ : I ≃ I'} {k : I'} {μ : I' ≃ I''} (hσ : f.IsIsomorphism g σ)
    (hμ : g.IsMutation l k μ) : f.IsMutation l (σ.symm k) (σ.trans μ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hμ
  have hk : ∀ a, a = σ.symm k ↔ σ a = k := fun a => by rw [Equiv.eq_symm_apply]
  have e : ∀ a, f.ε a (σ.symm k) = g.ε (σ a) k ∧ f.ε (σ.symm k) a = g.ε k (σ a) := fun a => by
    constructor
    · rw [← hσ.1, σ.apply_symm_apply]
    · rw [← hσ.1, σ.apply_symm_apply]
  refine ⟨fun a => by rw [Equiv.trans_apply, h1, hσ.2], fun a b hab => ?_,
    fun a b ha hb hab => ?_, fun a b ha hb hab => ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, h2 _ _ (by rwa [hk, hk] at hab), hσ.1]
  · rw [(e a).1, (e b).2] at hab
    rw [Equiv.trans_apply, Equiv.trans_apply, h3 _ _ (fun h => ha ((hk a).2 h))
      (fun h => hb ((hk b).2 h)) hab, hσ.1]
  · rw [(e a).1, (e b).2] at hab ⊢
    rw [Equiv.trans_apply, Equiv.trans_apply, h4 _ _ (fun h => ha ((hk a).2 h))
      (fun h => hb ((hk b).2 h)) hab, hσ.1]

/-- A mutation followed by a feed isomorphism is a mutation, given by the composite bijection. -/
theorem isMutation_of_isMutation_of_isIsomorphism {f : RationalFeed I} {g : RationalFeed I'}
    {l : RationalFeed I''} {k : I} {μ : I ≃ I'} {σ : I' ≃ I''} (hμ : f.IsMutation g k μ)
    (hσ : g.IsIsomorphism l σ) : f.IsMutation l k (μ.trans σ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hμ
  refine ⟨fun a => by rw [Equiv.trans_apply, hσ.2, h1], fun a b hab => ?_,
    fun a b ha hb hab => ?_, fun a b ha hb hab => ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, hσ.1, h2 _ _ hab]
  · rw [Equiv.trans_apply, Equiv.trans_apply, hσ.1, h3 _ _ ha hb hab]
  · rw [Equiv.trans_apply, Equiv.trans_apply, hσ.1, h4 _ _ ha hb hab]

end Letters

section Groupoid

/-- The class of a feed isomorphism in the saturated cluster modular groupoid. -/
def isoHom {f g : IndexedFeed.{u}} (σ : f.1 ≃ g.1) (h : f.2.IsIsomorphism g.2 σ) :
    SaturatedModularGroupoid.of f ⟶ SaturatedModularGroupoid.of g :=
  (Quotient.functor SaturatedRel).map (isoPath σ h)

/-- The class of a mutation in the saturated cluster modular groupoid. -/
def mutationHom {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) :
    SaturatedModularGroupoid.of f ⟶ SaturatedModularGroupoid.of g :=
  (Quotient.functor SaturatedRel).map (mutationPath k μ h)

/-- Two composed feed isomorphisms are the feed isomorphism of the composite bijection. -/
theorem isoHom_comp_isoHom {f g l : IndexedFeed.{u}} (σ : f.1 ≃ g.1) (τ : g.1 ≃ l.1)
    (hσ : f.2.IsIsomorphism g.2 σ) (hτ : g.2.IsIsomorphism l.2 τ)
    (hστ : f.2.IsIsomorphism l.2 (σ.trans τ)) :
    isoHom σ hσ ≫ isoHom τ hτ = isoHom (σ.trans τ) hστ :=
  ((Quotient.functor SaturatedRel).map_comp (isoPath σ hσ) (isoPath τ hτ)).symm.trans
    (CategoryTheory.Quotient.sound _ (Or.inl ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩))

/-- The identity bijection of a feed is the identity of the groupoid. -/
theorem isoHom_refl (f : IndexedFeed.{u}) (h : f.2.IsIsomorphism f.2 (Equiv.refl f.1)) :
    isoHom (Equiv.refl f.1) h = 𝟙 _ := by
  have := CategoryTheory.Quotient.sound SaturatedRel
    (f₁ := isoPath (Equiv.refl f.1) h ≫ 𝟙 _) (f₂ := 𝟙 _) (Or.inr (Or.inl ⟨rfl, h, rfl, rfl⟩))
  rw [Category.comp_id, CategoryTheory.Functor.map_id] at this
  exact this

/-- A feed isomorphism followed by a mutation is the mutation of the composite bijection. -/
theorem isoHom_comp_mutationHom {f g l : IndexedFeed.{u}} (σ : f.1 ≃ g.1) (k : g.1)
    (μ : g.1 ≃ l.1) (hσ : f.2.IsIsomorphism g.2 σ) (hμ : g.2.IsMutation l.2 k μ)
    (hσμ : f.2.IsMutation l.2 (σ.symm k) (σ.trans μ)) :
    isoHom σ hσ ≫ mutationHom k μ hμ = mutationHom (σ.symm k) (σ.trans μ) hσμ :=
  ((Quotient.functor SaturatedRel).map_comp (isoPath σ hσ) (mutationPath k μ hμ)).symm.trans
    (CategoryTheory.Quotient.sound _
      (Or.inr (Or.inr (Or.inl ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩))))

/-- A mutation followed by a feed isomorphism is the mutation of the composite bijection. -/
theorem mutationHom_comp_isoHom {f g l : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (σ : g.1 ≃ l.1) (hμ : f.2.IsMutation g.2 k μ) (hσ : g.2.IsIsomorphism l.2 σ)
    (hμσ : f.2.IsMutation l.2 k (μ.trans σ)) :
    mutationHom k μ hμ ≫ isoHom σ hσ = mutationHom k (μ.trans σ) hμσ :=
  ((Quotient.functor SaturatedRel).map_comp (mutationPath k μ hμ) (isoPath σ hσ)).symm.trans
    (CategoryTheory.Quotient.sound _
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩)))))

/-- `μ_k μ_k = id`: a mutation followed by the mutation in the direction `μ k` given by the
inverse bijection is the identity. -/
theorem mutationHom_comp_mutationHom_symm {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (hμ : f.2.IsMutation g.2 k μ) (hμ' : g.2.IsMutation f.2 (μ k) μ.symm) :
    mutationHom k μ hμ ≫ mutationHom (μ k) μ.symm hμ' = 𝟙 _ := by
  have := CategoryTheory.Quotient.sound SaturatedRel
    (f₁ := mutationPath k μ hμ ≫ mutationPath (μ k) μ.symm hμ' ≫ 𝟙 _) (f₂ := 𝟙 _)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩)))))
  rw [Category.comp_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at this
  exact this

/-- The class of a feed isomorphism depends only on the bijection. -/
theorem isoHom_congr {f g : IndexedFeed.{u}} {σ τ : f.1 ≃ g.1} (e : σ = τ)
    (hσ : f.2.IsIsomorphism g.2 σ) (hτ : f.2.IsIsomorphism g.2 τ) : isoHom σ hσ = isoHom τ hτ := by
  subst e
  rfl

/-- The class of a mutation depends only on the direction and the bijection. -/
theorem mutationHom_congr {f g : IndexedFeed.{u}} {k k' : f.1} {μ μ' : f.1 ≃ g.1} (ek : k = k')
    (eμ : μ = μ') (h : f.2.IsMutation g.2 k μ) (h' : f.2.IsMutation g.2 k' μ') :
    mutationHom k μ h = mutationHom k' μ' h' := by
  subst ek eμ
  rfl

/-- The relation `σ ∘ μ_k = μ_{σ k} ∘ σ`: for a mutation `μ` of `f` in the direction `k` and
feed isomorphisms `σ`, `σ'` out of its source and its target, and a mutation `μ'` in the direction
`σ k` with `σ' ∘ μ = μ' ∘ σ` as bijections, `μ` followed by `σ'` is `σ` followed by `μ'`. -/
theorem mutationHom_comp_isoHom_eq {f g f' g' : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (σ : f.1 ≃ f'.1) (σ' : g.1 ≃ g'.1) (μ' : f'.1 ≃ g'.1) (hμ : f.2.IsMutation g.2 k μ)
    (hσ : f.2.IsIsomorphism f'.2 σ) (hσ' : g.2.IsIsomorphism g'.2 σ')
    (hμ' : f'.2.IsMutation g'.2 (σ k) μ') (e : μ.trans σ' = σ.trans μ') :
    mutationHom k μ hμ ≫ isoHom σ' hσ' = isoHom σ hσ ≫ mutationHom (σ k) μ' hμ' := by
  rw [mutationHom_comp_isoHom k μ σ' hμ hσ' (isMutation_of_isMutation_of_isIsomorphism hμ hσ'),
    isoHom_comp_mutationHom σ (σ k) μ' hσ hμ' (isMutation_of_isIsomorphism_of_isMutation hσ hμ')]
  exact mutationHom_congr (σ.symm_apply_apply k).symm e _ _

/-- Induction on the morphisms of the saturated cluster modular groupoid: every morphism is a
composite of classes of feed isomorphisms and of mutations. -/
theorem hom_induction {P : ∀ {x y : SaturatedModularGroupoid.{u}}, (x ⟶ y) → Prop}
    (id : ∀ x : SaturatedModularGroupoid.{u}, P (𝟙 x))
    (iso : ∀ {x : SaturatedModularGroupoid.{u}} {f g : IndexedFeed.{u}}
      (φ : x ⟶ SaturatedModularGroupoid.of f)
      (σ : f.1 ≃ g.1) (h : f.2.IsIsomorphism g.2 σ), P φ → P (φ ≫ isoHom σ h))
    (mutation : ∀ {x : SaturatedModularGroupoid.{u}} {f g : IndexedFeed.{u}}
      (φ : x ⟶ SaturatedModularGroupoid.of f)
      (k : f.1) (μ : f.1 ≃ g.1) (h : f.2.IsMutation g.2 k μ), P φ → P (φ ≫ mutationHom k μ h))
    {x y : SaturatedModularGroupoid.{u}} (φ : x ⟶ y) : P φ := by
  induction φ using CategoryTheory.Quotient.induction with
  | h p =>
    induction p using Paths.induction with
    | id => exact id _
    | comp p e ih =>
      rw [Functor.map_comp]
      rcases e with ⟨σ, h⟩ | ⟨⟨k, μ⟩, h⟩
      · exact iso _ σ h ih
      · exact mutation _ k μ h ih

/-- The class of a feed isomorphism is invertible, with inverse the class of the inverse
bijection. -/
theorem isoHom_comp_isoHom_symm {f g : IndexedFeed.{u}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) (h' : g.2.IsIsomorphism f.2 σ.symm) :
    isoHom σ h ≫ isoHom σ.symm h' = 𝟙 _ := by
  rw [isoHom_comp_isoHom σ σ.symm h h' (isIsomorphism_trans h h'),
    isoHom_congr (Equiv.self_trans_symm σ) _ (isIsomorphism_refl _), isoHom_refl]

/-- The saturated cluster modular groupoid is a groupoid: each of its morphisms is invertible. -/
theorem isIso_hom {x y : SaturatedModularGroupoid.{u}} (φ : x ⟶ y) : IsIso φ := by
  induction φ using hom_induction with
  | id x => infer_instance
  | iso φ σ h ih =>
    have : IsIso (isoHom σ h) := ⟨isoHom σ.symm (isIsomorphism_symm h),
      isoHom_comp_isoHom_symm σ h _, isoHom_comp_isoHom_symm σ.symm _ h⟩
    infer_instance
  | mutation φ k μ h ih =>
    have : IsIso (mutationHom k μ h) := ⟨mutationHom (μ k) μ.symm (isMutation_symm h),
      mutationHom_comp_mutationHom_symm k μ h _, by
      rw [mutationHom_congr (μ.symm_apply_apply k).symm μ.symm_symm.symm h
        (isMutation_symm (isMutation_symm h))]
      exact mutationHom_comp_mutationHom_symm (μ k) μ.symm _ _⟩
    infer_instance

end Groupoid

section Invariants

/-- The feed that an object of the groupoid is. -/
def feedOf (x : SaturatedModularGroupoid.{u}) : IndexedFeed.{u} :=
  x.as

/-- The multipliers of two feeds joined by a morphism of the groupoid take the same values. -/
theorem range_d_eq_of_hom {x y : SaturatedModularGroupoid.{u}} (φ : x ⟶ y) :
    Set.range (feedOf y).2.d = Set.range (feedOf x).2.d := by
  induction φ using hom_induction with
  | id x => rfl
  | @iso x f g φ σ h ih =>
    refine Eq.trans ?_ ih
    change Set.range g.2.d = Set.range f.2.d
    exact Set.ext fun c => ⟨fun ⟨a, ha⟩ => ⟨σ.symm a, by rw [← ha, ← h.2, σ.apply_symm_apply]⟩,
      fun ⟨a, ha⟩ => ⟨σ a, by rw [← ha, h.2]⟩⟩
  | @mutation x f g φ k μ h ih =>
    refine Eq.trans ?_ ih
    change Set.range g.2.d = Set.range f.2.d
    exact Set.ext fun c => ⟨fun ⟨a, ha⟩ => ⟨μ.symm a, by rw [← ha, ← h.1, μ.apply_symm_apply]⟩,
      fun ⟨a, ha⟩ => ⟨μ a, by rw [← ha, h.1]⟩⟩

/-- The feed on one point with multiplier `n + 1`; its matrix is zero. -/
def pointFeed (n : ℕ) : IndexedFeed.{0} :=
  ⟨FintypeCat.of PUnit,
    { ε := 0
      d := fun _ => n + 1
      d_pos := fun _ => by positivity
      skew := fun _ _ => by simp }⟩

/-- There is no morphism in the groupoid between the one-point feeds with multipliers `1` and
`2`: feed cluster transformations keep the multipliers. -/
theorem isEmpty_hom_pointFeed :
    IsEmpty (SaturatedModularGroupoid.of (pointFeed 0) ⟶
      SaturatedModularGroupoid.of (pointFeed 1)) := by
  refine ⟨fun φ => ?_⟩
  have h : Set.range (pointFeed 1).2.d = Set.range (pointFeed 0).2.d := range_d_eq_of_hom φ
  have h1 : (2 : ℚ) ∈ Set.range (pointFeed 1).2.d :=
    ⟨PUnit.unit, show ((1 : ℕ) : ℚ) + 1 = 2 by norm_num⟩
  rw [h] at h1
  obtain ⟨a, ha⟩ := h1
  have ha' : ((0 : ℕ) : ℚ) + 1 = 2 := ha
  norm_num at ha'

end Invariants

section Parity

/-- The weight of a letter: the class of one modulo two for a mutation of a feed with one index,
and zero for the other letters. -/
noncomputable def letterParity {f g : IndexedFeed.{u}} (e : f ⟶ g) : Multiplicative (ZMod 2) :=
  Sum.elim (fun _ => 1) (fun _ => if Nat.card f.1 = 1 then Multiplicative.ofAdd 1 else 1)
    (e : FeedStep f g)

/-- The functor that adds the weights of the letters of a formal composite. -/
noncomputable def pathParityFunctor :
    Paths IndexedFeed.{u} ⥤ SingleObj (Multiplicative (ZMod 2)) :=
  Paths.lift { obj := fun _ => SingleObj.star _, map := fun e => letterParity e }

/-- The number, modulo two, of the mutations of feeds with one index in a formal composite. -/
noncomputable def pathParity {x y : Paths IndexedFeed.{u}} (p : x ⟶ y) :
    Multiplicative (ZMod 2) :=
  pathParityFunctor.map p

/-- A feed isomorphism has weight zero. -/
theorem pathParity_isoPath {f g : IndexedFeed.{u}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) : pathParity (isoPath σ h) = 1 :=
  Paths.lift_toPath _ _

/-- A mutation has weight one if its feed has one index, and zero otherwise. -/
theorem pathParity_mutationPath {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) :
    pathParity (mutationPath k μ h) =
      if Nat.card f.1 = 1 then Multiplicative.ofAdd (1 : ZMod 2) else 1 :=
  Paths.lift_toPath _ _

/-- The weight of a composite is the sum of the weights. -/
theorem pathParity_comp {x y z : Paths IndexedFeed.{u}} (p : x ⟶ y) (q : y ⟶ z) :
    pathParity (p ≫ q) = pathParity p * pathParity q :=
  (pathParityFunctor.map_comp p q).trans (mul_comm (pathParity q) (pathParity p))

/-- The empty composite has weight zero. -/
theorem pathParity_id (x : Paths IndexedFeed.{u}) : pathParity (𝟙 x) = 1 :=
  pathParityFunctor.map_id x

/-- A composite `(σ ∘ μ) ^ n` on a feed with one index has the weight of `n` modulo two, and on
other feeds the weight zero. -/
theorem pathParity_of_isPolygonWalk {I : FintypeCat.{u}} [DecidableEq I] (i j : I) (n : ℕ) :
    ∀ (f g : RationalFeed I)
      (w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩),
      IsPolygonWalk i j n f g w →
        pathParity w = (if Nat.card I = 1 then Multiplicative.ofAdd (1 : ZMod 2) else 1) ^ n := by
  induction n with
  | zero =>
    rintro f g w ⟨rfl, rfl⟩
    exact pathParity_id _
  | succ n ih =>
    rintro f g w ⟨f', f'', hμ, hσ, r, hr, rfl⟩
    rw [pathParity_comp, pathParity_comp, ih _ _ _ hr, pathParity_isoPath,
      pathParity_mutationPath, one_mul, pow_succ, mul_comm]

/-- Two formal composites that are identified in the groupoid have the same weight. -/
theorem pathParity_eq_of_saturatedRel (x y : IndexedFeed.{u})
    (p q : (Paths.of IndexedFeed.{u}).obj x ⟶ (Paths.of IndexedFeed.{u}).obj y)
    (h : SaturatedRel (X := x) (Y := y) p q) : pathParity p = pathParity q := by
  have two : ∀ c : Multiplicative (ZMod 2), c * c = 1 := by decide
  rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ |
    ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
    ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, _, i, j, p', w, ⟨-, h2⟩, hw, rfl, rfl⟩
  · exact (pathParity_comp _ _).trans (by
      rw [pathParity_isoPath, pathParity_isoPath, pathParity_isoPath, mul_one])
  · exact (pathParity_comp _ _).trans (by
      rw [pathParity_isoPath, one_mul])
  · exact (pathParity_comp _ _).trans (by
      rw [pathParity_isoPath, pathParity_mutationPath, pathParity_mutationPath, one_mul,
        Nat.card_congr σ])
  · exact (pathParity_comp _ _).trans (by
      rw [pathParity_isoPath, pathParity_mutationPath, pathParity_mutationPath, mul_one])
  · refine (pathParity_comp _ _).trans (((congrArg _ (pathParity_comp _ _)).trans ?_).trans
      (pathParity_id _).symm)
    rw [pathParity_mutationPath, pathParity_mutationPath, Nat.card_congr μ.symm]
    exact (congrArg _ (mul_one _)).trans (two _)
  · refine Eq.trans ?_ (pathParity_id _).symm
    rw [pathParity_of_isPolygonWalk i j _ _ _ _ hw]
    by_cases hc : Nat.card x.1 = 1
    · have : Subsingleton x.1 := (Nat.card_eq_one_iff_unique.1 hc).1
      have hp : ((p' : ℕ) : ℤ) = 0 := by
        rw [Subsingleton.elim j i, ε_self] at h2
        linarith
      have hp' : p' = 0 := Fin.ext (show (p' : ℕ) = 0 by exact_mod_cast hp)
      subst hp'
      rw [if_pos hc]
      decide
    · rw [if_neg hc, one_pow]

/-- The number, modulo two, of the mutations of feeds with one index in a morphism of the
groupoid: it does not depend on the formal composite that gives the morphism. -/
noncomputable def parity {x y : SaturatedModularGroupoid.{u}} (φ : x ⟶ y) :
    Multiplicative (ZMod 2) :=
  (CategoryTheory.Quotient.lift SaturatedRel pathParityFunctor
    pathParity_eq_of_saturatedRel).map φ

/-- The identity has weight zero. -/
theorem parity_id (x : SaturatedModularGroupoid.{u}) : parity (𝟙 x) = 1 :=
  CategoryTheory.Functor.map_id _ _

/-- The class of a mutation of a feed with one index has weight one. -/
theorem parity_mutationHom {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) (hf : Nat.card f.1 = 1) :
    parity (mutationHom k μ h) = Multiplicative.ofAdd (1 : ZMod 2) :=
  (pathParity_mutationPath k μ h).trans (if_pos hf)

/-- The mutation of the one-point feed exists: its value is the one-point feed. -/
theorem isMutation_pointFeed (n : ℕ) :
    (pointFeed n).2.IsMutation (pointFeed n).2 PUnit.unit (Equiv.refl _) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ ha => absurd rfl ha⟩

/-- The mutation of the one-point feed is not the identity of the groupoid. -/
theorem mutationHom_pointFeed_ne_id (n : ℕ)
    (h : (pointFeed n).2.IsMutation (pointFeed n).2 PUnit.unit (Equiv.refl _)) :
    mutationHom (f := pointFeed n) (g := pointFeed n) PUnit.unit (Equiv.refl _) h ≠ 𝟙 _ := by
  intro e
  have h1 := parity_mutationHom (f := pointFeed n) (g := pointFeed n) PUnit.unit (Equiv.refl _) h
    (Nat.card_unique (α := PUnit))
  exact absurd (h1.symm.trans ((congrArg parity e).trans (parity_id _))) (by decide)

/-- The mutation of the one-point feed is an involution. -/
theorem mutationHom_pointFeed_comp_self (n : ℕ)
    (h : (pointFeed n).2.IsMutation (pointFeed n).2 PUnit.unit (Equiv.refl _)) :
    mutationHom (f := pointFeed n) (g := pointFeed n) PUnit.unit (Equiv.refl _) h ≫
      mutationHom (f := pointFeed n) (g := pointFeed n) PUnit.unit (Equiv.refl _) h = 𝟙 _ :=
  mutationHom_comp_mutationHom_symm (f := pointFeed n) (g := pointFeed n) PUnit.unit
    (Equiv.refl _) h h

end Parity

section Examples

/-- The feed with multipliers `1` of a skew-symmetric integer matrix on `Fin n`. -/
def skewFeed {n : ℕ} (ε : Fin n → Fin n → ℤ) (h : ∀ i j, ε i j = -ε j i) : IndexedFeed.{0} :=
  ⟨FintypeCat.of (Fin n),
    { ε := Matrix.of ε
      d := fun _ => 1
      d_pos := fun _ => one_pos
      skew := fun i j => by rw [Matrix.of_apply, Matrix.of_apply, h i j]; simp }⟩

/-- The feed of type `A₃` with the linear orientation `0 → 1 → 2`. -/
def linearA3 : IndexedFeed.{0} :=
  skewFeed ![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] (by decide)

/-- The feed of the oriented triangle `0 → 2 → 1 → 0`. -/
def cyclicA3 : IndexedFeed.{0} :=
  skewFeed ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] (by decide)

/-- The mutation of the linear feed of type `A₃` in the middle direction is the oriented
triangle, the mutation of the triangle in the same direction is the linear feed again, and the
two mutations compose to the identity of the groupoid. -/
theorem mutationHom_linearA3_cyclicA3 :
    ∃ (h : linearA3.2.IsMutation cyclicA3.2 (1 : Fin 3) (Equiv.refl (Fin 3)))
      (h' : cyclicA3.2.IsMutation linearA3.2 (1 : Fin 3) (Equiv.refl (Fin 3))),
      mutationHom (f := linearA3) (g := cyclicA3) (1 : Fin 3) (Equiv.refl (Fin 3)) h ≫
        mutationHom (f := cyclicA3) (g := linearA3) (1 : Fin 3) (Equiv.refl (Fin 3)) h' = 𝟙 _ := by
  have h : linearA3.2.IsMutation cyclicA3.2 (1 : Fin 3) (Equiv.refl (Fin 3)) := by
    refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
    · change ∀ a b : Fin 3, a = 1 ∨ b = 1 →
        (![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] : Fin 3 → Fin 3 → ℤ) a b =
          -(![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℤ) a b
      decide
    · change ∀ a b : Fin 3, a ≠ 1 → b ≠ 1 →
        (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℤ) a 1 *
          (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℤ) 1 b ≤ 0 →
        (![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] : Fin 3 → Fin 3 → ℤ) a b =
          (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℤ) a b
      decide
    · change ∀ a b : Fin 3, a ≠ 1 → b ≠ 1 →
        0 < (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℤ) a 1 *
          (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℤ) 1 b →
        (![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] : Fin 3 → Fin 3 → ℤ) a b =
          (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℤ) a b +
            |(![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℤ) a 1| *
              (![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] : Fin 3 → Fin 3 → ℤ) 1 b
      decide
  exact ⟨h, isMutation_symm (f := linearA3.2) (g := cyclicA3.2) h,
    mutationHom_comp_mutationHom_symm (f := linearA3) (g := cyclicA3) (1 : Fin 3)
      (Equiv.refl (Fin 3)) h _⟩

section Polygon

/-- An endomorphism of an object of the groupoid as an element of its monoid of endomorphisms,
in which `x * y` is `y` followed by `x`. -/
def toEnd {x : SaturatedModularGroupoid.{u}} (φ : x ⟶ x) : End x :=
  φ

/-- If the mutation `μ` of `f` in the direction `i` followed by the transposition `σ` of `i` and
`j` comes back to `f`, there is for every `n` a composite `(σ ∘ μ) ^ n` from `f` to `f`, and its
class is the `n`-th power of the class of `σ ∘ μ` in the monoid of endomorphisms of `f`. -/
theorem exists_isPolygonWalk {I : FintypeCat.{u}} [DecidableEq I] (f f' : RationalFeed I)
    (i j : I) (hμ : f.IsMutation f' i (Equiv.refl I))
    (hσ : f'.IsIsomorphism f (Equiv.swap i j)) (n : ℕ) :
    ∃ w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩,
      IsPolygonWalk i j n f f w ∧
        toEnd ((Quotient.functor SaturatedRel).map w) =
          toEnd (mutationHom (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
            isoHom (f := ⟨I, f'⟩) (g := ⟨I, f⟩) (Equiv.swap i j) hσ) ^ n := by
  induction n with
  | zero =>
    refine ⟨𝟙 _, ⟨rfl, rfl⟩, ?_⟩
    rw [pow_zero]
    exact CategoryTheory.Functor.map_id _ _
  | succ n ih =>
    obtain ⟨w, hw, e⟩ := ih
    refine ⟨mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
      isoPath (f := ⟨I, f'⟩) (g := ⟨I, f⟩) (Equiv.swap i j) hσ ≫ w,
      ⟨f', f, hμ, hσ, w, hw, rfl⟩, ?_⟩
    rw [pow_succ, ← e]
    exact ((Quotient.functor SaturatedRel).map_comp _ _).trans
      ((congrArg _ ((Quotient.functor SaturatedRel).map_comp _ _)).trans
        (Category.assoc _ _ _).symm)

/-- The `(h + 2)`-gon relation: if `ε i j = -(p * ε j i) = -p` in the feed `f`, and the mutation
of `f` in the direction `i` followed by the transposition of `i` and `j` comes back to `f`, then
the class `X` of this composite satisfies `X ^ (h + 2) = 1` in the monoid of endomorphisms of `f`
in the groupoid, where `h = 2, 3, 4, 6` for `p = 0, 1, 2, 3`. -/
theorem polygon_pow_eq_one {I : FintypeCat.{u}} [hI : DecidableEq I] (f f' : RationalFeed I)
    (i j : I) (p : Fin 4) (hp : f.ε i j = -((p : ℤ) * f.ε j i) ∧ f.ε i j = -(p : ℤ))
    (hμ : f.IsMutation f' i (Equiv.refl I)) (hσ : f'.IsIsomorphism f (Equiv.swap i j)) :
    toEnd (mutationHom (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
      isoHom (f := ⟨I, f'⟩) (g := ⟨I, f⟩) (Equiv.swap i j) hσ) ^ (![2, 3, 4, 6] p + 2) = 1 := by
  obtain ⟨w, hw, e⟩ := exists_isPolygonWalk f f' i j hμ hσ (![2, 3, 4, 6] p + 2)
  rw [← e]
  have := CategoryTheory.Quotient.sound SaturatedRel (f₁ := w ≫ 𝟙 _) (f₂ := 𝟙 _)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hI, i, j, p, w, hp, hw, rfl, rfl⟩)))))
  rw [Category.comp_id, CategoryTheory.Functor.map_id] at this
  exact this

/-- The feed of type `A₂` with `ε 0 1 = -1` and `ε 1 0 = 1`. -/
def feedA2 : IndexedFeed.{0} :=
  skewFeed ![![0, -1], ![1, 0]] (by decide)

/-- The feed of type `A₂` with `ε 0 1 = 1` and `ε 1 0 = -1`. -/
def feedA2' : IndexedFeed.{0} :=
  skewFeed ![![0, 1], ![-1, 0]] (by decide)

/-- The transposition of the two elements of `Fin 2`. -/
def swap01 : Fin 2 ≃ Fin 2 :=
  Equiv.swap 0 1

/-- The pentagon relation: the mutation of the feed of type `A₂` in the direction `0`, followed
by the transposition of its two indices, is an endomorphism `X` of the feed in the groupoid with
`X ^ 5 = 1`. -/
theorem pentagon_feedA2 :
    ∃ (hμ : feedA2.2.IsMutation feedA2'.2 (0 : Fin 2) (Equiv.refl (Fin 2)))
      (hσ : feedA2'.2.IsIsomorphism feedA2.2 swap01),
      toEnd (mutationHom (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ ≫
        isoHom (f := feedA2') (g := feedA2) swap01 hσ) ^ 5 = 1 := by
  have hμ : feedA2.2.IsMutation feedA2'.2 (0 : Fin 2) (Equiv.refl (Fin 2)) := by
    refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
    · change ∀ a b : Fin 2, a = 0 ∨ b = 0 →
        (![![0, 1], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a b =
          -(![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) a b
      decide
    · change ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 →
        (![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) a 0 *
          (![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) 0 b ≤ 0 →
        (![![0, 1], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a b =
          (![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) a b
      decide
    · change ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 →
        0 < (![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) a 0 *
          (![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) 0 b →
        (![![0, 1], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a b =
          (![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) a b +
            |(![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) a 0| *
              (![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ) 0 b
      decide
  have hσ : feedA2'.2.IsIsomorphism feedA2.2 swap01 := by
    refine ⟨?_, fun _ => rfl⟩
    change ∀ a b : Fin 2, (![![0, -1], ![1, 0]] : Fin 2 → Fin 2 → ℤ)
      (Equiv.swap (0 : Fin 2) 1 a) (Equiv.swap (0 : Fin 2) 1 b) =
        (![![0, 1], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a b
    decide
  exact ⟨hμ, hσ, @polygon_pow_eq_one (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) feedA2.2
    feedA2'.2 (0 : Fin 2) (1 : Fin 2) 1 (by decide) hμ hσ⟩

end Polygon

end Examples

section Group

/-- The saturated cluster modular group of `i` is the group of automorphisms of `i` in the
saturated cluster modular groupoid on all feeds. -/
noncomputable def toAut (i : IndexedFeed.{u}) :
    saturatedModularGroup i ≃* Aut (SaturatedModularGroupoid.of i) :=
  (ObjectProperty.fullyFaithfulι _).autMulEquivOfFullyFaithful _

/-- The product `x * y` of the group is `y` followed by `x`. -/
theorem toAut_mul_hom (i : IndexedFeed.{u}) (x y : saturatedModularGroup i) :
    (toAut i (x * y)).hom = (toAut i y).hom ≫ (toAut i x).hom := by
  rw [map_mul]
  rfl

/-- The saturated cluster modular group of the one-point feed has an element of order two, the
class of the mutation. -/
theorem exists_ne_one_mul_self_eq_one_pointFeed (n : ℕ) :
    ∃ x : saturatedModularGroup (pointFeed n), x ≠ 1 ∧ x * x = 1 := by
  have h := isMutation_pointFeed n
  have hm := mutationHom_pointFeed_comp_self n h
  let m : Aut (SaturatedModularGroupoid.of (pointFeed n)) :=
    ⟨mutationHom (f := pointFeed n) (g := pointFeed n) PUnit.unit (Equiv.refl _) h,
      mutationHom (f := pointFeed n) (g := pointFeed n) PUnit.unit (Equiv.refl _) h, hm, hm⟩
  refine ⟨(toAut (pointFeed n)).symm m, fun e => ?_, ?_⟩
  · have e' : m = 1 := by
      rw [← (toAut (pointFeed n)).apply_symm_apply m, e, map_one]
    exact mutationHom_pointFeed_ne_id n h (congrArg Iso.hom e')
  · rw [← map_mul]
    have : m * m = 1 := Iso.ext hm
    rw [this, map_one]

/-- Every morphism of the groupoid out of the one-point feed is the class of one letter: a feed
isomorphism or a mutation. -/
theorem hom_pointFeed_eq (n : ℕ) {g : IndexedFeed.{0}}
    (φ : SaturatedModularGroupoid.of (pointFeed n) ⟶ SaturatedModularGroupoid.of g) :
    ∃ σ : PUnit ≃ g.1,
      (∃ h : (pointFeed n).2.IsIsomorphism g.2 σ, φ = isoHom (f := pointFeed n) σ h) ∨
        ∃ h : (pointFeed n).2.IsMutation g.2 PUnit.unit σ,
          φ = mutationHom (f := pointFeed n) PUnit.unit σ h := by
  have key : ∀ {x y : SaturatedModularGroupoid.{0}} (ψ : x ⟶ y)
      (e : x = SaturatedModularGroupoid.of (pointFeed n)),
      ∃ σ : PUnit ≃ (feedOf y).1,
        (∃ h : (pointFeed n).2.IsIsomorphism (feedOf y).2 σ,
          eqToHom e.symm ≫ ψ = isoHom (f := pointFeed n) (g := feedOf y) σ h) ∨
          ∃ h : (pointFeed n).2.IsMutation (feedOf y).2 PUnit.unit σ,
            eqToHom e.symm ≫ ψ = mutationHom (f := pointFeed n) (g := feedOf y) PUnit.unit σ h := by
    intro x y ψ
    induction ψ using hom_induction with
    | id x =>
      intro e
      subst e
      exact ⟨Equiv.refl _, Or.inl ⟨isIsomorphism_refl _,
        (Category.comp_id _).trans (isoHom_refl (pointFeed n) _).symm⟩⟩
    | @iso x f g φ σ h ih =>
      intro e
      subst e
      obtain ⟨τ, ⟨hτ, eτ⟩ | ⟨hτ, eτ⟩⟩ := ih rfl
      · refine ⟨τ.trans σ, Or.inl ⟨isIsomorphism_trans hτ h, ?_⟩⟩
        rw [← Category.assoc, eτ]
        exact isoHom_comp_isoHom (f := pointFeed n) τ σ hτ h _
      · refine ⟨τ.trans σ, Or.inr ⟨isMutation_of_isMutation_of_isIsomorphism hτ h, ?_⟩⟩
        rw [← Category.assoc, eτ]
        exact mutationHom_comp_isoHom (f := pointFeed n) PUnit.unit τ σ hτ h _
    | @mutation x f g φ k μ h ih =>
      intro e
      subst e
      obtain ⟨τ, ⟨hτ, eτ⟩ | ⟨hτ, eτ⟩⟩ := ih rfl
      · refine ⟨τ.trans μ, Or.inr ⟨isMutation_of_isIsomorphism_of_isMutation hτ h, ?_⟩⟩
        rw [← Category.assoc, eτ]
        exact isoHom_comp_mutationHom (f := pointFeed n) τ k μ hτ h _
      · have hk : k = τ PUnit.unit := (τ.apply_symm_apply k).symm
        have h' : (pointFeed n).2.IsIsomorphism g.2 (τ.trans μ) :=
          ⟨fun a b => (ε_self g.2 (μ (τ PUnit.unit))).trans rfl,
            fun a => (h.1 (τ a)).trans (hτ.1 a)⟩
        have hs : f.2.IsMutation (pointFeed n).2 (τ PUnit.unit) τ.symm := isMutation_symm hτ
        have e1 : mutationHom k μ h = mutationHom (g := pointFeed n) (τ PUnit.unit) τ.symm hs ≫
            isoHom (f := pointFeed n) (τ.trans μ) h' := by
          rw [mutationHom_comp_isoHom (g := pointFeed n) (τ PUnit.unit) τ.symm (τ.trans μ) hs h'
            (isMutation_of_isMutation_of_isIsomorphism hs h')]
          exact mutationHom_congr hk
            (Equiv.ext fun a => (congrArg μ (τ.apply_symm_apply a)).symm) _ _
        refine ⟨τ.trans μ, Or.inl ⟨h', ?_⟩⟩
        rw [← Category.assoc, eτ, e1]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (fun t => t ≫ isoHom (f := pointFeed n) (τ.trans μ) h')
            (mutationHom_comp_mutationHom_symm (f := pointFeed n) PUnit.unit τ hτ hs)).trans
              (Category.id_comp _))
  obtain ⟨σ, ⟨hσ, e⟩ | ⟨hσ, e⟩⟩ := key φ rfl
  · exact ⟨σ, Or.inl ⟨hσ, (Category.id_comp φ).symm.trans e⟩⟩
  · exact ⟨σ, Or.inr ⟨hσ, (Category.id_comp φ).symm.trans e⟩⟩

/-- The saturated cluster modular group of the one-point feed has two elements: the identity and
the class of the mutation. -/
theorem card_saturatedModularGroup_pointFeed (n : ℕ) :
    Nat.card (saturatedModularGroup (pointFeed n)) = 2 := by
  rw [Nat.card_congr (toAut (pointFeed n)).toEquiv]
  have h := isMutation_pointFeed n
  have hm := mutationHom_pointFeed_comp_self n h
  let m : Aut (SaturatedModularGroupoid.of (pointFeed n)) :=
    ⟨mutationHom (f := pointFeed n) (g := pointFeed n) PUnit.unit (Equiv.refl _) h,
      mutationHom (f := pointFeed n) (g := pointFeed n) PUnit.unit (Equiv.refl _) h, hm, hm⟩
  refine Nat.card_eq_two_iff.2 ⟨1, m, fun e => mutationHom_pointFeed_ne_id n h
    (congrArg Iso.hom e).symm, Set.eq_univ_of_forall fun a => ?_⟩
  obtain ⟨σ, ⟨hσ, e⟩ | ⟨hσ, e⟩⟩ := hom_pointFeed_eq n a.hom
  · refine Or.inl (Iso.ext ?_)
    rw [e, isoHom_congr (Subsingleton.elim σ (Equiv.refl _)) hσ (isIsomorphism_refl _)]
    exact isoHom_refl (pointFeed n) _
  · refine Or.inr (Iso.ext ?_)
    rw [e]
    exact mutationHom_congr rfl (Subsingleton.elim σ (Equiv.refl _)) hσ h

/-- The saturated cluster modular group of the one-point feed is not trivial. -/
theorem nontrivial_saturatedModularGroup_pointFeed (n : ℕ) :
    Nontrivial (saturatedModularGroup (pointFeed n)) := by
  obtain ⟨x, hx, -⟩ := exists_ne_one_mul_self_eq_one_pointFeed n
  exact ⟨⟨x, 1, hx⟩⟩

end Group

section Orientation

variable {I I' : Type u} [Finite I] [Finite I']

/-- The index `k` and one other index `a` are all the indices of the feed `f`, with `ε k a = c`
and `ε a k = -c`. -/
def IsA2At (f : RationalFeed I) (k : I) (c : ℤ) : Prop :=
  ∃ a, a ≠ k ∧ (∀ b, b = k ∨ b = a) ∧ f.ε k a = c ∧ f.ε a k = -c

/-- A feed is not at once of the two orientations at `k`. -/
theorem not_isA2At_neg_one {f : RationalFeed I} {k : I} (h : IsA2At f k 1) :
    ¬ IsA2At f k (-1) := by
  obtain ⟨a, -, -, h1, -⟩ := h
  rintro ⟨b, hb, hall, h1', -⟩
  rcases hall a with e | e
  · rw [e, ε_self] at h1
    exact absurd h1 (by norm_num)
  · rw [e] at h1
    rw [h1] at h1'
    exact absurd h1' (by norm_num)

/-- A feed isomorphism keeps the orientation at corresponding indices. -/
theorem isA2At_isIsomorphism {f : RationalFeed I} {g : RationalFeed I'} {σ : I ≃ I'}
    (h : f.IsIsomorphism g σ) (k : I) (c : ℤ) : IsA2At g (σ k) c ↔ IsA2At f k c := by
  constructor
  · rintro ⟨a, ha, hall, h1, h2⟩
    refine ⟨σ.symm a, fun e => ha (by rw [← e, σ.apply_symm_apply]), fun b => ?_, ?_, ?_⟩
    · rcases hall (σ b) with e | e
      · exact Or.inl (σ.injective e)
      · exact Or.inr (by rw [← e, σ.symm_apply_apply])
    · rw [← h.1, σ.apply_symm_apply]
      exact h1
    · rw [← h.1, σ.apply_symm_apply]
      exact h2
  · rintro ⟨a, ha, hall, h1, h2⟩
    refine ⟨σ a, fun e => ha (σ.injective e), fun b => ?_, ?_, ?_⟩
    · rcases hall (σ.symm b) with e | e
      · exact Or.inl (by rw [← e, σ.apply_symm_apply])
      · exact Or.inr (by rw [← e, σ.apply_symm_apply])
    · rw [h.1]
      exact h1
    · rw [h.1]
      exact h2

/-- A mutation in the direction `k` reverses the orientation at `k`. -/
theorem isA2At_isMutation {f : RationalFeed I} {g : RationalFeed I'} {k : I} {μ : I ≃ I'}
    (h : f.IsMutation g k μ) (c : ℤ) : IsA2At g (μ k) c ↔ IsA2At f k (-c) := by
  have e1 : ∀ a, g.ε (μ k) (μ a) = -f.ε k a := fun a => h.2.1 k a (Or.inl rfl)
  have e2 : ∀ a, g.ε (μ a) (μ k) = -f.ε a k := fun a => h.2.1 a k (Or.inr rfl)
  constructor
  · rintro ⟨a, ha, hall, h1, h2⟩
    have e1' := e1 (μ.symm a)
    have e2' := e2 (μ.symm a)
    rw [μ.apply_symm_apply] at e1' e2'
    refine ⟨μ.symm a, fun e => ha (by rw [← e, μ.apply_symm_apply]), fun b => ?_, ?_, ?_⟩
    · rcases hall (μ b) with e | e
      · exact Or.inl (μ.injective e)
      · exact Or.inr (by rw [← e, μ.symm_apply_apply])
    · linarith
    · linarith
  · rintro ⟨a, ha, hall, h1, h2⟩
    refine ⟨μ a, fun e => ha (μ.injective e), fun b => ?_, ?_, ?_⟩
    · rcases hall (μ.symm b) with e | e
      · exact Or.inl (by rw [← e, μ.apply_symm_apply])
      · exact Or.inr (by rw [← e, μ.apply_symm_apply])
    · rw [e1, h1, neg_neg]
    · rw [e2, h2, neg_neg]

open Classical in
/-- The weight of a mutation of the feed `f` in the direction `k`, an integer modulo five: `1`
if `f` has two indices `k`, `a` with `ε k a = -1` and `ε a k = 1`, and `-1` if it has two indices
`k`, `a` with `ε k a = 1` and `ε a k = -1`, and `0` for the other feeds. -/
noncomputable def mutationWeight (f : RationalFeed I) (k : I) : Multiplicative (ZMod 5) :=
  if IsA2At f k (-1) then Multiplicative.ofAdd 1
  else if IsA2At f k 1 then Multiplicative.ofAdd (-1) else 1

/-- A feed isomorphism keeps the weight of the mutations at corresponding indices. -/
theorem mutationWeight_isIsomorphism {f : RationalFeed I} {g : RationalFeed I'} {σ : I ≃ I'}
    (h : f.IsIsomorphism g σ) (k : I) : mutationWeight g (σ k) = mutationWeight f k := by
  classical
  unfold mutationWeight
  simp only [isA2At_isIsomorphism h]

/-- The mutation back has the opposite weight. -/
theorem mutationWeight_isMutation {f : RationalFeed I} {g : RationalFeed I'} {k : I} {μ : I ≃ I'}
    (h : f.IsMutation g k μ) : mutationWeight g (μ k) = (mutationWeight f k)⁻¹ := by
  classical
  unfold mutationWeight
  simp only [isA2At_isMutation h, neg_neg]
  by_cases h1 : IsA2At f k 1
  · rw [if_pos h1, if_neg (not_isA2At_neg_one h1), if_pos h1, ofAdd_neg, inv_inv]
  · by_cases h2 : IsA2At f k (-1)
    · rw [if_neg h1, if_pos h2, if_pos h2, ofAdd_neg]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, inv_one]

/-- A round of a polygon walk with `i ≠ j` keeps the weight of the mutation in the direction
`i`. -/
theorem mutationWeight_round {f f' f'' : RationalFeed I} [DecidableEq I] {i j : I} (hij : i ≠ j)
    (hμ : f.IsMutation f' i (Equiv.refl I)) (hσ : f'.IsIsomorphism f'' (Equiv.swap i j)) :
    mutationWeight f'' i = mutationWeight f i := by
  have e1 : f''.ε i j = -f.ε j i := by
    have h1 := hσ.1 j i
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left] at h1
    exact h1.trans (hμ.2.1 j i (Or.inr rfl))
  have e2 : f''.ε j i = -f.ε i j := by
    have h1 := hσ.1 i j
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left] at h1
    exact h1.trans (hμ.2.1 i j (Or.inl rfl))
  have key : ∀ c, IsA2At f'' i c ↔ IsA2At f i c := by
    intro c
    constructor
    · rintro ⟨a, ha, hall, h1, h2⟩
      obtain rfl : j = a := (hall j).resolve_left hij.symm
      exact ⟨j, ha, hall, by linarith, by linarith⟩
    · rintro ⟨a, ha, hall, h1, h2⟩
      obtain rfl : j = a := (hall j).resolve_left hij.symm
      exact ⟨j, ha, hall, by linarith, by linarith⟩
  classical
  unfold mutationWeight
  simp only [key]

/-- A round of a polygon walk with `i = j` inverts the weight of the mutation in the direction
`i`. -/
theorem mutationWeight_round_self {f f' f'' : RationalFeed I} [DecidableEq I] {i : I}
    (hμ : f.IsMutation f' i (Equiv.refl I)) (hσ : f'.IsIsomorphism f'' (Equiv.swap i i)) :
    mutationWeight f'' i = (mutationWeight f i)⁻¹ := by
  have h1 := mutationWeight_isIsomorphism hσ i
  rw [Equiv.swap_apply_left] at h1
  rw [h1]
  exact mutationWeight_isMutation hμ

end Orientation

section OrientationFunctor

/-- The weight of a letter: the weight of the mutation for a mutation, zero for a feed
isomorphism. -/
noncomputable def letterOrientation {f g : IndexedFeed.{u}} (e : f ⟶ g) :
    Multiplicative (ZMod 5) :=
  Sum.elim (fun _ => 1) (fun kμ => mutationWeight f.2 kμ.1.1) (e : FeedStep f g)

/-- The functor that adds the weights of the letters of a formal composite. -/
noncomputable def pathOrientationFunctor :
    Paths IndexedFeed.{u} ⥤ SingleObj (Multiplicative (ZMod 5)) :=
  Paths.lift { obj := fun _ => SingleObj.star _, map := fun e => letterOrientation e }

/-- The sum, modulo five, of the weights of the mutations in a formal composite. -/
noncomputable def pathOrientation {x y : Paths IndexedFeed.{u}} (p : x ⟶ y) :
    Multiplicative (ZMod 5) :=
  pathOrientationFunctor.map p

/-- A feed isomorphism has weight zero. -/
theorem pathOrientation_isoPath {f g : IndexedFeed.{u}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) : pathOrientation (isoPath σ h) = 1 :=
  Paths.lift_toPath _ _

/-- A mutation has its weight. -/
theorem pathOrientation_mutationPath {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) :
    pathOrientation (mutationPath k μ h) = mutationWeight f.2 k :=
  Paths.lift_toPath _ _

/-- The weight of a composite is the sum of the weights. -/
theorem pathOrientation_comp {x y z : Paths IndexedFeed.{u}} (p : x ⟶ y) (q : y ⟶ z) :
    pathOrientation (p ≫ q) = pathOrientation p * pathOrientation q :=
  (pathOrientationFunctor.map_comp p q).trans (mul_comm (pathOrientation q) (pathOrientation p))

/-- The empty composite has weight zero. -/
theorem pathOrientation_id (x : Paths IndexedFeed.{u}) : pathOrientation (𝟙 x) = 1 :=
  pathOrientationFunctor.map_id x

/-- A composite `(σ ∘ μ) ^ n` with `i ≠ j` has `n` times the weight of its first mutation. -/
theorem pathOrientation_of_isPolygonWalk {I : FintypeCat.{u}} [DecidableEq I] {i j : I}
    (hij : i ≠ j) (n : ℕ) :
    ∀ (f g : RationalFeed I)
      (w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩),
      IsPolygonWalk i j n f g w → pathOrientation w = mutationWeight f i ^ n := by
  induction n with
  | zero =>
    rintro f g w ⟨rfl, rfl⟩
    exact pathOrientation_id _
  | succ n ih =>
    rintro f g w ⟨f', f'', hμ, hσ, r, hr, rfl⟩
    rw [pathOrientation_comp, pathOrientation_comp, ih _ _ _ hr, pathOrientation_isoPath,
      pathOrientation_mutationPath, one_mul, mutationWeight_round hij hμ hσ, pow_succ, mul_comm]

/-- A composite `(σ ∘ μ) ^ n` with `i = j` has weight zero for even `n`, and the weight of its
first mutation for odd `n`. -/
theorem pathOrientation_of_isPolygonWalk_self {I : FintypeCat.{u}} [DecidableEq I] (i : I)
    (n : ℕ) :
    ∀ (f g : RationalFeed I)
      (w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩),
      IsPolygonWalk i i n f g w →
        pathOrientation w = if Even n then 1 else mutationWeight f i := by
  induction n with
  | zero =>
    rintro f g w ⟨rfl, rfl⟩
    exact pathOrientation_id _
  | succ n ih =>
    rintro f g w ⟨f', f'', hμ, hσ, r, hr, rfl⟩
    rw [pathOrientation_comp, pathOrientation_comp, ih _ _ _ hr, pathOrientation_isoPath,
      pathOrientation_mutationPath, one_mul, mutationWeight_round_self hμ hσ]
    by_cases hn : Even n
    · rw [if_pos hn, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hn), mul_one]
    · rw [if_neg hn, if_pos (Nat.even_add_one.2 hn), mul_inv_cancel]

/-- Two formal composites that are identified in the groupoid have the same weight. -/
theorem pathOrientation_eq_of_saturatedRel (x y : IndexedFeed.{u})
    (p q : (Paths.of IndexedFeed.{u}).obj x ⟶ (Paths.of IndexedFeed.{u}).obj y)
    (h : SaturatedRel (X := x) (Y := y) p q) : pathOrientation p = pathOrientation q := by
  rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ |
    ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
    ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, _, i, j, p', w, ⟨-, h2⟩, hw, rfl, rfl⟩
  · exact (pathOrientation_comp _ _).trans (by
      rw [pathOrientation_isoPath, pathOrientation_isoPath, pathOrientation_isoPath, mul_one])
  · exact (pathOrientation_comp _ _).trans (by
      rw [pathOrientation_isoPath, one_mul])
  · refine (pathOrientation_comp _ _).trans ?_
    rw [pathOrientation_isoPath, pathOrientation_mutationPath, pathOrientation_mutationPath,
      one_mul, ← mutationWeight_isIsomorphism hσ (σ.symm k), σ.apply_symm_apply]
  · exact (pathOrientation_comp _ _).trans (by
      rw [pathOrientation_isoPath, pathOrientation_mutationPath, pathOrientation_mutationPath,
        mul_one])
  · refine (pathOrientation_comp _ _).trans
      (((congrArg _ (pathOrientation_comp _ _)).trans ?_).trans (pathOrientation_id _).symm)
    rw [pathOrientation_mutationPath, pathOrientation_mutationPath,
      mutationWeight_isMutation hμ]
    exact (congrArg _ (mul_one _)).trans (mul_inv_cancel _)
  · refine Eq.trans ?_ (pathOrientation_id _).symm
    by_cases hij : i = j
    · subst hij
      rw [pathOrientation_of_isPolygonWalk_self i _ _ _ _ hw]
      have hp : ((p' : ℕ) : ℤ) = 0 := by
        rw [ε_self] at h2
        linarith
      have hp' : p' = 0 := Fin.ext (show (p' : ℕ) = 0 by exact_mod_cast hp)
      subst hp'
      exact if_pos (by decide)
    · rw [pathOrientation_of_isPolygonWalk hij _ _ _ _ hw]
      classical
      unfold mutationWeight
      by_cases hA : IsA2At x.2 i (-1)
      · rw [if_pos hA]
        obtain ⟨a, ha, hall, h1, -⟩ := hA
        obtain rfl : j = a := (hall j).resolve_left (Ne.symm hij)
        have hp : ((p' : ℕ) : ℤ) = 1 := by linarith
        have hp' : p' = 1 := Fin.ext (show (p' : ℕ) = 1 by exact_mod_cast hp)
        subst hp'
        decide
      · rw [if_neg hA]
        by_cases hB : IsA2At x.2 i 1
        · obtain ⟨a, ha, hall, h1, -⟩ := hB
          obtain rfl : j = a := (hall j).resolve_left (Ne.symm hij)
          have hp : (0 : ℤ) ≤ ((p' : ℕ) : ℤ) := Int.natCast_nonneg _
          linarith
        · rw [if_neg hB, one_pow]

/-- The sum, modulo five, of the weights of the mutations in a morphism of the groupoid: it does
not depend on the formal composite that gives the morphism. -/
noncomputable def orientation {x y : SaturatedModularGroupoid.{u}} (φ : x ⟶ y) :
    Multiplicative (ZMod 5) :=
  (CategoryTheory.Quotient.lift SaturatedRel pathOrientationFunctor
    pathOrientation_eq_of_saturatedRel).map φ

/-- The identity has weight zero. -/
theorem orientation_id (x : SaturatedModularGroupoid.{u}) : orientation (𝟙 x) = 1 :=
  CategoryTheory.Functor.map_id _ _

/-- The weight of a composite of morphisms is the sum of the weights. -/
theorem orientation_comp {x y z : SaturatedModularGroupoid.{u}} (φ : x ⟶ y) (ψ : y ⟶ z) :
    orientation (φ ≫ ψ) = orientation φ * orientation ψ :=
  (CategoryTheory.Functor.map_comp _ φ ψ).trans (mul_comm (orientation ψ) (orientation φ))

/-- The class of a feed isomorphism has weight zero. -/
theorem orientation_isoHom {f g : IndexedFeed.{u}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) : orientation (isoHom σ h) = 1 :=
  pathOrientation_isoPath σ h

/-- The class of a mutation has the weight of the mutation. -/
theorem orientation_mutationHom {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) : orientation (mutationHom k μ h) = mutationWeight f.2 k :=
  pathOrientation_mutationPath k μ h

end OrientationFunctor

section Pentagon

/-- In a feed with exactly two indices `i`, `j`, where `ε i j = -1` and `ε j i = 1`, the pentagon
element, the mutation in the direction `i` followed by the transposition of `i` and `j`, has
order exactly five in the monoid of endomorphisms of the feed in the groupoid: the
identifications do not collapse it. -/
theorem orderOf_pentagon {I : FintypeCat.{u}} [DecidableEq I] (f f' : RationalFeed I) (i j : I)
    (hij : i ≠ j) (hA : IsA2At f i (-1)) (hμ : f.IsMutation f' i (Equiv.refl I))
    (hσ : f'.IsIsomorphism f (Equiv.swap i j)) :
    orderOf (toEnd (mutationHom (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
      isoHom (f := ⟨I, f'⟩) (g := ⟨I, f⟩) (Equiv.swap i j) hσ)) = 5 := by
  have hp : f.ε i j = -(((1 : Fin 4) : ℕ) * f.ε j i) ∧ f.ε i j = -(((1 : Fin 4) : ℕ) : ℤ) := by
    obtain ⟨a, -, hall, h1, h2⟩ := hA
    obtain rfl : j = a := (hall j).resolve_left (Ne.symm hij)
    rw [h1, h2]
    norm_num
  have h5 := polygon_pow_eq_one f f' i j 1 hp hμ hσ
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine orderOf_eq_prime h5 fun e => ?_
  have h1 : orientation (mutationHom (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
      isoHom (f := ⟨I, f'⟩) (g := ⟨I, f⟩) (Equiv.swap i j) hσ) = Multiplicative.ofAdd 1 := by
    rw [orientation_comp, orientation_isoHom, orientation_mutationHom, mul_one]
    classical
    unfold mutationWeight
    exact if_pos hA
  have h2 : orientation (mutationHom (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
      isoHom (f := ⟨I, f'⟩) (g := ⟨I, f⟩) (Equiv.swap i j) hσ) = 1 :=
    (congrArg orientation e).trans (orientation_id _)
  exact absurd (h1.symm.trans h2) (by decide)

/-- The pentagon element of the feed of type `A₂` has order exactly five. -/
theorem orderOf_pentagon_feedA2 :
    ∃ (hμ : feedA2.2.IsMutation feedA2'.2 (0 : Fin 2) (Equiv.refl (Fin 2)))
      (hσ : feedA2'.2.IsIsomorphism feedA2.2 swap01),
      orderOf (toEnd (mutationHom (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ ≫
        isoHom (f := feedA2') (g := feedA2) swap01 hσ)) = 5 := by
  obtain ⟨hμ, hσ, -⟩ := pentagon_feedA2
  exact ⟨hμ, hσ, @orderOf_pentagon (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) feedA2.2
    feedA2'.2 (0 : Fin 2) (1 : Fin 2) (by decide)
    ⟨(1 : Fin 2), (by decide : (1 : Fin 2) ≠ 0), (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1), rfl,
      rfl⟩ hμ hσ⟩

/-- An endomorphism of a feed in the groupoid is the class of an element of the saturated
cluster modular group, of the same order. -/
theorem exists_orderOf_eq (i : IndexedFeed.{u})
    (φ : SaturatedModularGroupoid.of i ⟶ SaturatedModularGroupoid.of i) :
    ∃ x : saturatedModularGroup i, (toAut i x).hom = φ ∧ orderOf x = orderOf (toEnd φ) := by
  have := isIso_hom φ
  obtain ⟨a, rfl⟩ : ∃ a : Aut (SaturatedModularGroupoid.of i), a.hom = φ := ⟨asIso φ, rfl⟩
  refine ⟨(toAut i).symm a, ?_, ?_⟩
  · rw [MulEquiv.apply_symm_apply]
  · rw [← MulEquiv.orderOf_eq (toAut i), MulEquiv.apply_symm_apply,
      ← MulEquiv.orderOf_eq (Aut.unitsEndEquivAut _).symm, ← orderOf_units]
    rfl

/-- The saturated cluster modular group of the feed of type `A₂` has an element of order five,
the class of the pentagon element. -/
theorem exists_orderOf_eq_five_feedA2 : ∃ x : saturatedModularGroup feedA2, orderOf x = 5 := by
  obtain ⟨hμ, hσ, h⟩ := orderOf_pentagon_feedA2
  obtain ⟨x, -, hx⟩ := exists_orderOf_eq feedA2 (mutationHom (f := feedA2) (g := feedA2')
    (0 : Fin 2) (Equiv.refl (Fin 2)) hμ ≫ isoHom (f := feedA2') (g := feedA2) swap01 hσ)
  exact ⟨x, hx.trans h⟩

end Pentagon

section PolygonWalk

/-- One round of a polygon: the mutation in the direction `i` with the identity bijection,
followed by the transposition of `i` and `j`, as a morphism of the groupoid. -/
def roundHom {I : FintypeCat.{u}} {hI : DecidableEq I} (i j : I) {f f' f'' : RationalFeed I}
    (hμ : f.IsMutation f' i (Equiv.refl I)) (hσ : f'.IsIsomorphism f'' (Equiv.swap i j)) :
    SaturatedModularGroupoid.of ⟨I, f⟩ ⟶ SaturatedModularGroupoid.of ⟨I, f''⟩ :=
  mutationHom (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
    isoHom (f := ⟨I, f'⟩) (g := ⟨I, f''⟩) (Equiv.swap i j) hσ

/-- The `(h + 2)`-gon relation through any feeds: if `ε i j = -(p * ε j i) = -p` in the feed
`f`, the class in the groupoid of every composite `(σ ∘ μ) ^ (h + 2)` from `f` to `f` is the
identity of `f`, where `h = 2, 3, 4, 6` for `p = 0, 1, 2, 3`. -/
theorem map_eq_id_of_isPolygonWalk {I : FintypeCat.{u}} [hI : DecidableEq I] (f : RationalFeed I)
    (i j : I) (p : Fin 4) (hp : f.ε i j = -((p : ℤ) * f.ε j i) ∧ f.ε i j = -(p : ℤ))
    (w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩)
    (hw : IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f f w) :
    (Quotient.functor SaturatedRel).map w = 𝟙 _ := by
  have := CategoryTheory.Quotient.sound SaturatedRel (f₁ := w ≫ 𝟙 _) (f₂ := 𝟙 _)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hI, i, j, p, w, hp, hw, rfl, rfl⟩)))))
  rw [Category.comp_id, CategoryTheory.Functor.map_id] at this
  exact this

/-- Five rounds from the feed `f₀` through the feeds `f₁`, `f₂`, `f₃`, `f₄` back to `f₀` are a
composite `(σ ∘ μ) ^ 5` from `f₀` to `f₀`, whose class in the groupoid is the composite of the
classes of the five rounds. -/
theorem exists_isPolygonWalk_five {I : FintypeCat.{u}} [DecidableEq I] (i j : I)
    {f₀ f₀' f₁ f₁' f₂ f₂' f₃ f₃' f₄ f₄' : RationalFeed I}
    (μ₀ : f₀.IsMutation f₀' i (Equiv.refl I)) (σ₀ : f₀'.IsIsomorphism f₁ (Equiv.swap i j))
    (μ₁ : f₁.IsMutation f₁' i (Equiv.refl I)) (σ₁ : f₁'.IsIsomorphism f₂ (Equiv.swap i j))
    (μ₂ : f₂.IsMutation f₂' i (Equiv.refl I)) (σ₂ : f₂'.IsIsomorphism f₃ (Equiv.swap i j))
    (μ₃ : f₃.IsMutation f₃' i (Equiv.refl I)) (σ₃ : f₃'.IsIsomorphism f₄ (Equiv.swap i j))
    (μ₄ : f₄.IsMutation f₄' i (Equiv.refl I)) (σ₄ : f₄'.IsIsomorphism f₀ (Equiv.swap i j)) :
    ∃ w : (Paths.of IndexedFeed.{u}).obj ⟨I, f₀⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, f₀⟩,
      IsPolygonWalk i j 5 f₀ f₀ w ∧
        (Quotient.functor SaturatedRel).map w =
          roundHom i j μ₀ σ₀ ≫ roundHom i j μ₁ σ₁ ≫ roundHom i j μ₂ σ₂ ≫ roundHom i j μ₃ σ₃ ≫
            roundHom i j μ₄ σ₄ := by
  have h₀ : IsPolygonWalk i j 0 f₀ f₀ (𝟙 _) := ⟨rfl, rfl⟩
  have h₁ : IsPolygonWalk i j 1 f₄ f₀ _ := ⟨f₄', f₀, μ₄, σ₄, _, h₀, rfl⟩
  have h₂ : IsPolygonWalk i j 2 f₃ f₀ _ := ⟨f₃', f₄, μ₃, σ₃, _, h₁, rfl⟩
  have h₃ : IsPolygonWalk i j 3 f₂ f₀ _ := ⟨f₂', f₃, μ₂, σ₂, _, h₂, rfl⟩
  have h₄ : IsPolygonWalk i j 4 f₁ f₀ _ := ⟨f₁', f₂, μ₁, σ₁, _, h₃, rfl⟩
  refine ⟨_, ⟨f₀', f₁, μ₀, σ₀, _, h₄, rfl⟩, ?_⟩
  simp only [Category.comp_id, Functor.map_comp, roundHom, Category.assoc]
  rfl

/-- The pentagon relation through any feeds: if `ε i j = -1` and `ε j i = 1` in the feed `f₀`,
and five rounds, each the mutation in the direction `i` followed by the transposition of `i` and
`j`, lead from `f₀` through the feeds `f₁`, `f₂`, `f₃`, `f₄` back to `f₀`, then their composite
is the identity of `f₀` in the groupoid.  No round has to end at the feed where it starts. -/
theorem pentagon_rounds {I : FintypeCat.{u}} [DecidableEq I] (i j : I)
    {f₀ f₀' f₁ f₁' f₂ f₂' f₃ f₃' f₄ f₄' : RationalFeed I} (hp : f₀.ε i j = -1 ∧ f₀.ε j i = 1)
    (μ₀ : f₀.IsMutation f₀' i (Equiv.refl I)) (σ₀ : f₀'.IsIsomorphism f₁ (Equiv.swap i j))
    (μ₁ : f₁.IsMutation f₁' i (Equiv.refl I)) (σ₁ : f₁'.IsIsomorphism f₂ (Equiv.swap i j))
    (μ₂ : f₂.IsMutation f₂' i (Equiv.refl I)) (σ₂ : f₂'.IsIsomorphism f₃ (Equiv.swap i j))
    (μ₃ : f₃.IsMutation f₃' i (Equiv.refl I)) (σ₃ : f₃'.IsIsomorphism f₄ (Equiv.swap i j))
    (μ₄ : f₄.IsMutation f₄' i (Equiv.refl I)) (σ₄ : f₄'.IsIsomorphism f₀ (Equiv.swap i j)) :
    roundHom i j μ₀ σ₀ ≫ roundHom i j μ₁ σ₁ ≫ roundHom i j μ₂ σ₂ ≫ roundHom i j μ₃ σ₃ ≫
      roundHom i j μ₄ σ₄ = 𝟙 _ := by
  obtain ⟨w, hw, e⟩ := exists_isPolygonWalk_five i j μ₀ σ₀ μ₁ σ₁ μ₂ σ₂ μ₃ σ₃ μ₄ σ₄
  have hp' : f₀.ε i j = -((((1 : Fin 4) : ℕ) : ℤ) * f₀.ε j i) ∧
      f₀.ε i j = -(((1 : Fin 4) : ℕ) : ℤ) := by
    rw [hp.1, hp.2]
    norm_num
  rw [← e]
  exact map_eq_id_of_isPolygonWalk f₀ i j 1 hp' w hw

/-- The mutation with the identity bijection between the feeds of two skew-symmetric integer
matrices, from the rule of mutation read on the matrices. -/
theorem isMutation_skewFeed {n : ℕ} {ε ε' : Fin n → Fin n → ℤ} (h : ∀ i j, ε i j = -ε j i)
    (h' : ∀ i j, ε' i j = -ε' j i) (k : Fin n)
    (H : ∀ a b, ε' a b = if a = k ∨ b = k then -ε a b
      else if 0 < ε a k * ε k b then ε a b + |ε a k| * ε k b else ε a b) :
    (skewFeed ε h).2.IsMutation (skewFeed ε' h').2 k (Equiv.refl (Fin n)) := by
  refine ⟨fun _ => rfl, fun a b hab => ?_, fun a b ha hb hle => ?_, fun a b ha hb hlt => ?_⟩
  · exact (H a b).trans (if_pos hab)
  · exact (H a b).trans ((if_neg (by tauto)).trans (if_neg (not_lt.mpr hle)))
  · exact (H a b).trans ((if_neg (by tauto)).trans (if_pos hlt))

/-- The matrices of the ten feeds of the pentagon of the linear feed of type `A₃` for the indices
`1` and `0`: the matrix with the number `2 * t` is that of the feed after `t` rounds, and the
matrix with the number `2 * t + 1` that of its mutation in the direction `1`. -/
def pentagonMatrix : Fin 10 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]], ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]],
    ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]], ![![0, -1, 0], ![1, 0, -1], ![0, 1, 0]],
    ![![0, 1, -1], ![-1, 0, 0], ![1, 0, 0]], ![![0, -1, -1], ![1, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, -1], ![0, 1, 0]], ![![0, -1, 0], ![1, 0, 1], ![0, -1, 0]],
    ![![0, 1, 1], ![-1, 0, 0], ![-1, 0, 0]], ![![0, -1, 1], ![1, 0, 0], ![-1, 0, 0]]]

theorem pentagonMatrix_skew : ∀ (t : Fin 10) (i j : Fin 3),
    pentagonMatrix t i j = -pentagonMatrix t j i := by
  decide

/-- The feed of the matrix `pentagonMatrix t`, with multipliers `1`. -/
def pentagonFeed (t : Fin 10) : IndexedFeed.{0} :=
  skewFeed (pentagonMatrix t) (pentagonMatrix_skew t)

theorem isMutation_pentagonFeed (s t : Fin 10)
    (H : ∀ a b : Fin 3, pentagonMatrix t a b = if a = 1 ∨ b = 1 then -pentagonMatrix s a b
      else if 0 < pentagonMatrix s a 1 * pentagonMatrix s 1 b then
        pentagonMatrix s a b + |pentagonMatrix s a 1| * pentagonMatrix s 1 b
      else pentagonMatrix s a b) :
    (pentagonFeed s).2.IsMutation (pentagonFeed t).2 (1 : Fin 3) (Equiv.refl (Fin 3)) :=
  isMutation_skewFeed _ _ 1 H

/-- The transposition of the indices `1` and `0` of `Fin 3`. -/
def swap10 : Fin 3 ≃ Fin 3 :=
  Equiv.swap 1 0

theorem isIsomorphism_pentagonFeed (s t : Fin 10)
    (H : ∀ a b : Fin 3, pentagonMatrix t (swap10 a) (swap10 b) = pentagonMatrix s a b) :
    (pentagonFeed s).2.IsIsomorphism (pentagonFeed t).2 swap10 :=
  ⟨H, fun _ => rfl⟩

/-- The pentagon starts at the linear feed of type `A₃`, where `ε 1 0 = -1` and `ε 0 1 = 1`. -/
theorem pentagonFeed_zero : pentagonFeed 0 = linearA3 :=
  rfl

/-- The first round of the pentagon of the linear feed of type `A₃` does not come back to it:
it ends at an oriented triangle. -/
theorem pentagonFeed_two_ne : pentagonFeed 2 ≠ linearA3 := by
  intro h
  have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact absurd (congrArg (fun F : RationalFeed (Fin 3) => F.ε 0 2) h') (by decide)

/-- The pentagon relation on a feed with a third index.  In the linear feed of type `A₃` the
indices `1` and `0` have `ε 1 0 = -1`.  The mutation in the direction `1` followed by the
transposition of `1` and `0` leads to another feed, and five such rounds lead back to the linear
feed; their composite is the identity of the linear feed in the groupoid. -/
theorem pentagon_linearA3 :
    ∃ (μ₀ : (pentagonFeed 0).2.IsMutation (pentagonFeed 1).2 (1 : Fin 3) (Equiv.refl (Fin 3)))
      (σ₀ : (pentagonFeed 1).2.IsIsomorphism (pentagonFeed 2).2 swap10)
      (μ₁ : (pentagonFeed 2).2.IsMutation (pentagonFeed 3).2 (1 : Fin 3) (Equiv.refl (Fin 3)))
      (σ₁ : (pentagonFeed 3).2.IsIsomorphism (pentagonFeed 4).2 swap10)
      (μ₂ : (pentagonFeed 4).2.IsMutation (pentagonFeed 5).2 (1 : Fin 3) (Equiv.refl (Fin 3)))
      (σ₂ : (pentagonFeed 5).2.IsIsomorphism (pentagonFeed 6).2 swap10)
      (μ₃ : (pentagonFeed 6).2.IsMutation (pentagonFeed 7).2 (1 : Fin 3) (Equiv.refl (Fin 3)))
      (σ₃ : (pentagonFeed 7).2.IsIsomorphism (pentagonFeed 8).2 swap10)
      (μ₄ : (pentagonFeed 8).2.IsMutation (pentagonFeed 9).2 (1 : Fin 3) (Equiv.refl (Fin 3)))
      (σ₄ : (pentagonFeed 9).2.IsIsomorphism (pentagonFeed 0).2 swap10),
      roundHom (I := FintypeCat.of (Fin 3)) 1 0 μ₀ σ₀ ≫
        roundHom (I := FintypeCat.of (Fin 3)) 1 0 μ₁ σ₁ ≫
          roundHom (I := FintypeCat.of (Fin 3)) 1 0 μ₂ σ₂ ≫
            roundHom (I := FintypeCat.of (Fin 3)) 1 0 μ₃ σ₃ ≫
              roundHom (I := FintypeCat.of (Fin 3)) 1 0 μ₄ σ₄ = 𝟙 _ :=
  ⟨isMutation_pentagonFeed 0 1 (by decide), isIsomorphism_pentagonFeed 1 2 (by decide),
    isMutation_pentagonFeed 2 3 (by decide), isIsomorphism_pentagonFeed 3 4 (by decide),
    isMutation_pentagonFeed 4 5 (by decide), isIsomorphism_pentagonFeed 5 6 (by decide),
    isMutation_pentagonFeed 6 7 (by decide), isIsomorphism_pentagonFeed 7 8 (by decide),
    isMutation_pentagonFeed 8 9 (by decide), isIsomorphism_pentagonFeed 9 0 (by decide),
    pentagon_rounds (I := FintypeCat.of (Fin 3)) (1 : Fin 3) 0 ⟨rfl, rfl⟩ _ _ _ _ _ _ _ _ _ _⟩

/-- The linear feed of type `A₃` has a composite `(σ ∘ μ) ^ 5` to itself for the indices `1`
and `0`, although its first round does not come back to it. -/
theorem exists_isPolygonWalk_linearA3 :
    ∃ w, @IsPolygonWalk (FintypeCat.of (Fin 3)) (instDecidableEqFin 3) (1 : Fin 3) 0 5
      linearA3.2 linearA3.2 w := by
  obtain ⟨μ₀, σ₀, μ₁, σ₁, μ₂, σ₂, μ₃, σ₃, μ₄, σ₄, -⟩ := pentagon_linearA3
  obtain ⟨w, hw, -⟩ := @exists_isPolygonWalk_five (FintypeCat.of (Fin 3)) (instDecidableEqFin 3)
    (1 : Fin 3) 0 _ _ _ _ _ _ _ _ _ _ μ₀ σ₀ μ₁ σ₁ μ₂ σ₂ μ₃ σ₃ μ₄ σ₄
  exact ⟨w, hw⟩

/-- Two rounds from the feed `f` through the feed `g` back to `f`: for every `n` there is a
composite `(σ ∘ μ) ^ (2 * n)` from `f` to `f` whose class is the `n`-th power of the class of the
two rounds in the monoid of endomorphisms of `f`. -/
theorem exists_isPolygonWalk_two {I : FintypeCat.{u}} [DecidableEq I] (i j : I)
    {f f' g g' : RationalFeed I} (μ : f.IsMutation f' i (Equiv.refl I))
    (σ : f'.IsIsomorphism g (Equiv.swap i j)) (μ' : g.IsMutation g' i (Equiv.refl I))
    (σ' : g'.IsIsomorphism f (Equiv.swap i j)) (n : ℕ) :
    ∃ w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩,
      IsPolygonWalk i j (2 * n) f f w ∧
        toEnd ((Quotient.functor SaturatedRel).map w) =
          toEnd (roundHom i j μ σ ≫ roundHom i j μ' σ') ^ n := by
  induction n with
  | zero =>
    refine ⟨𝟙 _, ⟨rfl, rfl⟩, ?_⟩
    rw [pow_zero]
    exact CategoryTheory.Functor.map_id _ _
  | succ n ih =>
    obtain ⟨w, hw, e⟩ := ih
    refine ⟨mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) μ ≫
      isoPath (f := ⟨I, f'⟩) (g := ⟨I, g⟩) (Equiv.swap i j) σ ≫
      mutationPath (f := ⟨I, g⟩) (g := ⟨I, g'⟩) i (Equiv.refl I) μ' ≫
      isoPath (f := ⟨I, g'⟩) (g := ⟨I, f⟩) (Equiv.swap i j) σ' ≫ w,
      ⟨f', g, μ, σ, _, ⟨g', f, μ', σ', w, hw, rfl⟩, rfl⟩, ?_⟩
    rw [pow_succ, ← e]
    simp only [Functor.map_comp, roundHom, End.mul_def, toEnd, Category.assoc]
    rfl

/-- The `(h + 2)`-gon relation for two rounds that lead from the feed `f` through the feed `g`
back to `f`: if `ε i j = -(p * ε j i) = -p` in `f` and `2 * n = h + 2`, the `n`-th power of the
class of the two rounds is the identity of `f`. -/
theorem polygon_two_rounds {I : FintypeCat.{u}} [DecidableEq I] (i j : I)
    {f f' g g' : RationalFeed I} (p : Fin 4)
    (hp : f.ε i j = -((p : ℤ) * f.ε j i) ∧ f.ε i j = -(p : ℤ))
    (μ : f.IsMutation f' i (Equiv.refl I)) (σ : f'.IsIsomorphism g (Equiv.swap i j))
    (μ' : g.IsMutation g' i (Equiv.refl I)) (σ' : g'.IsIsomorphism f (Equiv.swap i j)) (n : ℕ)
    (hn : 2 * n = ![2, 3, 4, 6] p + 2) :
    toEnd (roundHom i j μ σ ≫ roundHom i j μ' σ') ^ n = 1 := by
  obtain ⟨w, hw, e⟩ := exists_isPolygonWalk_two i j μ σ μ' σ' n
  rw [hn] at hw
  rw [← e]
  exact map_eq_id_of_isPolygonWalk f i j p hp w hw

/-- The feed on two indices with `ε 0 1 = a`, `ε 1 0 = b` and the multipliers `d₀`, `d₁`. -/
def twoFeed (a b : ℤ) (d₀ d₁ : ℚ) (h₀ : 0 < d₀) (h₁ : 0 < d₁) (h : (a : ℚ) * d₀ = -(b * d₁)) :
    IndexedFeed.{0} :=
  ⟨FintypeCat.of (Fin 2),
    { ε := Matrix.of ![![0, a], ![b, 0]]
      d := ![d₀, d₁]
      d_pos := fun i => by fin_cases i <;> assumption
      skew := fun i j => by
        fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith }⟩

/-- The mutation of a feed on two indices in the direction `0` changes the signs of the two
entries of `ε` and keeps the multipliers. -/
theorem isMutation_twoFeed {a b a' b' : ℤ} {d₀ d₁ : ℚ} (h₀ : 0 < d₀) (h₁ : 0 < d₁)
    (h : (a : ℚ) * d₀ = -(b * d₁)) (h' : (a' : ℚ) * d₀ = -(b' * d₁)) (ha : a' = -a)
    (hb : b' = -b) :
    (twoFeed a b d₀ d₁ h₀ h₁ h).2.IsMutation (twoFeed a' b' d₀ d₁ h₀ h₁ h').2 (0 : Fin 2)
      (Equiv.refl (Fin 2)) := by
  subst ha hb
  have hq : (b : ℚ) * a ≤ 0 := by
    by_contra hc
    have hc' : 0 < (b : ℚ) * a := not_le.mp hc
    have e : (a : ℚ) * b * d₀ = -((b : ℚ) ^ 2 * d₁) := by linear_combination (b : ℚ) * h
    nlinarith [mul_pos hc' h₀, mul_nonneg (sq_nonneg (b : ℚ)) h₁.le]
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro (x : Fin 2) (y : Fin 2) _
    fin_cases x <;> fin_cases y <;> rfl
  · intro (x : Fin 2) (y : Fin 2) hx hy _
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd rfl hx | exact absurd rfl hy
  · intro (x : Fin 2) (y : Fin 2) hx hy hlt
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hx | exact absurd rfl hy | skip
    have hlt' : 0 < b * a := hlt
    exact absurd (by exact_mod_cast hlt' : (0 : ℚ) < b * a) (not_lt.mpr hq)

/-- The transposition of the two indices is a feed isomorphism from a feed on two indices to
the feed with the entries of `ε` and the multipliers exchanged. -/
theorem isIsomorphism_twoFeed {a b : ℤ} {d₀ d₁ : ℚ} (h₀ : 0 < d₀) (h₁ : 0 < d₁)
    (h : (a : ℚ) * d₀ = -(b * d₁)) (h' : (b : ℚ) * d₁ = -(a * d₀)) :
    (twoFeed a b d₀ d₁ h₀ h₁ h).2.IsIsomorphism (twoFeed b a d₁ d₀ h₁ h₀ h').2 swap01 := by
  refine ⟨?_, ?_⟩
  · intro (x : Fin 2) (y : Fin 2)
    fin_cases x <;> fin_cases y <;> rfl
  · intro (x : Fin 2)
    fin_cases x <;> rfl

/-- The feed of type `B₂` with `ε 0 1 = -2`, `ε 1 0 = 1` and the multipliers `1`, `2`. -/
def feedB2 : IndexedFeed.{0} :=
  twoFeed (-2) 1 1 2 one_pos two_pos (by norm_num)

/-- The feed of type `B₂` with `ε 0 1 = -1`, `ε 1 0 = 2` and the multipliers `2`, `1`. -/
def feedB2' : IndexedFeed.{0} :=
  twoFeed (-1) 2 2 1 two_pos one_pos (by norm_num)

/-- One round from the feed of type `B₂` does not come back to it: the multipliers are
exchanged. -/
theorem feedB2'_ne : feedB2' ≠ feedB2 := by
  intro h
  have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have h'' := congrArg (fun F : RationalFeed (Fin 2) => F.d 0) h'
  norm_num [feedB2, feedB2', twoFeed] at h''

/-- The hexagon relation for the feed of type `B₂`, where `ε 0 1 = -2 = -(2 * ε 1 0)`.  One
round, the mutation in the direction `0` followed by the transposition of the two indices, leads
to the feed with the multipliers exchanged, and a second round leads back; the third power of the
class of the two rounds, six rounds in all, is the identity of the feed in the groupoid. -/
theorem hexagon_feedB2 :
    ∃ (f' g' : RationalFeed (Fin 2))
      (μ : feedB2.2.IsMutation f' (0 : Fin 2) (Equiv.refl (Fin 2)))
      (σ : f'.IsIsomorphism feedB2'.2 swap01)
      (μ' : feedB2'.2.IsMutation g' (0 : Fin 2) (Equiv.refl (Fin 2)))
      (σ' : g'.IsIsomorphism feedB2.2 swap01),
      toEnd (roundHom (I := FintypeCat.of (Fin 2)) 0 1 μ σ ≫
        roundHom (I := FintypeCat.of (Fin 2)) 0 1 μ' σ') ^ 3 = 1 := by
  have μ := isMutation_twoFeed (a := -2) (b := 1) (a' := 2) (b' := -1) (d₀ := 1) (d₁ := 2)
    one_pos two_pos (by norm_num) (by norm_num) (by norm_num) rfl
  have σ := isIsomorphism_twoFeed (a := 2) (b := -1) (d₀ := 1) (d₁ := 2) one_pos two_pos
    (by norm_num) (by norm_num)
  have μ' := isMutation_twoFeed (a := -1) (b := 2) (a' := 1) (b' := -2) (d₀ := 2) (d₁ := 1)
    two_pos one_pos (by norm_num) (by norm_num) (by norm_num) rfl
  have σ' := isIsomorphism_twoFeed (a := 1) (b := -2) (d₀ := 2) (d₁ := 1) two_pos one_pos
    (by norm_num) (by norm_num)
  exact ⟨_, _, μ, σ, μ', σ', @polygon_two_rounds (FintypeCat.of (Fin 2)) (instDecidableEqFin 2)
    (0 : Fin 2) (1 : Fin 2) _ _ _ _ 2 ⟨rfl, rfl⟩ μ σ μ' σ' 3 rfl⟩

/-- The feed of type `G₂` with `ε 0 1 = -3`, `ε 1 0 = 1` and the multipliers `1`, `3`. -/
def feedG2 : IndexedFeed.{0} :=
  twoFeed (-3) 1 1 3 one_pos three_pos (by norm_num)

/-- The feed of type `G₂` with `ε 0 1 = -1`, `ε 1 0 = 3` and the multipliers `3`, `1`. -/
def feedG2' : IndexedFeed.{0} :=
  twoFeed (-1) 3 3 1 three_pos one_pos (by norm_num)

/-- The octagon relation for the feed of type `G₂`, where `ε 0 1 = -3 = -(3 * ε 1 0)`.  One
round leads to the feed with the multipliers exchanged, and a second round leads back; the
fourth power of the class of the two rounds, eight rounds in all, is the identity of the feed in
the groupoid. -/
theorem octagon_feedG2 :
    ∃ (f' g' : RationalFeed (Fin 2))
      (μ : feedG2.2.IsMutation f' (0 : Fin 2) (Equiv.refl (Fin 2)))
      (σ : f'.IsIsomorphism feedG2'.2 swap01)
      (μ' : feedG2'.2.IsMutation g' (0 : Fin 2) (Equiv.refl (Fin 2)))
      (σ' : g'.IsIsomorphism feedG2.2 swap01),
      toEnd (roundHom (I := FintypeCat.of (Fin 2)) 0 1 μ σ ≫
        roundHom (I := FintypeCat.of (Fin 2)) 0 1 μ' σ') ^ 4 = 1 := by
  have μ := isMutation_twoFeed (a := -3) (b := 1) (a' := 3) (b' := -1) (d₀ := 1) (d₁ := 3)
    one_pos three_pos (by norm_num) (by norm_num) (by norm_num) rfl
  have σ := isIsomorphism_twoFeed (a := 3) (b := -1) (d₀ := 1) (d₁ := 3) one_pos three_pos
    (by norm_num) (by norm_num)
  have μ' := isMutation_twoFeed (a := -1) (b := 3) (a' := 1) (b' := -3) (d₀ := 3) (d₁ := 1)
    three_pos one_pos (by norm_num) (by norm_num) (by norm_num) rfl
  have σ' := isIsomorphism_twoFeed (a := 1) (b := -3) (d₀ := 3) (d₁ := 1) three_pos one_pos
    (by norm_num) (by norm_num)
  exact ⟨_, _, μ, σ, μ', σ', @polygon_two_rounds (FintypeCat.of (Fin 2)) (instDecidableEqFin 2)
    (0 : Fin 2) (1 : Fin 2) _ _ _ _ 3 ⟨rfl, rfl⟩ μ σ μ' σ' 4 rfl⟩

/-- The pentagon of the linear feed of type `A₃` in short: for the indices `1` and `0` there is
a composite `(σ ∘ μ) ^ 5` from this feed to itself, and its class is the identity of the feed in
the groupoid. -/
theorem exists_isPolygonWalk_linearA3_map_eq_id :
    ∃ w, @IsPolygonWalk (FintypeCat.of (Fin 3)) (instDecidableEqFin 3) (1 : Fin 3) 0 5
        linearA3.2 linearA3.2 w ∧
      (Quotient.functor SaturatedRel).map w = 𝟙 (SaturatedModularGroupoid.of linearA3) := by
  obtain ⟨w, hw⟩ := exists_isPolygonWalk_linearA3
  exact ⟨w, hw, @map_eq_id_of_isPolygonWalk (FintypeCat.of (Fin 3)) (instDecidableEqFin 3)
    linearA3.2 (1 : Fin 3) 0 1 ⟨rfl, rfl⟩ w hw⟩

end PolygonWalk

section Twin

variable {I I' : Type u} [Finite I] [Finite I']

/-- The feed isomorphisms of the groupoid are the relabellings of the feed cluster
transformations. -/
theorem isIsomorphism_iff_isRelabelling (f : RationalFeed I) (g : RationalFeed I') (σ : I ≃ I') :
    f.IsIsomorphism g σ ↔ RationalFeed.ClusterTransformation.IsRelabelling σ f g :=
  Iff.rfl

/-- For integers `a` and `b` with `a * b ≤ 0` the integer `|a| * b + a * |b|` is `0`, and for
`0 < a * b` its half is `|a| * b`. -/
theorem abs_mul_add_div_two (a b : ℤ) :
    (|a| * b + a * |b|) / 2 = if 0 < a * b then |a| * b else 0 := by
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> rw [ha, hb]
  · rcases (mul_nonneg ha' hb').lt_or_eq with h | h
    · rw [if_pos h, ← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]
    · rw [if_neg (by omega), ← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero, ← h]
  · rw [if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha' hb'.le))]
    have : a * b + a * -b = 0 := by ring
    rw [this, Int.zero_ediv]
  · rw [if_neg (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg ha'.le hb'))]
    have : -a * b + a * b = 0 := by ring
    rw [this, Int.zero_ediv]
  · rw [if_pos (mul_pos_of_neg_of_neg ha' hb')]
    have : -a * b + a * -b = 2 * (-a * b) := by ring
    rw [this, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The mutations of the groupoid with the identity bijection are the elementary mutations of
the feed cluster transformations: the feed `g` is a mutation of `f` in the direction `k` with
the identity bijection exactly when it is the feed `μ_k f`. -/
theorem isMutation_refl_iff_eq_mutation (f g : RationalFeed I) (k : I) :
    f.IsMutation g k (Equiv.refl I) ↔ g = RationalFeed.ClusterTransformation.mutation f k := by
  constructor
  · rintro ⟨hd, h₁, h₂, h₃⟩
    ext a b
    · change g.ε a b = RationalFeed.ClusterTransformation.mutationMatrix f.ε k a b
      rw [RationalFeed.ClusterTransformation.mutationMatrix, Matrix.of_apply]
      by_cases hc : a = k ∨ b = k
      · rw [if_pos hc]
        exact h₁ a b hc
      · rw [if_neg hc, abs_mul_add_div_two]
        have ha : a ≠ k := fun h => hc (Or.inl h)
        have hb : b ≠ k := fun h => hc (Or.inr h)
        by_cases hp : 0 < f.ε a k * f.ε k b
        · rw [if_pos hp]
          exact h₃ a b ha hb hp
        · rw [if_neg hp, add_zero]
          exact h₂ a b ha hb (not_lt.mp hp)
    · exact hd a
  · rintro rfl
    refine ⟨fun _ => rfl, fun a b hc => ?_, fun a b ha hb hp => ?_, fun a b ha hb hp => ?_⟩
    · change RationalFeed.ClusterTransformation.mutationMatrix f.ε k a b = -f.ε a b
      rw [RationalFeed.ClusterTransformation.mutationMatrix, Matrix.of_apply, if_pos hc]
    · change RationalFeed.ClusterTransformation.mutationMatrix f.ε k a b = f.ε a b
      rw [RationalFeed.ClusterTransformation.mutationMatrix, Matrix.of_apply,
        if_neg (by tauto), abs_mul_add_div_two, if_neg (not_lt.mpr hp), add_zero]
    · change RationalFeed.ClusterTransformation.mutationMatrix f.ε k a b =
        f.ε a b + |f.ε a k| * f.ε k b
      rw [RationalFeed.ClusterTransformation.mutationMatrix, Matrix.of_apply,
        if_neg (by tauto), abs_mul_add_div_two, if_pos hp]

end Twin

end SaturatedTests

end Cluster
