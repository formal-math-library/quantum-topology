/-
Invariants of the formal composites of feed isomorphisms and mutations.
-/
import Canon.Cluster.SaturatedModularGroup
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.FinCases
import Mathlib.CategoryTheory.Types.Basic

/-!
# Invariants of formal composites of feed isomorphisms and mutations

The polygon relations and the absorption of feed isomorphisms do not follow from the other
identifications of the saturated cluster modular groupoid, and the saturated cluster modular group
of a feed with `ε = 0` need not be commutative. Each is shown by an invariant of formal composites:
the parity of the number of mutations, a parity of mutations in one named direction, and an action
on signed indices.

## Main results

* `Cluster.map_ne_id_of_isPolygonWalk_of_odd`: without the identifications of composites with
  more than two letters, an odd polygon is not the identity.
* `Cluster.map_isoPath_comp_mutationPath_ne`: without absorption, `σ ∘ μ_k` differs from
  `μ_{σ k} ∘ σ`.
* `Cluster.map_mutationPath_comp_isoPath_ne`: two loops of a feed with `ε = 0` that do not commute.
-/

universe u

open CategoryTheory

namespace Cluster

/-- A feed isomorphism or a mutation joins feeds that are both unlinked or both linked. -/
theorem forall_ε_eq_zero_iff {f g : IndexedFeed.{u}} (e : f ⟶ g) :
    (∀ a b, g.2.ε a b = 0) ↔ ∀ a b, f.2.ε a b = 0 := by
  rcases e with ⟨σ, hσ⟩ | ⟨⟨k, μ⟩, hμ⟩
  · exact ⟨fun h a b => (hσ.1 a b).symm.trans (h _ _), fun h a b => by
      rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b, hσ.1, h]⟩
  · obtain ⟨-, h1, h3, -⟩ := hμ
    dsimp only at h1 h3
    refine ⟨fun hg => ?_, fun hf a b => ?_⟩
    · have hk : ∀ a b, a = k ∨ b = k → f.2.ε a b = 0 := fun a b hab =>
        neg_eq_zero.1 ((h1 a b hab).symm.trans (hg _ _))
      intro a b
      by_cases hab : a = k ∨ b = k
      · exact hk a b hab
      · exact (h3 a b (fun e => hab (Or.inl e)) (fun e => hab (Or.inr e))
          (by rw [hk a k (Or.inr rfl), zero_mul])).symm.trans (hg _ _)
    · rw [← μ.apply_symm_apply a, ← μ.apply_symm_apply b]
      by_cases hab : μ.symm a = k ∨ μ.symm b = k
      · rw [h1 _ _ hab, hf, neg_zero]
      · rw [h3 _ _ (fun e => hab (Or.inl e)) (fun e => hab (Or.inr e)) (by simp [hf]), hf]

/-- A feed with `ε = 0` is its own mutation in every direction, with the identity bijection. -/
theorem isMutation_refl_of_forall_ε_eq_zero {f : IndexedFeed.{u}} (hε : ∀ a b, f.2.ε a b = 0)
    (k : f.1) : f.2.IsMutation f.2 k (Equiv.refl f.1) :=
  ⟨fun _ => rfl, fun a b _ => (hε a b).trans (by rw [hε a b, neg_zero]), fun _ _ _ _ _ => rfl,
    fun a _ _ _ h => absurd h (by rw [hε a k, zero_mul]; exact lt_irrefl _)⟩

/-- For every weight of mutations there is a multiplicative weight of formal composites that is
`1` on feed isomorphisms and takes equal values on composites with one class, whenever it does so
on the two sides of each identification. -/
theorem exists_pathWeight {M : Type} [CommMonoid M]
    (W : ∀ f g : IndexedFeed.{u}, f.1 → (f.1 ≃ g.1) → M) :
    ∃ w : ∀ f g : IndexedFeed.{u},
        ((Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g) → M,
      (∀ f g l (p : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g)
          (q : (Paths.of IndexedFeed.{u}).obj g ⟶ (Paths.of IndexedFeed.{u}).obj l),
        w f l (p ≫ q) = w f g p * w g l q) ∧
        (∀ f, w f f (𝟙 _) = 1) ∧
        (∀ (f g : IndexedFeed.{u}) (σ : f.1 ≃ g.1) (h : f.2.IsIsomorphism g.2 σ),
          w f g (isoPath σ h) = 1) ∧
        (∀ (f g : IndexedFeed.{u}) (k : f.1) (μ : f.1 ≃ g.1) (h : f.2.IsMutation g.2 k μ),
          w f g (mutationPath k μ h) = W f g k μ) ∧
        ∀ R : HomRel (Paths IndexedFeed.{u}),
          (∀ (f g : IndexedFeed.{u})
            (p q : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g),
            R p q → w f g p = w f g q) →
          ∀ (f g : IndexedFeed.{u})
            (p q : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g),
            (CategoryTheory.Quotient.functor R).map p =
              (CategoryTheory.Quotient.functor R).map q → w f g p = w f g q := by
  let letter : ∀ {f g : IndexedFeed.{u}}, (f ⟶ g) → M := fun {f g} e =>
    Sum.elim (fun _ => 1) (fun kμ => W f g kμ.1.1 kμ.1.2) (e : FeedStep f g)
  let F : Paths IndexedFeed.{u} ⥤ SingleObj M :=
    Paths.lift { obj := fun _ => SingleObj.star M, map := fun e => letter e }
  exact ⟨fun _ _ p => F.map p, fun _ _ _ p q => (F.map_comp p q).trans (mul_comm _ _),
    fun _ => F.map_id _, fun _ _ _ _ => Paths.lift_toPath _ _,
    fun _ _ _ _ _ => Paths.lift_toPath _ _,
    fun R hR _ _ _ _ e =>
      congrArg (CategoryTheory.Quotient.lift R F fun x y p q => hR x y p q).map e⟩

/-- A composite `(σ ∘ μ) ^ n` has `2 * n` letters. -/
theorem length_of_isPolygonWalk {I : FintypeCat.{u}} [DecidableEq I] (i j : I) (n : ℕ) :
    ∀ (f g : RationalFeed I) (w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, g⟩),
      IsPolygonWalk i j n f g w → w.length = 2 * n := by
  induction n with
  | zero =>
    rintro f g w ⟨rfl, rfl⟩
    rfl
  | succ n ih =>
    rintro f g w ⟨f', f'', hμ, hσ, r, hr, rfl⟩
    exact (Quiver.Path.length_comp _ _).trans ((congrArg _ ((Quiver.Path.length_comp _ _).trans
      (congrArg _ (ih _ _ _ hr)))).trans
        (show 1 + (1 + 2 * n) = 2 * (n + 1) by omega))

/-- The polygon relations are not consequences of the others: under identifications of composites
of at most two letters no composite `(σ ∘ μ) ^ n` with odd `n` of a feed to itself has the class of
the identity. -/
theorem map_ne_id_of_isPolygonWalk_of_odd (R : HomRel (Paths IndexedFeed.{u}))
    (hR : ∀ (x y : IndexedFeed.{u})
      (p q : (Paths.of IndexedFeed.{u}).obj x ⟶ (Paths.of IndexedFeed.{u}).obj y),
      R p q → SaturatedRel (X := x) (Y := y) p q ∧ Quiver.Path.length p ≤ 2)
    {I : FintypeCat.{u}} [DecidableEq I] {i j : I} {n : ℕ} (hn : Odd n) {f : RationalFeed I}
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩}
    (hw : IsPolygonWalk i j n f f w) :
    (CategoryTheory.Quotient.functor R).map w ≠ 𝟙 _ := by
  obtain ⟨c, hcomp, hid, hiso, hmut, hlift⟩ :=
    exists_pathWeight (M := Multiplicative (ZMod 2)) fun _ _ _ _ => Multiplicative.ofAdd 1
  have h2 : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  have hrel : ∀ (x y : IndexedFeed.{u})
      (p q : (Paths.of IndexedFeed.{u}).obj x ⟶ (Paths.of IndexedFeed.{u}).obj y),
      R p q → c x y p = c x y q := by
    intro x y p q h
    obtain ⟨hs, hlen⟩ := hR x y p q h
    rcases hs with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, hx, rfl, rfl⟩ |
      ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
      ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, dI, i, j, p', w, -, hw, ep, eq'⟩
    · exact (hcomp _ _ _ _ _).trans (by rw [hiso, hiso, hiso, one_mul])
    · exact (hcomp _ _ _ _ _).trans (by rw [hiso, one_mul])
    · exact (hcomp _ _ _ _ _).trans (by rw [hiso, hmut, hmut, one_mul])
    · exact (hcomp _ _ _ _ _).trans (by rw [hiso, hmut, hmut, mul_one])
    · exact (hcomp _ _ _ _ _).trans (by rw [hcomp, hmut, hmut, ← mul_assoc, h2, one_mul])
    · exfalso
      have hl : Quiver.Path.length w = 2 * (![2, 3, 4, 6] p' + 2) :=
        length_of_isPolygonWalk i j _ _ _ w hw
      have hl' : Quiver.Path.length w ≤ 2 := by
        rw [ep] at hlen
        exact hlen
      have : (2 : ℕ) ≤ ![2, 3, 4, 6] p' := by fin_cases p' <;> decide
      omega
  have key : ∀ (n : ℕ) (f g : RationalFeed I)
      (w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩),
      IsPolygonWalk i j n f g w → c _ _ w = Multiplicative.ofAdd (1 : ZMod 2) ^ n := by
    intro n
    induction n with
    | zero =>
      rintro f g w ⟨rfl, rfl⟩
      exact hid _
    | succ n ih =>
      rintro f g w ⟨f', f'', hμ, hσ, r, hr, rfl⟩
      rw [hcomp, hcomp, hmut, hiso, ih _ _ _ hr, one_mul, pow_succ']
  intro e
  have h := (hlift R hrel _ _ _ _
    (e.trans ((CategoryTheory.Quotient.functor R).map_id _).symm)).trans (hid ⟨I, f⟩)
  obtain ⟨m, rfl⟩ := hn
  have h' : Multiplicative.ofAdd (1 : ZMod 2) ^ (2 * m + 1) = 1 := (key _ _ _ w hw).symm.trans h
  rw [pow_succ, pow_mul, pow_two, h2, one_pow, one_mul] at h'
  exact absurd h' (by decide)

/-- Absorption is not a consequence of the other identifications: without the identifications
that give one mutation letter, a feed isomorphism `σ` of a feed with `ε = 0` to itself followed by
the mutation in the direction `σ k`, where `σ k ≠ k`, differs from the mutation in the direction
`k` followed by `σ`. -/
theorem map_isoPath_comp_mutationPath_ne (R : HomRel (Paths IndexedFeed.{u}))
    (hR : ∀ (x y : IndexedFeed.{u})
      (p q : (Paths.of IndexedFeed.{u}).obj x ⟶ (Paths.of IndexedFeed.{u}).obj y),
      R p q → SaturatedRel (X := x) (Y := y) p q ∧
        ¬ ∃ k μ h, q = mutationPath (f := x) (g := y) k μ h)
    {f₀ : IndexedFeed.{u}} (hε : ∀ a b, f₀.2.ε a b = 0) {k₀ : f₀.1} {σ₀ : f₀.1 ≃ f₀.1}
    (hne : σ₀ k₀ ≠ k₀) (hσ : f₀.2.IsIsomorphism f₀.2 σ₀)
    (h₀ : f₀.2.IsMutation f₀.2 k₀ (Equiv.refl f₀.1))
    (h₁ : f₀.2.IsMutation f₀.2 (σ₀ k₀) (Equiv.refl f₀.1)) :
    (CategoryTheory.Quotient.functor R).map
        (isoPath σ₀ hσ ≫ mutationPath (σ₀ k₀) (Equiv.refl f₀.1) h₁) ≠
      (CategoryTheory.Quotient.functor R).map
        (mutationPath k₀ (Equiv.refl f₀.1) h₀ ≫ isoPath σ₀ hσ) := by
  classical
  -- the weight of a mutation of a feed with `ε = 0` in a direction called `k₀` that it keeps
  let W : ∀ f g : IndexedFeed.{u}, f.1 → (f.1 ≃ g.1) → Multiplicative (ZMod 2) :=
    fun f g k μ =>
      if (∀ a b, f.2.ε a b = 0) ∧ HEq k k₀ ∧ HEq (μ k) k₀ then
        Multiplicative.ofAdd 1 else 1
  obtain ⟨c, hcomp, hid, hiso, hmut, hlift⟩ := exists_pathWeight W
  have h2 : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  have hrel : ∀ (x y : IndexedFeed.{u})
      (p q : (Paths.of IndexedFeed.{u}).obj x ⟶ (Paths.of IndexedFeed.{u}).obj y),
      R p q → c x y p = c x y q := by
    intro x y p q h
    obtain ⟨hs, hq⟩ := hR x y p q h
    rcases hs with ⟨g, σ, τ, hσ', hτ, hστ, rfl, rfl⟩ | ⟨rfl, hx, rfl, rfl⟩ |
      ⟨g, σ, k, μ, hσ', hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ', hμσ, rfl, rfl⟩ |
      ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, dI, i, j, p', w, ⟨-, hp⟩, hw, ep, eq'⟩
    · exact (hcomp _ _ _ _ _).trans (by rw [hiso, hiso, hiso, one_mul])
    · exact (hcomp _ _ _ _ _).trans (by rw [hiso, one_mul])
    · exact absurd ⟨_, _, _, rfl⟩ hq
    · exact absurd ⟨_, _, _, rfl⟩ hq
    · have e : W g x (μ k) μ.symm = W x g k μ := by
        have hiff : ((∀ a b, g.2.ε a b = 0) ∧ HEq (μ k) k₀ ∧ HEq (μ.symm (μ k)) k₀) ↔
            ((∀ a b, x.2.ε a b = 0) ∧ HEq k k₀ ∧ HEq (μ k) k₀) := by
          rw [μ.symm_apply_apply, forall_ε_eq_zero_iff (Sum.inr ⟨(k, μ), hμ⟩ : x ⟶ g)]
          exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
        exact if_congr hiff rfl rfl
      exact (hcomp _ _ _ _ _).trans (by rw [hcomp, hmut, hmut, e, ← mul_assoc, h2, one_mul])
    · obtain ⟨I, f⟩ := x
      -- every round has the same weight
      have key : ∀ (n : ℕ) (f g : RationalFeed I)
          (w : ((Paths.of IndexedFeed.{u}).obj ⟨I, f⟩) ⟶ ((Paths.of IndexedFeed.{u}).obj ⟨I, g⟩)),
          @IsPolygonWalk I dI i j n f g w →
            c _ _ w = W ⟨I, f⟩ ⟨I, f⟩ i (Equiv.refl I) ^ n := by
        intro n
        induction n with
        | zero =>
          rintro f g w ⟨rfl, rfl⟩
          exact hid _
        | succ n ih =>
          rintro f g w ⟨f', f'', hμ, hσ', r, hr, rfl⟩
          have hw' : (∀ a b, f''.ε a b = 0) ↔ ∀ a b, f.ε a b = 0 :=
            (forall_ε_eq_zero_iff (f := ⟨I, f'⟩) (g := ⟨I, f''⟩) (Sum.inl ⟨_, hσ'⟩)).trans
              (forall_ε_eq_zero_iff (f := ⟨I, f⟩) (g := ⟨I, f'⟩) (Sum.inr ⟨(i, _), hμ⟩))
          have e : W ⟨I, f''⟩ ⟨I, f''⟩ i (Equiv.refl I) = W ⟨I, f⟩ ⟨I, f⟩ i (Equiv.refl I) :=
            if_congr (and_congr_left' hw') rfl rfl
          rw [hcomp, hcomp, hmut, hiso, ih _ _ _ hr, e, one_mul, pow_succ']
      rw [ep, eq']
      refine (hcomp _ _ _ _ _).trans ((congrArg (· * _) (key _ _ _ _ hw)).trans ?_)
      have h4 : ∀ a : Multiplicative (ZMod 2), a ^ 4 = 1 ∧ a ^ 6 = 1 ∧ a ^ 8 = 1 := by decide
      fin_cases p'
      · exact (congrArg (· * _) (h4 _).1).trans (one_mul _)
      · have hne : ¬ ∀ a b, f.ε a b = 0 := fun h => by
          have hh : f.ε i j = -1 := hp
          rw [h i j] at hh
          norm_num at hh
        exact (congrArg (fun a => a ^ _ * _) (if_neg fun h => hne h.1)).trans
          ((congrArg (· * _) (one_pow _)).trans (one_mul _))
      · exact (congrArg (· * _) (h4 _).2.1).trans (one_mul _)
      · exact (congrArg (· * _) (h4 _).2.2).trans (one_mul _)
  intro e
  have h := (hcomp _ _ _ _ _).symm.trans ((hlift R hrel _ _ _ _ e).trans (hcomp _ _ _ _ _))
  rw [hiso, hmut, hmut] at h
  have w0 : W f₀ f₀ k₀ (Equiv.refl f₀.1) = Multiplicative.ofAdd 1 :=
    if_pos ⟨hε, HEq.rfl, HEq.rfl⟩
  have w1 : W f₀ f₀ (σ₀ k₀) (Equiv.refl f₀.1) = 1 := if_neg fun hh => hne (eq_of_heq hh.2.1)
  rw [w0, w1, one_mul, mul_one] at h
  exact absurd h (by decide)

/-- The saturated modular group is not commutative: on a feed with `ε = 0` a mutation in a
direction `k` and a feed isomorphism `σ` with `σ k ≠ k`, both of the feed to itself, give two
morphisms in the two orders. -/
theorem map_mutationPath_comp_isoPath_ne {f₀ : IndexedFeed.{u}} (hε : ∀ a b, f₀.2.ε a b = 0)
    {k₀ : f₀.1} {σ₀ : f₀.1 ≃ f₀.1} (hne : σ₀ k₀ ≠ k₀) (hσ : f₀.2.IsIsomorphism f₀.2 σ₀)
    (h₀ : f₀.2.IsMutation f₀.2 k₀ (Equiv.refl f₀.1)) :
    (CategoryTheory.Quotient.functor SaturatedRel).map
        (mutationPath k₀ (Equiv.refl f₀.1) h₀ ≫ isoPath σ₀ hσ) ≠
      (CategoryTheory.Quotient.functor SaturatedRel).map
        (isoPath σ₀ hσ ≫ mutationPath k₀ (Equiv.refl f₀.1) h₀) := by
  classical
  -- the action on signed indices of the feeds with `ε = 0`
  let V : IndexedFeed.{u} → Type u := fun f => {_v : f.1 × Bool // ∀ a b, f.2.ε a b = 0}
  let act : ∀ {f g : IndexedFeed.{u}}, (f ⟶ g) → V f → V g := fun {f g} e v =>
    ⟨Sum.elim (fun σ => (σ.1 v.1.1, v.1.2))
      (fun kμ => (kμ.1.2 v.1.1, xor v.1.2 (decide (v.1.1 = kμ.1.1)))) (e : FeedStep f g),
      (forall_ε_eq_zero_iff e).2 v.2⟩
  let F : Paths IndexedFeed.{u} ⥤ Type u :=
    Paths.lift { obj := fun f => V f, map := fun e => ↾(act e) }
  have hF : ∀ (x y : IndexedFeed.{u})
      (p q : ((Paths.of IndexedFeed.{u}).obj x) ⟶ ((Paths.of IndexedFeed.{u}).obj y)),
      SaturatedRel (X := x) (Y := y) p q → ∀ v : V x, (F.map p v).1 = (F.map q v).1 := by
    intro x y p q h v
    rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, hx, rfl, rfl⟩ |
      ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
      ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, dI, i, j, p', w, ⟨-, hp⟩, hw, rfl, rfl⟩
    · rfl
    · rfl
    · refine Prod.ext rfl (congrArg (xor v.1.2) ?_)
      exact decide_eq_decide.2 (Equiv.eq_symm_apply σ).symm
    · rfl
    · refine Prod.ext (μ.symm_apply_apply _) ?_
      show xor (xor v.1.2 (decide (v.1.1 = k))) (decide (μ v.1.1 = μ k)) = v.1.2
      by_cases hk : v.1.1 = k <;> simp [μ.injective.eq_iff, hk]
    · obtain ⟨I, f⟩ := x
      have h0 : p' = 0 := by
        have hij : f.ε i j = 0 := v.2 i j
        rw [hij] at hp
        exact Fin.ext (show (p' : ℕ) = 0 by omega)
      subst h0
      -- a round acts on signed indices as `r`
      let r : I × Bool → I × Bool := fun u => (Equiv.swap i j u.1, xor u.2 (decide (u.1 = i)))
      have key : ∀ (n : ℕ) (f g : RationalFeed I)
          (w : ((Paths.of IndexedFeed.{u}).obj ⟨I, f⟩) ⟶ ((Paths.of IndexedFeed.{u}).obj ⟨I, g⟩)),
          @IsPolygonWalk I dI i j n f g w → ∀ v : V ⟨I, f⟩, (F.map w v).1 = r^[n] v.1 := by
        intro n
        induction n with
        | zero =>
          rintro f g w ⟨rfl, rfl⟩ v
          rfl
        | succ n ih =>
          rintro f g w ⟨f', f'', hμ, hσ, t, ht, rfl⟩ v
          rw [Function.iterate_succ_apply]
          refine Eq.trans ?_ ((ih _ _ _ ht (F.map (mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i
            (Equiv.refl I) hμ ≫
              isoPath (f := ⟨I, f'⟩) (g := ⟨I, f''⟩) (Equiv.swap i j) hσ) v)).trans
              (congrArg r^[n] ?_))
          · rw [← Category.assoc, F.map_comp _ t]
            rfl
          · refine Prod.ext rfl (congrArg (xor v.1.2) ?_)
            exact decide_eq_decide.2 Iff.rfl
      refine (key 4 f f _ hw v).trans (Prod.ext ?_ ?_)
      · show Equiv.swap i j (Equiv.swap i j (Equiv.swap i j (Equiv.swap i j v.1.1))) = v.1.1
        simp
      · show xor (xor (xor (xor v.1.2 (decide (v.1.1 = i))) (decide (Equiv.swap i j v.1.1 = i)))
          (decide (Equiv.swap i j (Equiv.swap i j v.1.1) = i)))
            (decide (Equiv.swap i j (Equiv.swap i j (Equiv.swap i j v.1.1)) = i)) = v.1.2
        simp only [Equiv.swap_apply_self]
        cases v.1.2 <;> cases decide (v.1.1 = i) <;>
          cases decide (Equiv.swap i j v.1.1 = i) <;> rfl
  have hFeq : ∀ (x y : Paths IndexedFeed.{u}) (p q : x ⟶ y),
      SaturatedRel p q → F.map p = F.map q :=
    fun x y p q h => by
      ext v
      exact Subtype.ext (hF x y p q h v)
  intro e
  have h := congrArg (CategoryTheory.Quotient.lift SaturatedRel F hFeq).map e
  have hv := congrArg (fun φ => (φ (⟨(k₀, false), hε⟩ : V f₀)).1.2) h
  refine absurd hv ?_
  change xor false (@decide (k₀ = k₀) (Classical.propDecidable _)) ≠
    xor false (@decide (σ₀ k₀ = k₀) (Classical.propDecidable _))
  simp [hne]

end Cluster
