/-
The relations of the saturated groupoid hold for the maps of the feed tori.
-/
import Canon.Cluster.SaturatedMorphism
import Canon.Lemmas.Checks.FockGoncharov.FeedTori
import Canon.Lemmas.Cluster.FiniteType.RankTwoStrand
import Canon.Lemmas.Cluster.QuantumIntertwiner.Groupoid

/-!
# The `(h + 2)`-gon relations give trivial cluster transformations

Two feed cluster transformations with one morphism in the saturated groupoid give the same maps of
the feed `X`-tori and of the feed `A`-tori. For the `X`-tori the `(h + 2)`-gon relations are the
periods of the mutations at two labels, seen from a third label. For the `A`-tori they follow by
adding a new label for each label of the feed: the new coordinates of the map `p` of the larger feed
are the old coordinates.

## Main results

* `Checks.FeedTori.map_polygon`: the relation (20).
* `Checks.FeedTori.map_eq_of_isSameMorphism`: equal morphisms give equal maps.
-/

open CategoryTheory Cluster ClusterAlgebra RationalFeed RationalFeed.ensemblePoints

namespace Checks.FeedTori

universe u v

variable {P : Type v} [CoefficientSemifield P]

section Period

open Strand

/-- A turn is undone by the turn at the other label. -/
theorem turn_swap_turn_swap (s : Strand P) : turn (swap (turn (swap s))) = s := by
  obtain ⟨a, b, z, β, γ, u, v⟩ := s
  simp only [turn, swap, inv_add_one, Strand.mk.injEq, neg_neg, inv_inv]
  refine ⟨?_, trivial, ?_, trivial, trivial, ?_, trivial⟩
  · exact of_ofMul (by
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow]; match_scalars <;> omega)
  · exact of_ofMul (by
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow]; match_scalars <;> omega)
  · rcases le_total 0 v with hv | hv <;> rcases le_total 0 β with hβ | hβ <;>
      simp [hv, hβ]

/-- The period of type `A₁ × A₁`. -/
theorem turn_iterate_four {s : Strand P} (hβ : s.β = 0) (hγ : s.γ = 0) : turn^[4] s = s := by
  obtain ⟨a, b, z, β, γ, u, v⟩ := s
  simp only at hβ hγ
  subst hβ hγ
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, turn]
  simp only [inv_add_one, Strand.mk.injEq, neg_neg, inv_inv, max_self, zpow_zero, neg_zero, mul_one,
    zero_mul, add_zero, true_and, and_true]
  exact of_ofMul (by
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]; match_scalars <;> omega)

/-- **The periods of rank two**, with a third label. -/
theorem turn_iterate_gon (p : Fin 4) {s : Strand P} (h1 : s.γ = -((p : ℕ) : ℤ))
    (h2 : s.β = min ((p : ℕ) : ℤ) 1) : turn^[![2, 3, 4, 6] p + 2] s = s := by
  rcases Nat.eq_zero_or_pos (p : ℕ) with hp | hp
  · obtain rfl : p = 0 := Fin.ext hp
    exact turn_iterate_four (by simpa using h2) (by simpa using h1)
  · have hβ : s.β = 1 := by omega
    have h := Strand.polygon s (by omega) (by omega) (by rw [h1, hβ]; omega)
    have hn : (if -(s.β * s.γ) = 1 then 3 else if -(s.β * s.γ) = 2 then 4 else 6) =
        ![2, 3, 4, 6] p := by
      rw [h1, hβ]
      fin_cases p <;> first | exact absurd hp (lt_irrefl 0) | rfl
    rw [hn] at h
    rw [add_comm, Function.iterate_add_apply, h]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    have hs : ∀ t : Strand P, swap (swap t) = t := fun t => rfl
    have e := turn_swap_turn_swap (swap (turn (swap s)))
    rw [hs] at e
    rw [e, turn_swap_turn_swap]

end Period

section Walk

variable {I : FintypeCat.{u}} [DecidableEq I] {i j : I}

/-- What a strand records of a feed and a point at two labels. -/
def HasPair (i j : I) (f : RationalFeed I) (x : I → P) (s : Strand P) : Prop :=
  s.a = x i ∧ s.b = x j ∧ s.β = f.ε j i ∧ s.γ = f.ε i j

/-- What a strand records of a feed and a point at a third label. -/
def HasThird (i j l : I) (f : RationalFeed I) (x : I → P) (s : Strand P) : Prop :=
  s.z = x l ∧ s.u = f.ε l i ∧ s.v = f.ε l j

/-- One round of a polygon turns the strands. -/
theorem hasPair_walk (hij : i ≠ j) (n : ℕ) :
    ∀ {f g : RationalFeed I}
      {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
      (_ : IsPolygonWalk i j n f g w) {x : I → P} {s : Strand P} (_ : HasPair i j f x s),
      HasPair i j g (mapX P w x) (Strand.turn^[n] s) ∧
        ∀ l, l ≠ i → l ≠ j → HasThird i j l f x s →
          HasThird i j l g (mapX P w x) (Strand.turn^[n] s) := by
  induction n with
  | zero =>
    rintro f g w ⟨rfl, rfl⟩ x s hs
    rw [eqToHom_refl, mapX_id]
    exact ⟨hs, fun l _ _ h => h⟩
  | succ n ih =>
    rintro f g w ⟨f', f'', hμ, hσ, r, hr, rfl⟩ x s ⟨ha, hb, hβ, hγ⟩
    rw [mapX_comp, mapX_comp, mapX_mutationPath, mapX_isoPath]
    set y : I → P := (mutateXPoint f i x ∘ (Equiv.refl I).symm) ∘ (Equiv.swap i j).symm with hy
    have hyi : y i = mutateXPoint f i x j := by simp [hy]
    have hyj : y j = (x i)⁻¹ := by simp [hy, mutateXPoint]
    have eij : f''.ε i j = -f.ε j i := by
      have h1 := hσ.1 j i
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
      exact h1.trans (hμ.2.1 j i (Or.inr rfl))
    have eji : f''.ε j i = -f.ε i j := by
      have h1 := hσ.1 i j
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
      exact h1.trans (hμ.2.1 i j (Or.inl rfl))
    obtain ⟨h1, h2⟩ := ih hr (x := y) (s := Strand.turn s) ⟨by
        rw [hyi, mutateXPoint_of_ne f hij.symm, Strand.turn, ha, hb, hβ], by
        rw [hyj, Strand.turn, ha], by rw [eji, Strand.turn, hγ], by rw [eij, Strand.turn, hβ]⟩
    refine ⟨h1, fun l hli hlj ⟨hz, hu, hv⟩ => h2 l hli hlj ⟨?_, ?_, ?_⟩⟩
    · rw [hy, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hli hlj,
        Equiv.refl_symm, Equiv.coe_refl, Function.comp_id,
        mutateXPoint_of_ne f hli, Strand.turn, ha, hz, hu]
    · have h3 := hσ.1 l j
      rw [Equiv.swap_apply_of_ne_of_ne hli hlj, Equiv.swap_apply_right] at h3
      rw [h3]
      simp only [Strand.turn, hu, hv, hγ]
      rcases le_or_gt (f.ε l i * f.ε i j) 0 with hle | hlt
      · refine Eq.trans ?_ (hμ.2.2.1 l j hli hij.symm hle).symm
        rcases lt_trichotomy (f.ε l i) 0 with h | h | h
        · have h' : 0 ≤ f.ε i j := by nlinarith
          rw [max_eq_left h', max_eq_left (by omega)]
          ring
        · rw [h]
          simp
        · have h' : f.ε i j ≤ 0 := by nlinarith
          rw [max_eq_right h', max_eq_right (by omega)]
          ring
      · refine Eq.trans ?_ (hμ.2.2.2 l j hli hij.symm hlt).symm
        rcases lt_trichotomy (f.ε l i) 0 with h | h | h
        · have h' : f.ε i j < 0 := by nlinarith
          rw [max_eq_right h'.le, max_eq_left (by omega), abs_of_neg h]
          ring
        · rw [h, zero_mul] at hlt
          exact absurd hlt (lt_irrefl _)
        · have h' : 0 < f.ε i j := by nlinarith
          rw [max_eq_left h'.le, max_eq_right (by omega), abs_of_pos h]
          ring
    · have h3 := hσ.1 l i
      rw [Equiv.swap_apply_of_ne_of_ne hli hlj, Equiv.swap_apply_left] at h3
      rw [h3]
      exact (congrArg Neg.neg hu).trans (hμ.2.1 l i (Or.inr rfl)).symm

/-- The relation (20) on the feed `X`-tori, for two labels. -/
theorem mapX_polygon_of_ne (hij : i ≠ j) (p : Fin 4) {f g : RationalFeed I}
    (h1 : f.ε i j = -((p : ℕ) : ℤ)) (h2 : f.ε j i = min ((p : ℕ) : ℤ) 1)
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
    (hw : IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f g w) (x : I → P) : mapX P w x = x := by
  funext l
  obtain ⟨hP, hT⟩ := hasPair_walk hij _ hw (x := x)
    (s := ⟨x i, x j, x l, f.ε j i, f.ε i j, f.ε l i, f.ε l j⟩) ⟨rfl, rfl, rfl, rfl⟩
  rw [turn_iterate_gon p h1 h2] at hP hT
  rcases eq_or_ne l i with rfl | hli
  · exact hP.1.symm
  · rcases eq_or_ne l j with rfl | hlj
    · exact hP.2.1.symm
    · exact (hT l hli hlj ⟨rfl, rfl, rfl⟩).1.symm

end Walk

section Framing

open Sum

variable {I : FintypeCat.{u}} [DecidableEq I]

/-- The feed `f` with a new label joined to each of its labels. -/
def framed (f : RationalFeed I) : RationalFeed (FintypeCat.of (I ⊕ I)) where
  ε := Matrix.fromBlocks f.ε (-1) 1 0
  d := Sum.elim f.d f.d
  d_pos := Sum.rec f.d_pos f.d_pos
  skew := by
    rintro (i | i) (j | j)
    · exact f.skew i j
    · rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm, neg_div]
    · rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm, neg_div]
    · simp

/-- The new coordinates of the map `p` of the framed feed are the old coordinates. -/
theorem monomialPoint_framed (f : RationalFeed I) (a : I → P) (l : I) :
    monomialPoint (framed f) (Sum.elim a 1) (inr l) = a l := by
  cases nonempty_fintype I
  have h : ∀ m, a m ^ (1 : Matrix I I ℤ) l m = (Pi.mulSingle l (a l) : I → P) m := fun m => by
    rcases eq_or_ne m l with rfl | hm
    · rw [Matrix.one_apply_eq, zpow_one, Pi.mulSingle_eq_same]
    · rw [Matrix.one_apply_ne hm.symm, zpow_zero, Pi.mulSingle_eq_of_ne hm]
  simp only [monomialPoint, finprod_eq_prod_of_fintype, Fintype.prod_sum_type, framed,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, h]
  simp

/-- New labels with coordinate `1` do not change the mutation of a feed `A`-torus. -/
theorem mutateAPoint_elim {J J' : Type*} [Finite J] [Finite J'] {f : RationalFeed J}
    {f' : RationalFeed (J ⊕ J')} (h : ∀ a b, f'.ε (inl a) (inl b) = f.ε a b) (k : J) (a : J → P) :
    mutateAPoint f' (inl k) (Sum.elim a 1) = Sum.elim (mutateAPoint f k a) 1 := by
  cases nonempty_fintype J
  cases nonempty_fintype J'
  funext l
  rcases l with l | l
  · rcases eq_or_ne l k with rfl | hl
    · simp [mutateAPoint, finprod_eq_prod_of_fintype, h]
    · simp [mutateAPoint, hl]
  · simp [mutateAPoint]

/-- New labels with coordinate `1` do not change the maps of a polygon. -/
theorem mapA_walk_elim {i j : I} (n : ℕ) :
    ∀ {f g : RationalFeed I} {f' g' : RationalFeed (FintypeCat.of (I ⊕ I))}
      {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
      {w' : (Paths.of IndexedFeed.{u}).obj ⟨FintypeCat.of (I ⊕ I), f'⟩ ⟶
        (Paths.of IndexedFeed.{u}).obj ⟨FintypeCat.of (I ⊕ I), g'⟩}
      (_ : IsPolygonWalk i j n f g w) (_ : IsPolygonWalk (inl i : I ⊕ I) (inl j) n f' g' w')
      (_ : ∀ a b, f'.ε (inl a) (inl b) = f.ε a b) (a : I → P),
      mapA P w' (Sum.elim a 1) = Sum.elim (mapA P w a) 1 := by
  induction n with
  | zero =>
    rintro f g f' g' w w' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h a
    rw [eqToHom_refl, eqToHom_refl, mapA_id, mapA_id]
  | succ n ih =>
    rintro f g f' g' w w' ⟨f₁, f₂, hμ, hσ, r, hr, rfl⟩ ⟨f₁', f₂', hμ', hσ', r', hr', rfl⟩ h a
    rw [mapA_comp, mapA_comp, mapA_mutationPath, mapA_isoPath, mapA_comp, mapA_comp,
      mapA_mutationPath, mapA_isoPath, mutateAPoint_elim h]
    have hl : ∀ l, Equiv.swap (inl i : I ⊕ I) (inl j) (inl l) = inl (Equiv.swap i j l) := by
      intro l
      rw [← Equiv.Perm.sumCongr_swap_refl]
      rfl
    have hr₀ : ∀ l, Equiv.swap (inl i : I ⊕ I) (inl j) (inr l) = inr l := by
      intro l
      rw [← Equiv.Perm.sumCongr_swap_refl]
      rfl
    have e : (Sum.elim (mutateAPoint f i a) 1 ∘ (Equiv.refl (I ⊕ I)).symm) ∘
        (Equiv.swap (inl i) (inl j)).symm =
          Sum.elim ((mutateAPoint f i a ∘ (Equiv.refl I).symm) ∘ (Equiv.swap i j).symm)
            (1 : I → P) := by
      funext l
      rcases l with l | l <;> simp [hl, hr₀]
    refine (congrArg (mapA P r') e).trans (ih hr hr' (fun b c => ?_) _)
    have h1 := hσ.1 (Equiv.swap i j b) (Equiv.swap i j c)
    have h2 := hσ'.1 (Equiv.swap (inl i) (inl j) (inl b)) (Equiv.swap (inl i) (inl j) (inl c))
    rw [Equiv.swap_apply_self, Equiv.swap_apply_self] at h1 h2
    rw [h1, h2, hl, hl]
    have h3 := hμ.exchange_eq (Equiv.swap i j b) (Equiv.swap i j c)
    have h4 := hμ'.exchange_eq (inl (Equiv.swap i j b)) (inl (Equiv.swap i j c))
    refine h4.trans (Eq.trans ?_ h3.symm)
    simp [mutation_ε, matrixMutation, h]

attribute [local instance] FintypeCat.fintype in
/-- The relation (20) on the feed `A`-tori, for two labels. -/
theorem mapA_polygon_of_ne {i j : I} (hij : i ≠ j) (p : Fin 4) {f g : RationalFeed I}
    (h1 : f.ε i j = -((p : ℕ) : ℤ)) (h2 : f.ε j i = min ((p : ℕ) : ℤ) 1)
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
    (hw : IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f g w) (a : I → P) : mapA P w a = a := by
  obtain ⟨g', w', hw'⟩ := exists_isPolygonWalk (I := FintypeCat.of (I ⊕ I)) (inl i) (inl j)
    (![2, 3, 4, 6] p + 2) (framed f)
  have hne : (inl i : I ⊕ I) ≠ inl j := fun h => hij (inl_injective h)
  have hx := mapX_polygon_of_ne (I := FintypeCat.of (I ⊕ I)) (f := framed f) hne p h1 h2 hw'
    (monomialPoint (framed f) (Sum.elim a 1))
  obtain ⟨rfl, -⟩ := (gonLength_eq p ▸ hw').exists_phase one_pos (p := p) (s := -1)
    ⟨hne, Nat.le_of_lt_succ p.isLt, Or.inr rfl, by
      rw [show (framed f).ε (inl i) (inl j) = _ from h1]; ring, by
      rw [show (framed f).ε (inl j) (inl i) = _ from h2]; ring⟩
  have he := monomialPoint_mapA w' (Sum.elim a 1)
  rw [mapA_walk_elim _ hw hw' (fun _ _ => rfl)] at he
  funext l
  exact ((monomialPoint_framed f (mapA P w a) l).symm.trans
    (congrFun (he.trans hx) (inr l))).trans (monomialPoint_framed f a l)

end Framing

section Relations

variable {I : FintypeCat.{u}} [DecidableEq I]

/-- Two rounds in one direction return to the feed and to the point. -/
theorem polygon_self {i : I} {n : ℕ} {f g : RationalFeed I}
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
    (hw : IsPolygonWalk i i (n + 2) f g w) :
    ∃ r : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩,
      IsPolygonWalk i i n f g r ∧ (∀ x, mapX P w x = mapX P r x) ∧
        ∀ a, mapA P w a = mapA P r a := by
  obtain ⟨f₁, f₂, hμ, hσ, r, ⟨f₃, f₄, hμ', hσ', r', hr', rfl⟩, rfl⟩ := hw
  have hid : ∀ {a b : RationalFeed I}, a.IsIsomorphism b (Equiv.swap i i) → b = a := fun h =>
    RationalFeed.ext (funext₂ fun b c => by simpa using h.1 b c)
      (funext fun b => by simpa using h.2 b)
  obtain rfl := hid hσ
  obtain rfl := hid hσ'
  obtain rfl := eq_of_isMutation hμ
  obtain rfl : f₄ = f := (eq_of_isMutation hμ').trans (mutation_mutation_eq f i)
  refine ⟨r', hr', fun x => ?_, fun x => ?_⟩
  · simp only [mapX_comp, mapX_mutationPath, mapX_isoPath, Equiv.swap_self, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_id, mutateXPoint_mutation]
  · simp only [mapA_comp, mapA_mutationPath, mapA_isoPath, Equiv.swap_self, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_id, mutateAPoint_mutation]

attribute [local instance] FintypeCat.fintype in
/-- The relation (20): a polygon is a trivial cluster transformation. -/
theorem map_polygon {i j : I} (p : Fin 4) {f : RationalFeed I}
    (h1 : f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i)) (h2 : f.ε i j = -((p : ℕ) : ℤ))
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩}
    (hw : IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f f w) :
    (∀ x, mapX P w x = x) ∧ ∀ a, mapA P w a = a := by
  rcases eq_or_ne i j with rfl | hij
  · rw [ε_self_eq_zero] at h2
    obtain rfl : p = 0 := by exact_mod_cast neg_eq_zero.1 h2.symm
    obtain ⟨r, hr, hx, ha⟩ := polygon_self (n := 2) (P := P) hw
    obtain ⟨r', ⟨_, rfl⟩, hx', ha'⟩ := polygon_self (n := 0) (P := P) hr
    exact ⟨fun x => (hx x).trans ((hx' x).trans (mapX_id _)),
      fun a => (ha a).trans ((ha' a).trans (mapA_id _))⟩
  · have h3 : f.ε j i = min ((p : ℕ) : ℤ) 1 := by
      have h := (isGonPair_of_saturated f hij p h1 (s := -1) (Or.inr rfl) (by rw [h2]; ring)).snd
      linarith
    exact ⟨mapX_polygon_of_ne hij p h2 h3 hw, mapA_polygon_of_ne hij p h2 h3 hw⟩

/-- The relations that present the saturated groupoid hold for the maps of the feed tori. -/
theorem map_eq_of_saturatedRel {f g : IndexedFeed.{u}}
    {c c' : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g}
    (h : @SaturatedRel.{u} f g c c') :
    (∀ x, mapX P c x = mapX P c' x) ∧ ∀ a, mapA P c a = mapA P c' a := by
  rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ |
    ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
    ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, inst, i, j, p', w, ⟨h1, h2⟩, hw, rfl, rfl⟩
  · exact ⟨fun x => mapX_comp _ _ x, fun a => mapA_comp _ _ a⟩
  · rw [eqToHom_refl, Category.comp_id]
    exact ⟨fun x => (mapX_id x).symm, fun a => (mapA_id a).symm⟩
  · refine ⟨fun x => (mapX_comp _ _ x).trans ?_, fun a => (mapA_comp _ _ a).trans ?_⟩
    · have e := mutateXPoint_comp_symm σ hσ.1 (σ.symm k) x
      rw [σ.apply_symm_apply] at e
      exact congrArg (· ∘ μ.symm) e
    · have e := mutateAPoint_comp_symm σ hσ.1 (σ.symm k) a
      rw [σ.apply_symm_apply] at e
      exact congrArg (· ∘ μ.symm) e
  · exact ⟨fun x => mapX_comp _ _ x, fun a => mapA_comp _ _ a⟩
  · rw [eqToHom_refl, Category.comp_id]
    refine ⟨fun x => (mapX_comp _ _ x).trans (Eq.trans ?_ (mapX_id x).symm),
      fun a => (mapA_comp _ _ a).trans (Eq.trans ?_ (mapA_id a).symm)⟩
    · have e := mutateXPoint_comp_symm (P := P) μ hμ.exchange_eq k (mutateXPoint f.2 k x)
      rw [mutateXPoint_mutation] at e
      exact (congrArg (· ∘ μ) e).trans
        (by rw [Function.comp_assoc, μ.symm_comp_self, Function.comp_id])
    · have e := mutateAPoint_comp_symm (P := P) μ hμ.exchange_eq k (mutateAPoint f.2 k a)
      rw [mutateAPoint_mutation] at e
      exact (congrArg (· ∘ μ) e).trans
        (by rw [Function.comp_assoc, μ.symm_comp_self, Function.comp_id])
  · rw [eqToHom_refl]
    obtain ⟨hx, ha⟩ := map_polygon (P := P) p' h1 h2 hw
    exact ⟨fun x => (hx x).trans (mapX_id x).symm, fun a => (ha a).trans (mapA_id a).symm⟩

end Relations

/-- **Transformations with one morphism in the saturated groupoid give the same maps of the feed
tori**: they differ by a trivial cluster transformation. -/
theorem map_eq_of_isSameMorphism {f g : IndexedFeed.{u}} {c c' : Quiver.Path f g}
    (h : IsSameMorphism c c') :
    (∀ x, mapX P c x = mapX P c' x) ∧ ∀ a, mapA P c a = mapA P c' a := by
  have hX := congrArg (CategoryTheory.Quotient.lift SaturatedRel.{u} (torusX P) fun _ _ c c' h =>
    ConcreteCategory.hom_ext _ _ (map_eq_of_saturatedRel h).1).map h
  have hA := congrArg (CategoryTheory.Quotient.lift SaturatedRel.{u} (torusA P) fun _ _ c c' h =>
    ConcreteCategory.hom_ext _ _ (map_eq_of_saturatedRel h).2).map h
  exact ⟨fun x => ConcreteCategory.congr_hom hX x, fun a => ConcreteCategory.congr_hom hA a⟩

end Checks.FeedTori
