/-
Tests for the composition of transformations between indexed feeds.
-/
import Canon.Cluster.IndexedFeedTransformation.Composition
import Canon.Cluster.SaturatedModularGroup.Sanity
import Canon.Cluster.SaturatedMorphism.Sanity
import Canon.Lemmas.Cluster.QuantumIntertwiner.Groupoid

/-!
# Tests for the composition of transformations between indexed feeds

* the lengths add, composition is associative with the empty transformations as units, and a
  composite with one step appends that step;
* the class in the saturated groupoid of a composite is the composite of the classes, and the
  operators of a composite multiply in the reversed order;
* the mutation of the linear feed of type `A₃` and its inverse compose to two steps, which are
  not the empty transformation, though their class is the identity;
* the bijection of the index sets of a composite is that of the first transformation followed by
  that of the second, so composition is not commutative on loops, and it is cancellative;
* composition respects the identifications, every mutation composed with the mutation back has
  the class of the empty transformation, every polygon transformation is a round of two steps
  composed with transformations which make it trivial, and five rounds of the feed of type `A₂`
  compose to ten steps with the class of the empty transformation, no fewer rounds doing so;
* four rounds of two unlinked indices, six of the feed of type `B₂` and eight of the feed of type
  `G₂` compose to the class of the empty transformation, and no smaller number that leads back.
-/

namespace Cluster.IndexedFeedCompositionSanity

open CategoryTheory SaturatedTests

universe u

variable {f g h l : IndexedFeed.{u}}

/-- The bijection of the index sets along a transformation, read off letter by letter. -/
def indexEquiv {f : IndexedFeed.{u}} : ∀ {g : IndexedFeed.{u}}, Quiver.Path f g → (f.1 ≃ g.1)
  | _, .nil => Equiv.refl _
  | _, .cons c e => (indexEquiv c).trans (Sum.elim (fun s => s.1) (fun s => s.1.2) e)

/-- The `n`-th iterate of a loop, each time composed with one more copy. -/
def rounds {f : IndexedFeed.{u}} (c : IndexedFeed.Transformation f f) :
    ℕ → IndexedFeed.Transformation f f
  | 0 => Quiver.Path.nil
  | n + 1 => (rounds c n).comp c

/-- The steps of a composite are those of the two transformations. -/
theorem length_comp (c₁ : IndexedFeed.Transformation f g) (c₂ : IndexedFeed.Transformation g h) :
    Quiver.Path.length (c₁.comp c₂) = Quiver.Path.length c₁ + Quiver.Path.length c₂ :=
  Quiver.Path.length_comp c₁ c₂

/-- A composite with one step appends it. -/
theorem comp_single (c : IndexedFeed.Transformation f g) (e : g ⟶ h) :
    c.comp e.toPath = Quiver.Path.cons c e :=
  rfl

/-- Composition is associative. -/
theorem comp_assoc (c₁ : IndexedFeed.Transformation f g) (c₂ : IndexedFeed.Transformation g h)
    (c₃ : IndexedFeed.Transformation h l) : (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) :=
  Quiver.Path.comp_assoc c₁ c₂ c₃

/-- The empty transformations are units. -/
theorem comp_nil (c : IndexedFeed.Transformation f g) :
    c.comp Quiver.Path.nil = c ∧
      IndexedFeed.Transformation.comp (Quiver.Path.nil : IndexedFeed.Transformation f f) c = c :=
  ⟨rfl, Quiver.Path.nil_comp c⟩

/-- The bijection of the index sets of a composite is the bijection of the first transformation
followed by that of the second. -/
theorem indexEquiv_comp (c₁ : IndexedFeed.Transformation f g)
    (c₂ : IndexedFeed.Transformation g h) :
    indexEquiv (c₁.comp c₂) = (indexEquiv c₁).trans (indexEquiv c₂) := by
  unfold IndexedFeed.Transformation.comp
  induction c₂ with
  | nil => exact (Equiv.trans_refl _).symm
  | cons c e ih => rw [Quiver.Path.comp_cons, indexEquiv, indexEquiv, ih, Equiv.trans_assoc]

/-- A composite determines either transformation when the other is given. -/
theorem comp_cancel (c c' : IndexedFeed.Transformation f g)
    (d d' : IndexedFeed.Transformation g h) :
    (c.comp d = c'.comp d → c = c') ∧ (c.comp d = c.comp d' → d = d') :=
  ⟨fun e => Quiver.Path.comp_injective_left d e, fun e => Quiver.Path.comp_injective_right c e⟩

/-- The class of a composite is the composite of the classes. -/
theorem map_comp (c₁ : IndexedFeed.Transformation f g) (c₂ : IndexedFeed.Transformation g h) :
    (Quotient.functor SaturatedRel.{u}).map (c₁.comp c₂) =
      (Quotient.functor SaturatedRel.{u}).map (X := f) (Y := g) c₁ ≫
        (Quotient.functor SaturatedRel.{u}).map (X := g) (Y := h) c₂ :=
  (Quotient.functor SaturatedRel).map_comp (X := f) (Y := g) (Z := h) c₁ c₂

/-- Composites of transformations with the same morphisms have the same morphism. -/
theorem isSameMorphism_comp {c c' : IndexedFeed.Transformation f g}
    {d d' : IndexedFeed.Transformation g h} (hc : IsSameMorphism c c') (hd : IsSameMorphism d d') :
    IsSameMorphism (c.comp d) (c'.comp d') :=
  (map_comp c d).trans ((congrArg₂ (fun a b => a ≫ b) hc hd).trans (map_comp c' d').symm)

/-- `μ_k μ_k = id`: a mutation composed with the mutation back has the class of the empty
transformation. -/
theorem isSameMorphism_mutation_comp_mutation (k : f.1) (μ : f.1 ≃ g.1)
    (hμ : f.2.IsMutation g.2 k μ) :
    IsSameMorphism
      (IndexedFeed.Transformation.comp (mutationPath k μ hμ : IndexedFeed.Transformation f g)
        (mutationPath (μ k) μ.symm (isMutation_symm hμ)))
      Quiver.Path.nil :=
  SaturatedMorphismSanity.isSameMorphism_mutation_twice k μ hμ (isMutation_symm hμ)

/-- The operators of a composite multiply in the reversed order. -/
theorem quantumIntertwiner_comp_transformation (ħ : ℝ) (c₁ : IndexedFeed.Transformation f g)
    (c₂ : IndexedFeed.Transformation g h) :
    quantumIntertwiner ħ (c₁.comp c₂) =
      quantumIntertwiner ħ c₁ ∘L quantumIntertwiner ħ c₂ :=
  quantumIntertwiner_comp ħ c₁ c₂

/-- The mutation of the linear feed of type `A₃` and the mutation back compose to a
transformation of two steps, not the empty one. -/
theorem exists_comp_linearA3 :
    ∃ (c : IndexedFeed.Transformation linearA3 cyclicA3)
      (d : IndexedFeed.Transformation cyclicA3 linearA3),
      Quiver.Path.length (c.comp d) = 2 ∧ c.comp d ≠ Quiver.Path.nil ∧
        IsSameMorphism (c.comp d) Quiver.Path.nil := by
  refine ⟨mutationPath (f := linearA3) (g := cyclicA3) (1 : Fin 3) (Equiv.refl (Fin 3))
    mutationHom_linearA3_cyclicA3.1, mutationPath (f := cyclicA3) (g := linearA3) (1 : Fin 3)
      (Equiv.refl (Fin 3)) (isMutation_symm mutationHom_linearA3_cyclicA3.1),
    length_comp _ _, fun e => ?_, isSameMorphism_mutation_comp_mutation (f := linearA3)
      (g := cyclicA3) (1 : Fin 3) (Equiv.refl (Fin 3)) mutationHom_linearA3_cyclicA3.1⟩
  have h2 := congrArg Quiver.Path.length e
  exact absurd ((length_comp _ _).symm.trans h2) (show (2 : ℕ) ≠ 0 by decide)

/-- For the feed of three unlinked indices the transpositions of `0, 1` and of `1, 2` compose in
the two orders to different transformations, with different bijections of the indices. -/
theorem exists_comp_ne_comp_swap :
    ∃ (f : IndexedFeed.{0}) (c d : IndexedFeed.Transformation f f),
      indexEquiv (c.comp d) ≠ indexEquiv (d.comp c) ∧ c.comp d ≠ d.comp c := by
  let f : IndexedFeed.{0} := skewFeed (n := 3) (fun _ _ => 0) (fun _ _ => neg_zero.symm)
  let c : IndexedFeed.Transformation f f :=
    isoPath (f := f) (g := f) (show Fin 3 ≃ Fin 3 from Equiv.swap 0 1)
      ⟨fun _ _ => rfl, fun _ => rfl⟩
  let d : IndexedFeed.Transformation f f :=
    isoPath (f := f) (g := f) (show Fin 3 ≃ Fin 3 from Equiv.swap 1 2)
      ⟨fun _ _ => rfl, fun _ => rfl⟩
  have h : indexEquiv (c.comp d) ≠ indexEquiv (d.comp c) := fun e => by
    rw [indexEquiv_comp, indexEquiv_comp] at e
    exact absurd (congrArg (fun s : Fin 3 ≃ Fin 3 => s 0) e) (by
      show ¬ (Equiv.swap (1 : Fin 3) 2 (Equiv.swap 0 1 0) = Equiv.swap 0 1 (Equiv.swap 1 2 0))
      decide)
  exact ⟨f, c, d, h, fun e => h (congrArg indexEquiv e)⟩

/-- The iterates of a loop have the powers of its class. -/
theorem map_rounds (c : IndexedFeed.Transformation f f) (n : ℕ) :
    toEnd ((Quotient.functor SaturatedRel.{u}).map (rounds c n)) =
      toEnd ((Quotient.functor SaturatedRel.{u}).map (X := f) (Y := f) c) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (Quotient.functor SaturatedRel.{u}).map_id f
  | succ n ih =>
    rw [pow_succ', ← ih]
    exact map_comp (rounds c n) c

/-- A polygon transformation is a round of a mutation and a feed isomorphism composed with the
other rounds, and the composite has the class of the empty transformation and a phase for its
operator. -/
theorem exists_round_comp_of_isPolygonTransformation {I : FintypeCat.{u}} [DecidableEq I]
    {i j : I} {p : Fin 4} {a : RationalFeed I}
    {w : IndexedFeed.Transformation (⟨I, a⟩ : IndexedFeed.{u}) ⟨I, a⟩}
    (hw : IsPolygonTransformation i j p a a w) :
    ∃ (b : RationalFeed I) (u : IndexedFeed.Transformation (⟨I, a⟩ : IndexedFeed.{u}) ⟨I, b⟩)
      (r : IndexedFeed.Transformation (⟨I, b⟩ : IndexedFeed.{u}) ⟨I, a⟩),
      Quiver.Path.length u = 2 ∧ w = u.comp r ∧ IsSameMorphism (u.comp r) Quiver.Path.nil ∧
      ∀ ħ : ℝ, 0 < ħ → ∃ z : Circle, quantumIntertwiner ħ u ∘L quantumIntertwiner ħ r =
        (z : ℂ) • ContinuousLinearMap.id ℂ _ := by
  obtain ⟨n, hn⟩ : ∃ n, ![2, 3, 4, 6] p + 2 = n + 1 := ⟨_, rfl⟩
  have hs := SaturatedMorphismSanity.isSameMorphism_of_isPolygonTransformation hw
  have hp := fun ħ (hħ : (0 : ℝ) < ħ) =>
    SaturatedMorphismSanity.exists_phase_of_isPolygonTransformation hħ hw
  have h := hw.2.2.2
  rw [hn] at h
  obtain ⟨b', b, hμ, hσ, r, -, rfl⟩ := h
  let u : IndexedFeed.Transformation (⟨I, a⟩ : IndexedFeed.{u}) ⟨I, b⟩ :=
    IndexedFeed.Transformation.comp (g := ⟨I, b'⟩)
      (mutationPath (f := ⟨I, a⟩) (g := ⟨I, b'⟩) i (Equiv.refl I) hμ)
      (isoPath (f := ⟨I, b'⟩) (g := ⟨I, b⟩) (Equiv.swap i j) hσ)
  have e := comp_assoc (f := (⟨I, a⟩ : IndexedFeed.{u})) (g := ⟨I, b'⟩) (h := ⟨I, b⟩)
    (l := ⟨I, a⟩) (mutationPath i (Equiv.refl I) hμ) (isoPath (Equiv.swap i j) hσ) r
  refine ⟨b, u, r, length_comp _ _, e.symm, e.symm ▸ hs, fun ħ hħ => ?_⟩
  obtain ⟨z, hz⟩ := hp ħ hħ
  exact ⟨z, (quantumIntertwiner_comp_transformation ħ u r).symm.trans (e.symm ▸ hz)⟩

/-- Five rounds, each the mutation of the feed of type `A₂` followed by the transposition, compose
to ten steps with the class of the empty transformation; one to four rounds do not. -/
theorem pentagon_rounds :
    ∃ (hμ : feedA2.2.IsMutation feedA2'.2 (0 : Fin 2) (Equiv.refl (Fin 2)))
      (hσ : feedA2'.2.IsIsomorphism feedA2.2 swap01),
      let c : IndexedFeed.Transformation feedA2 feedA2 :=
        IndexedFeed.Transformation.comp
          (mutationPath (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ)
          (isoPath (f := feedA2') (g := feedA2) swap01 hσ)
      Quiver.Path.length (rounds c 5) = 10 ∧ IsSameMorphism (rounds c 5) Quiver.Path.nil ∧
        ∀ n, 0 < n → n < 5 → ¬ IsSameMorphism (rounds c n) Quiver.Path.nil := by
  obtain ⟨hμ, hσ, h⟩ := orderOf_pentagon_feedA2
  refine ⟨hμ, hσ, ?_⟩
  intro c
  have hc : toEnd ((Quotient.functor SaturatedRel.{0}).map (X := feedA2) (Y := feedA2) c) =
      toEnd (mutationHom (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ ≫
        isoHom (f := feedA2') (g := feedA2) swap01 hσ) :=
    map_comp (f := feedA2) (g := feedA2') (h := feedA2)
      (mutationPath (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ)
      (isoPath (f := feedA2') (g := feedA2) swap01 hσ)
  have hl : Quiver.Path.length c = 2 := length_comp _ _
  refine ⟨?_, ?_, fun n h0 h5 hn => ?_⟩
  · simp only [rounds, length_comp, hl]
    rfl
  · refine Eq.trans ?_ ((Quotient.functor SaturatedRel.{0}).map_id feedA2).symm
    refine (map_rounds c 5).trans ?_
    rw [hc, ← h]
    exact pow_orderOf_eq_one _
  · have e : toEnd ((Quotient.functor SaturatedRel.{0}).map (rounds c n)) = 1 :=
      hn.trans ((Quotient.functor SaturatedRel.{0}).map_id feedA2)
    rw [map_rounds, hc] at e
    exact absurd (Nat.le_of_dvd h0 (h ▸ orderOf_dvd_of_pow_eq_one e)) (by omega)

section RankTwo

variable {I I' : Type u} [Finite I] [Finite I']

/-- The feed `f` has two indices, `k` with the multiplier `s` and `a` with the multiplier `t`, and
`ε k a = x` and `ε a k = y`. -/
def IsPairAt (s t : ℚ) (x y : ℤ) (f : RationalFeed I) (k : I) : Prop :=
  ∃ a, a ≠ k ∧ (∀ b, b = k ∨ b = a) ∧ f.ε k a = x ∧ f.ε a k = y ∧ f.d k = s ∧ f.d a = t

/-- A mutation in either direction changes the signs of both entries. -/
theorem IsPairAt.of_isMutation {s t : ℚ} {x y : ℤ} {f : RationalFeed I} {g : RationalFeed I'}
    {i : I} {μ : I ≃ I'} (hμ : f.IsMutation g i μ) {k : I} (h : IsPairAt s t x y f k) :
    IsPairAt s t (-x) (-y) g (μ k) := by
  obtain ⟨a, ha, hall, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨μ a, fun e => ha (μ.injective e), fun b => ?_, hμ.2.1 k a ?_, hμ.2.1 a k ?_, hμ.1 k,
    hμ.1 a⟩
  · exact (hall (μ.symm b)).imp (fun e => by rw [← e, μ.apply_symm_apply])
      fun e => by rw [← e, μ.apply_symm_apply]
  · exact (hall i).imp Eq.symm Eq.symm
  · exact ((hall i).imp Eq.symm Eq.symm).symm

/-- A feed isomorphism keeps the entries. -/
theorem IsPairAt.of_isIsomorphism {s t : ℚ} {x y : ℤ} {f : RationalFeed I} {g : RationalFeed I'}
    {σ : I ≃ I'} (hσ : f.IsIsomorphism g σ) {k : I} (h : IsPairAt s t x y f k) :
    IsPairAt s t x y g (σ k) := by
  obtain ⟨a, ha, hall, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨σ a, fun e => ha (σ.injective e), fun b => ?_, hσ.1 k a, hσ.1 a k, hσ.2 k, hσ.2 a⟩
  exact (hall (σ.symm b)).imp (fun e => by rw [← e, σ.apply_symm_apply])
    fun e => by rw [← e, σ.apply_symm_apply]

/-- A mutation in either direction changes the signs of both entries, read backwards too. -/
theorem isPairAt_isMutation_iff {s t : ℚ} {x y : ℤ} {f : RationalFeed I} {g : RationalFeed I'}
    {i : I} {μ : I ≃ I'} (hμ : f.IsMutation g i μ) (k : I) :
    IsPairAt s t x y g (μ k) ↔ IsPairAt s t (-x) (-y) f k := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.of_isMutation (isMutation_symm hμ)
  · simpa using h.of_isMutation hμ

/-- A feed isomorphism keeps the entries, read backwards too. -/
theorem isPairAt_isIsomorphism_iff {s t : ℚ} {x y : ℤ} {f : RationalFeed I} {g : RationalFeed I'}
    {σ : I ≃ I'} (hσ : f.IsIsomorphism g σ) (k : I) :
    IsPairAt s t x y g (σ k) ↔ IsPairAt s t x y f k :=
  ⟨fun h => by simpa using h.of_isIsomorphism (isIsomorphism_symm hσ),
    fun h => h.of_isIsomorphism hσ⟩

open Classical in
/-- The weight modulo `N` of the index `k` of the feed `f`: `1` if `ε k a = x` and `ε a k = y`,
`-1` if `ε k a = -x` and `ε a k = -y`, for the only other index `a` and the multipliers `s` of `k`
and `t` of `a`, and `0` for all other feeds. -/
noncomputable def pairWeight (N : ℕ) (s t : ℚ) (x y : ℤ) (f : RationalFeed I) (k : I) :
    Multiplicative (ZMod N) :=
  if IsPairAt s t x y f k then Multiplicative.ofAdd 1
  else if IsPairAt s t (-x) (-y) f k then Multiplicative.ofAdd (-1) else 1

/-- A feed isomorphism keeps the weights. -/
theorem pairWeight_isIsomorphism {N : ℕ} {s t : ℚ} {x y : ℤ} {f : RationalFeed I}
    {g : RationalFeed I'} {σ : I ≃ I'} (hσ : f.IsIsomorphism g σ) (k : I) :
    pairWeight N s t x y g (σ k) = pairWeight N s t x y f k := by
  classical
  unfold pairWeight
  simp only [isPairAt_isIsomorphism_iff hσ]

/-- A mutation changes the signs of the weights, if a zero weight is its own negative. -/
theorem pairWeight_isMutation {N : ℕ} {s t : ℚ} {x y : ℤ} (hN : x = 0 → (1 : ZMod N) = -1)
    {f : RationalFeed I} {g : RationalFeed I'} {i : I} {μ : I ≃ I'} (hμ : f.IsMutation g i μ)
    (k : I) : pairWeight N s t x y g (μ k) = (pairWeight N s t x y f k)⁻¹ := by
  classical
  unfold pairWeight
  simp only [isPairAt_isMutation_iff hμ, neg_neg]
  by_cases h : IsPairAt s t x y f k
  · by_cases h' : IsPairAt s t (-x) (-y) f k
    · rw [if_pos h', if_pos h, ← ofAdd_neg, ← hN]
      obtain ⟨a, ha, hall, h1, -⟩ := h
      obtain ⟨b, hb, -, h2, -⟩ := h'
      obtain rfl : b = a := (hall b).resolve_left hb
      omega
    · rw [if_pos h, if_neg h', if_pos h, ofAdd_neg]
  · by_cases h' : IsPairAt s t (-x) (-y) f k
    · rw [if_pos h', if_neg h, if_pos h', ofAdd_neg, inv_inv]
    · rw [if_neg h, if_neg h', if_neg h', if_neg h, inv_one]

end RankTwo

section RankTwoFunctor

variable {N : ℕ} {s t : ℚ} {x y : ℤ}

/-- The weight of a letter: that of the direction for a mutation, zero for a feed isomorphism. -/
noncomputable def letterWeight (N : ℕ) (s t : ℚ) (x y : ℤ) {f g : IndexedFeed.{u}} (e : f ⟶ g) :
    Multiplicative (ZMod N) :=
  Sum.elim (fun _ => 1) (fun kμ => pairWeight N s t x y f.2 kμ.1.1) (e : FeedStep f g)

/-- The functor that adds the weights of the letters of a formal composite. -/
noncomputable def pairWeightFunctor (N : ℕ) (s t : ℚ) (x y : ℤ) :
    Paths IndexedFeed.{u} ⥤ SingleObj (Multiplicative (ZMod N)) :=
  Paths.lift { obj := fun _ => SingleObj.star _, map := fun e => letterWeight N s t x y e }

/-- The sum of the weights of the directions of the mutations of a formal composite. -/
noncomputable def pathWeight (N : ℕ) (s t : ℚ) (x y : ℤ) {f g : Paths IndexedFeed.{u}}
    (p : f ⟶ g) : Multiplicative (ZMod N) :=
  (pairWeightFunctor N s t x y).map p

/-- A feed isomorphism has the weight zero. -/
theorem pathWeight_isoPath {f g : IndexedFeed.{u}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) : pathWeight N s t x y (isoPath σ h) = 1 :=
  Paths.lift_toPath _ _

/-- A mutation has the weight of its direction. -/
theorem pathWeight_mutationPath {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) :
    pathWeight N s t x y (mutationPath k μ h) = pairWeight N s t x y f.2 k :=
  Paths.lift_toPath _ _

/-- The weights add in a composite. -/
theorem pathWeight_comp {f g h : Paths IndexedFeed.{u}} (p : f ⟶ g) (q : g ⟶ h) :
    pathWeight N s t x y (p ≫ q) = pathWeight N s t x y p * pathWeight N s t x y q :=
  ((pairWeightFunctor N s t x y).map_comp p q).trans
    (mul_comm (pathWeight N s t x y q) (pathWeight N s t x y p))

/-- The empty composite has the weight zero. -/
theorem pathWeight_id (f : Paths IndexedFeed.{u}) : pathWeight N s t x y (𝟙 f) = 1 :=
  (pairWeightFunctor N s t x y).map_id f

/-- The weight of `n` rounds of a polygon, from the weights `a` of `i` and `b` of `j` at its start:
two rounds have the weight `a - b`. -/
theorem pathWeight_of_isPolygonWalk (hN : x = 0 → (1 : ZMod N) = -1) {I : FintypeCat.{u}}
    [DecidableEq I] {i j : I} (n : ℕ) :
    ∀ (f g : RationalFeed I)
      (w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩),
      IsPolygonWalk i j n f g w → pathWeight N s t x y w =
        (pairWeight N s t x y f i * (pairWeight N s t x y f j)⁻¹) ^ (n / 2) *
          pairWeight N s t x y f i ^ (n % 2) := by
  induction n with
  | zero =>
    rintro f g w ⟨rfl, rfl⟩
    exact (pathWeight_id _).trans (by simp)
  | succ n ih =>
    rintro f g w ⟨f', f'', hμ, hσ, r, hr, rfl⟩
    have hi : pairWeight N s t x y f'' i = (pairWeight N s t x y f j)⁻¹ := by
      rw [← pairWeight_isMutation hN hμ j, ← pairWeight_isIsomorphism hσ, Equiv.refl_apply,
        Equiv.swap_apply_right]
    have hj : pairWeight N s t x y f'' j = (pairWeight N s t x y f i)⁻¹ := by
      rw [← pairWeight_isMutation hN hμ i, ← pairWeight_isIsomorphism hσ, Equiv.refl_apply,
        Equiv.swap_apply_left]
    rw [pathWeight_comp, pathWeight_comp, ih _ _ _ hr, pathWeight_isoPath, pathWeight_mutationPath,
      one_mul, hi, hj, inv_inv]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have h1 : 2 * m / 2 = m := by omega
      have h2 : 2 * m % 2 = 0 := by omega
      have h3 : (2 * m + 1) / 2 = m := by omega
      have h4 : (2 * m + 1) % 2 = 1 := by omega
      rw [h1, h2, h3, h4, pow_zero, pow_one, mul_one, mul_comm, mul_comm (_)⁻¹]
    · have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m + 1) % 2 = 1 := by omega
      have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h4 : (2 * m + 1 + 1) % 2 = 0 := by omega
      rw [h1, h2, h3, h4, pow_zero, pow_one, mul_one, pow_succ,
        mul_comm (_)⁻¹ (pairWeight N s t x y f i), mul_left_comm]

/-- Composites that are identified in the groupoid have the same weight, if weights are taken modulo
half the number `h + 2` of the rounds of the polygon for `p = 0, 2, 3`. -/
theorem pathWeight_eq_of_saturatedRel {p : Fin 4} (hp : p ≠ 1) (hN : 2 * N = ![2, 3, 4, 6] p + 2)
    (hx : x = -(p : ℤ)) (hy : y = if p = 0 then 0 else 1) (f g : IndexedFeed.{u})
    (v w : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g)
    (h : SaturatedRel (X := f) (Y := g) v w) :
    pathWeight N s t x y v = pathWeight N s t x y w := by
  have h0 : x = 0 → (1 : ZMod N) = -1 := by
    intro e
    have hp0 : p = 0 := Fin.ext (show (p : ℕ) = 0 by omega)
    subst hp0
    obtain rfl : N = 2 := by
      have : 2 * N = 4 := hN
      omega
    decide
  rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ |
    ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
    ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, _, i, j, p', w, ⟨h1, h2⟩, hw, rfl, rfl⟩
  · exact (pathWeight_comp _ _).trans (by
      rw [pathWeight_isoPath, pathWeight_isoPath, pathWeight_isoPath, mul_one])
  · exact (pathWeight_comp _ _).trans (by
      rw [pathWeight_isoPath, one_mul])
  · refine (pathWeight_comp _ _).trans ?_
    rw [pathWeight_isoPath, pathWeight_mutationPath, pathWeight_mutationPath,
      one_mul, ← pairWeight_isIsomorphism hσ (σ.symm k), σ.apply_symm_apply]
  · exact (pathWeight_comp _ _).trans (by
      rw [pathWeight_isoPath, pathWeight_mutationPath, pathWeight_mutationPath,
        mul_one])
  · refine (pathWeight_comp _ _).trans
      (((congrArg _ (pathWeight_comp _ _)).trans ?_).trans (pathWeight_id _).symm)
    rw [pathWeight_mutationPath, pathWeight_mutationPath, pairWeight_isMutation h0 hμ]
    exact (congrArg _ (mul_one _)).trans (mul_inv_cancel _)
  · refine Eq.trans ?_ (pathWeight_id _).symm
    rw [pathWeight_of_isPolygonWalk h0 _ _ _ _ hw]
    by_cases hij : i = j
    · subst hij
      rw [ε_self] at h2
      obtain rfl : p' = 0 := Fin.ext (by simpa using h2.symm)
      simp
    by_cases hpp : p' = p
    · subst hpp
      rw [← hN, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos, pow_zero, mul_one]
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one]
    · have hne : (p' : ℕ) ≠ p := fun e => hpp (Fin.ext e)
      have hp1 : (p : ℕ) ≠ 1 := fun e => hp (Fin.ext e)
      have hy' : ((p : ℕ) = 0 ∧ y = 0) ∨ ((p : ℕ) ≠ 0 ∧ y = 1) := by
        by_cases e : p = 0
        · exact Or.inl ⟨congrArg Fin.val e, hy.trans (if_pos e)⟩
        · exact Or.inr ⟨fun e' => e (Fin.ext e'), hy.trans (if_neg e)⟩
      have hi : pairWeight N s t x y f.2 i = 1 := by
        unfold pairWeight
        rw [if_neg, if_neg] <;> rintro ⟨a, -, hall, h3, h4, -⟩ <;>
          obtain rfl : j = a := (hall j).resolve_left (Ne.symm hij) <;> omega
      have hj : pairWeight N s t x y f.2 j = 1 := by
        unfold pairWeight
        rw [if_neg, if_neg] <;> rintro ⟨a, -, hall, h3, h4, -⟩ <;>
          obtain rfl : i = a := (hall i).resolve_left hij
        · rw [h3] at h1
          rcases hy' with ⟨e, rfl⟩ | ⟨e, rfl⟩
          · omega
          · have e' : (p' : ℤ) = 1 := by omega
            rw [e', one_mul] at h1
            omega
        · omega
      rw [hi, hj, inv_one, mul_one, one_pow, one_pow, mul_one]

/-- The weight of the iterates of a loop. -/
theorem pathWeight_rounds {f : IndexedFeed.{u}} (c : IndexedFeed.Transformation f f) (n : ℕ) :
    pathWeight N s t x y (rounds c n) = pathWeight N s t x y (f := f) (g := f) c ^ n := by
  induction n with
  | zero =>
    exact (pathWeight_id (N := N) (s := s) (t := t) (x := x) (y := y) _).trans (pow_zero _).symm
  | succ n ih => exact (pathWeight_comp _ _).trans ((congrArg (· * _) ih).trans (pow_succ _ _).symm)

/-- Let `p` be `0`, `2` or `3` and `2 * N = h + 2`. From the feed of two indices with `ε 0 1 = -p`
and unequal multipliers, one round, a mutation followed by the transposition, leads to another feed
and a second one back. The iterates of these two rounds composed have the class of the empty
transformation exactly at the multiples of `N`: this is the relation of the square, the hexagon and
the octagon. -/
theorem isSameMorphism_rounds_twoFeed_iff {p : Fin 4} (hp : p ≠ 1)
    (hN : 2 * N = ![2, 3, 4, 6] p + 2) (hx : x = -(p : ℤ)) (hy : y = if p = 0 then 0 else 1)
    (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) (h : (x : ℚ) * s = -(y * t))
    (h' : ((-y : ℤ) : ℚ) * t = -((-x : ℤ) * s)) :
    ∃ (c : IndexedFeed.Transformation (twoFeed x y s t hs ht h) (twoFeed (-y) (-x) t s ht hs h'))
      (d : IndexedFeed.Transformation (twoFeed (-y) (-x) t s ht hs h') (twoFeed x y s t hs ht h)),
      Quiver.Path.length c = 2 ∧ Quiver.Path.length d = 2 ∧
        ∀ n, IsSameMorphism (rounds (c.comp d) n) Quiver.Path.nil ↔ N ∣ n := by
  have hx' : ((-x : ℤ) : ℚ) * s = -((-y : ℤ) * t) := by push_cast; linarith
  have hy' : (y : ℚ) * t = -(x * s) := by linarith
  have μ := isMutation_twoFeed (a' := -x) (b' := -y) hs ht h hx' rfl rfl
  have σ := isIsomorphism_twoFeed hs ht hx' h'
  have μ' := isMutation_twoFeed (a' := y) (b' := x) ht hs h' hy' (neg_neg y).symm (neg_neg x).symm
  have σ' := isIsomorphism_twoFeed ht hs hy' h
  let F := twoFeed x y s t hs ht h
  let F' := twoFeed (-x) (-y) s t hs ht hx'
  let G := twoFeed (-y) (-x) t s ht hs h'
  let G' := twoFeed y x t s ht hs hy'
  let c : IndexedFeed.Transformation F G := IndexedFeed.Transformation.comp (g := F')
    (mutationPath (f := F) (g := F') (0 : Fin 2) (Equiv.refl (Fin 2)) μ)
    (isoPath (f := F') (g := G) swap01 σ)
  let d : IndexedFeed.Transformation G F := IndexedFeed.Transformation.comp (g := G')
    (mutationPath (f := G) (g := G') (0 : Fin 2) (Equiv.refl (Fin 2)) μ')
    (isoPath (f := G') (g := F) swap01 σ')
  have hc : (Quotient.functor SaturatedRel.{0}).map (X := F) (Y := F) (c.comp d) =
      roundHom (I := FintypeCat.of (Fin 2)) 0 1 μ σ ≫
        roundHom (I := FintypeCat.of (Fin 2)) 0 1 μ' σ' :=
    (map_comp c d).trans (congrArg₂ (fun a b => a ≫ b) (map_comp _ _) (map_comp _ _))
  have hpow : toEnd ((Quotient.functor SaturatedRel.{0}).map (X := F) (Y := F) (c.comp d)) ^ N =
      1 := by
    rw [hc]
    refine @polygon_two_rounds (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) (0 : Fin 2)
      (1 : Fin 2) _ _ _ _ p ⟨?_, hx⟩ μ σ μ' σ' N hN
    change x = -((p : ℤ) * y)
    by_cases e : p = 0
    · rw [hx, hy, if_pos e, e]
      rfl
    · rw [hx, hy, if_neg e, mul_one]
  have hF : pairWeight N s t x y F.2 (0 : Fin 2) = Multiplicative.ofAdd 1 := by
    unfold pairWeight
    exact if_pos ⟨(1 : Fin 2), show (1 : Fin 2) ≠ 0 by decide,
      show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide, rfl, rfl, rfl, rfl⟩
  have hG : pairWeight N s t x y G.2 (0 : Fin 2) = 1 := by
    unfold pairWeight
    rw [if_neg, if_neg] <;> exact fun ⟨_, _, _, _, _, e, _⟩ => hst e.symm
  have hw : pathWeight N s t x y (f := F) (g := F) (c.comp d) = Multiplicative.ofAdd 1 :=
    (pathWeight_comp _ _).trans ((congrArg₂ (fun a b => a * b)
      ((pathWeight_comp _ _).trans (congrArg₂ (fun a b => a * b)
        ((pathWeight_mutationPath (f := F) (g := F') (0 : Fin 2) _ μ).trans hF)
        (pathWeight_isoPath (f := F') (g := G) swap01 σ)))
      ((pathWeight_comp _ _).trans (congrArg₂ (fun a b => a * b)
        ((pathWeight_mutationPath (f := G) (g := G') (0 : Fin 2) _ μ').trans hG)
        (pathWeight_isoPath (f := G') (g := F) swap01 σ')))).trans (by simp))
  refine ⟨c, d, rfl, rfl, fun n => ⟨fun e => ?_, ?_⟩⟩
  · have e' : pathWeight N s t x y (rounds (c.comp d) n) = 1 :=
      (congrArg (CategoryTheory.Quotient.lift SaturatedRel (pairWeightFunctor N s t x y)
        (pathWeight_eq_of_saturatedRel hp hN hx hy)).map e).trans (pathWeight_id _)
    rw [pathWeight_rounds, hw, ← ofAdd_nsmul, nsmul_one] at e'
    exact (ZMod.natCast_eq_zero_iff n N).mp (Multiplicative.ofAdd.injective e')
  · rintro ⟨m, rfl⟩
    refine Eq.trans ?_ ((Quotient.functor SaturatedRel.{0}).map_id F).symm
    refine (map_rounds (c.comp d) (N * m)).trans ?_
    rw [pow_mul, hpow, one_pow]
    rfl

/-- Two unlinked indices with the multipliers `1` and `2`, the feed of type `B₂` and the feed of
type `G₂`: two rounds composed come back to the feed, and their iterates have the class of the
empty transformation exactly at the multiples of `2`, of `3` and of `4`. -/
theorem square_hexagon_octagon :
    (∃ (g : IndexedFeed.{0}) (c : IndexedFeed.Transformation
        (twoFeed 0 0 1 2 one_pos two_pos (by norm_num)) g) (d : IndexedFeed.Transformation g _),
      Quiver.Path.length c = 2 ∧ Quiver.Path.length d = 2 ∧
        ∀ n, IsSameMorphism (rounds (c.comp d) n) Quiver.Path.nil ↔ 2 ∣ n) ∧
    (∃ (c : IndexedFeed.Transformation feedB2 feedB2')
        (d : IndexedFeed.Transformation feedB2' feedB2),
      Quiver.Path.length c = 2 ∧ Quiver.Path.length d = 2 ∧
        ∀ n, IsSameMorphism (rounds (c.comp d) n) Quiver.Path.nil ↔ 3 ∣ n) ∧
    ∃ (c : IndexedFeed.Transformation feedG2 feedG2')
        (d : IndexedFeed.Transformation feedG2' feedG2),
      Quiver.Path.length c = 2 ∧ Quiver.Path.length d = 2 ∧
        ∀ n, IsSameMorphism (rounds (c.comp d) n) Quiver.Path.nil ↔ 4 ∣ n :=
  ⟨⟨_, isSameMorphism_rounds_twoFeed_iff (p := 0) (x := 0) (y := 0) (by decide) rfl rfl rfl
      one_pos two_pos (by norm_num) (by norm_num) (by norm_num)⟩,
    isSameMorphism_rounds_twoFeed_iff (p := 2) (x := -2) (y := 1) (by decide) rfl rfl rfl
      one_pos two_pos (by norm_num) (by norm_num) (by norm_num),
    isSameMorphism_rounds_twoFeed_iff (p := 3) (x := -3) (y := 1) (by decide) rfl rfl rfl
      one_pos three_pos (by norm_num) (by norm_num) (by norm_num)⟩

end RankTwoFunctor

end Cluster.IndexedFeedCompositionSanity
