/-
Chains of a space relative to a system of balls at ideal points.
-/
import Canon.Lemmas.SingularHomology.SmallChainMap
import Canon.Lemmas.Homology.EquivariantComparison
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Chains relative to a system of balls

Let a group act on a space `H` and on a set `P` of ideal points, and let a system of disjoint open
sets `ball p`, `p : P`, be permuted accordingly, with a filter of deep neighbourhoods at each ideal
point; in the application `H` is hyperbolic space, `P` the fixed points of the cusps and the balls
are horoballs. The complex on the simplices that lie in no ball, with the points of one ball
identified with its ideal point in degree zero, has a free action in positive degrees when the
action on `H` is free. Every chain of the space `H ⊕ P`, in which the deep neighbourhoods are
neighbourhoods of the ideal points, is sent to this complex by an equivariant chain map.

## Main definitions and results

* `CuspChains.BallSystem`, `CuspChains.BallSystem.Simplex`, `CuspChains.BallSystem.boundary`.
* `CuspChains.BallSystem.Hat`: the space with the ideal points added.
* `CuspChains.BallSystem.toRelative`, with `CuspChains.BallSystem.boundary_toRelative` and
  `CuspChains.BallSystem.toRelative_smul`: the equivariant chain map.
-/

noncomputable section

open Finsupp SingularSubdivision Set Topology

namespace CuspChains

/-- A system of disjoint open balls at ideal points, permuted by a group, with deep
neighbourhoods. -/
structure BallSystem (G H P : Type*) [Group G] [TopologicalSpace H] [MulAction G H]
    [MulAction G P] where
  /-- The ball at an ideal point. -/
  ball : P → Set H
  /-- The balls are open. -/
  isOpen_ball : ∀ p, IsOpen (ball p)
  /-- Balls at different points are disjoint. -/
  eq_of_mem : ∀ {p q x}, x ∈ ball p → x ∈ ball q → p = q
  /-- The group permutes the balls. -/
  smul_mem_ball : ∀ (g : G) p x, g • x ∈ ball (g • p) ↔ x ∈ ball p
  /-- The deep neighbourhoods of an ideal point. -/
  nhd : P → Filter H
  /-- The ball is a deep neighbourhood. -/
  ball_mem_nhd : ∀ p, ball p ∈ nhd p
  /-- The group permutes the deep neighbourhoods. -/
  preimage_mem_nhd : ∀ (g : G) p (U : Set H), U ∈ nhd (g • p) → (g • ·) ⁻¹' U ∈ nhd p

variable {G H P : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H]

namespace BallSystem

variable (S : BallSystem G H P)

omit [ContinuousConstSMul G H] in
/-- A translate of a ball is the ball of the translated point. -/
theorem smul_mem_ball_iff (g : G) (p : P) (x : H) : g • x ∈ S.ball p ↔ x ∈ S.ball (g⁻¹ • p) := by
  rw [← S.smul_mem_ball g (g⁻¹ • p), smul_inv_smul]

/-- The basis of the relative complex: the simplices that lie in no ball and, in degree zero
only, the ideal points. -/
abbrev Simplex (n : ℕ) :=
  {σ : C(Splx n, H) // ∀ p, ¬ range σ ⊆ S.ball p} ⊕ {_p : P // n = 0}

/-- The action on the basis. -/
instance instMulActionSimplex (n : ℕ) : MulAction G (S.Simplex n) where
  smul g := Sum.map
    (fun σ => ⟨g • σ.1, fun p hp => σ.2 (g⁻¹ • p) (by
      rintro _ ⟨t, rfl⟩
      exact (S.smul_mem_ball_iff g p (σ.1 t)).1 (hp ⟨t, rfl⟩))⟩)
    (fun p => ⟨g • p.1, p.2⟩)
  one_smul := by
    rintro (σ | p)
    · exact congrArg Sum.inl (Subtype.ext (one_smul G σ.1))
    · exact congrArg Sum.inr (Subtype.ext (one_smul G p.1))
  mul_smul := by
    rintro g h (σ | p)
    · exact congrArg Sum.inl (Subtype.ext (mul_smul g h σ.1))
    · exact congrArg Sum.inr (Subtype.ext (mul_smul g h p.1))

/-- A simplex in no ball is moved to itself only by an element fixing a point. -/
theorem eq_one_of_smul_inl (hfree : ∀ (g : G) (x : H), g • x = x → g = 1) {n : ℕ} (g : G)
    (σ : {σ : C(Splx n, H) // ∀ p, ¬ range σ ⊆ S.ball p})
    (h : g • (Sum.inl σ : S.Simplex n) = Sum.inl σ) : g = 1 :=
  hfree g (σ.1 (stdSimplex.vertex 0))
    (DFunLike.congr_fun (congrArg Subtype.val (Sum.inl.inj h)) (stdSimplex.vertex 0))

/-- In positive degrees the action is free as soon as the action on the space is. -/
theorem eq_one_of_smul_eq (hfree : ∀ (g : G) (x : H), g • x = x → g = 1) {n : ℕ} (g : G)
    (s : S.Simplex (n + 1)) (h : g • s = s) : g = 1 := by
  rcases s with σ | p
  · exact S.eq_one_of_smul_inl hfree g σ h
  · exact absurd p.2 (Nat.succ_ne_zero n)

open Classical in
/-- A singular simplex of `H` as a chain of the relative complex. -/
def reduce (n : ℕ) (σ : C(Splx n, H)) : S.Simplex n →₀ ℤ :=
  if h : ∀ p, ¬ range σ ⊆ S.ball p then single (.inl ⟨σ, h⟩) 1
  else if hn : n = 0 then single (.inr ⟨(_root_.not_forall_not.1 h).choose, hn⟩) 1 else 0

omit [ContinuousConstSMul G H] in
/-- A simplex in no ball is a basis element. -/
theorem reduce_of_forall {n : ℕ} {σ : C(Splx n, H)} (h : ∀ p, ¬ range σ ⊆ S.ball p) :
    S.reduce n σ = single (.inl ⟨σ, h⟩) 1 :=
  dif_pos h

omit [ContinuousConstSMul G H] in
/-- A point of a ball becomes its ideal point. -/
theorem reduce_zero_of_subset {σ : C(Splx 0, H)} {p : P} (h : range σ ⊆ S.ball p) :
    S.reduce 0 σ = single (.inr ⟨p, rfl⟩) 1 := by
  have he : ¬ ∀ q, ¬ range σ ⊆ S.ball q := fun h' => h' p h
  have hq : (_root_.not_forall_not.1 he).choose = p :=
    S.eq_of_mem ((_root_.not_forall_not.1 he).choose_spec ⟨stdSimplex.vertex 0, rfl⟩)
      (h ⟨stdSimplex.vertex 0, rfl⟩)
  rw [reduce, dif_neg he, dif_pos rfl]
  simp only [hq]

omit [ContinuousConstSMul G H] in
/-- A simplex in a ball becomes zero in positive degree. -/
theorem reduce_succ_of_subset {n : ℕ} {σ : C(Splx (n + 1), H)} {p : P}
    (h : range σ ⊆ S.ball p) : S.reduce (n + 1) σ = 0 := by
  rw [reduce, dif_neg fun h' => h' p h, dif_neg (Nat.succ_ne_zero n)]

/-- A chain of `H` as a chain of the relative complex. -/
def reduceChain (n : ℕ) : SChain H n →ₗ[ℤ] S.Simplex n →₀ ℤ :=
  linearCombination ℤ (S.reduce n)

/-- The boundary of the relative complex. -/
def boundary (n : ℕ) (s : S.Simplex (n + 1)) : S.Simplex n →₀ ℤ :=
  match s with
  | .inl σ => S.reduceChain n (sbdry H n (single σ.1 1))
  | .inr _ => 0

omit [ContinuousConstSMul G H] in
/-- The boundary of a simplex in one ball becomes zero. -/
theorem reduceChain_sbdry_of_subset {n : ℕ} {σ : C(Splx (n + 1), H)} {p : P}
    (h : range σ ⊆ S.ball p) : S.reduceChain n (sbdry H n (single σ 1)) = 0 := by
  rw [sbdry_single, map_sum]
  cases n with
  | zero =>
    have hf : ∀ i : Fin 2,
        S.reduceChain 0 (single (σ.comp (face 0 i)) 1) = single (.inr ⟨p, rfl⟩) 1 := fun i => by
      rw [reduceChain, linearCombination_single, one_smul]
      exact S.reduce_zero_of_subset (range_comp_subset h _)
    simp only [map_smul, hf]
    simp
  | succ n =>
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, reduceChain, linearCombination_single,
      S.reduce_succ_of_subset (range_comp_subset h _), smul_zero, smul_zero]

omit [ContinuousConstSMul G H] in
/-- Reduction commutes with the boundaries. -/
theorem boundary_reduceChain {n : ℕ} (c : SChain H (n + 1)) :
    linearCombination ℤ (S.boundary n) (S.reduceChain (n + 1) c) =
      S.reduceChain n (sbdry H n c) := by
  suffices h : linearCombination ℤ (S.boundary n) ∘ₗ S.reduceChain (n + 1) =
      S.reduceChain n ∘ₗ sbdry H n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, reduceChain, linearCombination_single, one_smul]
  by_cases h : ∀ p, ¬ range σ ⊆ S.ball p
  · rw [S.reduce_of_forall h, linearCombination_single, one_smul]
    rfl
  · simp only [not_forall, not_not] at h
    obtain ⟨p, hp⟩ := h
    rw [S.reduce_succ_of_subset hp, map_zero]
    exact (S.reduceChain_sbdry_of_subset hp).symm

omit [ContinuousConstSMul G H] in
/-- The boundary of the relative complex squares to zero. -/
theorem boundary_boundary {n : ℕ} (s : S.Simplex (n + 2)) :
    linearCombination ℤ (S.boundary n) (S.boundary (n + 1) s) = 0 := by
  rcases s with σ | p
  · exact (S.boundary_reduceChain _).trans (by rw [sbdry_sbdry, map_zero])
  · exact absurd p.2 (Nat.succ_ne_zero _)

/-- Reduction is equivariant. -/
theorem reduce_smul (g : G) {n : ℕ} (σ : C(Splx n, H)) :
    S.reduce n (g • σ) = mapDomain (g • ·) (S.reduce n σ) := by
  by_cases h : ∀ p, ¬ range σ ⊆ S.ball p
  · have h' : ∀ p, ¬ range ⇑(g • σ) ⊆ S.ball p := fun p hp => h (g⁻¹ • p) (by
      rintro _ ⟨t, rfl⟩
      exact (S.smul_mem_ball_iff g p _).1 (hp ⟨t, rfl⟩))
    rw [S.reduce_of_forall h, S.reduce_of_forall h', mapDomain_single]
    rfl
  · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 h
    have hp' : range ⇑(g • σ) ⊆ S.ball (g • p) := by
      rintro _ ⟨t, rfl⟩
      exact (S.smul_mem_ball g p _).2 (hp ⟨t, rfl⟩)
    cases n with
    | zero =>
      rw [S.reduce_zero_of_subset hp, S.reduce_zero_of_subset hp', mapDomain_single]
      rfl
    | succ n => rw [S.reduce_succ_of_subset hp, S.reduce_succ_of_subset hp', mapDomain_zero]

/-- The boundary is equivariant. -/
theorem boundary_smul (g : G) {n : ℕ} (s : S.Simplex (n + 1)) :
    S.boundary n (g • s) = mapDomain (g • ·) (S.boundary n s) := by
  rcases s with σ | p
  · change S.reduceChain n (sbdry H n (single (g • σ.1) 1)) =
      mapDomain (g • ·) (S.reduceChain n (sbdry H n (single σ.1 1)))
    rw [sbdry_single, sbdry_single, map_sum, map_sum, mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, reduceChain, linearCombination_single, linearCombination_single,
      one_smul, one_smul, mapDomain_smul, ← S.reduce_smul]
    rfl
  · exact absurd p.2 (Nat.succ_ne_zero n)

/-- The space `H` with the ideal points added. -/
def Hat (_S : BallSystem G H P) : Type _ := H ⊕ P

/-- A point of `H` in the space with the ideal points. -/
def incl (x : H) : S.Hat := Sum.inl x

/-- An ideal point in the space with the ideal points. -/
def ideal (p : P) : S.Hat := Sum.inr p

/-- A set is open when its trace on `H` is open and is a deep neighbourhood of its ideal
points. -/
instance instTopologicalSpaceHat : TopologicalSpace S.Hat where
  IsOpen U := IsOpen (S.incl ⁻¹' U) ∧ ∀ p, S.ideal p ∈ U → S.incl ⁻¹' U ∈ S.nhd p
  isOpen_univ := ⟨isOpen_univ, fun _ _ => Filter.univ_mem⟩
  isOpen_inter U V hU hV :=
    ⟨hU.1.inter hV.1, fun p hp => Filter.inter_mem (hU.2 p hp.1) (hV.2 p hp.2)⟩
  isOpen_sUnion 𝒞 h := by
    refine ⟨?_, fun p hp => ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (h U hU).1
    · obtain ⟨U, hU, hpU⟩ := hp
      exact Filter.mem_of_superset ((h U hU).2 p hpU) (preimage_mono (subset_sUnion_of_mem hU))

/-- The action on the space with the ideal points. -/
instance instMulActionHat : MulAction G S.Hat where
  smul g x := Sum.map (g • ·) (g • ·) x
  one_smul := by
    rintro (x | p)
    · exact congrArg Sum.inl (one_smul G x)
    · exact congrArg Sum.inr (one_smul G p)
  mul_smul := by
    rintro g h (x | p)
    · exact congrArg Sum.inl (mul_smul g h x)
    · exact congrArg Sum.inr (mul_smul g h p)

/-- The group acts by homeomorphisms on the space with the ideal points. -/
instance instContinuousConstSMulHat : ContinuousConstSMul G S.Hat :=
  ⟨fun g => continuous_def.2 fun U hU => ⟨hU.1.preimage (continuous_const_smul g),
    fun p hp => S.preimage_mem_nhd g p (S.incl ⁻¹' U) (hU.2 (g • p) hp)⟩⟩

omit [ContinuousConstSMul G H] in
/-- The space `H` is an open subspace of the space with the ideal points. -/
theorem isOpenEmbedding_incl : IsOpenEmbedding S.incl := by
  have hinj : Function.Injective S.incl := fun _ _ h => Sum.inl.inj h
  refine .of_continuous_injective_isOpenMap (continuous_def.2 fun U hU => hU.1) hinj
    fun U hU => ⟨?_, fun p hp => ?_⟩
  · rwa [preimage_image_eq _ hinj]
  · obtain ⟨x, -, hx⟩ := hp
    exact (Sum.inl_ne_inr hx).elim

/-- The ball completed by its ideal point. -/
def hatBall (p : P) : Set S.Hat := insert (S.ideal p) (S.incl '' S.ball p)

/-- The cover by the space and the completed balls. -/
def cover : Set (Set S.Hat) := insert (range S.incl) (range S.hatBall)

omit [ContinuousConstSMul G H] in
/-- A point of `H` is in a completed ball exactly when it is in the ball. -/
theorem incl_mem_hatBall {p : P} {x : H} : S.incl x ∈ S.hatBall p ↔ x ∈ S.ball p := by
  refine ⟨fun h => ?_, fun h => Or.inr ⟨x, h, rfl⟩⟩
  rcases h with h | ⟨y, hy, h⟩
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inl.inj h) ▸ hy

omit [ContinuousConstSMul G H] in
/-- An ideal point is only in its own completed ball. -/
theorem ideal_mem_hatBall {p q : P} : S.ideal q ∈ S.hatBall p ↔ q = p := by
  refine ⟨fun h => ?_, fun h => Or.inl (h ▸ rfl)⟩
  rcases h with h | ⟨y, -, h⟩
  · exact Sum.inr.inj h
  · exact (Sum.inl_ne_inr h).elim

omit [ContinuousConstSMul G H] in
/-- The interiors of the cover cover the space. -/
theorem iUnion_interior_cover : ⋃ U ∈ S.cover, interior U = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases x with x | p
  · exact mem_biUnion (mem_insert _ _) (by
      rw [S.isOpenEmbedding_incl.isOpen_range.interior_eq]
      exact ⟨x, rfl⟩)
  · have ho : IsOpen (S.hatBall p) := by
      refine ⟨?_, fun q hq => ?_⟩
      · have : S.incl ⁻¹' S.hatBall p = S.ball p := Set.ext fun x => S.incl_mem_hatBall
        rw [this]
        exact S.isOpen_ball p
      · obtain rfl := S.ideal_mem_hatBall.1 hq
        exact Filter.mem_of_superset (S.ball_mem_nhd q) fun x hx => S.incl_mem_hatBall.2 hx
    exact mem_biUnion (mem_insert_of_mem _ ⟨p, rfl⟩) (by
      rw [ho.interior_eq]
      exact Or.inl rfl)

/-- The part in `H` of a singular simplex with image in `H`. -/
def restrict {n : ℕ} (σ : C(Splx n, S.Hat)) (h : range σ ⊆ range S.incl) : C(Splx n, H) where
  toFun t := (h ⟨t, rfl⟩).choose
  continuous_toFun := S.isOpenEmbedding_incl.isEmbedding.continuous_iff.2
    (σ.continuous.congr fun t => ((h ⟨t, rfl⟩).choose_spec).symm)

omit [ContinuousConstSMul G H] in
/-- The restriction lies over the simplex. -/
theorem incl_restrict {n : ℕ} (σ : C(Splx n, S.Hat)) (h : range σ ⊆ range S.incl) (t : Splx n) :
    S.incl (S.restrict σ h t) = σ t :=
  (h ⟨t, rfl⟩).choose_spec

open Classical in
/-- A small simplex as a chain of the relative complex. -/
def reduceHat (n : ℕ) (σ : C(Splx n, S.Hat)) : S.Simplex n →₀ ℤ :=
  if h : range σ ⊆ range S.incl then S.reduce n (S.restrict σ h)
  else if h' : n = 0 ∧ ∃ p, range σ ⊆ S.hatBall p then single (.inr ⟨h'.2.choose, h'.1⟩) 1
  else 0

omit [ContinuousConstSMul G H] in
/-- A point of a completed ball becomes the ideal point. -/
theorem reduceHat_zero_of_subset {σ : C(Splx 0, S.Hat)} {p : P} (h : range σ ⊆ S.hatBall p) :
    S.reduceHat 0 σ = single (.inr ⟨p, rfl⟩) 1 := by
  by_cases hi : range σ ⊆ range S.incl
  · rw [reduceHat, dif_pos hi]
    refine S.reduce_zero_of_subset ?_
    rintro _ ⟨t, rfl⟩
    exact S.incl_mem_hatBall.1 ((S.incl_restrict σ hi t).symm ▸ h ⟨t, rfl⟩)
  · rw [reduceHat, dif_neg hi, dif_pos ⟨rfl, p, h⟩]
    have hq : ∀ q, range σ ⊆ S.hatBall q → q = p := fun q hq => by
      obtain ⟨y, ⟨t, rfl⟩, hy⟩ := Set.not_subset.1 hi
      rcases hσ : σ t with x | r
      · exact absurd ⟨x, hσ.symm⟩ hy
      · have h1 : S.ideal r ∈ S.hatBall q := hq ⟨t, hσ⟩
        have h2 : S.ideal r ∈ S.hatBall p := h ⟨t, hσ⟩
        rw [← S.ideal_mem_hatBall.1 h1, ← S.ideal_mem_hatBall.1 h2]
    have he : ∃ q, range σ ⊆ S.hatBall q := ⟨p, h⟩
    have := hq _ he.choose_spec
    simp only [this]

omit [ContinuousConstSMul G H] in
/-- A simplex in a completed ball becomes zero in positive degree. -/
theorem reduceHat_succ_of_subset {n : ℕ} {σ : C(Splx (n + 1), S.Hat)} {p : P}
    (h : range σ ⊆ S.hatBall p) : S.reduceHat (n + 1) σ = 0 := by
  by_cases hi : range σ ⊆ range S.incl
  · rw [reduceHat, dif_pos hi]
    refine S.reduce_succ_of_subset (p := p) ?_
    rintro _ ⟨t, rfl⟩
    exact S.incl_mem_hatBall.1 ((S.incl_restrict σ hi t).symm ▸ h ⟨t, rfl⟩)
  · rw [reduceHat, dif_neg hi, dif_neg]
    exact fun h' => Nat.succ_ne_zero n h'.1

omit [ContinuousConstSMul G H] in
/-- The boundary commutes with the reduction of a small simplex. -/
theorem boundary_reduceHat {n : ℕ} {σ : C(Splx (n + 1), S.Hat)} (h : IsSmall S.cover σ) :
    linearCombination ℤ (S.boundary n) (S.reduceHat (n + 1) σ) =
      linearCombination ℤ (S.reduceHat n) (sbdry S.Hat n (single σ 1)) := by
  obtain ⟨U, hU, hσ⟩ := h
  rcases hU with rfl | ⟨p, rfl⟩
  · rw [reduceHat, dif_pos hσ]
    have e : S.reduce (n + 1) (S.restrict σ hσ) =
        S.reduceChain (n + 1) (single (S.restrict σ hσ) 1) := by
      rw [reduceChain, linearCombination_single, one_smul]
    rw [e, S.boundary_reduceChain, sbdry_single, sbdry_single]
    simp only [map_sum, map_smul, reduceChain, linearCombination_single, one_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reduceHat, dif_pos (range_comp_subset hσ _)]
    congr 2
  · rw [S.reduceHat_succ_of_subset hσ, map_zero, sbdry_single]
    simp only [map_sum, map_smul, linearCombination_single, one_smul]
    cases n with
    | zero =>
      simp only [S.reduceHat_zero_of_subset (range_comp_subset hσ _)]
      simp
    | succ n =>
      simp only [S.reduceHat_succ_of_subset (range_comp_subset hσ _), smul_zero,
        Finset.sum_const_zero]

omit [ContinuousConstSMul G H] in
/-- The translate of a completed ball. -/
theorem smul_mem_hatBall (g : G) (p : P) (x : S.Hat) :
    g • x ∈ S.hatBall (g • p) ↔ x ∈ S.hatBall p := by
  rcases x with x | q
  · exact (S.incl_mem_hatBall (x := g • x)).trans
      ((S.smul_mem_ball g p x).trans S.incl_mem_hatBall.symm)
  · exact (S.ideal_mem_hatBall (q := g • q)).trans
      ((smul_left_cancel_iff g).trans S.ideal_mem_hatBall.symm)

omit [ContinuousConstSMul G H] in
/-- A translate is in `H` exactly when the point is. -/
theorem smul_mem_range_incl (g : G) (x : S.Hat) : g • x ∈ range S.incl ↔ x ∈ range S.incl := by
  rcases x with x | q
  · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨g • x, rfl⟩⟩
  · exact ⟨fun ⟨y, hy⟩ => (Sum.inl_ne_inr hy).elim, fun ⟨y, hy⟩ => (Sum.inl_ne_inr hy).elim⟩

/-- Smallness is unchanged by translation. -/
theorem isSmall_smul_iff (g : G) {n : ℕ} (σ : C(Splx n, S.Hat)) :
    IsSmall S.cover (g • σ) ↔ IsSmall S.cover σ := by
  have key : ∀ (a : G) (τ : C(Splx n, S.Hat)), IsSmall S.cover τ → IsSmall S.cover (a • τ) := by
    rintro a τ ⟨U, hU, hτ⟩
    rcases hU with rfl | ⟨p, rfl⟩
    · exact ⟨_, mem_insert _ _, by
        rintro _ ⟨t, rfl⟩
        exact (S.smul_mem_range_incl a _).2 (hτ ⟨t, rfl⟩)⟩
    · exact ⟨_, mem_insert_of_mem _ ⟨a • p, rfl⟩, by
        rintro _ ⟨t, rfl⟩
        exact (S.smul_mem_hatBall a p _).2 (hτ ⟨t, rfl⟩)⟩
  exact ⟨fun h => by simpa using key g⁻¹ _ h, key g σ⟩

/-- Translation of a small simplex commutes with its reduction. -/
theorem reduceHat_smul (g : G) {n : ℕ} {σ : C(Splx n, S.Hat)} (h : IsSmall S.cover σ) :
    S.reduceHat n (g • σ) = mapDomain (g • ·) (S.reduceHat n σ) := by
  obtain ⟨U, hU, hσ⟩ := h
  rcases hU with rfl | ⟨p, rfl⟩
  · have hg : range ⇑(g • σ) ⊆ range S.incl := by
      rintro _ ⟨t, rfl⟩
      exact (S.smul_mem_range_incl g _).2 (hσ ⟨t, rfl⟩)
    rw [reduceHat, dif_pos hg, reduceHat, dif_pos hσ, ← S.reduce_smul]
    congr 1
    ext t
    exact S.isOpenEmbedding_incl.injective
      ((S.incl_restrict _ hg t).trans (congrArg (g • ·) (S.incl_restrict σ hσ t)).symm)
  · have hg : range ⇑(g • σ) ⊆ S.hatBall (g • p) := by
      rintro _ ⟨t, rfl⟩
      exact (S.smul_mem_hatBall g p _).2 (hσ ⟨t, rfl⟩)
    cases n with
    | zero =>
      rw [S.reduceHat_zero_of_subset hσ, S.reduceHat_zero_of_subset hg, mapDomain_single]
      rfl
    | succ n => rw [S.reduceHat_succ_of_subset hσ, S.reduceHat_succ_of_subset hg, mapDomain_zero]

/-- The chain map from the space with ideal points to the relative complex. -/
def toRelative (n : ℕ) : SChain S.Hat n →ₗ[ℤ] S.Simplex n →₀ ℤ :=
  linearCombination ℤ (S.reduceHat n) ∘ₗ toSmall S.cover n

omit [ContinuousConstSMul G H] in
/-- A linear map is determined on a chain of small simplices by its values on small simplices. -/
theorem eq_of_smallSupp {n : ℕ} {M : Type*} [AddCommGroup M] (f f' : SChain S.Hat n →ₗ[ℤ] M)
    (h : ∀ σ : C(Splx n, S.Hat), IsSmall S.cover σ → f (single σ 1) = f' (single σ 1))
    {c : SChain S.Hat n} (hc : SmallSupp S.cover c) : f c = f' c := by
  rw [← c.sum_single, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have : (single σ (c σ) : SChain S.Hat n) = c σ • single σ 1 := by simp
  rw [this, map_smul, map_smul, h σ (hc σ hσ)]

omit [ContinuousConstSMul G H] in
/-- The map to the relative complex is a chain map. -/
theorem boundary_toRelative {n : ℕ} (c : SChain S.Hat (n + 1)) :
    linearCombination ℤ (S.boundary n) (S.toRelative (n + 1) c) =
      S.toRelative n (sbdry S.Hat n c) := by
  rw [toRelative, toRelative, LinearMap.comp_apply, LinearMap.comp_apply, ← sbdry_toSmall]
  exact S.eq_of_smallSupp
    (linearCombination ℤ (S.boundary n) ∘ₗ linearCombination ℤ (S.reduceHat (n + 1)))
    (linearCombination ℤ (S.reduceHat n) ∘ₗ sbdry S.Hat n)
    (fun σ hσ => by
      simpa [linearCombination_single] using S.boundary_reduceHat hσ)
    (smallSupp_toSmall S.iUnion_interior_cover c)

/-- Translation of chains of the space with ideal points. -/
def translate (g : G) : C(S.Hat, S.Hat) := ⟨(g • ·), continuous_const_smul g⟩

/-- The map to the relative complex is equivariant. -/
theorem toRelative_smul (g : G) {n : ℕ} (c : SChain S.Hat n) :
    S.toRelative n (push (S.translate g) n c) = mapDomain (g • ·) (S.toRelative n c) := by
  rw [toRelative, LinearMap.comp_apply, LinearMap.comp_apply,
    ← push_toSmall (S.translate g) fun _ σ => S.isSmall_smul_iff g σ]
  exact S.eq_of_smallSupp (linearCombination ℤ (S.reduceHat n) ∘ₗ push (S.translate g) n)
    (lmapDomain ℤ ℤ (g • ·) ∘ₗ linearCombination ℤ (S.reduceHat n))
    (fun σ hσ => by
      simp only [LinearMap.comp_apply, push_single, linearCombination_single, one_smul,
        lmapDomain_apply]
      exact S.reduceHat_smul g hσ)
    (smallSupp_toSmall S.iUnion_interior_cover c)

end BallSystem

end CuspChains
