/-
Tests for the maps between complexes on generators and levels and the maps they induce.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount
import Canon.HeegaardFloer.Holomorphic.Flavour.Sanity
import Canon.Lemmas.FloerTheory.LevelMap.Restriction
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Mathlib.Tactic

/-!
# Tests for `FloerAnalysis.levelMap` and `FloerAnalysis.InducesOnHomology`

* On one set of generators `levelMap` is the differential of the flavours.
* One arrow from a set of two generators to a set of three sends `[0, 1]` to `[2, 0]`, lowering
  the level by the number at the basepoint, and kills `[0, 0]` and the other generator.
* A map of complexes induces at most one map; the identity induces the identity; induced maps
  compose and add; the zero map induces zero.
* The identity does not induce zero on a homology that is not zero, and over the integers it
  induces the identity, not its negative.
* With finitely many terms the map has the source's form: a sum over the generators and the
  multiplicities, on all levels `[x, i] ↦ ∑ c x y n • [y, i - n]`, on the hat level the terms of
  multiplicity zero alone; with the counts of strips as coefficients this is the continuation
  map, with those of triangles the map of a triple.
* On all levels the maps given by coefficients, finitely many for each generator, are exactly those
  that commute with `U`, and the coefficients are unique.
* A map inducing zero on homology induces nothing unless it is a chain map commuting with `U`.
* A map that carries a cycle to a chain that is not a cycle induces nothing, and so does one
  that carries a boundary to a class that is not zero.
* The shift by the multiplicity one is `U` and that by zero the identity.  For coefficients that
  vanish below zero the maps compose by convolution and commute with `U` in every flavour.
* Every chain map commuting with `U` induces exactly one map.  When `U` commutes with the
  differentials the homology is cycles modulo boundaries, the variable acting as `U`, and the
  induced map is `f` on them; homotopic maps induce the same map.
* Values: the homology of an arrow off the basepoint is zero and the identity induces zero there;
  on `HF⁺` of one generator `U` induces the variable, neither zero nor the identity; the diagonal
  of one generator into two induces a map that is injective and not surjective.
-/

namespace FloerAnalysis.LevelMapSanity

open HeegaardFloer
open scoped Polynomial

section General

variable {R : Type*} [CommRing R] {G G' G'' : Type*} {L : Set ℤ}

/-- On one set of generators the map with coefficients `c` is the differential with these
coefficients. -/
theorem levelMap_eq_levelDifferential (c : G → G → ℤ → R) :
    levelMap c L = levelDifferential c L :=
  rfl

/-- One arrow, from the first of two generators to the last of three, with the number `1` at the
basepoint. -/
def arrow (u : Fin 2) (v : Fin 3) (k : ℤ) : ℤ :=
  if u = 0 ∧ v = 2 ∧ k = 1 then 1 else 0

/-- The arrow carries `[0, 1]` to `[2, 0]`. -/
theorem levelMap_arrow :
    levelMap arrow ({0, 1} : Set ℤ) (Finsupp.single ((0 : Fin 2), ⟨1, Or.inr rfl⟩) 1) =
      Finsupp.single ((2 : Fin 3), ⟨0, Or.inl rfl⟩) 1 := by
  simp only [levelMap, Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_single _ ((2 : Fin 3), (⟨0, Or.inl rfl⟩ : ({0, 1} : Set ℤ)))]
  · simp [arrow]
  · intro p hp
    rw [Finsupp.single_eq_zero, arrow, if_neg]
    rintro ⟨-, h₂, h₃⟩
    exact hp (Prod.ext h₂ (Subtype.ext (show (p.2 : ℤ) = 0 by omega)))

/-- The arrow kills `[0, 0]`, whose image would have a level below the least one, and every
`[1, i]`. -/
theorem levelMap_arrow_eq_zero (u : Fin 2) (i : ({0, 1} : Set ℤ)) (h : u = 1 ∨ (i : ℤ) = 0) :
    levelMap arrow ({0, 1} : Set ℤ) (Finsupp.single (u, i) 1) = 0 := by
  simp only [levelMap, Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  rw [Finsupp.single_eq_zero, arrow, if_neg]
  rintro ⟨h₁, -, h₃⟩
  rcases h with h | h
  · exact absurd (h₁.symm.trans h) (by decide)
  · rcases p.2.2 with hp | hp
    · omega
    · rw [Set.mem_singleton_iff] at hp
      omega

variable {cG : G → G → ℤ → R} {cG' : G' → G' → ℤ → R} {cG'' : G'' → G'' → ℤ → R}

/-- A map of complexes induces at most one map of homology. -/
theorem inducesOnHomology_unique {f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {m m' : levelHomology cG L →ₗ[R[X]] levelHomology cG' L}
    (h : InducesOnHomology f m) (h' : InducesOnHomology f m') : m = m' := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective b
  obtain ⟨_, e⟩ := h.2.2 v hb
  obtain ⟨_, e'⟩ := h'.2.2 v hb
  exact e.trans e'.symm

/-- The identity induces the identity. -/
theorem inducesOnHomology_id :
    InducesOnHomology (cG := cG) (cG' := cG) (L := L) LinearMap.id LinearMap.id :=
  ⟨rfl, rfl, fun _ hv => ⟨hv, rfl⟩⟩

/-- The composite of two maps induces the composite of the maps they induce. -/
theorem inducesOnHomology_comp {f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {f' : (G' × L →₀ R) →ₗ[R] (G'' × L →₀ R)}
    {m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L}
    {m' : levelHomology cG' L →ₗ[R[X]] levelHomology cG'' L}
    (h : InducesOnHomology f m) (h' : InducesOnHomology f' m') :
    InducesOnHomology (f' ∘ₗ f) (m' ∘ₗ m) := by
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [LinearMap.comp_assoc, h.1, ← LinearMap.comp_assoc, h'.1, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, h.2.1, ← LinearMap.comp_assoc, h'.2.1, LinearMap.comp_assoc]
  obtain ⟨hfv, e⟩ := h.2.2 v hv
  obtain ⟨hf'v, e'⟩ := h'.2.2 (f v) hfv
  exact ⟨hf'v, (congrArg m' e).trans e'⟩

/-- The zero map induces zero. -/
theorem inducesOnHomology_zero :
    InducesOnHomology (cG := cG) (cG' := cG') (L := L) 0 0 := by
  refine ⟨by simp, by simp, fun v _ => ?_⟩
  refine ⟨by simp [stableCycles], ((Submodule.Quotient.mk_eq_zero _).2 ?_).symm⟩
  simp [Submodule.submoduleOf]

/-- If the induced map is fixed, a boundary goes to the class zero. -/
theorem mk_map_eq_zero_of_mem_range {f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L} (h : InducesOnHomology f m)
    (v : G × L →₀ R) (hv : Module.AEval'.of (lowerLevel R G L) v ∈
      stableCycles (lowerLevel R G L) (levelDifferential cG L))
    (hb : v ∈ LinearMap.range (levelDifferential cG L)) :
    ∃ hfv : Module.AEval'.of (lowerLevel R G' L) (f v) ∈
        stableCycles (lowerLevel R G' L) (levelDifferential cG' L),
      (Submodule.Quotient.mk ⟨_, hfv⟩ : levelHomology cG' L) = 0 := by
  obtain ⟨hfv, e⟩ := h.2.2 v hv
  have h0 : (Submodule.Quotient.mk ⟨_, hv⟩ : levelHomology cG L) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨v, hb, rfl⟩)
  exact ⟨hfv, e.symm.trans ((congrArg m h0).trans (map_zero m))⟩

end General

section Formula

variable {R : Type*} [CommRing R] {G G' : Type*} [Fintype G'] (c : G → G' → ℤ → R)

/-- With finitely many multiplicities, on all levels: `[x, i]` goes to the sum over the generators
`y` and the multiplicities `n` of `c x y n • [y, i - n]`. -/
theorem levelMap_univ_single (x : G) (i : ℤ) (s : Finset ℤ)
    (hs : ∀ y n, c x y n ≠ 0 → n ∈ s) :
    levelMap c Set.univ (Finsupp.single (x, ⟨i, Set.mem_univ _⟩) 1) =
      ∑ y : G', ∑ n ∈ s, c x y n •
        Finsupp.single (y, (⟨i - n, Set.mem_univ _⟩ : (Set.univ : Set ℤ))) (1 : R) := by
  classical
  simp only [levelMap, Finsupp.linearCombination_single, one_smul, Finsupp.smul_single_one]
  rw [finsum_eq_sum_of_support_subset (s := (Finset.univ ×ˢ s).map
    ⟨fun q : G' × ℤ => (q.1, (⟨i - q.2, Set.mem_univ _⟩ : (Set.univ : Set ℤ))), fun a b h => by
      have h1 := (Prod.ext_iff.1 h).1
      have h2 := Subtype.ext_iff.1 (Prod.ext_iff.1 h).2
      exact Prod.ext h1 (sub_right_inj.1 h2)⟩), Finset.sum_map, Finset.sum_product]
  · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun n _ => ?_
    show Finsupp.single _ (c x y (i - (i - n))) = _
    rw [sub_sub_cancel]
    rfl
  · rintro ⟨y, j, _⟩ hj
    rw [Function.mem_support, ne_eq, Finsupp.single_eq_zero] at hj
    refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨(y, i - j), ?_, ?_⟩)
    · exact Finset.mem_product.2 ⟨Finset.mem_univ _, hs y _ hj⟩
    · exact Prod.ext rfl (Subtype.ext (sub_sub_cancel i j))

/-- On the hat level the map counts the multiplicity zero alone. -/
theorem levelMap_hat_single (x : G) :
    levelMap c Flavour.hat.levels (Finsupp.single (x, ⟨0, rfl⟩) 1) =
      ∑ y : G', c x y 0 • Finsupp.single (y, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : R) := by
  simp only [levelMap, Finsupp.linearCombination_single, one_smul, Finsupp.smul_single_one]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map
    ⟨fun y : G' => (y, (⟨0, rfl⟩ : Flavour.hat.levels)), fun a b h => congrArg Prod.fst h⟩),
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun y _ => ?_
    show Finsupp.single _ (c x y (0 - 0)) = _
    rw [sub_self]
    rfl
  · rintro ⟨y, j, hj⟩ -
    refine Finset.mem_coe.2 (Finset.mem_map.2 ⟨y, Finset.mem_univ _, ?_⟩)
    exact Prod.ext rfl (Subtype.ext (show (0 : ℤ) = j from hj.symm))

/-- On all levels the map commutes with `U` when each generator has finitely many multiplicities. -/
theorem levelMap_univ_comp_lowerLevel (s : G → Finset ℤ) (hs : ∀ x y n, c x y n ≠ 0 → n ∈ s x) :
    levelMap c Set.univ ∘ₗ lowerLevel R G Set.univ =
      lowerLevel R G' Set.univ ∘ₗ levelMap c Set.univ := by
  refine Finsupp.lhom_ext' fun ⟨x, i, _⟩ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
    levelMap_univ_single c x i (s x) (hs x), map_sum, map_smul]
  simp only [lowerLevel, Finsupp.linearCombination_single, one_smul, Set.mem_univ, dite_true]
  rw [levelMap_univ_single c x (i - 1) (s x) (hs x)]
  simp only [sub_right_comm i 1]

end Formula

section Equivariant

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- The value of the map on `[x, i]` when the sum is finite. -/
theorem levelMap_univ_single_apply {c : G → G' → ℤ → R}
    (hc : ∀ x, {p : G' × ℤ | c x p.1 p.2 ≠ 0}.Finite) (x : G) (i : (Set.univ : Set ℤ))
    (q : G' × (Set.univ : Set ℤ)) :
    levelMap c Set.univ (Finsupp.single (x, i) 1) q = c x q.1 ((i : ℤ) - q.2) := by
  classical
  simp only [levelMap, Finsupp.linearCombination_single, one_smul]
  have hfin : (Function.support fun p' : G' × (Set.univ : Set ℤ) =>
      Finsupp.single p' (c x p'.1 ((i : ℤ) - p'.2))).Finite := by
    refine ((hc x).preimage (f := fun p' : G' × (Set.univ : Set ℤ) => (p'.1, (i : ℤ) - p'.2))
      ?_).subset fun p' hp' => ?_
    · rintro ⟨a, m, hm⟩ - ⟨b, n, hn⟩ - h
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      simp only at h
      obtain rfl : m = n := by omega
      rfl
    · exact fun h => hp' (Finsupp.single_eq_zero.2 h)
  rw [finsum_eq_sum _ hfin, Finsupp.finsetSum_apply, Finset.sum_eq_single q]
  · exact Finsupp.single_eq_same
  · exact fun p' _ h => Finsupp.single_eq_of_ne h.symm
  · intro h
    have : Finsupp.single q (c x q.1 ((i : ℤ) - q.2)) = 0 := by
      simpa using h
    rw [this, Finsupp.zero_apply]

/-- On all levels `U` moves the coefficients by one level. -/
theorem lowerLevel_univ_apply (v : G × (Set.univ : Set ℤ) →₀ R) (y : G) (j : ℤ) :
    lowerLevel R G Set.univ v (y, ⟨j, Set.mem_univ _⟩) = v (y, ⟨j + 1, Set.mem_univ _⟩) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [map_add, hv, hw]
  | single p r =>
    obtain ⟨x, i, hi⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single, Set.mem_univ, dif_pos,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Prod.mk.injEq,
      Subtype.mk.injEq]
    exact if_congr (and_congr_right fun _ => by omega) rfl rfl

/-- On all levels the maps given by coefficients, finitely many for each generator, are exactly
those that commute with `U`; the coefficients of such a map are unique. -/
theorem existsUnique_levelMap_univ
    (f : (G × (Set.univ : Set ℤ) →₀ R) →ₗ[R] (G' × (Set.univ : Set ℤ) →₀ R))
    (hf : f ∘ₗ lowerLevel R G Set.univ = lowerLevel R G' Set.univ ∘ₗ f) :
    ∃! c : G → G' → ℤ → R,
      (∀ x, {p : G' × ℤ | c x p.1 p.2 ≠ 0}.Finite) ∧ levelMap c Set.univ = f := by
  have step (x : G) (i : ℤ) (y : G') (j : ℤ) :
      f (Finsupp.single (x, ⟨i - 1, Set.mem_univ _⟩) 1) (y, ⟨j, Set.mem_univ _⟩) =
        f (Finsupp.single (x, ⟨i, Set.mem_univ _⟩) 1) (y, ⟨j + 1, Set.mem_univ _⟩) := by
    rw [← lowerLevel_univ_apply, ← LinearMap.comp_apply, ← hf]
    simp [lowerLevel]
  have all (x : G) (i : ℤ) : ∀ (y : G') (j : ℤ),
      f (Finsupp.single (x, ⟨i, Set.mem_univ _⟩) 1) (y, ⟨j, Set.mem_univ _⟩) =
        f (Finsupp.single (x, ⟨0, Set.mem_univ _⟩) 1) (y, ⟨j - i, Set.mem_univ _⟩) := by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro y j
      have := step x (i + 1) y (j - 1)
      simp only [add_sub_cancel_right, sub_add_cancel] at this
      rw [← this, ih]
      exact congrArg _ (Prod.ext rfl (Subtype.ext (by ring)))
    | pred i ih =>
      intro y j
      rw [step x (-i) y j, ih]
      exact congrArg _ (Prod.ext rfl (Subtype.ext (by ring)))
  let c (x : G) (y : G') (n : ℤ) : R :=
    f (Finsupp.single (x, ⟨0, Set.mem_univ _⟩) 1) (y, ⟨-n, Set.mem_univ _⟩)
  have hfin (x : G) : {p : G' × ℤ | c x p.1 p.2 ≠ 0}.Finite := by
    refine ((f (Finsupp.single (x, ⟨0, Set.mem_univ _⟩) 1)).support.finite_toSet.preimage
      (f := fun p : G' × ℤ => (p.1, (⟨-p.2, Set.mem_univ _⟩ : (Set.univ : Set ℤ)))) ?_).subset
      fun p hp => by simpa using hp
    rintro ⟨a, m⟩ - ⟨b, n⟩ - h
    simpa using h
  refine ⟨c, ⟨hfin, Finsupp.lhom_ext' fun ⟨x, i, hi⟩ => LinearMap.ext_ring ?_⟩, fun d hd => ?_⟩
  · refine Finsupp.ext fun ⟨y, j, hj⟩ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
      levelMap_univ_single_apply hfin, all x i y j]
    simp only [c, neg_sub]
  · funext x y n
    simp only [c]
    rw [← hd.2, levelMap_univ_single_apply hd.1]
    simp

end Equivariant

section Laws

variable {R : Type*} [CommRing R] {G G' G'' : Type*} {L : Set ℤ}

open Classical in
/-- The coefficient one at the multiplicity one from each generator to itself gives `U`, on every
set of levels: the level falls by the multiplicity. -/
theorem levelMap_shift :
    levelMap (fun (x y : G) n => if x = y ∧ n = 1 then (1 : R) else 0) L = lowerLevel R G L := by
  refine Finsupp.lhom_ext' fun ⟨x, i⟩ => LinearMap.ext_ring ?_
  simp only [levelMap, lowerLevel, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rw [finsum_eq_single _ (x, ⟨(i : ℤ) - 1, h⟩), if_pos ⟨rfl, sub_sub_cancel _ _⟩]
    rintro ⟨y, j⟩ hne
    rw [Finsupp.single_eq_zero, if_neg]
    rintro ⟨rfl, hj⟩
    have hj' : (j : ℤ) = (i : ℤ) - 1 := by dsimp only at hj; omega
    exact hne (Prod.ext rfl (Subtype.ext hj'))
  · refine finsum_eq_zero_of_forall_eq_zero fun ⟨y, j⟩ => ?_
    rw [Finsupp.single_eq_zero, if_neg]
    rintro ⟨-, hj⟩
    exact h (by rw [show (i : ℤ) - 1 = j by dsimp only at hj; omega]; exact j.2)

open Classical in
/-- The coefficient one at the multiplicity zero from each generator to itself gives the
identity. -/
theorem levelMap_diagonal :
    levelMap (fun (x y : G) n => if x = y ∧ n = 0 then (1 : R) else 0) L = LinearMap.id := by
  refine Finsupp.lhom_ext' fun ⟨x, i⟩ => LinearMap.ext_ring ?_
  simp only [levelMap, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_coe, id_eq,
    Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_single _ (x, i), if_pos ⟨rfl, sub_self _⟩]
  rintro ⟨y, j⟩ hne
  rw [Finsupp.single_eq_zero, if_neg]
  rintro ⟨rfl, hj⟩
  exact hne (Prod.ext rfl (Subtype.ext (show (j : ℤ) = i by dsimp only at hj; omega)))

/-- In every flavour the maps with coefficients that vanish below multiplicity zero compose by
convolution in the multiplicity. -/
theorem levelMap_comp_eq_convolve [Finite G'] [Finite G''] (f : Flavour) {c : G → G' → ℤ → R}
    {d : G' → G'' → ℤ → R} (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hd : ∀ y z n, n < 0 → d y z n = 0) (hcf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hdf : ∀ y z, {n | d y z n ≠ 0}.Finite)
    (hcd : ∀ x z, {n | FlavourLevels.convolve c d x z n ≠ 0}.Finite) :
    levelMap d f.levels ∘ₗ levelMap c f.levels =
      levelMap (FlavourLevels.convolve c d) f.levels :=
  have := FlavourLevels.ordConnected_levels f
  FlavourLevels.levelMap_comp hc hd (FlavourLevels.isSummable_of_finite hcf _)
    (FlavourLevels.isSummable_of_finite hdf _) (FlavourLevels.isSummable_of_finite hcd _)

/-- In every flavour such a map commutes with `U`. -/
theorem levelMap_comp_lowerLevel [Finite G'] (f : Flavour) {c : G → G' → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hfin : FlavourLevels.IsSummable c f.levels) :
    levelMap c f.levels ∘ₗ lowerLevel R G f.levels =
      lowerLevel R G' f.levels ∘ₗ levelMap c f.levels :=
  LinearMap.ext fun v => (FlavourLevels.lowerLevel_levelMap f hfin hneg v).symm

/-- The map on the negative levels is the restriction of that on all levels, and that on the
levels from zero is induced by it, when the coefficients vanish below zero. -/
theorem levelMap_minus_and_plus [Finite G'] {c : G → G' → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hfin : ∀ x y, {n | c x y n ≠ 0}.Finite) :
    FloerTheory.LevelMap.levelShift R G' 0 Flavour.minus.levels Flavour.infinity.levels ∘ₗ
        levelMap c Flavour.minus.levels =
      levelMap c Flavour.infinity.levels ∘ₗ
        FloerTheory.LevelMap.levelShift R G 0 Flavour.minus.levels Flavour.infinity.levels ∧
    FloerTheory.LevelMap.levelShift R G' 0 Flavour.infinity.levels Flavour.plus.levels ∘ₗ
        levelMap c Flavour.infinity.levels =
      levelMap c Flavour.plus.levels ∘ₗ
        FloerTheory.LevelMap.levelShift R G 0 Flavour.infinity.levels Flavour.plus.levels :=
  ⟨FloerTheory.LevelMap.levelMap_minus hneg hfin, FloerTheory.LevelMap.levelMap_plus hneg hfin⟩

variable {cG : G → G → ℤ → R} {cG' : G' → G' → ℤ → R}

/-- Every chain map that commutes with `U` induces exactly one map. -/
theorem existsUnique_inducesOnHomology {f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    (hδ : f ∘ₗ levelDifferential cG L = levelDifferential cG' L ∘ₗ f)
    (hU : f ∘ₗ lowerLevel R G L = lowerLevel R G' L ∘ₗ f) :
    ∃! m, InducesOnHomology (cG := cG) (cG' := cG') f m :=
  have ⟨m, hm⟩ := FloerAnalysis.exists_inducesOnHomology hδ hU
  ⟨m, hm, fun _ h => inducesOnHomology_unique h hm⟩

/-- When `U` is a chain map the homology (`levelHomology` is the case of the endomorphisms `U` and
the differential of the levels) is the cycles modulo the boundaries: an additive bijection carries
the class of each cycle `v` to that of `v`. -/
theorem exists_addEquiv_ker_quotient_range {M : Type*} [AddCommGroup M] [Module R M]
    {U δ : Module.End R M} (h : U * δ = δ * U) :
    ∃ e : polynomialHomology U δ ≃+
        (LinearMap.ker δ ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ)),
      ∀ v (hv : δ v = 0), e (FlavourSanity.cls h v hv) = Submodule.Quotient.mk ⟨v, hv⟩ := by
  let K : LinearMap.ker δ →+ polynomialHomology U δ :=
    AddMonoidHom.mk' (fun v => FlavourSanity.cls h v.1 v.2) fun v w => by
      exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _))
  let N := (LinearMap.range δ).submoduleOf (LinearMap.ker δ)
  have hK : ∀ v ∈ N.toAddSubgroup, K v = 0 := fun v hv =>
    (FlavourSanity.cls_eq_zero_iff h v.1 v.2).2 hv
  let q : (LinearMap.ker δ ⧸ N) →+ polynomialHomology U δ :=
    QuotientAddGroup.lift N.toAddSubgroup K hK
  have hbij : Function.Bijective q := by
    refine ⟨(injective_iff_map_eq_zero q).2 fun a ha => ?_, fun b => ?_⟩
    · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact (Submodule.Quotient.mk_eq_zero _).2 ((FlavourSanity.cls_eq_zero_iff h v.1 v.2).1 ha)
    · obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective a
      exact ⟨Submodule.Quotient.mk ⟨v, (FlavourSanity.mem_stableCycles_iff h v).1 ha⟩, rfl⟩
  exact ⟨(AddEquiv.ofBijective q hbij).symm, fun v hv =>
    (AddEquiv.ofBijective q hbij).injective (by rw [AddEquiv.apply_symm_apply]; rfl)⟩

/-- When `U` is a chain map on both sides, `f` induces `m` exactly when it is a chain map
commuting with `U` that carries the class of each `v` with zero differential to that of `f v`. -/
theorem inducesOnHomology_iff_cls
    (h : lowerLevel R G L * levelDifferential cG L = levelDifferential cG L * lowerLevel R G L)
    (h' : lowerLevel R G' L * levelDifferential cG' L =
      levelDifferential cG' L * lowerLevel R G' L)
    (f : (G × L →₀ R) →ₗ[R] (G' × L →₀ R))
    (m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L) :
    InducesOnHomology f m ↔
      f ∘ₗ levelDifferential cG L = levelDifferential cG' L ∘ₗ f ∧
        f ∘ₗ lowerLevel R G L = lowerLevel R G' L ∘ₗ f ∧
        ∀ v (hv : levelDifferential cG L v = 0), ∃ hfv : levelDifferential cG' L (f v) = 0,
          m (FlavourSanity.cls h v hv) = FlavourSanity.cls h' (f v) hfv := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun hm v hv => ?_, fun hm v hv => ?_⟩
  · obtain ⟨hfv, e⟩ := hm v ((FlavourSanity.mem_stableCycles_iff h v).2 hv)
    exact ⟨(FlavourSanity.mem_stableCycles_iff h' _).1 hfv, e⟩
  · obtain ⟨hfv, e⟩ := hm v ((FlavourSanity.mem_stableCycles_iff h v).1 hv)
    exact ⟨(FlavourSanity.mem_stableCycles_iff h' _).2 hfv, e⟩

/-- Homotopic maps induce the same map. -/
theorem inducesOnHomology_eq_of_homotopy {f f' : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {m m' : levelHomology cG L →ₗ[R[X]] levelHomology cG' L} (hf : InducesOnHomology f m)
    (hf' : InducesOnHomology f' m') (k : (G × L →₀ R) →ₗ[R] (G' × L →₀ R))
    (hk : f - f' = levelDifferential cG' L ∘ₗ k + k ∘ₗ levelDifferential cG L) : m = m' := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective b
  have hv : levelDifferential cG L v = 0 := by simpa using hb 1
  obtain ⟨hfv, e⟩ := hf.2.2 v hb
  obtain ⟨hfv', e'⟩ := hf'.2.2 v hb
  refine e.trans (Eq.trans ?_ e'.symm)
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨f v - f' v, ⟨k v, ?_⟩, ?_⟩)
  · have := LinearMap.congr_fun hk v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, hv, map_zero,
      add_zero] at this
    exact this.symm
  · exact map_sub _ _ _

end Laws

open scoped Manifold ContDiff in
/-- With the counts of strips as coefficients it is the source's continuation map: `[x, i]` goes to
the sum over `y` and `n` of the count of index zero and multiplicity `n` times `[y, i - n]`. -/
theorem levelMap_continuationCount {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (z : S)
    (K : ℝ → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Fintype ↥(torus a ∩ torus b)] (x : ↥(torus a ∩ torus b)) (i : ℤ) (s : Finset ℤ)
    (hs : ∀ (y : ↥(torus a ∩ torus b)) n, continuationCount a b z K x.1 y.1 n ≠ 0 → n ∈ s) :
    levelMap (fun u v : ↥(torus a ∩ torus b) => continuationCount a b z K u.1 v.1) Set.univ
        (Finsupp.single (x, ⟨i, Set.mem_univ _⟩) 1) =
      ∑ y : ↥(torus a ∩ torus b), ∑ n ∈ s, continuationCount a b z K x.1 y.1 n •
        Finsupp.single (y, (⟨i - n, Set.mem_univ _⟩ : (Set.univ : Set ℤ))) (1 : ZMod 2) :=
  levelMap_univ_single _ x i s hs

open scoped Manifold ContDiff in
/-- With the counts of triangles that have one corner at `θ` as coefficients it is the source's map
of a triple: `[x, i] ⊗ [θ, 0]` goes to the sum over `v` and `n` of the count of index zero and
multiplicity `n` times `[v, i - n]`. -/
theorem levelMap_triangleLevelCount {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b c : Fin d → Set S) (z : S)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Fintype ↥(torus a ∩ torus c)] (x : ↥(torus a ∩ torus b)) (θ : ↥(torus b ∩ torus c)) (i : ℤ)
    (s : Finset ℤ)
    (hs : ∀ (v : ↥(torus a ∩ torus c)) n,
      triangleLevelCount a b c z J x.1 θ.1 v.1 n ≠ 0 → n ∈ s) :
    levelMap (fun (u : ↥(torus a ∩ torus b)) (v : ↥(torus a ∩ torus c)) n =>
        triangleLevelCount a b c z J u.1 θ.1 v.1 n) Set.univ
        (Finsupp.single (x, ⟨i, Set.mem_univ _⟩) 1) =
      ∑ v : ↥(torus a ∩ torus c), ∑ n ∈ s, triangleLevelCount a b c z J x.1 θ.1 v.1 n •
        Finsupp.single (v, (⟨i - n, Set.mem_univ _⟩ : (Set.univ : Set ℤ))) (1 : ZMod 2) :=
  levelMap_univ_single _ x i s hs

section NonExamples

/-- A single generator on the level zero, with no differential: the identity does not induce
zero. -/
theorem id_not_inducesOnHomology_zero :
    ¬ InducesOnHomology (cG := fun (_ _ : Unit) (_ : ℤ) => (1 - 1 : ℤ))
      (cG' := fun (_ _ : Unit) (_ : ℤ) => (1 - 1 : ℤ)) (L := Flavour.hat.levels)
      LinearMap.id 0 := by
  intro h
  let v : Unit × Flavour.hat.levels →₀ ℤ := Finsupp.single ((), ⟨0, rfl⟩) 1
  have hd : levelDifferential (fun (_ _ : Unit) (_ : ℤ) => (1 - 1 : ℤ)) Flavour.hat.levels = 0 := by
    rw [show (fun (_ _ : Unit) (_ : ℤ) => (1 - 1 : ℤ)) = fun _ _ _ => 0 from rfl]
    exact FlavourSanity.levelDifferential_zero
  have hU : lowerLevel ℤ Unit Flavour.hat.levels *
      levelDifferential (fun (_ _ : Unit) (_ : ℤ) => (1 - 1 : ℤ)) Flavour.hat.levels =
      levelDifferential (fun (_ _ : Unit) (_ : ℤ) => (1 - 1 : ℤ)) Flavour.hat.levels *
        lowerLevel ℤ Unit Flavour.hat.levels := by rw [hd, mul_zero, zero_mul]
  have hz : ∀ w, levelDifferential (fun (_ _ : Unit) (_ : ℤ) => (1 - 1 : ℤ))
      Flavour.hat.levels w = 0 := fun w => by rw [hd]; rfl
  obtain ⟨hfv, e⟩ := h.2.2 v ((FlavourSanity.mem_stableCycles_iff hU v).2 (hz v))
  obtain ⟨w, hw⟩ := (FlavourSanity.cls_eq_zero_iff hU v (hz v)).1 e.symm
  rw [hz] at hw
  exact Finsupp.single_ne_zero.2 one_ne_zero hw.symm

/-- Over the integers, on a single generator without differential, the identity induces the
identity. -/
theorem id_inducesOnHomology_id_int :
    InducesOnHomology (cG := fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ))
      (cG' := fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ)) (L := Flavour.hat.levels)
      LinearMap.id LinearMap.id :=
  inducesOnHomology_id

/-- Two generators joined by an arrow that avoids the basepoint. -/
def step (u v : Bool) (k : ℤ) : ℤ :=
  if u = false ∧ v = true ∧ k = 0 then 1 else 0

/-- The identity from the complex without differential to the complex of the arrow induces
nothing: a cycle goes to a chain that is not a cycle. -/
theorem not_exists_induces_of_not_cycle :
    ¬ ∃ m, InducesOnHomology (cG := fun (_ _ : Bool) (_ : ℤ) => (0 : ℤ)) (cG' := step)
      (L := Flavour.hat.levels) LinearMap.id m := by
  rintro ⟨m, h⟩
  have hd : ∀ w, levelDifferential (fun (_ _ : Bool) (_ : ℤ) => (0 : ℤ))
      Flavour.hat.levels w = 0 := fun w => by rw [FlavourSanity.levelDifferential_zero]; rfl
  have hU : lowerLevel ℤ Bool Flavour.hat.levels = 0 := FlavourSanity.lowerLevel_hat
  let v : Bool × Flavour.hat.levels →₀ ℤ := Finsupp.single (false, ⟨0, rfl⟩) 1
  obtain ⟨hfv, -⟩ := h.2.2 v fun P => hd _
  have := (FlavourSanity.mem_stableCycles_iff (by rw [hU, zero_mul, mul_zero]) _).1 hfv
  rw [LinearMap.id_apply, FlavourSanity.IsArrow.apply (x := false) (y := true) (n := 0)
    (fun u v k hne => by unfold step at hne; split_ifs at hne with hc <;>
      [exact hc; exact absurd rfl hne])
    (if_pos ⟨rfl, rfl, rfl⟩) _ (⟨0, rfl⟩ : Flavour.hat.levels) (by simp)] at this
  exact Finsupp.single_ne_zero.2 one_ne_zero this

/-- The identity from the complex of the arrow to the complex without differential induces
nothing: a boundary goes to a class that is not zero. -/
theorem not_exists_induces_of_boundary :
    ¬ ∃ m, InducesOnHomology (cG := step) (cG' := fun (_ _ : Bool) (_ : ℤ) => (0 : ℤ))
      (L := Flavour.hat.levels) LinearMap.id m := by
  rintro ⟨m, h⟩
  have hU : lowerLevel ℤ Bool Flavour.hat.levels = 0 := FlavourSanity.lowerLevel_hat
  have hd : ∀ w, levelDifferential (fun (_ _ : Bool) (_ : ℤ) => (0 : ℤ))
      Flavour.hat.levels w = 0 := fun w => by rw [FlavourSanity.levelDifferential_zero]; rfl
  have ha : FlavourSanity.IsArrow step false true 0 := fun u v k hne => by
    unfold step at hne
    split_ifs at hne with hc <;> [exact hc; exact absurd rfl hne]
  let v : Bool × Flavour.hat.levels →₀ ℤ := Finsupp.single (true, ⟨0, rfl⟩) 1
  have hdv : levelDifferential step Flavour.hat.levels v = 0 :=
    ha.apply_of_ne Bool.true_eq_false.mp _ _
  obtain ⟨hfv, e⟩ := mk_map_eq_zero_of_mem_range h v
    ((FlavourSanity.mem_stableCycles_iff (by rw [hU, zero_mul, mul_zero]) v).2 hdv)
    ⟨Finsupp.single (false, ⟨0, rfl⟩) 1, ha.apply (if_pos ⟨rfl, rfl, rfl⟩) _ _ (by simp)⟩
  obtain ⟨w, hw⟩ := (FlavourSanity.cls_eq_zero_iff
    (by rw [hU, zero_mul, mul_zero]) v (hd v)).1 e
  rw [hd] at hw
  exact Finsupp.single_ne_zero.2 one_ne_zero hw.symm

/-- The projection onto the first generator of the arrow carries every cycle to zero, so it would
induce zero; but it is not a chain map and induces nothing. -/
theorem not_exists_induces_of_not_chainMap :
    ¬ ∃ m, InducesOnHomology (cG := step) (cG' := step) (L := Flavour.hat.levels)
      (Finsupp.linearCombination ℤ fun p : Bool × Flavour.hat.levels =>
        if p.1 = false then Finsupp.single p 1 else 0) m := by
  rintro ⟨m, h, -, -⟩
  have ha : FlavourSanity.IsArrow step false true 0 := fun u v k hne => by
    unfold step at hne
    split_ifs at hne with hc <;> [exact hc; exact absurd rfl hne]
  have := LinearMap.congr_fun h (Finsupp.single (false, (⟨0, rfl⟩ : Flavour.hat.levels)) 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, if_true,
    ha.apply (if_pos ⟨rfl, rfl, rfl⟩) (⟨0, rfl⟩ : Flavour.hat.levels)
      (⟨0, rfl⟩ : Flavour.hat.levels) (by simp)] at this
  exact Finsupp.single_ne_zero.2 one_ne_zero this.symm

/-- The null-homotopic map `dh + hd` of the arrow, `h` undoing it at the level zero alone: the
identity on the level zero and zero above.  It commutes with the differential but not with `U`. -/
noncomputable def levelZeroPart : (Bool × Flavour.plus.levels →₀ ℤ) →ₗ[ℤ] (Bool × Flavour.plus.levels →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun p => if (p.2 : ℤ) = 0 then Finsupp.single p 1 else 0

/-- The level zero part induces nothing, as it does not commute with `U`. -/
theorem not_exists_induces_of_not_commute :
    ¬ ∃ m, InducesOnHomology (cG := step) (cG' := step) (L := Flavour.plus.levels)
      levelZeroPart m := by
  rintro ⟨m, -, h, -⟩
  have h1 : (1 : ℤ) ∈ Flavour.plus.levels := show (0 : ℤ) ≤ 1 from zero_le_one
  have h0 : (1 : ℤ) - 1 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ 1 - 1 by norm_num
  have := LinearMap.congr_fun h (Finsupp.single (false, (⟨1, h1⟩ : Flavour.plus.levels)) 1)
  simp only [levelZeroPart, lowerLevel, LinearMap.comp_apply, Finsupp.linearCombination_single,
    one_smul, dif_pos h0, if_neg one_ne_zero, map_zero] at this
  rw [if_pos (sub_self 1)] at this
  exact Finsupp.single_ne_zero.2 one_ne_zero this

end NonExamples

section Values

/-- The arrow `step` as an arrow of the flavours' tests. -/
theorem isArrow_step : FlavourSanity.IsArrow step false true 0 := fun u v k hne => by
  unfold step at hne
  split_ifs at hne with hc <;> [exact hc; exact absurd rfl hne]

/-- The homology of the arrow off the basepoint is zero in the hat flavour. -/
theorem subsingleton_levelHomology_step :
    Subsingleton (levelHomology step Flavour.hat.levels) :=
  FlavourSanity.arrow_zero isArrow_step (if_pos ⟨rfl, rfl, rfl⟩) Bool.false_ne_true
    (fun u => by cases u <;> simp) _

/-- The identity of the arrow induces the identity, which is zero there; it is a chain map for
the arrow's own differential and for no other multiple of it. -/
theorem id_inducesOnHomology_step :
    InducesOnHomology (cG := step) (cG' := step) (L := Flavour.hat.levels) LinearMap.id 0 ∧
      ∀ (a : ℤ) (m : levelHomology (fun u v k => a * step u v k) Flavour.hat.levels →ₗ[ℤ[X]]
        levelHomology step Flavour.hat.levels),
        InducesOnHomology LinearMap.id m → a = 1 := by
  have := subsingleton_levelHomology_step
  refine ⟨⟨rfl, rfl, fun v hv => ⟨hv, Subsingleton.elim _ _⟩⟩, fun a m h => ?_⟩
  let i : Flavour.hat.levels := ⟨0, rfl⟩
  have := congrArg (fun v => v (true, i)) (LinearMap.congr_fun h.1 (Finsupp.single (false, i) 1))
  simp only [LinearMap.comp_apply, LinearMap.id_apply,
    isArrow_step.apply (if_pos ⟨rfl, rfl, rfl⟩) i i (by simp)] at this
  rw [show levelDifferential (fun u v k => a * step u v k) Flavour.hat.levels
      (Finsupp.single (false, i) 1) = Finsupp.single (true, i) a from ?_] at this
  · simpa using this
  · simp only [levelDifferential, Finsupp.linearCombination_single, one_smul]
    rw [finsum_eq_single _ (true, i)]
    · simp [step]
    · rintro ⟨v, j⟩ hne
      rw [Finsupp.single_eq_zero, step, if_neg, mul_zero]
      rintro ⟨-, rfl, -⟩
      exact hne (Prod.ext rfl (Subtype.ext j.2))

/-- On `HF⁺` of one generator without differential `U` induces the variable, which is neither
zero nor the identity. -/
theorem lowerLevel_inducesOnHomology :
    ∃ m, InducesOnHomology (cG := fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ))
        (cG' := fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ)) (L := Flavour.plus.levels)
        (lowerLevel ℤ Unit Flavour.plus.levels) m ∧
      (∀ v, m v = (Polynomial.X : ℤ[X]) • v) ∧ m ≠ 0 ∧ m ≠ LinearMap.id := by
  let c : Unit → Unit → ℤ → ℤ := fun _ _ _ => 0
  have hd : levelDifferential c Flavour.plus.levels = 0 := FlavourSanity.levelDifferential_zero
  obtain ⟨m, hm, -⟩ := existsUnique_inducesOnHomology (cG := c) (cG' := c)
    (f := lowerLevel ℤ Unit Flavour.plus.levels) (by rw [hd]; simp) rfl
  have hX : ∀ v, m v = (Polynomial.X : ℤ[X]) • v := by
    intro a
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective b
    obtain ⟨hfv, e⟩ := hm.2.2 v hb
    exact e.trans (congrArg Submodule.Quotient.mk (Subtype.ext (Module.AEval'.X_smul_of _ _).symm))
  obtain ⟨u, v, hv, hXv, hXu⟩ := FlavourSanity.plus_zero_differential (R := ℤ) ()
  refine ⟨m, hm, hX, fun h => hv ?_, fun h => hv ?_⟩
  · rw [← hXu, ← hX, h, LinearMap.zero_apply]
  · rw [← hXv, ← hX, h, LinearMap.id_apply]

/-- The diagonal of one generator into two. -/
def diagonal (_ : Unit) (_ : Bool) (k : ℤ) : ℤ :=
  if k = 0 then 1 else 0

/-- On the hat flavour without differentials the diagonal of one generator into two induces a map
that is injective and not surjective. -/
theorem diagonal_inducesOnHomology :
    ∃ m, InducesOnHomology (cG := fun (_ _ : Unit) (_ : ℤ) => (0 : ℤ))
        (cG' := fun (_ _ : Bool) (_ : ℤ) => (0 : ℤ)) (L := Flavour.hat.levels)
        (levelMap diagonal Flavour.hat.levels) m ∧
      Function.Injective m ∧ ¬ Function.Surjective m := by
  let c : Unit → Unit → ℤ → ℤ := fun _ _ _ => 0
  let c' : Bool → Bool → ℤ → ℤ := fun _ _ _ => 0
  let i : Flavour.hat.levels := ⟨0, rfl⟩
  have hd : levelDifferential c Flavour.hat.levels = 0 := FlavourSanity.levelDifferential_zero
  have hd' : levelDifferential c' Flavour.hat.levels = 0 := FlavourSanity.levelDifferential_zero
  have hU : lowerLevel ℤ Unit Flavour.hat.levels * levelDifferential c Flavour.hat.levels =
      levelDifferential c Flavour.hat.levels * lowerLevel ℤ Unit Flavour.hat.levels := by
    rw [hd]; simp
  have hU' : lowerLevel ℤ Bool Flavour.hat.levels * levelDifferential c' Flavour.hat.levels =
      levelDifferential c' Flavour.hat.levels * lowerLevel ℤ Bool Flavour.hat.levels := by
    rw [hd']; simp
  obtain ⟨m, hm, -⟩ := existsUnique_inducesOnHomology (cG := c) (cG' := c')
    (f := levelMap diagonal Flavour.hat.levels) (by rw [hd, hd']; simp)
    (by rw [FlavourSanity.lowerLevel_hat, FlavourSanity.lowerLevel_hat]; simp)
  have hval : ∀ v b, levelMap diagonal Flavour.hat.levels v (b, i) = v ((), i) := by
    intro v b
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single p r =>
      obtain ⟨⟨⟩, j⟩ := p
      obtain rfl : j = i := Subtype.ext j.2
      have hs : FlavourLevels.IsSummable diagonal Flavour.hat.levels :=
        FlavourLevels.isSummable_of_bddBelow (fun x y n hn => if_neg hn.ne) ⟨0, fun _ h => ge_of_eq h⟩
      rw [FlavourLevels.levelMap_single_apply hs]
      simp [diagonal]
  refine ⟨m, hm, (injective_iff_map_eq_zero m).2 fun a ha => ?_, fun hs => ?_⟩
  · obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective b
    obtain ⟨hfv, e⟩ := hm.2.2 v hb
    obtain ⟨w, hw⟩ := (FlavourSanity.cls_eq_zero_iff hU' _
      ((FlavourSanity.mem_stableCycles_iff hU' _).1 hfv)).1 (e.symm.trans ha)
    rw [hd'] at hw
    obtain rfl : v = 0 := Finsupp.ext fun ⟨⟨⟩, j⟩ => by
      obtain rfl : j = i := Subtype.ext j.2
      rw [← hval v true, ← hw]
      rfl
    exact (FlavourSanity.cls_eq_zero_iff hU _ (map_zero _)).2 (zero_mem _)
  · obtain ⟨a, ha⟩ := hs (FlavourSanity.cls hU' (Finsupp.single (true, i) 1) (by rw [hd']; rfl))
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective b
    obtain ⟨hfv, e⟩ := hm.2.2 v hb
    obtain ⟨w, hw⟩ := PolynomialHomology.sub_mem_range hU'
      (hv := (FlavourSanity.mem_stableCycles_iff hU' _).1 hfv)
      (hw := by rw [hd']; rfl) (e.symm.trans ha)
    rw [hd'] at hw
    have h0 : ∀ b, v ((), i) - Finsupp.single (true, i) (1 : ℤ) (b, i) = 0 := fun b => by
      rw [← hval v b, ← Finsupp.sub_apply, ← hw]; rfl
    have h1 := h0 true
    have h2 := h0 false
    rw [Finsupp.single_eq_same] at h1
    rw [Finsupp.single_eq_of_ne (by simp)] at h2
    omega

end Values

end FloerAnalysis.LevelMapSanity
