import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.RelativePath
import Canon.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.RelativeCohomology.Triple

/-!
# Properties of the Steenrod squares

The properties by which the Steenrod squares are characterised, for the construction
`AlgebraicTopology.steenrodSq` by cup-`i` products:

* `steenrodSq_mk`: `Sqⁱ` of the class of a relative cocycle `u` is the class of `u ⌣ₙ₋ᵢ u`;
* `steenrodSq_zero`: `Sq⁰` is the identity;
* `steenrodSq_eq_zero_of_lt`: `Sqⁱ` vanishes on the classes of degree less than `i`;
* `steenrodSq_self`, `forget_steenrodSq_self`: on the classes of degree `i`, `Sqⁱ` is the cup
  square;
* `map_steenrodSq`: the squares are natural for maps of pairs;
* `steenrodSq_connecting`: the squares commute with the connecting homomorphisms
  `Hⁿ(S, T) → Hⁿ⁺¹(X, S)`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The Steenrod square `Sqⁱ` of the class of a relative cocycle `u` of degree `n` is the class
of the cup-`(n - i)` square of `u`. -/
theorem steenrodSq_mk (i : ℕ) (S : Set X) {n m : ℕ} (h : n + i = m)
    (u : relativeCocycles (ZMod 2) X (ZMod 2) S n) :
    steenrodSq i S h (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨cochainCupI (n - i) n n m u.1 u.1,
        cochainCupI_self_mem_relativeCocycles (n - i) m u.2⟩ :=
  rfl

/-- The Steenrod square `Sq⁰` is the identity. -/
theorem steenrodSq_zero (S : Set X) {n : ℕ} (h : n + 0 = n) :
    steenrodSq 0 S h = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [steenrodSq_mk, LinearMap.id_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (cochainCupI_top_self n u.1))

/-- The Steenrod square `Sqⁱ` vanishes on the classes of degree less than `i`. -/
theorem steenrodSq_eq_zero_of_lt (S : Set X) {i n m : ℕ} (h : n + i = m) (hi : n < i) :
    steenrodSq i S h = 0 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [steenrodSq_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  change cochainCupI (n - i) n n m u.1 u.1 ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S m
  rw [cochainCupI_eq_zero_of_ne (by omega)]
  exact Submodule.zero_mem _

/-- The cup square of a relative cocycle modulo 2 is a relative cocycle. -/
theorem cochainCup_self_mem_relativeCocycles {S : Set X} {n : ℕ}
    {u : singularCochain X (ZMod 2) n} (hu : u ∈ relativeCocycles (ZMod 2) X (ZMod 2) S n) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) n n u u ∈
      relativeCocycles (ZMod 2) X (ZMod 2) S (n + n) := by
  rw [← cochainCupI_zero_eq_cochainCup]
  exact cochainCupI_self_mem_relativeCocycles 0 (n + n) hu

/-- On the classes of degree `n` the Steenrod square `Sqⁿ` is the cup square: the class of a
relative cocycle `u` goes to the class of the cup product of `u` with itself. -/
theorem steenrodSq_self (S : Set X) {n m : ℕ} (h : n + n = m)
    (u : relativeCocycles (ZMod 2) X (ZMod 2) S n) :
    steenrodSq n S h (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk ⟨h ▸ cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) n n u.1 u.1,
        by subst h; exact cochainCup_self_mem_relativeCocycles u.2⟩ := by
  subst h
  rw [steenrodSq_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change cochainCupI (n - n) n n (n + n) u.1 u.1 = _
  rw [Nat.sub_self, cochainCupI_zero_eq_cochainCup]

/-- On the classes of degree `n` the Steenrod square `Sqⁿ` is the cup square: in the cohomology
of `X` the image of `Sqⁿ c` is the cup product of the image of `c` with itself. -/
theorem forget_steenrodSq_self (S : Set X) (n : ℕ)
    (c : relativeCohomology (ZMod 2) X (ZMod 2) S n) :
    relativeCohomology.forget (ZMod 2) X (ZMod 2) S (n + n) (steenrodSq n S rfl c) =
      cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
        (relativeCohomology.forget (ZMod 2) X (ZMod 2) S n c)
        (relativeCohomology.forget (ZMod 2) X (ZMod 2) S n c) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [steenrodSq_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change cochainCupI (n - n) n n (n + n) u.1 u.1 = _
  rw [Nat.sub_self, cochainCupI_zero_eq_cochainCup]
  rfl

/-- The Steenrod squares are natural: they commute with the homomorphisms induced by the
continuous maps of pairs. -/
theorem map_steenrodSq {Y : Type u} [TopologicalSpace Y] (i : ℕ) {S : Set X} {T : Set Y}
    {n m : ℕ} (h : n + i = m) (f : C(X, Y)) (hf : Set.MapsTo f S T)
    (c : relativeCohomology (ZMod 2) Y (ZMod 2) T n) :
    relativeCohomology.map (ZMod 2) (ZMod 2) m f hf (steenrodSq i T h c) =
      steenrodSq i S h (relativeCohomology.map (ZMod 2) (ZMod 2) n f hf c) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [steenrodSq_mk, relativeCohomology.map_mk, relativeCohomology.map_mk, steenrodSq_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact singularCochainMap_cochainCupI f (n - i) n n m u.1 u.1

/-- The cochain-level identity behind the stability of the Steenrod squares.  Let `a` be a
cochain modulo 2 of `X` whose restriction `ψ` to the subspace `S` is a cocycle.  Then
`d a ⌣ₖ₊₁ d a` and the coboundary of the extension by zero of `ψ ⌣ₖ ψ` differ by a relative
coboundary of `(X, S)`: by the coboundary of `a ⌣ₖ a + d a ⌣ₖ₊₁ a` plus the extension by zero of
`ψ ⌣ₖ ψ`, a cochain that restricts to zero on `S`. -/
theorem cochainCupI_succ_coboundary_sub_extend_mem (S : Set X) (k n m : ℕ)
    (a : singularCochain X (ZMod 2) n)
    (ha : singularCoboundary (ZMod 2) ↥S (ZMod 2) n
      (singularCochainMap (ZMod 2) (ZMod 2) n ((ContinuousMap.id X).restrict S) a) = 0) :
    cochainCupI (k + 1) (n + 1) (n + 1) (m + 1) (singularCoboundary (ZMod 2) X (ZMod 2) n a)
        (singularCoboundary (ZMod 2) X (ZMod 2) n a) -
      singularCoboundary (ZMod 2) X (ZMod 2) m
        (singularCochainExtend (ZMod 2) (ZMod 2) m ((ContinuousMap.id X).restrict S)
          (cochainCupI k n n m
            (singularCochainMap (ZMod 2) (ZMod 2) n ((ContinuousMap.id X).restrict S) a)
            (singularCochainMap (ZMod 2) (ZMod 2) n ((ContinuousMap.id X).restrict S) a))) ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S (m + 1) := by
  set ι : C(↥S, X) := (ContinuousMap.id X).restrict S with hι
  have hη : cochainCupI k n n m a a +
      cochainCupI (k + 1) (n + 1) n m (singularCoboundary (ZMod 2) X (ZMod 2) n a) a -
      singularCochainExtend (ZMod 2) (ZMod 2) m ι
        (cochainCupI k n n m (singularCochainMap (ZMod 2) (ZMod 2) n ι a)
          (singularCochainMap (ZMod 2) (ZMod 2) n ι a)) ∈
      relativeCochains (ZMod 2) X (ZMod 2) S m := by
    rw [mem_relativeCochains_iff_restrict_eq_zero, ← hι, map_sub, map_add,
      singularCochainMap_singularCochainExtend m ι (restrict_id_injective S),
      singularCochainMap_cochainCupI, singularCochainMap_cochainCupI,
      singularCochainMap_singularCoboundary, ha, map_zero, LinearMap.zero_apply, add_zero,
      sub_self]
  refine ⟨_, hη, ?_⟩
  rw [map_sub, cochainCupI_succ_coboundary_self]

/-- The cup square of the coboundary of a cochain `a` modulo 2 of `X` whose restriction to the
subspace `S` is a cocycle is a relative coboundary of `(X, S)`, in every degree. -/
theorem cochainCupI_zero_coboundary_self_mem (S : Set X) (n m : ℕ)
    (a : singularCochain X (ZMod 2) n)
    (ha : singularCoboundary (ZMod 2) ↥S (ZMod 2) n
      (singularCochainMap (ZMod 2) (ZMod 2) n ((ContinuousMap.id X).restrict S) a) = 0) :
    cochainCupI 0 (n + 1) (n + 1) m (singularCoboundary (ZMod 2) X (ZMod 2) n a)
        (singularCoboundary (ZMod 2) X (ZMod 2) n a) ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S m := by
  have hda : singularCoboundary (ZMod 2) X (ZMod 2) n a ∈
      relativeCochains (ZMod 2) X (ZMod 2) S (n + 1) := by
    rw [mem_relativeCochains_iff_restrict_eq_zero, singularCochainMap_singularCoboundary, ha]
  cases m with
  | zero =>
    rw [cochainCupI_eq_zero_of_lt_left (Nat.succ_pos n)]
    exact Submodule.zero_mem _
  | succ m =>
    have hη : cochainCupI 0 n (n + 1) m a (singularCoboundary (ZMod 2) X (ZMod 2) n a) ∈
        relativeCochains (ZMod 2) X (ZMod 2) S m :=
      cochainCupI_mem_relativeCochains_right 0 n m a hda
    refine ⟨_, hη, ?_⟩
    rw [singularCoboundary_cochainCupI_zero, singularCoboundary_singularCoboundary, map_zero,
      add_zero]

/-- **The Steenrod squares are stable**: they commute with the connecting homomorphisms
`Hⁿ(S, T; ℤ/2) → Hⁿ⁺¹(X, S; ℤ/2)` of a subspace `S` of `X` and a subset `T` of `S`. -/
theorem steenrodSq_connecting (i : ℕ) (S : Set X) (T : Set ↥S) {n m : ℕ} (h : n + i = m)
    (h' : n + 1 + i = m + 1) (c : relativeCohomology (ZMod 2) ↥S (ZMod 2) T n) :
    steenrodSq i S h' (relativeCohomology.connecting (ZMod 2) (ZMod 2) S T n c) =
      relativeCohomology.connecting (ZMod 2) (ZMod 2) S T m (steenrodSq i T h c) := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.connecting_mk, steenrodSq_mk, steenrodSq_mk,
    relativeCohomology.connecting_mk, Submodule.Quotient.eq]
  set ι : C(↥S, X) := (ContinuousMap.id X).restrict S with hι
  set a : singularCochain X (ZMod 2) n := singularCochainExtend (ZMod 2) (ZMod 2) n ι ψ.1
    with ha
  have hres : singularCochainMap (ZMod 2) (ZMod 2) n ι a = ψ.1 :=
    singularCochainMap_singularCochainExtend n ι (restrict_id_injective S) ψ.1
  have hcocycle : singularCoboundary (ZMod 2) ↥S (ZMod 2) n
      (singularCochainMap (ZMod 2) (ZMod 2) n ι a) = 0 := by
    rw [hres]
    exact ψ.2.2
  change cochainCupI (n + 1 - i) (n + 1) (n + 1) (m + 1)
        (singularCoboundary (ZMod 2) X (ZMod 2) n a)
        (singularCoboundary (ZMod 2) X (ZMod 2) n a) -
      singularCoboundary (ZMod 2) X (ZMod 2) m
        (singularCochainExtend (ZMod 2) (ZMod 2) m ι (cochainCupI (n - i) n n m ψ.1 ψ.1)) ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S (m + 1)
  rcases Nat.lt_or_ge n i with hi | hi
  · rw [cochainCupI_eq_zero_of_ne (by omega) ψ.1 ψ.1, map_zero, map_zero, sub_zero,
      show n + 1 - i = 0 by omega]
    exact cochainCupI_zero_coboundary_self_mem S n (m + 1) a hcocycle
  · have key := cochainCupI_succ_coboundary_sub_extend_mem S (n - i) n m a hcocycle
    rw [hres] at key
    rw [show n + 1 - i = n - i + 1 by omega]
    exact key

end AlgebraicTopology
