import Canon.AlgebraicTopology.Operad.Equivariant.Coinduction

universe u v w

open scoped BigOperators
open CategoryTheory

namespace CoinductionSanity

section NonSigma

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- The `G`-fixed points of a non-Σ `G`-operad are closed under `γ`: if `c` and every `dᵢ` are
fixed by `g`, so is `γ(c; d₁, …, dₖ)`.
Catalogue: ht-def-non-symmetric-operad-2. -/
theorem comp_fixed (O : NonSigmaGOperad.{u, v} G) (g : G) {k : ℕ} (js : Fin k → ℕ)
    (c : O.ops k) (d : ∀ i, O.ops (js i)) (hc : g • c = c) (hd : ∀ i, g • d i = d i) :
    g • O.comp js c d = O.comp js c d := by
  rw [O.smul_comp, hc]
  simp only [hd]

/-- The space of `0`-ary operations of a non-Σ `G`-operad is a single point (`C(0) = *`).
Catalogue: ht-def-non-symmetric-operad-2. -/
theorem ops_zero_subsingleton (O : NonSigmaGOperad.{u, v} G) (x y : O.ops 0) : x = y :=
  Subsingleton.elim x y

/-- The trivial action of `G` on a point. -/
abbrev pointAction (G : Type) [Group G] : MulAction G PUnit.{1} where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The laws are consistent: every `C(j)` a point with the trivial action is a non-Σ `G`-operad.
Catalogue: ht-def-non-symmetric-operad-2. -/
theorem nonempty_nonSigmaGOperad (G : Type) [Group G] [TopologicalSpace G] :
    Nonempty (NonSigmaGOperad.{0, 0} G) :=
  ⟨{ toNonSigmaOperad :=
       { ops := fun _ ↦ PUnit
         one := PUnit.unit
         comp := fun _ _ _ ↦ PUnit.unit
         continuous_comp := fun _ ↦ continuous_const
         one_comp := fun _ ↦ Subsingleton.elim _ _
         comp_one := fun _ ↦ Subsingleton.elim _ _
         comp_assoc := fun _ _ _ _ _ ↦ Subsingleton.elim _ _ }
     action := fun _ ↦ pointAction G
     continuous_smul := fun _ ↦ continuous_const
     smul_one := fun _ ↦ rfl
     smul_comp := fun _ _ _ _ _ ↦ rfl }⟩

/-- Characterisation: every `G`-operad has an underlying non-Σ `G`-operad, whose non-Σ operad is
`Operad.toNonSigma` of the underlying operad (the `Σⱼ`-relabelling forgotten, the block
reindexings read as casts) and whose `G`-action is that of the `G`-operad.
Catalogue: ht-def-non-symmetric-operad-2. -/
theorem exists_nonSigmaGOperad_of_gOperad (O : GOperad.{u} G) :
    ∃ (P : NonSigmaGOperad.{u} G) (h : P.toNonSigmaOperad = O.toOperad.toNonSigma),
      ∀ (n : ℕ) (g : G) (x : P.ops n),
        cast (congrArg (NonSigmaOperad.ops · n) h) (g • x) =
          g • (cast (congrArg (NonSigmaOperad.ops · n) h) x : O.ops n) :=
  ⟨{ toNonSigmaOperad := O.toOperad.toNonSigma
     uniqueZero := O.uniqueZero
     action := O.action
     continuous_smul := O.continuous_smul
     smul_one := O.smul_one
     smul_comp := O.smul_comp }, rfl, fun _ _ _ ↦ rfl⟩

/-- Characterisation, `G` trivial: a non-Σ operad with `C(0)` a point is the underlying non-Σ
operad of a non-Σ `G`-operad for the trivial group.
Catalogue: ht-def-non-symmetric-operad-2. -/
theorem exists_nonSigmaGOperad_unit (L : NonSigmaOperad.{u}) [Unique (L.ops 0)] :
    ∃ P : NonSigmaGOperad.{u, 0} Unit, P.toNonSigmaOperad = L :=
  ⟨{ toNonSigmaOperad := L
     action := fun _ ↦
       { smul := fun _ x ↦ x
         one_smul := fun _ ↦ rfl
         mul_smul := fun _ _ _ ↦ rfl }
     continuous_smul := fun _ ↦ continuous_snd
     smul_one := fun _ ↦ rfl
     smul_comp := fun _ _ _ _ _ ↦ rfl }, rfl⟩

end NonSigma

section Coind

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- For `H = G`, evaluation at `1` is a bijection `N_G^G O(n) = F_G(G, O(n)) → O(n)`.
Catalogue: ht-def-coinduction-of-an-operad. -/
theorem coind_top_eval_bijective (O : GOperad.{u} (⊤ : Subgroup G)) (n : ℕ) :
    Function.Bijective fun f : (O.coind).ops n ↦ f.1 1 := by
  have hf : ∀ (f : (O.coind).ops n) (x : G),
      f.1 x = (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup G)) • f.1 1 := fun f x ↦ by
    have := f.2 ⟨x, Subgroup.mem_top x⟩ 1
    rwa [mul_one] at this
  refine ⟨fun f f' h ↦ Subtype.ext (funext fun x ↦ by rw [hf f x, hf f' x]; exact congrArg _ h),
    fun c ↦ ⟨⟨fun x ↦ (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup G)) • c, fun h x ↦ ?_⟩, ?_⟩⟩
  · show (⟨h * x, Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) • c =
      h • ((⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup G)) • c)
    rw [← mul_smul]
    rfl
  · exact one_smul _ c

/-- For `H = G`, evaluation at `1` is `G`-equivariant: `(g • f)(1) = g • f(1)`, so `N_G^G O ≅ O`.
Catalogue: ht-def-coinduction-of-an-operad. -/
theorem coind_top_eval_smul (O : GOperad.{u} (⊤ : Subgroup G)) (n : ℕ) (g : G)
    (f : (O.coind).ops n) :
    (g • f).1 1 = (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup G)) • f.1 1 := by
  have := f.2 ⟨g, Subgroup.mem_top g⟩ 1
  rw [mul_one] at this
  show f.1 (1 * g) = _
  rwa [one_mul]

/-- A `G`-fixed point of `N_H^G O(n)` evaluates at `1` to an `H`-fixed point of `O(n)`.
Catalogue: ht-def-coinduction-of-an-operad. -/
theorem coind_fixed_eval {H : Subgroup G} (O : GOperad.{u} H) (n : ℕ) (f : (O.coind).ops n)
    (hf : ∀ g : G, g • f = f) (h : H) : h • f.1 1 = f.1 1 := by
  have h1 : f.1 (1 * (h : G)) = f.1 1 := congrArg (fun f' : (O.coind).ops n ↦ f'.1 1) (hf h)
  calc h • f.1 1 = f.1 (h * 1) := (f.2 h 1).symm
    _ = f.1 (1 * h) := by rw [mul_one, one_mul]
    _ = f.1 1 := h1

/-- Every `H`-fixed point of `O(n)` is the value at `1` of a `G`-fixed point of `N_H^G O(n)` (the
constant map): `(N_H^G O(n))^G ≅ O(n)^H`.
Catalogue: ht-def-coinduction-of-an-operad. -/
theorem coind_fixed_of_fixed {H : Subgroup G} (O : GOperad.{u} H) (n : ℕ) (c : O.ops n)
    (hc : ∀ h : H, h • c = c) : ∃ f : (O.coind).ops n, (∀ g : G, g • f = f) ∧ f.1 1 = c :=
  ⟨⟨fun _ ↦ c, fun h _ ↦ (hc h).symm⟩, fun _ ↦ rfl, rfl⟩

end Coind

section IndexedSigma

open ActionCategory

variable {G : Type v} [Group G]

/-- On the fibre over `t`, the stabiliser `Stab(t)` acts through the family: for `s • t = t`,
`s • (t, x) = (t, S(s) x)`.
Catalogue: ht-con-disjoint-union-of-sets-indexed-by-a-g-set. -/
theorem indexedSigma_smul_of_stab {T : Type u} [MulAction G T] (S : ActionCategory G T ⥤ Type w)
    (p : IndexedSigma S) (s : G) (hs : s • p.1 = p.1) :
    s • p = Sigma.mk p.1 (S.map (Subtype.mk s hs : @Quiver.Hom (ActionCategory G T) _ p.1 p.1)
      p.2) := by
  obtain ⟨t, x⟩ := p
  have key : ∀ (b : T) (hb : s • t = b), S.map (homSmul t s) x ≍
      S.map (Subtype.mk s hb : @Quiver.Hom (ActionCategory G T) _ t b) x := by
    intro b hb
    subst hb
    rfl
  exact Sigma.ext hs (key t hs)

/-- Test, `K = e`: over `T = G/e = G`, the indexed union of the constant family `T'` is the
induced `G`-set `G ×_e T' = G × T'`, `G` acting on the first factor.
Catalogue: ht-con-disjoint-union-of-sets-indexed-by-a-g-set. -/
theorem indexedSigma_const_regular (T' : Type w) (g : G)
    (p : IndexedSigma ((Functor.const (ActionCategory G G)).obj T')) :
    Equiv.sigmaEquivProd G T' (g • p) =
      (g * (Equiv.sigmaEquivProd G T' p).1, (Equiv.sigmaEquivProd G T' p).2) :=
  rfl

/-- The indexed union of the constant family over the free `G`-set `G` is free: only `1` fixes a
point.
Catalogue: ht-con-disjoint-union-of-sets-indexed-by-a-g-set. -/
theorem indexedSigma_const_regular_free (T' : Type w) (g : G)
    (p : IndexedSigma ((Functor.const (ActionCategory G G)).obj T')) (h : g • p = p) : g = 1 := by
  have h1 : g * p.1 = p.1 := congrArg Sigma.fst h
  exact mul_eq_right.mp h1

end IndexedSigma

end CoinductionSanity
