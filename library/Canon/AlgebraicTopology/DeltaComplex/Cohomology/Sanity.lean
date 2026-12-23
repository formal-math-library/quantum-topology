import Canon.AlgebraicTopology.DeltaComplex.Cohomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.UnitInterval

universe u v

open CategoryTheory Opposite Simplicial

/-- `H_i ≅ X_i` when the differentials into and out of degree `i` vanish. -/
noncomputable def HomologicalComplex.homologyIsoXOfDZero {R : Type u} [Ring R] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{v} R) c) (i : ι)
    (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) : K.homology i ≅ K.X i :=
  (K.isoHomologyπ _ i rfl h₁).symm ≪≫ K.iCyclesIso i _ rfl h₂

/-- A chain complex with zero differentials has `H_i(X) ≅ X_i` for all `i`.
Catalogue: ht-def-homology-of-a-chain-complex. -/
theorem HomologicalComplex.nonempty_homology_iso_of_d_eq_zero {R : Type u} [Ring R]
    (K : ChainComplex (ModuleCat.{v} R) ℤ) (hK : ∀ i j, K.d i j = 0) (i : ℤ) :
    Nonempty (K.homology i ≅ K.X i) :=
  ⟨K.homologyIsoXOfDZero i (hK _ _) (hK _ _)⟩

/-- The homology in degree `i` vanishes when the differential out of degree `i` is injective. -/
theorem HomologicalComplex.subsingleton_homology_of_injective {R : Type u} [Ring R] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι)
    (hd : Function.Injective (K.d i j).hom) : Subsingleton (K.homology i) := by
  have h0 : ∀ z, (K.iCycles i).hom z = 0 := fun z ↦ hd ((LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (K.iCycles_d i j)) z).trans (map_zero (K.d i j).hom).symm)
  have hc : Subsingleton (K.cycles i) := ⟨fun a b ↦
    (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance ((h0 a).trans (h0 b).symm)⟩
  refine ⟨fun x y ↦ ?_⟩
  have hs := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  rw [Subsingleton.elim a b]

namespace CategoryTheory.SemiSimplicialObject

/-- The circle as a Δ-complex: one vertex and one edge, both ends of the edge at the vertex. -/
def oneEdgeCircle : SemiSimplicialObject Type where
  obj n := PLift (n.unop.len ≤ 1)
  map {n m} f := TypeCat.ofHom fun h ↦ ⟨le_trans (by
    have hf := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f.unop).injective
    simp only [Fintype.card_fin] at hf
    omega) h.down⟩

/-- The constant semi-simplicial set on `ℕ`: infinitely many vertices. -/
abbrev natConst : SemiSimplicialObject Type := (Functor.const _).obj ℕ

/-- The constant semi-simplicial set on `PUnit`: one simplex in each dimension. -/
abbrev punitConst : SemiSimplicialObject Type := (Functor.const _).obj PUnit

/-- The simplicial boundary of a single simplex, as an alternating sum of its faces. -/
theorem boundaryMap_single_one (X : SemiSimplicialObject (Type u)) (m : ℕ)
    (β : X.obj (op ⦋m + 1⦌ₛ)) :
    @Eq (X.obj (op ⦋m⦌ₛ) →₀ ℤ) ((boundaryMap ℤ X m).hom (Finsupp.single β 1))
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (X.δ i β) (1 : ℤ)) := by
  simp only [boundaryMap, chainComplex, alternatingFaceMapComplex, ChainComplex.of_d,
    ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (Finsupp.mapDomain_single (f := ConcreteCategory.hom (X.δ i)) (a := β) (b := (1 : ℤ)))

instance (n : ℕ) : Subsingleton (oneEdgeCircle.obj (op ⦋n⦌ₛ)) :=
  ⟨fun a b ↦ by cases a; cases b; rfl⟩

instance (n : ℕ) : Subsingleton (dunceHat.obj (op ⦋n⦌ₛ)) :=
  ⟨fun a b ↦ by cases a; cases b; rfl⟩

/-- `H^Δ_n(S¹) ≅ ℤ` for `n = 0, 1` and `0` for `n ≥ 2`, for the Δ-complex structure
`oneEdgeCircle` on `S¹` with one vertex and one edge (Hatcher, Example 2.2).

Catalogue: ht-def-simplicial-homology-2. -/
theorem simplicialHomology_oneEdgeCircle :
    Nonempty (simplicialHomology oneEdgeCircle ℤ 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (simplicialHomology oneEdgeCircle ℤ 1 ≃ₗ[ℤ] ℤ) ∧
      ∀ n, 2 ≤ n → Subsingleton (simplicialHomology oneEdgeCircle ℤ n) := by
  set K := chainComplex ℤ oneEdgeCircle
  have hsub : ∀ n, 2 ≤ n → Subsingleton (K.X n) := fun n hn ↦ by
    have : IsEmpty (oneEdgeCircle.obj (op ⦋n⦌ₛ)) :=
      ⟨fun h ↦ absurd h.down (show ¬ n ≤ 1 by omega)⟩
    exact show Subsingleton (oneEdgeCircle.obj (op ⦋n⦌ₛ) →₀ ℤ) from inferInstance
  have d10 : K.d 1 0 = 0 := ModuleCat.hom_ext (Finsupp.lhom_ext' fun β ↦ LinearMap.ext_ring
    ((boundaryMap_single_one oneEdgeCircle 0 β).trans (by
      rw [Fin.sum_univ_two, Subsingleton.elim (oneEdgeCircle.δ 1 β) (oneEdgeCircle.δ 0 β)]
      simp
      try rfl)))
  have d21 : K.d 2 1 = 0 := by
    have := hsub 2 le_rfl
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero])
  have h00 : K.d 0 0 = 0 := K.shape 0 0 (by simp)
  have hv : ∀ n, Subsingleton (oneEdgeCircle.obj (op ⦋n⦌ₛ)) := fun n ↦ inferInstance
  refine ⟨⟨(K.homologyIsoXOfDZero 0 (by rw [ChainComplex.prev]; exact d10)
      (by rw [ChainComplex.next_nat_zero]; exact h00)).toLinearEquiv.trans
      (Finsupp.uniqueLinearEquiv ℤ ℤ (⟨Nat.zero_le 1⟩ : oneEdgeCircle.obj (op ⦋0⦌ₛ)))⟩,
    ⟨(K.homologyIsoXOfDZero 1 (by rw [ChainComplex.prev]; exact d21)
      (by rw [ChainComplex.next_nat_succ]; exact d10)).toLinearEquiv.trans
      (Finsupp.uniqueLinearEquiv ℤ ℤ (⟨le_rfl⟩ : oneEdgeCircle.obj (op ⦋1⦌ₛ)))⟩,
    fun n hn ↦ ?_⟩
  have := hsub n hn
  exact K.subsingleton_homology_of_injective n (n - 1) fun a b _ ↦ Subsingleton.elim a b

/-- `H^Δ_2` of the dunce hat vanishes: `∂τ = e` for its `2`-simplex `τ`, so there are no
`2`-cycles, although the chain group `Δ₂` is `ℤ`.
Catalogue: ht-def-simplicial-homology-2. -/
theorem subsingleton_simplicialHomology_dunceHat_two :
    Subsingleton (simplicialHomology dunceHat ℤ 2) := by
  refine (chainComplex ℤ dunceHat).subsingleton_homology_of_injective 2 1 ?_
  obtain ⟨b, hb⟩ : ∃ b : (dunceHat.obj (op ⦋1 + 1⦌ₛ) →₀ ℤ) →ₗ[ℤ] dunceHat.obj (op ⦋1⦌ₛ) →₀ ℤ,
      ∀ x, b x = (boundaryMap ℤ dunceHat 1).hom x :=
    ⟨(boundaryMap ℤ dunceHat 1).hom, fun _ ↦ rfl⟩
  set τ : dunceHat.obj (op ⦋1 + 1⦌ₛ) := ⟨le_rfl⟩
  obtain ⟨e, he⟩ : ∃ e : dunceHat.obj (op ⦋1⦌ₛ), ∀ i : Fin (1 + 2), dunceHat.δ i τ = e :=
    ⟨⟨by decide⟩, fun _ ↦ rfl⟩
  have hτ : b (Finsupp.single τ 1) = Finsupp.single e 1 :=
    (hb _).trans ((boundaryMap_single_one dunceHat 1 τ).trans (by
      simp only [he]
      simp [Fin.sum_univ_succ]))
  have hinj : Function.Injective b := by
    refine (injective_iff_map_eq_zero b).2 fun x hx ↦ ?_
    have hx' : x = Finsupp.single τ (x τ) :=
      Finsupp.ext fun a ↦ by rw [Subsingleton.elim a τ, Finsupp.single_eq_same]
    rw [hx', ← Finsupp.smul_single_one, map_smul, hτ, Finsupp.smul_single_one,
      Finsupp.single_eq_zero] at hx
    rw [hx', hx, Finsupp.single_zero]
  exact fun x y h ↦ hinj ((hb x).trans (h.trans (hb y).symm))

/-- `Δ⁰(X; G)` is the group `G^V` of functions on the vertex set `V = X₀`.
Catalogue: ht-def-simplicial-cochain-group. -/
theorem nonempty_cochainGroup_zero_equiv (X : SemiSimplicialObject (Type u)) (G : Type v)
    [AddCommGroup G] : Nonempty (cochainGroup X G 0 ≃ₗ[ℤ] (X.obj (op ⦋0⦌ₛ) → G)) :=
  ⟨LinearEquiv.refl ℤ _⟩

/-- `Δⁿ(X; G) ≅ Hom(Δₙ(X), G)`: a cochain is the same as a homomorphism on chains.
Catalogue: ht-def-simplicial-cochain-group. -/
theorem nonempty_cochainGroup_addEquiv_hom (X : SemiSimplicialObject (Type u)) (G : Type v)
    [AddCommGroup G] (n : ℕ) : Nonempty (cochainGroup X G n ≃+ (chainGroup ℤ X n →ₗ[ℤ] G)) :=
  ⟨Finsupp.lift G ℤ (X.obj (op ⦋n⦌ₛ))⟩

/-- `δφ([v₀, v₁]) = φ(v₁) - φ(v₀)`: the face opposite `v₀` is the final vertex.
Catalogue: ht-def-coboundary-map. -/
theorem coboundary_zero_apply (X : SemiSimplicialObject (Type u)) (G : Type v) [AddCommGroup G]
    (φ : X.obj (op ⦋0⦌ₛ) → G) (β : X.obj (op ⦋0 + 1⦌ₛ)) :
    (coboundary X G 0).hom φ β = φ (X.δ 0 β) - φ (X.δ 1 β) := by
  simp [coboundary, Fin.sum_univ_two, sub_eq_add_neg]

/-- `δψ([v₀, v₁, v₂]) = ψ([v₁, v₂]) - ψ([v₀, v₂]) + ψ([v₀, v₁])`.
Catalogue: ht-def-coboundary-map. -/
theorem coboundary_one_apply (X : SemiSimplicialObject (Type u)) (G : Type v) [AddCommGroup G]
    (ψ : X.obj (op ⦋1⦌ₛ) → G) (γ : X.obj (op ⦋1 + 1⦌ₛ)) :
    (coboundary X G 1).hom ψ γ = ψ (X.δ 0 γ) - ψ (X.δ 1 γ) + ψ (X.δ 2 γ) := by
  simp [coboundary, Fin.sum_univ_three, sub_eq_add_neg]

/-- `δδ = 0` on `0`-cochains.
Catalogue: ht-def-coboundary-map. -/
theorem coboundary_coboundary_zero (X : SemiSimplicialObject (Type u)) (G : Type v)
    [AddCommGroup G] (φ : X.obj (op ⦋0⦌ₛ) → G) :
    (coboundary X G 1).hom ((coboundary X G 0).hom φ) = 0 := by
  have h := (cochainComplex X G).d_comp_d 0 1 (1 + 1)
  simp only [cochainComplex, CochainComplex.of_d] at h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) φ

/-- The constant `0`-cochain `1` on infinitely many vertices is not compactly supported.
Catalogue: ht-def-cohomology-with-compact-supports-2. -/
theorem const_one_notMem_compactCochains :
    (fun _ ↦ (1 : ℤ)) ∉ compactCochains natConst ℤ 0 := by
  intro h
  have h' : (Function.support fun _ : ℕ ↦ (1 : ℤ)).Finite := h
  rw [Function.support_const one_ne_zero] at h'
  exact Set.infinite_univ h'

/-- A cochain supported on a single simplex is compactly supported.
Catalogue: ht-def-cohomology-with-compact-supports-2. -/
theorem single_mem_compactCochains (X : SemiSimplicialObject (Type u)) (G : Type v)
    [AddCommGroup G] (n : ℕ) [DecidableEq (X.obj (op ⦋n⦌ₛ))] (α : X.obj (op ⦋n⦌ₛ)) (g : G) :
    Pi.single α g ∈ compactCochains X G n :=
  (Set.finite_singleton α).subset fun x hx ↦ by
    by_contra h
    exact hx (by simp [Set.mem_singleton_iff.not.1 h])

/-- One simplex in each dimension, each a face of the next, is not locally finite, although
each simplex is a face of only one simplex of the next dimension.
Catalogue: ht-def-cohomology-with-compact-supports-2. -/
theorem not_isLocallyFinite_punitConst : ¬ IsLocallyFinite punitConst := by
  intro h
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (⟨m, PUnit.unit⟩ :
    Σ m : ℕ, punitConst.obj (op ⦋m⦌ₛ))) (fun a b hab ↦ congrArg Sigma.fst hab) (fun m ↦ ?_)
    (h 0 PUnit.unit)
  exact ⟨SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono (fun _ ↦ 0)
    fun a b hab ↦ absurd hab (by
      have ha : (a : ℕ) < 1 := a.2
      have hb : (b : ℕ) < 1 := b.2
      rw [Fin.lt_def]
      omega)), rfl⟩

theorem len_le_of_hom {a b : SemiSimplexCategory} (f : a ⟶ b) : a.len ≤ b.len := by
  simpa using Fintype.card_le_of_embedding (SemiSimplexCategory.homEquiv f).toEmbedding

theorem integerLine_val_comp_zero {m n p : ℕ} (hp : p ≤ 1) (e1 : Fin (m + 1) ↪o Fin (n + 1))
    (e2 : Fin (n + 1) ↪o Fin (p + 1)) : ((e2 (e1 0) : Fin _) : ℕ) = e1 0 + e2 0 := by
  have hn : n ≤ p := by simpa using Fintype.card_le_of_embedding e2.toEmbedding
  suffices h : ∀ j : Fin (n + 1), ((e2 j : Fin _) : ℕ) = e2 0 + j by
    rw [h, Nat.add_comm]
  intro j
  rcases Nat.lt_or_ge n 1 with h | h
  · obtain rfl : n = 0 := by omega
    obtain rfl : j = 0 := Fin.ext (by have := j.isLt; simp)
    simp
  · obtain rfl : p = 1 := by omega
    obtain rfl : n = 1 := by omega
    have h1 : e2 0 < e2 1 := e2.lt_iff_lt.mpr (by decide)
    rw [Fin.lt_def] at h1
    have := (e2 1).isLt
    have hj : j = 0 ∨ j = 1 := by
      by_cases hj : (j : ℕ) = 0
      · exact Or.inl (Fin.ext hj)
      · exact Or.inr (Fin.ext (by have := j.isLt; simp; omega))
    rcases hj with rfl | rfl
    · simp
    · simp; omega

/-- The real line as a Δ-complex: vertices and edges indexed by `ℤ`, the edge `k` being
`[k, k + 1]`, no simplices of dimension `2` or more. -/
def integerLine : SemiSimplicialObject Type where
  obj n := ℤ × PLift (n.unop.len ≤ 1)
  map f := TypeCat.ofHom fun p ↦
    (p.1 + ((SemiSimplexCategory.homEquiv f.unop 0 : Fin _) : ℕ),
      ⟨le_trans (len_le_of_hom f.unop) p.2.down⟩)
  map_id n := by
    ext p
    · simp
    · rfl
  map_comp f g := by
    ext p
    · have h := integerLine_val_comp_zero p.2.down (SemiSimplexCategory.homEquiv g.unop)
        (SemiSimplexCategory.homEquiv f.unop)
      simp [h, add_assoc]
      ring
    · rfl

/-- The vertex `k` of the integer line. -/
def integerLineVertex (k : ℤ) : integerLine.obj (op ⦋0⦌ₛ) := (k, ⟨Nat.zero_le 1⟩)

/-- The edge `[k, k + 1]` of the integer line. -/
def integerLineEdge (k : ℤ) : integerLine.obj (op ⦋1⦌ₛ) := (k, ⟨le_rfl⟩)

theorem integerLineVertex_eta (p : integerLine.obj (op ⦋0⦌ₛ)) :
    p = integerLineVertex (p : ℤ × PLift (0 ≤ 1)).1 := rfl

theorem integerLineEdge_eta (e : integerLine.obj (op ⦋1⦌ₛ)) :
    e = integerLineEdge (e : ℤ × PLift (1 ≤ 1)).1 := rfl

theorem integerLineVertex_injective : Function.Injective integerLineVertex :=
  fun _ _ h ↦ congrArg (fun p : integerLine.obj (op ⦋0⦌ₛ) ↦ (p : ℤ × PLift (0 ≤ 1)).1) h

theorem integerLine_δ_zero (k : ℤ) :
    integerLine.δ 0 (integerLineEdge k) = integerLineVertex (k + 1) := rfl

theorem integerLine_δ_one (k : ℤ) : integerLine.δ 1 (integerLineEdge k) = integerLineVertex k := by
  have h : integerLine.δ 1 (integerLineEdge k) = integerLineVertex (k + 0) := rfl
  rwa [add_zero] at h

/-- The integer line is locally finite: a simplex is a face of at most three simplices. -/
theorem integerLine_isLocallyFinite : integerLine.IsLocallyFinite := by
  intro n α
  refine Set.Finite.of_injOn
    (f := fun p : (Σ m : ℕ, integerLine.obj (op ⦋m⦌ₛ)) ↦ (p.1, (p.2 : ℤ × PLift (p.1 ≤ 1)).1))
    (t := Set.Iic 1 ×ˢ Set.Icc ((α : ℤ × PLift (n ≤ 1)).1 - 1) (α : ℤ × PLift (n ≤ 1)).1)
    ?_ ?_ ((Set.finite_Iic 1).prod (Set.finite_Icc _ _))
  · rintro ⟨m, q⟩ ⟨f, hf⟩
    have hm : m ≤ 1 := (q : ℤ × PLift (m ≤ 1)).2.down
    have hv : ((SemiSimplexCategory.homEquiv f 0 : Fin _) : ℕ) < m + 1 :=
      (SemiSimplexCategory.homEquiv f 0).isLt
    have h1 := congrArg (fun r : ℤ × PLift (n ≤ 1) ↦ r.1) hf
    change (q : ℤ × PLift (m ≤ 1)).1 + (((SemiSimplexCategory.homEquiv f 0 : Fin _) : ℕ) : ℤ)
      = _ at h1
    refine ⟨hm, ?_, ?_⟩ <;> simp only <;> omega
  · rintro ⟨m, q⟩ - ⟨m', q'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact congrArg (Sigma.mk m) (show (q : ℤ × PLift (m ≤ 1)) = q' from
      Prod.ext h2 (show (⟨(q : ℤ × PLift (m ≤ 1)).2.down⟩ : PLift (m ≤ 1)) =
        ⟨(q' : ℤ × PLift (m ≤ 1)).2.down⟩ from rfl))

/-- A finitely supported `g : ℤ → G` with `g (k + 1) = g k` for `k ≠ 0` vanishes. -/
theorem eq_zero_of_finite_support_of_step {G : Type v} [AddCommGroup G] (g : ℤ → G)
    (hfin : (Function.support g).Finite) (h : ∀ k, k ≠ 0 → g (k + 1) = g k) :
    (∀ m : ℕ, g (m + 1) = 0) ∧ ∀ m : ℕ, g (-m) = 0 := by
  have up : ∀ m : ℕ, g (m + 1) = g 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [← ih]; push_cast; exact h _ (by omega)
  have down : ∀ m : ℕ, g (-m) = g 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← ih]
      have := h (-((m : ℤ) + 1)) (by omega)
      push_cast
      rw [← this]
      congr 1
      ring
  have h1 : g 1 = 0 := by
    by_contra hne
    refine (Set.Ici_infinite (1 : ℤ)).mono ?_ hfin
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨(k - 1).toNat, by simp at hk; omega⟩
    simpa [Function.mem_support, up m] using hne
  have h0 : g 0 = 0 := by
    by_contra hne
    refine (Set.Iic_infinite (0 : ℤ)).mono ?_ hfin
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -m := ⟨(-k).toNat, by simp at hk; omega⟩
    simpa [Function.mem_support, down m] using hne
  exact ⟨fun m ↦ (up m).trans h1, fun m ↦ (down m).trans h0⟩

/-- The differential of the compactly supported complex is `δ` on the underlying cochains. -/
theorem compactCochainComplex_d_val (X : SemiSimplicialObject (Type u)) (G : Type v)
    [AddCommGroup G] (hX : X.IsLocallyFinite) (n : ℕ) (x : (X.compactCochainComplex G hX).X n) :
    Subtype.val (p := (· ∈ X.compactCochains G (n + 1)))
        (((X.compactCochainComplex G hX).d n (n + 1)).hom x) =
      (X.coboundary G n).hom (Subtype.val (p := (· ∈ X.compactCochains G n)) x) := by
  simp only [compactCochainComplex, CochainComplex.of_d]
  rfl

theorem coboundary_integerLine_apply {G : Type v} [AddCommGroup G]
    (φ : integerLine.obj (op ⦋0⦌ₛ) → G) (k : ℤ) :
    (integerLine.coboundary G 0).hom φ (integerLineEdge k) =
      φ (integerLineVertex (k + 1)) - φ (integerLineVertex k) := by
  rw [coboundary_zero_apply, integerLine_δ_zero, integerLine_δ_one]

/-- `H⁰_c(ℝ; G) = 0` for `ℝ` with vertices at the integers (Hatcher, Example 3.32): a compactly
supported `0`-cocycle is constant on the connected line, hence zero.
Catalogue: ht-def-cohomology-with-compact-supports-2. -/
theorem isZero_compactCohomology_integerLine_zero (G : Type v) [AddCommGroup G] :
    Limits.IsZero (integerLine.compactCohomology G integerLine_isLocallyFinite 0) := by
  let K := integerLine.compactCochainComplex G integerLine_isLocallyFinite
  change Limits.IsZero (K.homology 0)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' K 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  refine ⟨0, ?_⟩
  rw [map_zero]
  change (K.d 0 1).hom x = 0 at hx
  have hδ := (compactCochainComplex_d_val integerLine G integerLine_isLocallyFinite 0 x).symm.trans
    (congrArg (Subtype.val (p := (· ∈ integerLine.compactCochains G 1))) hx)
  let φ : integerLine.obj (op ⦋0⦌ₛ) → G :=
    Subtype.val (p := (· ∈ integerLine.compactCochains G 0)) x
  have hfin : (Function.support φ).Finite :=
    Subtype.property (p := (· ∈ integerLine.compactCochains G 0)) x
  have hstep : ∀ k : ℤ, φ (integerLineVertex (k + 1)) = φ (integerLineVertex k) := by
    intro k
    have := congrFun hδ (integerLineEdge k)
    rw [coboundary_integerLine_apply] at this
    exact sub_eq_zero.mp this
  have hg := eq_zero_of_finite_support_of_step (fun k ↦ φ (integerLineVertex k))
    (hfin.preimage integerLineVertex_injective.injOn) (fun k _ ↦ hstep k)
  have hall : ∀ k : ℤ, φ (integerLineVertex k) = 0 := by
    intro k
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · cases m with
      | zero => simpa using hg.2 0
      | succ m => simpa using hg.1 m
    · exact hg.2 m
  symm
  exact Subtype.ext (funext fun p ↦ by rw [integerLineVertex_eta p]; exact hall _)

/-- `H¹_c(ℝ; ℤ) ≠ 0` for `ℝ` with vertices at the integers (Hatcher, Example 3.32, where it is
`ℤ`): the cocycle `1` on the edge `[0, 1]` is not `δ` of a compactly supported `0`-cochain.
Catalogue: ht-def-cohomology-with-compact-supports-2. -/
theorem not_isZero_compactCohomology_integerLine_one :
    ¬ Limits.IsZero (integerLine.compactCohomology ℤ integerLine_isLocallyFinite 1) := by
  let K := integerLine.compactCochainComplex ℤ integerLine_isLocallyFinite
  change ¬ Limits.IsZero (K.homology 1)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' K 0 1 2 (by simp) (CochainComplex.next ℕ 1),
    ShortComplex.moduleCat_exact_iff]
  intro h
  let ψ : integerLine.obj (op ⦋1⦌ₛ) → ℤ :=
    fun e ↦ if (e : ℤ × PLift (1 ≤ 1)).1 = 0 then 1 else 0
  have hψ : ψ ∈ integerLine.compactCochains ℤ 1 := by
    show (Function.support ψ).Finite
    refine (Set.finite_singleton (integerLineEdge 0)).subset ?_
    intro e he
    rw [integerLineEdge_eta e]
    by_contra hne
    apply he
    have : (e : ℤ × PLift (1 ≤ 1)).1 ≠ 0 := fun h0 ↦ hne (by rw [h0]; rfl)
    simp [ψ, this]
  have h2 : ∀ y z : integerLine.compactCochains ℤ 2, y = z := fun _ _ ↦
    Subtype.ext (funext fun e ↦ absurd (e : ℤ × PLift (2 ≤ 1)).2.down (by decide))
  obtain ⟨x, hx⟩ := h (show K.X 1 from (⟨ψ, hψ⟩ : integerLine.compactCochains ℤ 1)) (h2 _ _)
  change (K.d 0 1).hom x = _ at hx
  have hδ := (compactCochainComplex_d_val integerLine ℤ integerLine_isLocallyFinite 0 x).symm.trans
    (congrArg (Subtype.val (p := (· ∈ integerLine.compactCochains ℤ 1))) hx)
  let φ : integerLine.obj (op ⦋0⦌ₛ) → ℤ :=
    Subtype.val (p := (· ∈ integerLine.compactCochains ℤ 0)) x
  have hfin : (Function.support φ).Finite :=
    Subtype.property (p := (· ∈ integerLine.compactCochains ℤ 0)) x
  have hstep : ∀ k : ℤ, φ (integerLineVertex (k + 1)) - φ (integerLineVertex k) =
      if k = 0 then 1 else 0 := by
    intro k
    have := congrFun hδ (integerLineEdge k)
    rw [coboundary_integerLine_apply] at this
    exact this
  have hg := eq_zero_of_finite_support_of_step (fun k ↦ φ (integerLineVertex k))
    (hfin.preimage integerLineVertex_injective.injOn)
    (fun k hk ↦ by have := hstep k; rw [if_neg hk] at this; exact sub_eq_zero.mp this)
  have h1 := hg.1 0
  have h0 := hg.2 0
  have := hstep 0
  simp only [Nat.cast_zero, zero_add, neg_zero, if_true] at h1 h0 this
  rw [h1, h0] at this
  exact absurd this (by decide)

end CategoryTheory.SemiSimplicialObject

namespace Topology.DeltaComplexStructure

variable {X : Type u} [TopologicalSpace X]

/-- For `ψ = 0` the empty set is a transverse curve system on any `2`-dimensional Δ-complex.
Catalogue: ht-con-transverse-curve-system-c-associated-to-a-1-cochain. -/
theorem nonempty_transverseCurveSystem_zero (K : DeltaComplexStructure X)
    (hK : ∀ n, 3 ≤ n → IsEmpty (K.simplex n)) : Nonempty (TransverseCurveSystem K 0) :=
  ⟨{ carrier := ∅
     isEmpty_simplex := hK
     isCocycle := map_zero _
     isClosed_carrier := isClosed_empty
     subset_iUnion_range := Set.empty_subset _
     preimage_eq_empty := fun _ _ ↦ Set.preimage_empty
     exists_arc := fun _ _ _ _ hi _ ↦ absurd hi zero_ne_one
     vertex_notMem := fun _ _ ↦ Set.notMem_empty _
     finite_inter := fun _ ↦ Set.finite_empty.subset fun _ ht ↦ absurd ht (Set.notMem_empty _)
     card_inter := fun α ↦ by
       have : IsEmpty {t // K.charMap 1 α t ∈ (∅ : Set X)} := ⟨fun t ↦ t.2⟩
       simp }⟩

/-- A curve system meets every edge on which `ψ` is nonzero.
Catalogue: ht-con-transverse-curve-system-c-associated-to-a-1-cochain. -/
theorem TransverseCurveSystem.exists_mem_of_ne_zero {K : DeltaComplexStructure X}
    {ψ : K.simplex 1 → ZMod 2} (C : TransverseCurveSystem K ψ) (α : K.simplex 1)
    (hα : ψ α ≠ 0) : ∃ t, K.charMap 1 α t ∈ C.carrier := by
  have hc : Nat.card {t // K.charMap 1 α t ∈ C.carrier} ≠ 0 := by
    rw [C.card_inter α]
    exact (ZMod.val_ne_zero _).2 hα
  obtain ⟨⟨t, ht⟩⟩ := (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero hc)).1
  exact ⟨t, ht⟩

/-- In a `2`-simplex `σ` whose edges `i ≠ j` carry `ψ = 1`, the preimage of a curve system in
`Δ²` is connected: it is one arc.
Catalogue: ht-con-transverse-curve-system-c-associated-to-a-1-cochain. -/
theorem TransverseCurveSystem.isConnected_preimage {K : DeltaComplexStructure X}
    {ψ : K.simplex 1 → ZMod 2} (C : TransverseCurveSystem K ψ) (σ : K.simplex 2) {i j : Fin 3}
    (hij : i ≠ j) (hi : ψ (SemiSimplicialObject.δ K.toSemiSSet (n := 1) i σ) = 1)
    (hj : ψ (SemiSimplicialObject.δ K.toSemiSSet (n := 1) j σ) = 1) :
    _root_.IsConnected (K.charMap 2 σ ⁻¹' C.carrier) := by
  obtain ⟨γ, -, hγ, -⟩ := C.exists_arc σ i j hij hi hj
  exact hγ ▸ isConnected_range γ.continuous

/-- Non-instance (the whisker configuration): a set `W` whose preimage in a `2`-simplex `σ` with
`ψ = 1` on two edges `i ≠ j` is the union of two disjoint nonempty closed pieces `A`, `B` (for
instance two short segments, each entering `σ` from the midpoint of one of these edges and
ending inside `σ`) is not a transverse curve system for `ψ`, although it may cross each edge
`ψ(α)` times and be locally an interval.
Catalogue: ht-con-transverse-curve-system-c-associated-to-a-1-cochain. -/
theorem not_exists_transverseCurveSystem_carrier_eq_of_preimage_eq_union
    {K : DeltaComplexStructure X} {ψ : K.simplex 1 → ZMod 2} (σ : K.simplex 2) {i j : Fin 3}
    (hij : i ≠ j) (hi : ψ (SemiSimplicialObject.δ K.toSemiSSet (n := 1) i σ) = 1)
    (hj : ψ (SemiSimplicialObject.δ K.toSemiSSet (n := 1) j σ) = 1) (W : Set X)
    (A B : Set (stdSimplex ℝ (Fin 3))) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hA' : A.Nonempty) (hB' : B.Nonempty) (hW : K.charMap 2 σ ⁻¹' W = A ∪ B) :
    ¬ ∃ C : TransverseCurveSystem K ψ, C.carrier = W := by
  rintro ⟨C, rfl⟩
  obtain ⟨γ, -, hγ, -⟩ := C.exists_arc σ i j hij hi hj
  have h := (isConnected_range γ.continuous).isPreconnected
  rw [hγ, hW] at h
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 h A B hA hB subset_rfl
      (by rw [hAB.inter_eq, Set.inter_empty]) with h1 | h1
  · obtain ⟨b, hb⟩ := hB'
    exact hAB.ne_of_mem (h1 (Or.inr hb)) hb rfl
  · obtain ⟨a, ha⟩ := hA'
    exact hAB.ne_of_mem ha (h1 (Or.inl ha)) rfl

end Topology.DeltaComplexStructure

namespace Topology.DeltaComplexStructure.Triangle

open Set

/-- The `n`-faces of `Δ²`: strictly monotone maps `Fin (n + 1) → Fin 3`. -/
abbrev Face (n : ℕ) : Type := {g : Fin (n + 1) → Fin 3 // StrictMono g}

theorem map_apply_self {m k : ℕ} {g : Fin m → Fin k} (hg : Function.Injective g)
    (s : stdSimplex ℝ (Fin m)) (i : Fin m) : stdSimplex.map g s (g i) = s i := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [show Finset.univ.filter (fun x ↦ g x = g i) = {i} from
    Finset.ext fun x ↦ by simp [hg.eq_iff]]
  simp

theorem map_apply_of_forall_ne {m k : ℕ} (g : Fin m → Fin k) (s : stdSimplex ℝ (Fin m))
    (y : Fin k) (hy : ∀ i, g i ≠ y) : stdSimplex.map g s y = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [show Finset.univ.filter (fun x ↦ g x = y) = ∅ from
    Finset.ext fun x ↦ by simp [hy x]]
  simp

theorem map_injective {m k : ℕ} {g : Fin m → Fin k} (hg : Function.Injective g) :
    Function.Injective (stdSimplex.map (S := ℝ) g) := fun s t h ↦
  stdSimplex.ext (funext fun i ↦ by
    rw [← map_apply_self hg s i, ← map_apply_self hg t i, h])

/-- If `x = g_* t` with `t` in the open simplex, the positive coordinates of `x` are the image
of `g`. -/
theorem image_eq_of_map {n : ℕ} {g : Fin (n + 1) → Fin 3} (hg : Function.Injective g)
    {t : stdSimplex ℝ (Fin (n + 1))} (ht : ∀ i, 0 < t i) :
    Finset.univ.image g = Finset.univ.filter (fun j ↦ 0 < stdSimplex.map g t j) := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    rw [map_apply_self hg]
    exact ht i
  · intro hj
    by_contra h
    push Not at h
    rw [map_apply_of_forall_ne g t j h] at hj
    exact lt_irrefl _ hj

theorem face_eq_of_image_eq {n m : ℕ} (g : Face n) (h : Face m)
    (he : Finset.univ.image g.1 = Finset.univ.image h.1) :
    (⟨n, g⟩ : Σ n, Face n) = ⟨m, h⟩ := by
  have hn : n + 1 = m + 1 := by
    have := congrArg Finset.card he
    rwa [Finset.card_image_of_injective _ g.2.injective,
      Finset.card_image_of_injective _ h.2.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at this
  obtain rfl : n = m := by omega
  have hr : Set.range g.1 = Set.range h.1 := by
    rw [← Set.image_univ, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      ← Finset.coe_image, he]
  exact congrArg (Sigma.mk n) (Subtype.ext (g.2.range_inj h.2 |>.1 hr))

theorem exists_face_of_mem (x : stdSimplex ℝ (Fin 3)) :
    ∃ p : Σ n, Face n, x ∈ stdSimplex.map p.2.1 '' {t | ∀ i, 0 < t i} := by
  set S := Finset.univ.filter (fun j ↦ 0 < x j) with hS
  have hpos : 0 < S.card := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h0 : ∀ j, x j = 0 := fun j ↦ le_antisymm (not_lt.1 (h (Finset.mem_univ j))) (by simp)
    have := stdSimplex.sum_eq_one x
    simp [h0] at this
  have hc : S.card = S.card - 1 + 1 := by omega
  set g := S.orderEmbOfFin hc
  have hrange : Finset.univ.image g = S := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.range_orderEmbOfFin]
  have hsum : ∑ i, x (g i) = 1 := by
    rw [← Finset.sum_image (f := fun j ↦ x j) (fun a _ b _ h ↦ g.injective h), hrange, hS,
      Finset.sum_filter_of_ne (fun j _ hj ↦ lt_of_le_of_ne (by simp) (Ne.symm hj))]
    exact stdSimplex.sum_eq_one x
  let t : stdSimplex ℝ (Fin (S.card - 1 + 1)) := ⟨fun i ↦ x (g i), fun i ↦ by simp, hsum⟩
  refine ⟨⟨_, g, g.strictMono⟩, t, fun i ↦ ?_, ?_⟩
  · have : g i ∈ S := Finset.orderEmbOfFin_mem S hc i
    exact (Finset.mem_filter.1 this).2
  · refine stdSimplex.ext (funext fun j ↦ ?_)
    by_cases hj : j ∈ S
    · rw [← hrange, Finset.mem_image] at hj
      obtain ⟨i, -, rfl⟩ := hj
      exact map_apply_self g.injective t i
    · rw [map_apply_of_forall_ne _ t j fun i h ↦ hj (h ▸ Finset.orderEmbOfFin_mem S hc i)]
      exact (le_antisymm (not_lt.1 fun h ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        (by simp)).symm

/-- The standard Δ-complex structure on `Δ²`: one `n`-simplex for each strictly monotone
`g : Fin (n + 1) → Fin 3` (three vertices, three edges, one `2`-simplex), with characteristic
map the linear inclusion `g_* = stdSimplex.map g`. -/
@[reducible] noncomputable def triangle :
    Topology.DeltaComplexStructure (stdSimplex ℝ (Fin 3)) where
  simplex := Face
  charMap n g := ⟨stdSimplex.map g.1, stdSimplex.continuous_map _⟩
  injOn_charMap n g := (map_injective g.2.injective).injOn
  existsUnique_mem x := by
    obtain ⟨p, hp⟩ := exists_face_of_mem x
    refine ⟨p, hp, fun q hq ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := hp
    obtain ⟨s, hs, hsx⟩ := hq
    refine face_eq_of_image_eq _ _ ?_
    rw [image_eq_of_map q.2.2.injective hs, image_eq_of_map p.2.2.injective ht]
    simp only [ContinuousMap.coe_mk] at hsx
    rw [hsx]
  face_eq n g i := ⟨⟨g.1 ∘ Fin.succAbove i, g.2.comp (Fin.strictMono_succAbove i)⟩, fun t ↦ by
    simp only [ContinuousMap.coe_mk]
    exact stdSimplex.map_comp_apply _ _ t⟩
  isOpen_iff A := by
    refine ⟨fun h n g ↦ h.preimage (stdSimplex.continuous_map _), fun h ↦ ?_⟩
    have := h 2 ⟨id, strictMono_id⟩
    have hid : stdSimplex.map (S := ℝ) (id : Fin 3 → Fin 3) = id :=
      funext stdSimplex.map_id_apply
    simpa only [ContinuousMap.coe_mk, hid, Set.preimage_id] using this

/-- The faces of a simplex of `triangle` are obtained by composing with `Fin.succAbove`. -/
theorem triangle_δ {n : ℕ} (i : Fin (n + 2)) (σ : triangle.simplex (n + 1)) :
    (SemiSimplicialObject.δ triangle.toSemiSSet i σ : Face n).1 = σ.1 ∘ Fin.succAbove i := by
  have hface : ∀ t, triangle.charMap (n + 1) σ (stdSimplex.map (Fin.succAbove i) t) =
      triangle.charMap n (SemiSimplicialObject.δ triangle.toSemiSSet i σ) t := fun t ↦ by
    dsimp only [SemiSimplicialObject.δ, Topology.DeltaComplexStructure.toSemiSSet]
    exact (Exists.choose_spec (p := fun β : triangle.simplex n ↦ ∀ t, triangle.charMap (n + 1) σ
      (stdSimplex.map (Fin.succAbove i) t) = triangle.charMap n β t) _) t
  funext k
  have := hface (stdSimplex.vertex k)
  simp only [triangle, ContinuousMap.coe_mk, stdSimplex.map_vertex] at this
  exact (stdSimplex.vertex_injective this).symm

/-- The `0`-cochain `φ`: the indicator of the vertex `v₀` of `Δ²`. -/
def phi : triangle.toSemiSSet.obj (op ⦋0⦌ₛ) → ZMod 2 :=
  fun v ↦ if (v : Face 0).1 0 = 0 then 1 else 0

/-- The `1`-cocycle `ψ = δφ`. -/
noncomputable def psi : triangle.simplex 1 → ZMod 2 :=
  (SemiSimplicialObject.coboundary triangle.toSemiSSet (ZMod 2) 0).hom phi

/-- `ψ` is `1` exactly on the edges `[v₀, v₁]`, `[v₀, v₂]` starting at `v₀`. -/
theorem psi_apply (e : triangle.simplex 1) : psi e = if (e : Face 1).1 0 = 0 then 1 else 0 := by
  have h := SemiSimplicialObject.coboundary_zero_apply triangle.toSemiSSet (ZMod 2) phi e
  refine h.trans ?_
  have h1 : (e : Face 1).1 1 ≠ 0 := fun h ↦
    absurd ((e : Face 1).2 (show (0 : Fin 2) < 1 by decide)) (by rw [h]; exact Fin.not_lt_zero _)
  simp only [phi, triangle_δ, Function.comp_apply]
  rw [show (Fin.succAbove (0 : Fin 2) 0 : Fin 2) = 1 from rfl,
    show (Fin.succAbove (1 : Fin 2) 0 : Fin 2) = 0 from rfl, if_neg h1]
  split_ifs <;> decide

/-- The only `2`-simplex of `triangle` is the identity of `Fin 3`. -/
theorem face_two_eq (σ : Face 2) : σ.1 = id := by
  refine (σ.2.range_inj strictMono_id).1 ?_
  rw [Set.range_id, Set.range_eq_univ]
  exact Finite.injective_iff_surjective.1 σ.2.injective

theorem psi_δ_two (σ : triangle.simplex 2) (i : Fin 3) :
    psi (SemiSimplicialObject.δ triangle.toSemiSSet (n := 1) i σ) =
      if i = 0 then 0 else 1 := by
  refine (psi_apply _).trans ?_
  erw [triangle_δ (n := 1) i σ]
  rw [face_two_eq σ]
  fin_cases i <;> rfl

/-- The coordinate at `v₀` of a point of the edge `e`. -/
theorem edge_coord (e : Face 1) (s : stdSimplex ℝ (Fin 2)) :
    stdSimplex.map e.1 s 0 = if e.1 0 = 0 then s 0 else 0 := by
  split_ifs with h
  · conv_lhs => rw [← h]
    exact map_apply_self e.2.injective s 0
  · refine map_apply_of_forall_ne _ s 0 fun i hi ↦ ?_
    fin_cases i
    · exact h hi
    · exact absurd (e.2 (show (0 : Fin 2) < 1 by decide))
        (by simp only [Fin.mk_one] at hi; rw [hi]; exact Fin.not_lt_zero _)

theorem stdSimplex_two_eq {s t : stdSimplex ℝ (Fin 2)} (h : s 0 = t 0) : s = t := by
  have hs := stdSimplex.add_eq_one s
  have ht := stdSimplex.add_eq_one t
  refine stdSimplex.ext (funext fun k ↦ ?_)
  fin_cases k
  · exact h
  · simp only [Fin.mk_one]
    linarith

/-- A point with `x i = 0` lies on the `i`-th face of `Δ²`. -/
theorem mem_range_face (i : Fin 3) (x : stdSimplex ℝ (Fin 3)) (hx : x i = 0) :
    x ∈ Set.range (stdSimplex.map (S := ℝ) (Fin.succAbove i)) := by
  have hsum : ∑ k, x (i.succAbove k) = 1 := by
    have := stdSimplex.sum_eq_one x
    rwa [Fin.sum_univ_succAbove _ i, hx, zero_add] at this
  refine ⟨⟨fun k ↦ x (i.succAbove k), fun k ↦ by simp, hsum⟩, stdSimplex.ext (funext fun y ↦ ?_)⟩
  by_cases hy : y = i
  · subst hy
    rw [map_apply_of_forall_ne _ _ _ (Fin.succAbove_ne y), hx]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hy
    exact map_apply_self (Fin.succAbove_right_injective) _ k

/-- The curve system `C_ψ = {x | x₀ = 1/2}`. -/
def curve : Set (stdSimplex ℝ (Fin 3)) := {x | x 0 = 1 / 2}

/-- The arc `t ↦ (1/2, (1 - t)/2, t/2)` from the midpoint of `[v₀, v₁]` to that of `[v₀, v₂]`. -/
noncomputable def arc : C(unitInterval, stdSimplex ℝ (Fin 3)) where
  toFun t := ⟨![1 / 2, (1 - t) / 2, t / 2], fun k ↦ by
      have := unitInterval.nonneg t
      have := unitInterval.le_one t
      fin_cases k <;> simp <;> linarith,
    by simp [Fin.sum_univ_three]; ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    fin_cases k <;> simp <;> fun_prop

@[simp] theorem arc_apply (t : unitInterval) (k : Fin 3) :
    arc t k = ![1 / 2, (1 - (t : ℝ)) / 2, (t : ℝ) / 2] k := rfl

theorem arc_injective : Function.Injective arc := fun s t h ↦ by
  have := congrArg (fun x : stdSimplex ℝ (Fin 3) ↦ x 2) h
  simp only [arc_apply] at this
  exact Subtype.ext (by simpa using this)

theorem range_arc : Set.range arc = curve := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    simp [curve]
  · intro hx
    have h0 : x 0 = 1 / 2 := hx
    have hs := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_three, h0] at hs
    have h1 := stdSimplex.zero_le x 1
    have h2 := stdSimplex.zero_le x 2
    refine ⟨⟨2 * x 2, by linarith, by linarith⟩, stdSimplex.ext (funext fun k ↦ ?_)⟩
    fin_cases k <;> simp [h0]
    linarith

theorem arc_pos (t : unitInterval) (h0 : 0 < t) (h1 : t < 1) (k : Fin 3) : 0 < arc t k := by
  fin_cases k <;> simp <;> assumption

/-- The inhabitant: the transverse curve system of `ψ = δφ` on the Δ-complex `Δ²`, the segment
`{x₀ = 1/2}` joining the midpoints of the two edges `[v₀, v₁]`, `[v₀, v₂]` where `ψ = 1`. -/
noncomputable def curveSystem : TransverseCurveSystem triangle psi where
  carrier := curve
  isEmpty_simplex n hn := ⟨fun g ↦ by
    have := Fintype.card_le_of_injective _ (g : Face n).2.injective
    simp only [Fintype.card_fin] at this
    omega⟩
  isCocycle := SemiSimplicialObject.coboundary_coboundary_zero _ _ phi
  isClosed_carrier := isClosed_eq ((continuous_apply 0).comp continuous_subtype_val)
    continuous_const
  subset_iUnion_range x _ := Set.mem_iUnion.2
    ⟨(⟨id, strictMono_id⟩ : Face 2), x, stdSimplex.map_id_apply x⟩
  preimage_eq_empty σ h := absurd (h 1) (by rw [psi_δ_two]; decide)
  exists_arc σ i j hij hi hj := by
    rw [psi_δ_two] at hi hj
    have hσ : (triangle.charMap 2 σ : _ → _) = id := by
      funext x
      change stdSimplex.map (σ : Face 2).1 x = x
      rw [face_two_eq]
      exact stdSimplex.map_id_apply x
    have hp : triangle.charMap 2 σ ⁻¹' curve = curve := by rw [hσ, Set.preimage_id]
    rw [hp]
    fin_cases i <;> fin_cases j <;> simp at hi hj hij
    · refine ⟨arc.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
        arc_injective.comp unitInterval.symm_involutive.injective, ?_, ?_, ?_, ?_⟩
      · rw [← range_arc]
        ext x
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨_, rfl⟩
        · rintro ⟨t, rfl⟩
          exact ⟨unitInterval.symm t, by simp⟩
      · exact mem_range_face 1 _ (by simp)
      · exact mem_range_face 2 _ (by simp)
      · intro t h0 h1
        refine arc_pos _ ?_ ?_
        · have : (t : ℝ) < 1 := h1
          change (0 : ℝ) < 1 - t
          linarith
        · have : (0 : ℝ) < t := h0
          change 1 - (t : ℝ) < 1
          linarith
    · refine ⟨arc, arc_injective, range_arc, ?_, ?_, fun t h0 h1 ↦ arc_pos t h0 h1⟩
      · exact mem_range_face 2 _ (by simp)
      · exact mem_range_face 1 _ (by simp)
  vertex_notMem v t h := by
    change stdSimplex.map (v : Face 0).1 t 0 = 1 / 2 at h
    by_cases hv : (v : Face 0).1 0 = 0
    · conv_lhs at h => rw [← hv]
      rw [map_apply_self (v : Face 0).2.injective,
        stdSimplex.eq_one_of_unique (X := Fin 1)] at h
      norm_num at h
    · rw [map_apply_of_forall_ne _ _ _ fun i ↦ by rwa [Subsingleton.elim (α := Fin 1) i 0]] at h
      norm_num at h
  finite_inter α := by
    refine Set.Subsingleton.finite fun s hs t ht ↦ ?_
    change stdSimplex.map (α : Face 1).1 s 0 = 1 / 2 at hs
    change stdSimplex.map (α : Face 1).1 t 0 = 1 / 2 at ht
    rw [edge_coord] at hs ht
    split_ifs at hs ht
    · exact stdSimplex_two_eq (hs.trans ht.symm)
    · norm_num at hs
  card_inter α := by
    rw [psi_apply]
    have hc : ∀ s : stdSimplex ℝ (Fin 2), triangle.charMap 1 α s ∈ curve ↔
        (if (α : Face 1).1 0 = 0 then s 0 else 0) = 1 / 2 := fun s ↦ by
      rw [← edge_coord]
      rfl
    split_ifs with h
    · refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟨![1 / 2, 1 / 2], fun k ↦ by
        fin_cases k <;> norm_num, by simp; norm_num⟩, (hc _).2 (by rw [if_pos h]; rfl)⟩,
        fun s ↦ Subtype.ext (stdSimplex_two_eq ?_)⟩
      have := (hc s).1 s.2
      rw [if_pos h] at this
      exact this
    · have : IsEmpty {t // triangle.charMap 1 α t ∈ curve} := ⟨fun s ↦ by
        have := (hc s).1 s.2
        rw [if_neg h] at this
        norm_num at this⟩
      simp

/-- `TransverseCurveSystem` is inhabited by a nonzero cocycle: `ψ = δφ ≠ 0` on `Δ²`.
Catalogue: ht-con-transverse-curve-system-c-associated-to-a-1-cochain. -/
theorem nonempty_transverseCurveSystem_triangle : Nonempty (TransverseCurveSystem triangle psi) :=
  ⟨curveSystem⟩

noncomputable example : TransverseCurveSystem triangle psi := curveSystem

/-- The cocycle `ψ` of the inhabitant is not zero: it is `1` on the edge `[v₀, v₁]`.
Catalogue: ht-con-transverse-curve-system-c-associated-to-a-1-cochain. -/
theorem psi_ne_zero : psi ≠ 0 := fun h ↦ by
  have := congrFun h ⟨![0, 1], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  rw [psi_apply] at this
  exact absurd this (by decide)

end Topology.DeltaComplexStructure.Triangle
