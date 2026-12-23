import Canon.AlgebraicTopology.DeltaComplex.Homology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

universe u v

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.SemiSimplicialObject

variable (X : SemiSimplicialObject (Type u))

/-- The `n`-th simplicial homology `H^Δ_n(X; R) = Ker ∂ₙ / Im ∂ₙ₊₁` of the combinatorial data `X`
of a Δ-complex: the homology of the simplicial chain complex `(Δₙ(X; R), ∂ₙ)`. Hatcher's is
`R = ℤ`. It differs from the homology of an abstract simplicial complex, whose simplices are
vertex sets.
Original citation: Hatcher, Algebraic Topology, p. 106.
See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 2.5
(i); Lurie, Kerodon, Definition 2.5.5.2.
Catalogue: ht-def-simplicial-homology-2. -/
noncomputable def simplicialHomology (R : Type v) [Ring R] (n : ℕ) : ModuleCat.{max u v} R :=
  (chainComplex R X).homology n

variable (G : Type v) [AddCommGroup G]

/-- The simplicial coboundary `δ : Δⁿ(X; G) → Δⁿ⁺¹(X; G)` on `G`-valued functions on simplices,
`δφ([v₀, …, vₙ₊₁]) = ∑ⱼ (-1)ʲ φ([v₀, …, v̂ⱼ, …, vₙ₊₁])`, the face opposite `vⱼ` of `β` being
`X.δ j β`. It is `φ ↦ φ ∘ ∂`, the dual of the simplicial boundary.
See more: Møller, From singular chains to Alexander duality, 4.38 (The cochain complex of a Δ-set);
Gathmann, Algebraic Topology of Smooth Manifolds (class notes, 2026).
Catalogue: ht-def-coboundary-map. -/
noncomputable def coboundary (n : ℕ) :
    ModuleCat.of ℤ (X.obj (op ⦋n⦌ₛ) → G) ⟶ ModuleCat.of ℤ (X.obj (op ⦋n + 1⦌ₛ) → G) :=
  ModuleCat.ofHom
    (∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • LinearMap.funLeft ℤ G (X.δ j : _ → _))

/-- The simplicial cochain complex `(Δⁿ(X; G), δ)`: in degree `n` the group of all functions from
the `n`-simplices of `X` to `G`, with the simplicial coboundary. `δδ = 0` because `δ` is dual to
`∂` and `∂∂ = 0`.
See more: Møller, From singular chains to Alexander duality, 4.38 (The cochain complex of a Δ-set);
Gathmann, Algebraic Topology of Smooth Manifolds (class notes, 2026).
Catalogue: ht-def-coboundary-map. -/
noncomputable def cochainComplex : CochainComplex (ModuleCat.{max u v} ℤ) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of ℤ (X.obj (op ⦋n⦌ₛ) → G)) (coboundary X G) fun n ↦ by
    obtain ⟨b, hb⟩ : ∃ b : ∀ m, (X.obj (op ⦋m + 1⦌ₛ) →₀ ℤ) →ₗ[ℤ] X.obj (op ⦋m⦌ₛ) →₀ ℤ,
        ∀ m x, b m x = (boundaryMap ℤ X m).hom x := ⟨fun m ↦ (boundaryMap ℤ X m).hom, fun _ _ ↦ rfl⟩
    have hs : ∀ m (β : X.obj (op ⦋m + 1⦌ₛ)), b m (Finsupp.single β 1) =
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (X.δ i β) (1 : ℤ) := by
      refine fun m β ↦ (hb m _).trans ?_
      simp only [boundaryMap, chainComplex, alternatingFaceMapComplex, ChainComplex.of_d,
        ModuleCat.hom_sum, ModuleCat.hom_zsmul]
      erw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
        (Finsupp.mapDomain_single (f := ConcreteCategory.hom (X.δ i)) (a := β) (b := (1 : ℤ)))
    have hbb : ∀ m x, b m (b (m + 1) x) = 0 := fun m x ↦
      (hb m _).trans ((congrArg (boundaryMap ℤ X m).hom (hb (m + 1) x)).trans
        (LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom ((chainComplex ℤ X).d_comp_d (m + 1 + 1) (m + 1) m)) x))
    have key : ∀ m (φ : X.obj (op ⦋m⦌ₛ) → G) (β : X.obj (op ⦋m + 1⦌ₛ)),
        (coboundary X G m).hom φ β = Finsupp.linearCombination ℤ φ (b m (Finsupp.single β 1)) := by
      intro m φ β
      rw [hs]
      simp only [coboundary, Int.reduceNeg, ConcreteCategory.hom_ofHom, LinearMap.coe_sum,
        LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.funLeft_apply,
        Finsupp.smul_single, Int.zsmul_eq_mul, mul_one, map_sum, Finsupp.linearCombination_single]
    have dual : ∀ m (φ : X.obj (op ⦋m⦌ₛ) → G),
        Finsupp.linearCombination ℤ ((coboundary X G m).hom φ) =
          Finsupp.linearCombination ℤ φ ∘ₗ b m := by
      refine fun m φ ↦ Finsupp.lhom_ext fun β c ↦ ?_
      rw [LinearMap.comp_apply, ← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        map_smul, map_smul, Finsupp.linearCombination_single, one_smul, key]
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ funext fun γ ↦ ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, key, dual, LinearMap.comp_apply, hbb, map_zero]
    rfl

/-- The group `Δⁿ(X; G)` of `G`-valued simplicial `n`-cochains, that is, functions from the
`n`-simplices of `X` to `G`. This is the degree-`n` object of the simplicial cochain complex.
Since `Δₙ(X)` is free on the `n`-simplices, it is `Hom(Δₙ(X), G)`.

See more: Møller, From singular chains to Alexander duality, 4.38 (The cochain complex of a Δ-set);
Gathmann, Algebraic Topology of Smooth Manifolds (class notes, 2026).
Catalogue: ht-def-simplicial-cochain-group. -/
noncomputable abbrev cochainGroup (n : ℕ) : ModuleCat.{max u v} ℤ :=
  (cochainComplex X G).X n

/-- A semi-simplicial set is *locally finite* (its realization is a locally compact Δ-complex:
every point has a neighbourhood meeting only finitely many simplices) if every `n`-simplex `α`
is a face `f*β` of only finitely many simplices `β` of all dimensions.
Original citation: Hatcher, Algebraic Topology, §3.3.
See more: Gallier, Notes on Convex Sets, arXiv:0805.0292.
Catalogue: ht-def-cohomology-with-compact-supports-2. -/
def IsLocallyFinite : Prop :=
  ∀ (n : ℕ) (α : X.obj (op ⦋n⦌ₛ)),
    (Set.ofPred fun p : Σ m : ℕ, X.obj (op ⦋m⦌ₛ) ↦ ∃ f : ⦋n⦌ₛ ⟶ ⦋p.1⦌ₛ, X.map f.op p.2 = α).Finite

/-- The compactly supported simplicial cochains `Δⁿ_c(X; G) ⊆ Δⁿ(X; G)`: the cochains taking
nonzero values on only finitely many `n`-simplices.
Original citation: Hatcher, Algebraic Topology, §3.3.
See more: Manning and Wang, Cohomology and the Bowditch boundary, arXiv:1806.07074, Appendix A,
Definition A.1; Druţu and Kapovich, Geometric Group Theory.
Catalogue: ht-def-cohomology-with-compact-supports-2. -/
def compactCochains (n : ℕ) : Submodule ℤ (X.obj (op ⦋n⦌ₛ) → G) where
  carrier := {φ | (Function.support φ).Finite}
  add_mem' ha hb := (Set.Finite.union ha hb).subset (Function.support_add _ _)
  zero_mem' := by simp only [Set.mem_ofPred_eq, Function.support_zero, Set.finite_empty]
  smul_mem' c φ h := Set.Finite.subset h (Function.support_const_smul_subset c φ)

/-- The subcomplex `(Δⁿ_c(X; G), δ)` of compactly supported cochains of a locally finite `X`.
It is closed under `δ`: `δφ` can be nonzero only on `(n + 1)`-simplices that have a face where
`φ` is nonzero, and local finiteness leaves only finitely many of these.

Original citation: Hatcher, Algebraic Topology, §3.3.
See more: Manning and Wang, Cohomology and the Bowditch boundary, arXiv:1806.07074, Appendix A,
Definition A.1; Druţu and Kapovich, Geometric Group Theory.
Catalogue: ht-def-cohomology-with-compact-supports-2. -/
noncomputable def compactCochainComplex (hX : IsLocallyFinite X) :
    CochainComplex (ModuleCat.{max u v} ℤ) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of ℤ (compactCochains X G n))
    (fun n ↦ ModuleCat.ofHom <| (coboundary X G n).hom.restrict fun φ hφ ↦ by
      show (Function.support ((coboundary X G n).hom φ)).Finite
      refine (Set.Finite.biUnion (t := fun α ↦ Sigma.mk (n + 1) ⁻¹'
          Set.ofPred fun p : Σ m : ℕ, X.obj (op ⦋m⦌ₛ) ↦ ∃ f : ⦋n⦌ₛ ⟶ ⦋p.1⦌ₛ, X.map f.op p.2 = α) hφ
        fun α _ ↦ (hX n α).preimage sigma_mk_injective.injOn).subset fun β hβ ↦ ?_
      have hβ' : ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • φ (X.δ j β) ≠ 0 := by
        simpa only [Int.reduceNeg, ne_eq, coboundary, ConcreteCategory.hom_ofHom,
          LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
          LinearMap.funLeft_apply] using Function.mem_support.1 hβ
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ'
      exact Set.mem_biUnion (x := X.δ j β)
        (Function.mem_support.2 fun h ↦ hj (by rw [h, smul_zero])) ⟨_, rfl⟩)
    fun n ↦ by
      have h := (cochainComplex X G).d_comp_d n (n + 1) (n + 1 + 1)
      simp only [cochainComplex, CochainComplex.of_d] at h
      refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ Subtype.ext ?_)
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) φ.1

/-- Simplicial cohomology with compact supports `H^n_c(X; G)` of a locally finite Δ-complex: the
cohomology of the complex of compactly supported simplicial cochains.
Original citation: Hatcher, Algebraic Topology, §3.3.
See more: Manning and Wang, Cohomology and the Bowditch boundary, arXiv:1806.07074, Appendix A,
Definition A.1; Druţu and Kapovich, Geometric Group Theory.
Catalogue: ht-def-cohomology-with-compact-supports-2. -/
noncomputable def compactCohomology (hX : IsLocallyFinite X) (n : ℕ) : ModuleCat.{max u v} ℤ :=
  (compactCochainComplex X G hX).homology n

end CategoryTheory.SemiSimplicialObject

namespace Topology.DeltaComplexStructure

variable {X : Type u} [TopologicalSpace X]

/-- The simplicial homology `H^Δ_n(X; R)` of a Δ-complex structure `K` on a space `X`.
Original citation: Hatcher, Algebraic Topology, p. 106.
See more: Ranicki and Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 2.5
(i); Frigerio and Moraschini, Gromov's theory of multicomplexes, arXiv:1808.07307.
Catalogue: ht-def-simplicial-homology-2. -/
noncomputable abbrev simplicialHomology (K : DeltaComplexStructure X) (R : Type v) [Ring R]
    (n : ℕ) : ModuleCat.{max u v} R :=
  SemiSimplicialObject.simplicialHomology K.toSemiSSet R n

/-- A transverse curve system `C_ψ` for a `ℤ/2`-cochain `ψ` with `δψ = 0` on a `2`-dimensional
Δ-complex `X` (classically a surface), built as usual from one arc in each `2`-simplex:
a closed subset `C ⊆ X` lying in the union of the `2`-simplices, missing every vertex and meeting
each edge `α` in exactly `ψ(α) ∈ {0, 1}` points, whose preimage under the characteristic map
`σ : Δ² → X` of each `2`-simplex is empty when `ψ` vanishes on the edges of `σ`, and otherwise
is one embedded arc joining the crossing points on the two edges of `σ` with `ψ = 1`, its
interior in the open simplex. So the curves cross the `1`-skeleton transversely and end only on
edges. Hatcher's refinement for `ℤ` coefficients (oriented arcs) is not encoded.
See more: Friedl, Algebraic topology I-VI, Chapter 67 (Simplicial cohomology).
Catalogue: ht-con-transverse-curve-system-c-associated-to-a-1-cochain. -/
structure TransverseCurveSystem (K : DeltaComplexStructure X) (ψ : K.simplex 1 → ZMod 2) where
  /-- The union `C_ψ ⊆ X` of the curves. -/
  carrier : Set X
  /-- `X` is `2`-dimensional: `K` has no simplices of dimension `3` or more. -/
  isEmpty_simplex : ∀ n, 3 ≤ n → IsEmpty (K.simplex n)
  /-- `ψ` is a cocycle, `δψ = 0`. -/
  isCocycle : (SemiSimplicialObject.coboundary K.toSemiSSet (ZMod 2) 1).hom ψ = 0
  /-- `C_ψ` is closed in `X`. -/
  isClosed_carrier : IsClosed carrier
  /-- `C_ψ` lies in the union of the closed `2`-simplices. -/
  subset_iUnion_range : carrier ⊆ ⋃ σ : K.simplex 2, Set.range (K.charMap 2 σ)
  /-- A `2`-simplex on whose three edges `ψ` vanishes does not meet `C_ψ`. -/
  preimage_eq_empty : ∀ σ : K.simplex 2,
    (∀ i : Fin 3, ψ (SemiSimplicialObject.δ K.toSemiSSet (n := 1) i σ) = 0) →
      K.charMap 2 σ ⁻¹' carrier = ∅
  /-- If `ψ = 1` on the edges `i ≠ j` of the `2`-simplex `σ`, the preimage of `C_ψ` in `Δ²` is
  one embedded arc from the `i`-th face to the `j`-th face, its interior in the open simplex. -/
  exists_arc : ∀ (σ : K.simplex 2) (i j : Fin 3), i ≠ j →
    ψ (SemiSimplicialObject.δ K.toSemiSSet (n := 1) i σ) = 1 →
    ψ (SemiSimplicialObject.δ K.toSemiSSet (n := 1) j σ) = 1 →
    ∃ γ : C(unitInterval, stdSimplex ℝ (Fin 3)), Function.Injective γ ∧
      Set.range γ = K.charMap 2 σ ⁻¹' carrier ∧
      γ 0 ∈ Set.range (stdSimplex.map (S := ℝ) (Fin.succAbove i)) ∧
      γ 1 ∈ Set.range (stdSimplex.map (S := ℝ) (Fin.succAbove j)) ∧
      ∀ t : unitInterval, 0 < t → t < 1 → ∀ k, 0 < γ t k
  /-- `C_ψ` contains no vertex. -/
  vertex_notMem : ∀ (v : K.simplex 0) t, K.charMap 0 v t ∉ carrier
  /-- `C_ψ` meets each edge in finitely many points. -/
  finite_inter : ∀ α : K.simplex 1, {t | K.charMap 1 α t ∈ carrier}.Finite
  /-- `C_ψ` meets the edge `α` in exactly `ψ(α) ∈ {0, 1}` points. -/
  card_inter : ∀ α : K.simplex 1, Nat.card {t // K.charMap 1 α t ∈ carrier} = (ψ α).val

end Topology.DeltaComplexStructure
