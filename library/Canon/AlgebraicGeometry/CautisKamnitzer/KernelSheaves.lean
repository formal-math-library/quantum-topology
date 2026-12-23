/-
The sheaves from which the kernels of Cautis and Kamnitzer are built.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Charts
import Canon.AlgebraicGeometry.CautisKamnitzer.Loci
import Canon.AlgebraicGeometry.EquivariantSheaf.Subquotient
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Basic

/-!
# Equivariant sheaves on products of two varieties `Y_n`

On a product of intersections of charts the functions vanishing at all pairs of related chains
cut out a correspondence.  The line bundle `E` is the subquotient of the free sheaf on the
coordinates given by two neighbouring members of the universal chain, with the weights of the
basis vectors, and its dual that given by their annihilators.

## Main definitions

* `CautisKamnitzer.locusIdeal`: the ideal of the pairs of related chains.
* `CautisKamnitzer.lineBundleSheaf`, `CautisKamnitzer.dualLineBundleSheaf`: `E` and its dual.
* `CautisKamnitzer.capSheaf`, `CautisKamnitzer.cupSheaf`: `O_X ⊗ E'_i` and `O_X ⊗ E_{i+1}^∨`.
* `CautisKamnitzer.crossingSheaf`, `CautisKamnitzer.twistedCrossingSheaf`: `O_Z` and
  `O_Z ⊗ E_{i+1}^∨ ⊗ E'_i`.
* `CautisKamnitzer.diagonalSheaf`: `O_Δ`.
-/

noncomputable section

open LaurentPolynomial AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N a b n : ℕ}

/-- The ideal of the functions that vanish at every pair of related chains, on the product of an
intersection of charts of each factor. -/
def locusIdeal (ha : a ≤ N) (hb : b ≤ N) (Rel : ChainRelation N a N b)
    (U : ChartSet a × ChartSet b) :
    Ideal (chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2) where
  carrier := {x | ∀ (A : Type) [CommRing A] [Algebra ℂ A]
    (φ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] A),
      Rel A ((chartChain ha U.1).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        ((chartChain hb U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom) →
        φ x = 0}
  add_mem' hx hy A _ _ φ h := by rw [map_add, hx A φ h, hy A φ h, add_zero]
  zero_mem' A _ _ φ _ := map_zero φ
  smul_mem' c x hx A _ _ φ h := by rw [smul_eq_mul, map_mul, hx A φ h, mul_zero]

/-- Restriction keeps these ideals. -/
theorem res_mem_locusIdeal (ha : a ≤ N) (hb : b ≤ N) (Rel : ChainRelation N a N b)
    {U V : ChartSet a × ChartSet b} (h : U ≤ V) (x) (hx : x ∈ locusIdeal ha hb Rel U) :
    Algebra.TensorProduct.map (chartRes ha h.1) (chartRes hb h.2) x ∈
      locusIdeal ha hb Rel V := fun A _ _ φ hφ => by
  refine hx A (φ.comp (Algebra.TensorProduct.map (chartRes ha h.1) (chartRes hb h.2))) ?_
  rw [AlgHom.comp_assoc, AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
  have h₁ := map_comp_chartRes ha h.1 (φ.comp Algebra.TensorProduct.includeLeft)
  have h₂ := map_comp_chartRes hb h.2 (φ.comp Algebra.TensorProduct.includeRight)
  exact h₁.symm ▸ h₂.symm ▸ hφ

/-- The vectors orthogonal to a submodule. -/
def annihilatorVectors {R : Type} [CommRing R] (S : Submodule R (Fin 2 × Fin N → R)) :
    Submodule R (Fin 2 × Fin N → R) where
  carrier := {c | ∀ v ∈ S, ∑ p, c p * v p = 0}
  add_mem' {x y} hx hy v hv := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx v hv, hy v hv, add_zero]
  zero_mem' v _ := by simp
  smul_mem' r x hx v hv := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx v hv, mul_zero]

/-- A map of rings carries orthogonal vectors to vectors orthogonal to the base change. -/
theorem comp_mem_annihilatorVectors {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {S : Submodule R (Fin 2 × Fin N → R)} {c : Fin 2 × Fin N → R}
    (hc : c ∈ annihilatorVectors S) : f ∘ c ∈ annihilatorVectors (Submodule.coordMap f S) :=
    fun v hv => by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    simp only [Function.comp_apply, ← map_mul, ← map_sum, hc u hu, map_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul r x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, hx, mul_zero]

variable (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- Restriction carries the members of one universal chain into those of the other. -/
theorem comp_mem_member_chartChain {U V : ChartSet n} (h : U ≤ V) (k : ℕ)
    {v : Fin 2 × Fin N → chartOverlap hn U} (hv : v ∈ (chartChain hn U).member k) :
    chartRes hn h ∘ v ∈ (chartChain hn V).member k := by
  rw [← map_chartRes hn h, member_map]
  exact Submodule.comp_mem_coordMap (f := (chartRes hn h).toRingHom) hv

/-- Restriction carries forms vanishing on a member of one universal chain to such forms. -/
theorem comp_mem_annihilatorVectors_member {U V : ChartSet n} (h : U ≤ V) (k : ℕ)
    {c : Fin 2 × Fin N → chartOverlap hn U}
    (hc : c ∈ annihilatorVectors ((chartChain hn U).member k)) :
    chartRes hn h ∘ c ∈ annihilatorVectors ((chartChain hn V).member k) := by
  rw [← map_chartRes hn h, member_map]
  exact comp_mem_annihilatorVectors (chartRes hn h).toRingHom hc

/-- The data of the line bundle `E`: two neighbouring members of the universal chains. -/
def lineData (i : Fin n) : (chartDiagram hn d w).Subquotient (Fin 2 × Fin N) :=
  (torusWeight d w, ⟨(fun U => (chartChain hn U).member (i + 1),
    fun U => (chartChain hn U).member i), fun h _ =>
      ⟨fun hv => comp_mem_member_chartChain hn h _ hv,
        fun hv => comp_mem_member_chartChain hn h _ hv⟩⟩)

/-- The data of the dual line bundle: the annihilators of the two members. -/
def dualLineData (i : Fin n) : (chartDiagram hn d w).Subquotient (Fin 2 × Fin N) :=
  (fun p => -torusWeight d w p, ⟨(fun U => annihilatorVectors ((chartChain hn U).member i),
    fun U => annihilatorVectors ((chartChain hn U).member (i + 1))), fun h _ =>
      ⟨fun hc => comp_mem_annihilatorVectors_member hn h _ hc,
        fun hc => comp_mem_annihilatorVectors_member hn h _ hc⟩⟩)

/-- **The line bundle `E` as an equivariant sheaf**: on an intersection of charts its sections of
weight `k` are the vectors of weight `k` in the member `i + 1` of the universal chain modulo those
in the member `i`.  A vector has weight `k` when the coordinate of each basis vector of weight `m`
has weight `k - m`.

See more: cautis-kamnitzer-knot-homology-derived p.5
Convention: i is counted from zero, so this is the source's E_{i+1}; the equivariant structure comes from the action on the ambient space, with no twist; t acts on sections by (t s)(x) = t s(t⁻¹x). -/
def lineBundleSheaf (i : Fin n) : (chartDiagram hn d w).Modules :=
  (lineData hn d w i).toModule

/-- **The dual of the line bundle `E`**: the linear forms on the ambient space vanishing on the
member `i` modulo those vanishing on the member `i + 1`, with the opposite weights.

See more: cautis-kamnitzer-knot-homology-derived p.16
Convention: i is counted from zero, so this is the source's E_{i+1}^∨; the members being direct summands, this subquotient of the dual of the free sheaf is the dual bundle. -/
def dualLineBundleSheaf (i : Fin n) : (chartDiagram hn d w).Modules :=
  (dualLineData hn d w i).toModule

variable (ha : a ≤ N) (hb : b ≤ N)

/-- The restriction of data on the product to the pairs of related chains. -/
def restrictToLocus {ι : Type} (Rel : ChainRelation N a N b)
    (S : ((chartDiagram ha d w).prod (chartDiagram hb d w)).Subquotient ι) :
    ((chartDiagram ha d w).prod (chartDiagram hb d w)).Subquotient ι :=
  S.restrictTo (locusIdeal ha hb Rel) fun h x hx => res_mem_locusIdeal ha hb Rel h x hx

/-- **The sheaf `O_X ⊗ E'_i` of a cap** on `Y_n × Y_{n+2}`: the line bundle of the second factor
on the pairs of chains related by the cap at `i`.

(`i` is counted from zero, so `E'` is the source's `E'_{i+1}`.) -/
def capSheaf (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    ((chartDiagram hn d w).prod (chartDiagram hn₂ d w)).Modules :=
  (restrictToLocus d w hn hn₂ (fun _ _ M L => InCapCorrespondence i M L)
    ((lineData hn₂ d w i.castSucc).pullbackSpan (GradedRingDiagram.Map.snd _ _))).toModule

/-- **The sheaf `O_X ⊗ E_{i+1}^∨` of a cup** on `Y_{n+2} × Y_n`: the dual line bundle of the first
factor on the pairs of chains related by the cap at `i`.

(`i` is counted from zero, so `E^∨` is the source's `E_{i+2}^∨`.) -/
def cupSheaf (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    ((chartDiagram hn₂ d w).prod (chartDiagram hn d w)).Modules :=
  (restrictToLocus d w hn₂ hn (fun _ _ L M => InCapCorrespondence i M L)
    ((dualLineData hn₂ d w i.succ).pullbackSpan (GradedRingDiagram.Map.fst _ _))).toModule

/-- **The sheaf `O_Z` of a crossing** on `Y_{n+2} × Y_{n+2}`.

(`i` is counted from zero.) -/
def crossingSheaf (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    ((chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w)).Modules :=
  (restrictToLocus d w hn₂ hn₂ (fun _ _ L L' => InCrossingLocus i L L')
    (Subquotient.unit _)).toModule

/-- **The sheaf `O_Z ⊗ E_{i+1}^∨ ⊗ E'_i` of a crossing**: the dual bundle of the first factor
tensored with the bundle of the second one, on the subscheme of the crossing.

(`i` is counted from zero, so the indices are the source's `i + 2` and `i + 1`.) -/
def twistedCrossingSheaf (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    ((chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w)).Modules :=
  (restrictToLocus d w hn₂ hn₂ (fun _ _ L L' => InCrossingLocus i L L')
    (((dualLineData hn₂ d w i.succ).pullbackSpan (GradedRingDiagram.Map.fst _ _)).tensorSpan
      ((lineData hn₂ d w i.castSucc).pullbackSpan (GradedRingDiagram.Map.snd _ _)))).toModule

/-- **The structure sheaf of the diagonal** of `Y_n × Y_n`, the kernel of the identity.

See more: cautis-kamnitzer-knot-homology-derived p.20
Convention: the diagonal is the subscheme of the pairs of equal chains, in all algebras. -/
def diagonalSheaf : ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules :=
  (restrictToLocus d w hn hn (fun _ _ M M' => M = M') (Subquotient.unit _)).toModule

end CautisKamnitzer

end
