/-
The twisted chain complex of a triangulation as the chains of the universal covering tensored with
a representation.
-/
import Canon.Lemmas.Torsion.MatrixComplex
import Canon.Triangulation.Torsion

/-!
# Chains of the universal covering

Friedl and Vidussi form the complex `C_*(Ñ) ⊗_{ℤ[π₁(N)]} V` for a representation `α` of `π₁(N)` on a
vector space `V`: the group acts on the universal covering `Ñ` from the left by deck
transformations, and the chains are a right module by `σ · g = g⁻¹ σ`.  The library defines the
complex by its matrices in the bases of lifted cells.

Here the simplices of the universal covering of a triangulated space `X` are written out, with their
faces and the deck transformations.  A point of the universal covering is a homotopy class of paths
from the base point, and a simplex of it is given by a simplex of `X` and a point over the least
vertex of this simplex.

* `Checks.UniversalCoveringChains.exists_equiv`: the tensor product over the group ring, with the
  boundary of the universal covering, is isomorphic to the complex of the library, and the lifted
  simplices with the canonical basis of `V` go to the basis of the library.
-/

open MulOpposite TriangulationB

noncomputable section

namespace Checks.UniversalCoveringChains

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (x₀ : X)

/-- The `n`-simplices of the universal covering: an `n`-simplex of the triangulated space with a
point of the universal covering over its least vertex. -/
abbrev Lift (n : ℕ) : Type _ :=
  Σ s : T.Simplex n, Path.Homotopic.Quotient x₀ (T.vertex (s.vertex 0))

variable {T x₀}

/-- The least vertices of a simplex and of a face of it span an edge or a vertex. -/
theorem pair_mem {n : ℕ} (s : T.Simplex (n + 1)) (m : Fin (n + 2)) :
    {s.vertex 0, (s.face m).vertex 0} ∈ T.complex.faces :=
  T.pair_mem_faces s.2.1 (s.vertex_mem 0) (Finset.mem_of_mem_erase ((s.face m).vertex_mem 0))

/-- The face of a simplex of the universal covering opposite its vertex number `m`: its point over
the least vertex is reached along the edge from the least vertex of the simplex. -/
def face {n : ℕ} (σ : Lift T x₀ (n + 1)) (m : Fin (n + 2)) : Lift T x₀ n :=
  ⟨σ.1.face m, σ.2.trans (Path.Homotopic.Quotient.mk (T.edgePath (pair_mem σ.1 m)))⟩

/-- The deck transformation of a loop `g`: it runs `g` before the path to the given point. -/
def deck {n : ℕ} (g : FundamentalGroup X x₀) (σ : Lift T x₀ n) : Lift T x₀ n :=
  ⟨σ.1, (FundamentalGroup.toPath g).trans σ.2⟩

variable {F : Type*} [Field F] {k : ℕ}

variable (T x₀ F k) in
/-- The boundary of the chains of the universal covering with coefficients in `F ^ k`. -/
def boundary (n : ℕ) : (Lift T x₀ (n + 1) →₀ Fin k → F) →ₗ[F] (Lift T x₀ n →₀ Fin k → F) :=
  Finsupp.lsum F fun σ => ∑ m : Fin (n + 2), (-1 : F) ^ (m : ℕ) • Finsupp.lsingle (face σ m)

/-- The relations `σ · g ⊗ u = σ ⊗ α (g) u` of the tensor product over the group ring, for a
representation `α` of the group of the loops, multiplied in the order in which they are run. -/
def relations (α : (FundamentalGroup X x₀)ᵐᵒᵖ →* Matrix.GeneralLinearGroup (Fin k) F) (n : ℕ) :
    Submodule F (Lift T x₀ n →₀ Fin k → F) :=
  Submodule.span F {x | ∃ (g : FundamentalGroup X x₀) (σ : Lift T x₀ n) (u : Fin k → F),
    x = Finsupp.single (deck g⁻¹ σ) u -
      Finsupp.single σ ((α (op g) : Matrix (Fin k) (Fin k) F).mulVec u)}

/-- The representation of Mathlib's fundamental group, in which `p * q` runs `q` first, that
belongs to a representation of the group of the loops in the order in which they are run. -/
def rep (α : (FundamentalGroup X x₀)ᵐᵒᵖ →* Matrix.GeneralLinearGroup (Fin k) F) :
    FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F :=
  α.comp (MulEquiv.inv' (FundamentalGroup X x₀)).toMonoidHom

/-- The chain `s ⊗ u` of the complex of the library. -/
def tensor {n : ℕ} (s : T.Simplex n) : (Fin k → F) →ₗ[F] (T.Simplex n × Fin k → F) where
  toFun u p := open Classical in if p.1 = s then u p.2 else 0
  map_add' u v := by
    ext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    ext p
    simp

/-- The boundary of a chain `s ⊗ u` in the complex of the library, face by face. -/
theorem mulVec_twistedBoundary_tensor
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (q : T.Simplex (n + 1)) (u : Fin k → F) :
    (T.twistedBoundary ρ γ n).mulVec (tensor q u) = ∑ m : Fin (n + 2), (-1 : F) ^ (m : ℕ) •
      tensor (q.face m) ((ρ (T.edgeLoop γ (q.vertex 0) ((q.face m).vertex 0)) :
        Matrix (Fin k) (Fin k) F).mulVec u) := by
  classical
  have hq : q.1 = Finset.univ.map q.vertex.toEmbedding :=
    (Finset.map_orderEmbOfFin_univ q.1 q.2.2).symm
  have hface : ∀ (p : T.Simplex n) (m : Fin (n + 2)),
      q.1.erase (q.vertex m) = p.1 ↔ p = q.face m := fun p m =>
    ⟨fun h => Subtype.ext h.symm, fun h => h ▸ rfl⟩
  funext ⟨p, i⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single q, Finset.sum_apply]
  · have h1 : ∀ j, T.twistedBoundary ρ γ n (p, i) (q, j) = ∑ m : Fin (n + 2), if p = q.face m then
        (-1) ^ (m : ℕ) * (ρ (T.edgeLoop γ (q.vertex 0) (p.vertex 0)) : Matrix (Fin k) (Fin k) F) i j
          else 0 := by
      intro j
      refine (Finset.sum_congr hq fun _ _ => rfl).trans ((Finset.sum_map _ _ _).trans ?_)
      refine Finset.sum_congr rfl fun m _ => if_congr (hface p m) ?_ rfl
      exact congrArg (fun c => (-1 : F) ^ c * _) (q.card_filter_lt_vertex m)
    simp only [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : p = q.face m
    · subst hm
      simp [tensor, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    · simp [tensor, hm]
  · intro q' _ hq'
    simp [tensor, hq']
  · simp

/-- The map from the chains of the universal covering with coefficients to the complex of the
library: the simplex `σ` over `s` is the chosen lift of `s` moved by a loop, which acts on the
coefficient. -/
def collapse (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    (Lift T x₀ n →₀ Fin k → F) →ₗ[F] (T.Simplex n × Fin k → F) :=
  Finsupp.lsum F fun σ => tensor σ.1 ∘ₗ Matrix.mulVecLin (ρ (FundamentalGroup.fromPath
    (σ.2.trans (γ (T.vertex (σ.1.vertex 0))).symm)) : Matrix (Fin k) (Fin k) F)

/-- The value of the map on one simplex of the universal covering. -/
theorem collapse_single (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (σ : Lift T x₀ n) (u : Fin k → F) :
    collapse ρ γ n (Finsupp.single σ u) = tensor σ.1 ((ρ (FundamentalGroup.fromPath
      (σ.2.trans (γ (T.vertex (σ.1.vertex 0))).symm)) : Matrix (Fin k) (Fin k) F).mulVec u) := by
  simp [collapse]

/-- The map is compatible with the boundaries. -/
theorem collapse_boundary (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (x : Lift T x₀ (n + 1) →₀ Fin k → F) :
    collapse ρ γ n (boundary T x₀ F k n x) =
      (T.twistedBoundary ρ γ n).mulVec (collapse ρ γ (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add]
  | single σ u =>
    rw [collapse_single, mulVec_twistedBoundary_tensor]
    simp only [boundary, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul, Finsupp.lsingle_apply, collapse_single]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, T.edgeLoop_of_mem γ (pair_mem σ.1 m)]
    have h : ((face σ m).2.trans (γ (T.vertex ((face σ m).1.vertex 0))).symm) =
        (σ.2.trans (γ (T.vertex (σ.1.vertex 0))).symm).trans
          (((γ (T.vertex (σ.1.vertex 0))).trans
            (Path.Homotopic.Quotient.mk (T.edgePath (pair_mem σ.1 m)))).trans
              (γ (T.vertex ((σ.1.face m).vertex 0))).symm) := by
      change (σ.2.trans _).trans _ = _
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (γ (T.vertex (σ.1.vertex 0))).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      exact Path.Homotopic.Quotient.trans_assoc _ _ _
    rw [h]
    rfl

/-- The lift of a simplex through the chosen point of the universal covering. -/
def lift (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (s : T.Simplex n) : Lift T x₀ n :=
  ⟨s, γ (T.vertex (s.vertex 0))⟩

/-- The chosen lift of `s` with the coefficient `u` goes to `s ⊗ u`. -/
theorem collapse_lift (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (s : T.Simplex n) (u : Fin k → F) :
    collapse ρ γ n (Finsupp.single (lift γ s) u) = tensor s u := by
  have h : FundamentalGroup.fromPath
      ((lift γ s).2.trans (γ (T.vertex ((lift γ s).1.vertex 0))).symm) = 1 :=
    Path.Homotopic.Quotient.trans_symm _
  rw [collapse_single, h, map_one, Units.val_one, Matrix.one_mulVec]
  rfl

variable (T F k) in
/-- The chains of the universal covering on the chosen lifts. -/
def expand (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    (T.Simplex n × Fin k → F) →ₗ[F] (Lift T x₀ n →₀ Fin k → F) :=
  ∑ s : T.Simplex n, Finsupp.lsingle (lift γ s) ∘ₗ LinearMap.funLeft F F (Prod.mk s)

/-- The chain `s ⊗ u` on the chosen lift of `s`. -/
theorem expand_tensor (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {n : ℕ} (s : T.Simplex n)
    (u : Fin k → F) : expand T F k γ n (tensor s u) = Finsupp.single (lift γ s) u := by
  classical
  rw [expand, LinearMap.sum_apply, Finset.sum_eq_single s]
  · refine congrArg (Finsupp.single _) (funext fun i => ?_)
    simp [tensor, LinearMap.funLeft_apply]
  · intro s' _ hs'
    have h : LinearMap.funLeft F F (Prod.mk s') (tensor s u) = 0 := by
      funext i
      simp [tensor, LinearMap.funLeft_apply, hs']
    rw [LinearMap.comp_apply, h, map_zero]
  · simp

/-- Every chain of the complex of the library comes from one on the chosen lifts. -/
theorem collapse_expand (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (f : T.Simplex n × Fin k → F) :
    collapse ρ γ n (expand T F k γ n f) = f := by
  classical
  rw [expand, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, collapse_lift]
  funext ⟨p, i⟩
  simp [Finset.sum_apply, tensor, LinearMap.funLeft_apply]

/-- The kernel of the map consists of the relations of the tensor product. -/
theorem ker_collapse (α : (FundamentalGroup X x₀)ᵐᵒᵖ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    LinearMap.ker (collapse (T := T) (rep α) γ n) = relations α n := by
  apply le_antisymm
  · intro x hx
    have key : ∀ y : Lift T x₀ n →₀ Fin k → F,
        y - expand T F k γ n (collapse (rep α) γ n y) ∈ relations α n := by
      intro y
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz =>
        rw [map_add, map_add, add_sub_add_comm]
        exact add_mem hy hz
      | single σ u =>
        rw [collapse_single, expand_tensor]
        refine Submodule.subset_span ⟨(FundamentalGroup.fromPath
          (σ.2.trans (γ (T.vertex (σ.1.vertex 0))).symm))⁻¹, lift γ σ.1, u, ?_⟩
        congr 2
        rw [inv_inv]
        refine Sigma.ext rfl (heq_of_eq ?_)
        change σ.2 = (σ.2.trans (γ (T.vertex (σ.1.vertex 0))).symm).trans
          (γ (T.vertex (σ.1.vertex 0)))
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
    simpa [LinearMap.mem_ker.1 hx] using key x
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, σ, u, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, collapse_single, collapse_single,
      Matrix.mulVec_mulVec]
    have h1 : α (op g) = rep α g⁻¹ := congrArg (fun h => α (op h)) (inv_inv g).symm
    have h2 : FundamentalGroup.fromPath
        ((deck g⁻¹ σ).2.trans (γ (T.vertex ((deck g⁻¹ σ).1.vertex 0))).symm) =
          FundamentalGroup.fromPath (σ.2.trans (γ (T.vertex (σ.1.vertex 0))).symm) * g⁻¹ :=
      Path.Homotopic.Quotient.trans_assoc _ _ _
    rw [h1, h2, map_mul, Units.val_mul]
    rfl

/-- **The complex of the source.**  Let `α` be a representation of the group of the loops, in the
order in which they are run.  The chains of the universal covering tensored over the group ring with
`F ^ k` form a complex isomorphic to the complex of the library for `α`.  The isomorphism takes the
chosen lift of `s`, with the `i`-th canonical basis vector, to the basis vector of `(s, i)`. -/
theorem exists_equiv (α : (FundamentalGroup X x₀)ᵐᵒᵖ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ e : ∀ n, ((Lift T x₀ n →₀ Fin k → F) ⧸ relations α n) ≃ₗ[F]
        (T.twistedChainComplex (rep α) γ).X n,
      (∀ n x, e n (Submodule.Quotient.mk (boundary T x₀ F k n x)) =
        ((T.twistedChainComplex (rep α) γ).d (n + 1) n).hom (e (n + 1) (Submodule.Quotient.mk x))) ∧
      ∀ n (s : T.Simplex n) (i : Fin k),
        e n (Submodule.Quotient.mk (Finsupp.single (lift γ s) (Pi.single i 1))) =
          (Pi.single (s, i) 1 : T.Simplex n × Fin k → F) := by
  classical
  refine ⟨fun n => (Submodule.quotEquivOfEq _ _ (ker_collapse α γ n).symm).trans
    (LinearMap.quotKerEquivOfSurjective (collapse (rep α) γ n)
      fun f => ⟨_, collapse_expand (rep α) γ n f⟩), fun n x => ?_, fun n s i => ?_⟩
  · change collapse (rep α) γ n (boundary T x₀ F k n x) =
      ((T.twistedChainComplex (rep α) γ).d (n + 1) n).hom (collapse (rep α) γ (n + 1) x)
    rw [collapse_boundary]
    exact (Torsion.matrixComplex_d_apply (fun n => T.twistedBoundary (rep α) γ n)
      (T.twistedBoundary_mul_twistedBoundary (rep α) γ) n _).symm
  · change collapse (rep α) γ n (Finsupp.single (lift γ s) (Pi.single i 1)) = _
    rw [collapse_lift]
    funext ⟨p, j⟩
    simp [tensor, Pi.single_apply, Prod.ext_iff, ite_and]

end Checks.UniversalCoveringChains
