/-
The twisted boundary matrices of a triangulation are the matrices of the chain complex of the
universal covering, tensored over the group ring with a representation.
-/
import Canon.Lemmas.Triangulation.TwistedCellular
import Canon.Lemmas.Triangulation.TwistedFace

/-!
# The twisted chain complex of the universal covering

Let `π` be the fundamental group of a space `N`, with the product of loops in the order in which
they are run through, and `α` a representation of `π` on the vector space `F ^ k` of columns.
The group `π` acts on the universal covering `Ñ` from the left by deck transformations, and the
chains of `Ñ` are a right module by `σ · g = g⁻¹ σ`.  The twisted chain complex of `N` is
`C_*(Ñ) ⊗_{ℤ[π]} F ^ k`, in which `(σ · g) ⊗ v = σ ⊗ α(g) v`.

For a triangulated space `N` this complex has the basis `σ ⊗ eᵢ`, for lifts `σ` of the simplices
and the standard basis vectors `eᵢ`, and the matrices of its differentials in this basis are the
matrices `TriangulationB.twistedBoundary`.  The representation in them is `g ↦ α(g)⁻¹`, because
Mathlib's product of two loops runs through the second one first.

## Main definitions and results

* `Checks.TwistedUniversalCover.Twisted α C`: the vector space `C ⊗_{ℤ[π]} F ^ k`.
* `Checks.TwistedUniversalCover.basis`: its basis `b i ⊗ e_j` for a basis `b` of `C` over `ℤ[π]`.
* `Checks.TwistedUniversalCover.complex α C`: the complex `C ⊗_{ℤ[π]} F ^ k`.
* `Checks.TwistedUniversalCover.IsLift`: lifts of the simplices through given classes of paths.
* `Checks.TwistedUniversalCover.existsUnique_deckRep`: for the universal covering, representations
  of the fundamental group are representations of the group of deck transformations.
* `Checks.TwistedUniversalCover.IsLift.exists_basis_toMatrix_eq_twistedBoundary`: the matrices of
  the twisted chain complex.
-/

open AlgebraicTopology CategoryTheory TensorProduct

noncomputable section

namespace Checks.TwistedUniversalCover

/-! ### The tensor product over the group ring -/

section Tensor

variable {π : Type*} [Group π] {F : Type*} [Field F] {k : ℕ}
  (α : π →* Matrix.GeneralLinearGroup (Fin k) F)

/-- The relations `(σ · g) ⊗ v = σ ⊗ α(g) v` of the tensor product `C ⊗_{ℤ[π]} F ^ k`, for the
right action `σ · g = g⁻¹ σ` of `π` on a left module `C` over the group ring.  The vector is
written first, so that `F` acts on the left factor of Mathlib's tensor product. -/
def relations (C : Type*) [AddCommGroup C] [Module (MonoidAlgebra ℤ π) C] :
    Submodule F ((Fin k → F) ⊗[ℤ] C) :=
  Submodule.span F (Set.range fun x : π × C × (Fin k → F) =>
    x.2.2 ⊗ₜ[ℤ] (MonoidAlgebra.of ℤ π x.1⁻¹ • x.2.1) -
      (α x.1 : Matrix (Fin k) (Fin k) F).mulVec x.2.2 ⊗ₜ[ℤ] x.2.1)

/-- The vector space `C ⊗_{ℤ[π]} F ^ k`. -/
abbrev Twisted (C : Type*) [AddCommGroup C] [Module (MonoidAlgebra ℤ π) C] : Type _ :=
  ((Fin k → F) ⊗[ℤ] C) ⧸ relations α C

variable {C C' : Type*} [AddCommGroup C] [Module (MonoidAlgebra ℤ π) C] [AddCommGroup C']
  [Module (MonoidAlgebra ℤ π) C']

/-- The element `σ ⊗ v` of `C ⊗_{ℤ[π]} F ^ k`. -/
def tmul (σ : C) (v : Fin k → F) : Twisted α C :=
  Submodule.Quotient.mk (v ⊗ₜ[ℤ] σ)

/-- The defining relation, for the left action: `(g σ) ⊗ v = σ ⊗ α(g⁻¹) v`. -/
theorem of_smul_tmul (g : π) (σ : C) (v : Fin k → F) :
    tmul α (MonoidAlgebra.of ℤ π g • σ) v =
      tmul α σ ((α g⁻¹ : Matrix (Fin k) (Fin k) F).mulVec v) := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(g⁻¹, σ, v), ?_⟩)
  simp

/-- The element `σ ⊗ v` is additive in `v`. -/
theorem tmul_add (σ : C) (v w : Fin k → F) : tmul α σ (v + w) = tmul α σ v + tmul α σ w := by
  unfold tmul
  rw [TensorProduct.add_tmul, Submodule.Quotient.mk_add]

/-- The element `σ ⊗ v` is additive in `σ`. -/
theorem add_tmul (σ τ : C) (v : Fin k → F) : tmul α (σ + τ) v = tmul α σ v + tmul α τ v := by
  unfold tmul
  rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add]

/-- Scalars come out of the second factor. -/
theorem tmul_smul (a : F) (σ : C) (v : Fin k → F) : tmul α σ (a • v) = a • tmul α σ v := by
  unfold tmul
  rw [← TensorProduct.smul_tmul', Submodule.Quotient.mk_smul]

/-- The map `v ↦ σ ⊗ v`. -/
def tmulHom (σ : C) : (Fin k → F) →ₗ[F] Twisted α C where
  toFun := tmul α σ
  map_add' := tmul_add α σ
  map_smul' a v := tmul_smul α a σ v

/-- The map `σ ↦ σ ⊗ v`. -/
def homTmul (v : Fin k → F) : C →+ Twisted α C :=
  AddMonoidHom.mk' (fun σ => tmul α σ v) fun σ τ => add_tmul α σ τ v

/-- The homomorphism from the group ring to the opposite ring of the `k × k` matrices with
`g ↦ α(g⁻¹)`. -/
def groupRingHom : MonoidAlgebra ℤ π →ₐ[ℤ] (Matrix (Fin k) (Fin k) F)ᵐᵒᵖ :=
  MonoidAlgebra.lift ℤ (Matrix (Fin k) (Fin k) F)ᵐᵒᵖ π
    { toFun := fun g => MulOpposite.op (α g⁻¹ : Matrix (Fin k) (Fin k) F)
      map_one' := by simp
      map_mul' := fun g h => by simp }

/-- The homomorphism sends an element `g` of the group to the matrix `α(g⁻¹)`. -/
theorem groupRingHom_of (g : π) : groupRingHom α (MonoidAlgebra.of ℤ π g) =
    MulOpposite.op (α g⁻¹ : Matrix (Fin k) (Fin k) F) :=
  MonoidAlgebra.lift_of _ _

/-- The defining relation for elements of the group ring. -/
theorem smul_tmul (a : MonoidAlgebra ℤ π) (σ : C) (v : Fin k → F) :
    tmul α (a • σ) v = tmul α σ ((groupRingHom α a).unop.mulVec v) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [of_smul_tmul, groupRingHom_of, MulOpposite.unop_op]
  | add a b ha hb => rw [add_smul, add_tmul, ha, hb, map_add, MulOpposite.unop_add,
      Matrix.add_mulVec, tmul_add]
  | smul n a ha =>
    rw [map_zsmul, MulOpposite.unop_smul, Matrix.smul_mulVec, smul_assoc]
    refine (map_zsmul (homTmul α v) n (a • σ)).trans ?_
    rw [show homTmul α v (a • σ) = tmul α (a • σ) v from rfl, ha]
    exact (map_zsmul (tmulHom α σ).toAddMonoidHom n _).symm

/-- The map `σ ⊗ v ↦ f(σ) ⊗ v` of a homomorphism `f` of modules over the group ring. -/
def map (f : C →ₗ[MonoidAlgebra ℤ π] C') : Twisted α C →ₗ[F] Twisted α C' :=
  Submodule.mapQ (relations α C) (relations α C')
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : (Fin k → F) →ₗ[F] (Fin k → F))
      f.toAddMonoidHom.toIntLinearMap)
    (by
      rw [relations, Submodule.span_le]
      rintro _ ⟨⟨g, σ, v⟩, rfl⟩
      refine Submodule.subset_span ⟨(g, f σ, v), ?_⟩
      simp)

/-- The map of `f` sends `σ ⊗ v` to `f(σ) ⊗ v`. -/
theorem map_tmul (f : C →ₗ[MonoidAlgebra ℤ π] C') (σ : C) (v : Fin k → F) :
    map α f (tmul α σ v) = tmul α (f σ) v :=
  rfl

/-- Linear maps that agree on the elements `σ ⊗ v` are equal. -/
theorem hom_ext {V : Type*} [AddCommGroup V] [Module F V] {f g : Twisted α C →ₗ[F] V}
    (h : ∀ σ v, f (tmul α σ v) = g (tmul α σ v)) : f = g := by
  refine Submodule.linearMap_qext _ (TensorProduct.AlgebraTensorModule.ext fun v σ => h σ v)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι (MonoidAlgebra ℤ π) C)

/-- The coordinates of `C ⊗_{ℤ[π]} F ^ k` for a basis of `C` over the group ring. -/
def coord : Twisted α C →ₗ[F] (ι × Fin k → F) :=
  (relations α C).liftQ (TensorProduct.AlgebraTensorModule.lift
    { toFun := fun v => (AddMonoidHom.mk'
        (fun σ x => ((groupRingHom α (b.repr σ x.1)).unop.mulVec v x.2 : F)) fun σ τ => by
          ext x
          simp [Matrix.add_mulVec]).toIntLinearMap
      map_add' := fun v w => by
        ext σ x
        simp [Matrix.mulVec_add]
      map_smul' := fun a v => by
        ext σ x
        simp [Matrix.mulVec_smul] })
    (by
      rw [relations, Submodule.span_le]
      rintro _ ⟨⟨g, σ, v⟩, rfl⟩
      refine LinearMap.mem_ker.2 (funext fun x => ?_)
      simp only [map_sub, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
        AddHom.coe_mk, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, Pi.sub_apply,
        Pi.zero_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, groupRingHom_of,
        MulOpposite.unop_mul, MulOpposite.unop_op, inv_inv, Matrix.mulVec_mulVec, sub_self])

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates of `σ ⊗ v`: the coordinate of `σ` at `i`, an element of the group ring,
acts on `v`. -/
theorem coord_tmul (σ : C) (v : Fin k → F) (x : ι × Fin k) :
    coord α b (tmul α σ v) x = (groupRingHom α (b.repr σ x.1)).unop.mulVec v x.2 :=
  rfl

/-- **A basis of `C ⊗_{ℤ[π]} F ^ k`**: the elements `b i ⊗ e_j`, for a basis `b` of `C` over the
group ring and the standard basis vectors `e_j`. -/
def basis : Module.Basis (ι × Fin k) F (Twisted α C) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofLinearMap (coord α b)
    (Fintype.linearCombination F fun x : ι × Fin k => tmul α (b x.1) (Pi.single x.2 1))
    (by
      refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.single_apply,
        Fintype.linearCombination_apply_single, one_smul, coord_tmul, Module.Basis.repr_self]
      obtain ⟨i, j⟩ := x
      obtain ⟨i', j'⟩ := y
      by_cases h : i = i'
      · subst h
        simp [Pi.single_apply, Matrix.one_apply]
      · rw [Finsupp.single_eq_of_ne (Ne.symm h), map_zero, MulOpposite.unop_zero,
          Matrix.zero_mulVec, Pi.zero_apply,
          Pi.single_eq_of_ne fun h' => h (congrArg Prod.fst h').symm])
    (hom_ext α fun σ v => by
      have h : ∀ i, ∑ j, (groupRingHom α (b.repr σ i)).unop.mulVec v j •
          tmul α (b i) (Pi.single j 1) = tmul α (b.repr σ i • b i) v := fun i => by
        rw [smul_tmul]
        conv_rhs => rw [← Finset.univ_sum_single ((groupRingHom α (b.repr σ i)).unop.mulVec v)]
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (map_sum (tmulHom α (b i)) _ _).symm
        rw [← tmul_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
        rfl
      rw [LinearMap.comp_apply, Fintype.linearCombination_apply, Fintype.sum_prod_type]
      simp only [coord_tmul, h, LinearMap.id_apply]
      refine (map_sum (homTmul α v) (fun i => b.repr σ i • b i) Finset.univ).symm.trans ?_
      rw [b.sum_repr]
      rfl))

/-- The coordinates of `σ ⊗ v` in the basis: the coordinate of `σ` at `i`, an element of the group
ring, acts on `v`. -/
theorem basis_repr_tmul (σ : C) (v : Fin k → F) (x : ι × Fin k) :
    (basis α b).repr (tmul α σ v) x = (groupRingHom α (b.repr σ x.1)).unop.mulVec v x.2 := by
  rw [basis, Module.Basis.ofEquivFun_repr_apply]
  rfl

/-- The elements of the basis are `b i ⊗ e_j`. -/
theorem basis_apply (x : ι × Fin k) : basis α b x = tmul α (b x.1) (Pi.single x.2 1) := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  exact (Fintype.linearCombination_apply_single F _ x 1).trans (one_smul F _)

/-- **Matrices of twisted maps.**  In the bases `b i ⊗ e_j` the matrix of `σ ⊗ v ↦ f(σ) ⊗ v` comes
from the matrix of `f` over the group ring: every entry is replaced by a block, an element `g` of
the group by the matrix `α(g⁻¹)`. -/
theorem toMatrix_map {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b' : Module.Basis κ (MonoidAlgebra ℤ π) C') (f : C →ₗ[MonoidAlgebra ℤ π] C') (x : ι × Fin k)
    (y : κ × Fin k) : LinearMap.toMatrix (basis α b) (basis α b') (map α f) y x =
      (groupRingHom α (b'.repr (f (b x.1)) y.1)).unop y.2 x.2 := by
  rw [LinearMap.toMatrix_apply, basis_apply, map_tmul, basis_repr_tmul, Matrix.mulVec_single_one]
  rfl

omit [Fintype ι] in
/-- The block of a signed translate of a basis vector. -/
theorem groupRingHom_repr_smul (m : ℕ) (g : π) (s i : ι) (l j : Fin k) :
    (groupRingHom α (b.repr ((-1 : ℤ) ^ m • (MonoidAlgebra.of ℤ π g • b s)) i)).unop l j =
      if s = i then (-1) ^ m * ((α g)⁻¹ : Matrix.GeneralLinearGroup (Fin k) F).1 l j else 0 := by
  rw [map_zsmul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_apply]
  split_ifs
  · rw [smul_eq_mul, mul_one, map_zsmul, groupRingHom_of, map_inv, MulOpposite.unop_smul,
      MulOpposite.unop_op, Matrix.smul_apply, zsmul_eq_mul]
    push_cast
    rfl
  · simp

end Tensor

/-! ### The complex -/

/-- The chain complex `C ⊗_{ℤ[π]} F ^ k` of a chain complex `C` of modules over the group ring, with
the differential `σ ⊗ v ↦ ∂σ ⊗ v`. -/
def complex {π F : Type} [Group π] [Field F] {k : ℕ} (α : π →* Matrix.GeneralLinearGroup (Fin k) F)
    (C : ChainComplex (ModuleCat.{0} (MonoidAlgebra ℤ π)) ℕ) :
    ChainComplex (ModuleCat.{0} F) ℕ where
  X n := ModuleCat.of F (Twisted α (C.X n))
  d m n := ModuleCat.ofHom (map α (C.d m n).hom)
  shape m n h := by
    rw [C.shape m n h]
    ext1
    exact hom_ext α fun _ v => map_zero (homTmul α v)
  d_comp_d' l m n _ _ := by
    ext1
    refine hom_ext α fun σ v => ?_
    change tmul α ((C.d m n).hom ((C.d l m).hom σ)) v = 0
    rw [show (C.d m n).hom ((C.d l m).hom σ) = (C.d l m ≫ C.d m n).hom σ from rfl, C.d_comp_d]
    exact map_zero (homTmul α v)

/-! ### Lifted simplices in a covering -/

section Covering

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {T : TriangulationB X} {x₀ : X}
  {G : Type} [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
  (e₀ : p ⁻¹' {x₀}) (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- Lifts `L n s` of the simplices of a triangulated space to a covering: the least vertex of every
simplex goes to the end of the lift of the path class `γ` to this vertex, from the point `e₀` over
the base point. -/
structure IsLift (L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E)) : Prop where
  /-- The lift lies over the simplex. -/
  base : ∀ n s x, p (L n s x) = s.toSingular x
  /-- The lift of the least vertex. -/
  vertex_zero : ∀ n s, L n s (stdSimplex.vertex 0) =
    hp.isCoveringMap.monodromy (γ (T.vertex (s.vertex 0))) e₀

variable {hp e₀ γ}

/-- The lift of a simplex that starts over the least vertex at a point `e` reaches the next vertex
at the end of the lift of the edge from `e`. -/
theorem lift_vertex_one {d : ℕ} (s : T.Simplex (d + 1))
    (h : {(s.vertex 0 : Fin T.numVertices), s.vertex 1} ∈ T.complex.faces)
    (F : C(stdSimplex ℝ (Fin (d + 2)), E)) (hF : ∀ x, p (F x) = s.toSingular x)
    (e : p ⁻¹' {T.vertex (s.vertex 0)}) (h0 : F (stdSimplex.vertex 0) = e) :
    F (stdSimplex.vertex 1) =
      hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (T.edgePath h)) e := by
  classical
  have hmem : ∀ t : unitInterval, (1 - (t : ℝ)) • (Pi.single 0 1 : Fin (d + 2) → ℝ) +
      (t : ℝ) • Pi.single 1 1 ∈ stdSimplex ℝ (Fin (d + 2)) := fun t =>
    convex_stdSimplex ℝ (Fin (d + 2)) (single_mem_stdSimplex ℝ 0) (single_mem_stdSimplex ℝ 1)
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  have hcont : Continuous fun t : unitInterval =>
      (⟨_, hmem t⟩ : stdSimplex ℝ (Fin (d + 2))) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hs : (T.edgePath h) 0 = p (e : E) := (T.edgePath h).source.trans e.2.symm
  have key : (fun t : unitInterval => F ⟨_, hmem t⟩) =
      hp.isCoveringMap.liftPath (T.edgePath h) (e : E) hs := by
    rw [hp.isCoveringMap.eq_liftPath_iff]
    refine ⟨F.continuous.comp hcont,
      funext fun t => (hF _).trans (s.toSingular_eq_edgePath h t _ rfl), ?_⟩
    rw [← h0]
    refine congrArg F (Subtype.ext ?_)
    simp
  change _ = hp.isCoveringMap.liftPath (T.edgePath h) (e : E) hs 1
  rw [← key]
  refine congrArg F (Subtype.ext ?_)
  simp

variable {L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E)} (hL : IsLift hp e₀ γ L)

include hL

/-- The face of a lifted simplex that contains the least vertex is the lift of the face. -/
theorem IsLift.face {d : ℕ} (s : T.Simplex (d + 1)) {i : Fin (d + 2)} (hi : i ≠ 0) :
    (L (d + 1) s).comp (stdFace i) = L d (s.face i) := by
  classical
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (d + 1))).isPreconnected
  refine DFunLike.coe_injective (hp.isCoveringMap.eq_of_comp_eq
    ((L (d + 1) s).comp (stdFace i)).continuous (L d (s.face i)).continuous (funext fun y => ?_)
    (stdSimplex.vertex 0) ?_)
  · exact (hL.base _ _ _).trans ((s.toSingular_stdFace i y).trans (hL.base _ _ _).symm)
  · have hv : stdFace i (stdSimplex.vertex (0 : Fin (d + 1))) = stdSimplex.vertex 0 :=
      (stdSimplex.map_vertex _ _).trans (by rw [Fin.succAbove_ne_zero_zero hi])
    rw [ContinuousMap.comp_apply, hv, hL.vertex_zero, hL.vertex_zero, s.face_vertex,
      Fin.succAbove_ne_zero_zero hi]

/-- The face of a lifted simplex opposite the least vertex is the lift of the face moved by the deck
transformation of the class of the first edge. -/
theorem IsLift.face_zero {d : ℕ} (s : T.Simplex (d + 1)) (x : stdSimplex ℝ (Fin (d + 1))) :
    L (d + 1) s (stdFace 0 x) = (hp.fundamentalGroupToMulOpposite e₀
      (T.edgeLoop γ (s.vertex 0) (s.vertex 1))).unop • L d (s.face 0) x := by
  classical
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (d + 1))).isPreconnected
  have _ := hp.toContinuousConstSMul
  have h : {(s.vertex 0 : Fin T.numVertices), s.vertex 1} ∈ T.complex.faces :=
    T.pair_mem_faces s.2.1 (s.vertex_mem 0) (s.vertex_mem 1)
  set g := (hp.fundamentalGroupToMulOpposite e₀ (T.edgeLoop γ (s.vertex 0) (s.vertex 1))).unop
    with hg
  refine congrFun (hp.isCoveringMap.eq_of_comp_eq (g₁ := fun x => L (d + 1) s (stdFace 0 x))
    (g₂ := fun x => g • L d (s.face 0) x) ((L (d + 1) s).continuous.comp (stdFace 0).continuous)
    ((continuous_const_smul g).comp (L d (s.face 0)).continuous) (funext fun y => ?_)
    (stdSimplex.vertex 0) ?_) x
  · exact (hL.base _ _ _).trans ((s.toSingular_stdFace 0 y).trans
      ((hp.map_smul g).trans (hL.base _ _ _)).symm)
  · have hv : stdFace 0 (stdSimplex.vertex (0 : Fin (d + 1))) = stdSimplex.vertex 1 :=
      stdSimplex.map_vertex _ _
    have hℓ : hp.toPermFiber x₀ g e₀ = hp.isCoveringMap.monodromy
        (((γ (T.vertex (s.vertex 0))).trans (Path.Homotopic.Quotient.mk (T.edgePath h))).trans
          (γ (T.vertex (s.vertex 1))).symm) e₀ := by
      refine Subtype.ext ?_
      have h1 := hp.unop_fundamentalGroupToMulOpposite_smul (e := e₀)
        (γ := T.edgeLoop γ (s.vertex 0) (s.vertex 1))
      rw [T.edgeLoop_of_mem γ h] at h1 hg
      rw [hg]
      exact h1
    have h2 := hp.monodromy_toPermFiber (g := g) (γ := γ (T.vertex (s.vertex 1))) (e := e₀)
    rw [hv, lift_vertex_one (hp := hp) s h (L (d + 1) s) (hL.base _ _) _ (hL.vertex_zero _ _),
      hL.vertex_zero, s.vertex_zero_face_zero, ← hp.isCoveringMap.monodromy_trans_apply]
    refine Eq.trans ?_ (congrArg Subtype.val h2)
    rw [hℓ, ← hp.isCoveringMap.monodromy_trans_apply, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

omit hL

/-- Lifts of the simplices exist. -/
theorem exists_isLift (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀})
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ L : ∀ n, T.Simplex n → C(stdSimplex ℝ (Fin (n + 1)), E), IsLift hp e₀ γ L := by
  classical
  have hex : ∀ n (s : T.Simplex n), ∃ F : C(stdSimplex ℝ (Fin (n + 1)), E),
      F (stdSimplex.vertex 0) = hp.isCoveringMap.monodromy (γ (T.vertex (s.vertex 0))) e₀ ∧
        ∀ x, p (F x) = s.toSingular x := by
    intro n s
    have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
      (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
        ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩
    have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
      (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
    obtain ⟨F, ⟨h1, h2⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts s.toSingular
      (stdSimplex.vertex 0) (hp.isCoveringMap.monodromy (γ (T.vertex (s.vertex 0))) e₀)
      ((hp.isCoveringMap.monodromy (γ (T.vertex (s.vertex 0))) e₀).2.trans
        (s.toSingular_stdSimplex_vertex 0).symm)
    exact ⟨F, h1, fun x => congrFun h2 x⟩
  choose L hL0 hLb using hex
  exact ⟨L, hLb, hL0⟩

/-- For the universal covering every representation `ρ` of the fundamental group belongs to one
representation `α` of the group of deck transformations: `ρ` sends a loop to the inverse of the
value of `α` at the deck transformation that moves `e₀` to the end of the lift of the loop. -/
theorem existsUnique_deckRep [SimplyConnectedSpace E] {F : Type*} [Field F] {k : ℕ}
    (hp : IsQuotientCoveringMap p G) (e₀ : p ⁻¹' {x₀})
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F) :
    ∃! α : G →* Matrix.GeneralLinearGroup (Fin k) F,
      ∀ ℓ, ρ ℓ = (α (hp.fundamentalGroupToMulOpposite e₀ ℓ).unop)⁻¹ := by
  let φ := hp.fundamentalGroupEquiv e₀
  refine ⟨{ toFun := fun g => (ρ (φ.symm (MulOpposite.op g)))⁻¹
            map_one' := by rw [MulOpposite.op_one, map_one, map_one, inv_one]
            map_mul' := fun g h => by
              rw [MulOpposite.op_mul, map_mul, map_mul, mul_inv_rev] },
    fun ℓ => ?_, fun α hα => MonoidHom.ext fun g => ?_⟩
  · have h : φ.symm (hp.fundamentalGroupToMulOpposite e₀ ℓ) = ℓ := φ.symm_apply_apply ℓ
    simp [h]
  · have h : hp.fundamentalGroupToMulOpposite e₀ (φ.symm (MulOpposite.op g)) = MulOpposite.op g :=
      φ.apply_symm_apply _
    change α g = (ρ (φ.symm (MulOpposite.op g)))⁻¹
    rw [hα, h, inv_inv, MulOpposite.unop_op]

/-- The twisted boundary matrix as a sum over the faces of the column simplex. -/
theorem twistedBoundary_apply_eq_sum {F : Type} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) (a : T.Simplex n × Fin k)
    (q : T.Simplex (n + 1) × Fin k) :
    T.twistedBoundary ρ γ n a q = ∑ i : Fin (n + 2), if q.1.face i = a.1 then (-1) ^ (i : ℕ) *
      (ρ (T.edgeLoop γ (q.1.vertex 0) ((q.1.face i).vertex 0)) : Matrix (Fin k) (Fin k) F) a.2 q.2
    else 0 := by
  classical
  have h := Finset.sum_map Finset.univ q.1.vertex.toEmbedding (fun v =>
    if q.1.1.erase v = a.1.1 then (-1 : F) ^ (q.1.1.filter (· < v)).card *
      (ρ (T.edgeLoop γ (q.1.vertex 0) (a.1.vertex 0)) : Matrix (Fin k) (Fin k) F) a.2 q.2 else 0)
  have hmap : Finset.univ.map q.1.vertex.toEmbedding = q.1.1 :=
    Finset.map_orderEmbOfFin_univ q.1.1 q.1.2.2
  rw [hmap] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : q.1.face i = a.1
  · have h1 : q.1.1.erase (q.1.vertex.toEmbedding i) = a.1.1 := congrArg Subtype.val hi
    rw [if_pos hi, if_pos h1, hi]
    exact congrArg (fun m => (-1 : F) ^ m * _) (q.1.card_filter_lt_vertex i)
  · rw [if_neg hi, if_neg]
    exact fun h' => hi (Subtype.ext h')

variable [T2Space X]

open Topology.RelCWComplex in
include hL in
/-- The boundary of the cellular chain of a lifted simplex. -/
theorem IsLift.d_cellClass (n : ℕ) (q : T.Simplex (n + 1)) :
    letI := T.cwComplex
    haveI := hp.toContinuousConstSMul
    ((Topology.CWComplex.coveringCellularChainComplex hp).d (n + 1) n).hom
        (equivariantCellClass ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g) (n + 1)
          (TriangulationB.ballLift (L (n + 1) q))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (MonoidAlgebra.of ℤ G (hp.fundamentalGroupToMulOpposite e₀
            (T.edgeLoop γ (q.vertex 0) ((q.face i).vertex 0))).unop •
          equivariantCellClass ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g) n
            (TriangulationB.ballLift (L n (q.face i)))) := by
  let _ := T.cwComplex
  have _ := hp.toContinuousConstSMul
  let A := fun m => (deckRepresentation ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g)
    m).asModuleEquiv
  have key := T.cellularChainComplex_d_cellClass_ballLift p q (L (n + 1) q) (hL.base _ q)
  rw [cellularChainComplex_dB] at key
  refine (equivariantCellularComplex_d_apply ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g) n
    _).trans ((congrArg (A n).symm key).trans ?_)
  refine (map_sum (A n).symm _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (map_zsmul (A n).symm _ _).trans (congrArg _ ?_)
  by_cases hi : i = 0
  · subst hi
    have hcomp : (L (n + 1) q).comp (stdFace 0) = (smulMap G (hp.fundamentalGroupToMulOpposite e₀
        (T.edgeLoop γ (q.vertex 0) ((q.face 0).vertex 0))).unop).comp (L n (q.face 0)) := by
      rw [q.vertex_zero_face_zero]
      exact ContinuousMap.ext fun x => hL.face_zero q x
    rw [hcomp]
    exact (of_smul_equivariantCellClass ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g) n _
      (TriangulationB.ballLift (L n (q.face 0)))).symm
  · rw [hL.face q hi, TriangulationB.Simplex.face_vertex, Fin.succAbove_ne_zero_zero hi,
      T.edgeLoop_self, map_one, MulOpposite.unop_one, map_one, one_smul]
    rfl

open Topology.RelCWComplex in
include hL in
/-- **The twisted boundary matrices are the matrices of the twisted chain complex.**  Let `p` be a
regular covering of a triangulated space with group `G`, for instance the universal covering, `α` a
representation of `G` over a field `F`, and `ρ` the representation of the fundamental group that
belongs to it.  The classes of the lifted simplices, tensored with the standard basis vectors, form
a basis of `C_*(E) ⊗_{ℤ[G]} F ^ k`, in which the matrices of the differentials are the matrices
`TriangulationB.twistedBoundary T ρ γ n`. -/
theorem IsLift.exists_basis_toMatrix_eq_twistedBoundary {F : Type} [Field F] {k : ℕ}
    (α : G →* Matrix.GeneralLinearGroup (Fin k) F)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (hρ : ∀ ℓ, ρ ℓ = (α (hp.fundamentalGroupToMulOpposite e₀ ℓ).unop)⁻¹) :
    letI := T.cwComplex
    haveI := hp.toContinuousConstSMul
    ∃ b : ∀ n, Module.Basis (T.Simplex n × Fin k) F
        ((complex α (Topology.CWComplex.coveringCellularChainComplex hp)).X n),
      (∀ n s i, b n (s, i) = tmul α (equivariantCellClass ℤ (Set.univ : Set X) G
        (fun g _ => hp.map_smul g) n (TriangulationB.ballLift (L n s))) (Pi.single i 1)) ∧
      ∀ n, LinearMap.toMatrix (b (n + 1)) (b n)
        ((complex α (Topology.CWComplex.coveringCellularChainComplex hp)).d (n + 1) n).hom =
          T.twistedBoundary ρ γ n := by
  classical
  let _ := T.cwComplex
  have _ := hp.toContinuousConstSMul
  let f : Topology.CWComplex.FundamentalFamily p :=
    Topology.CWComplex.FundamentalFamily.mk hp.isCoveringMap
      (fun n i => TriangulationB.ballLift (L n i.down))
      (fun n i v => (hL.base n i.down _).trans (i.down.cellFun_coe v).symm)
  choose B hB using exists_basis_equivariantCellularComplex ℤ hp f
  let c : ∀ n (s : T.Simplex n), (Topology.CWComplex.coveringCellularChainComplex hp).X n :=
    fun n s => equivariantCellClass ℤ (Set.univ : Set X) G (fun g _ => hp.map_smul g) n
      (TriangulationB.ballLift (L n s))
  let b := fun n => (B n).reindex Equiv.ulift
  have hb : ∀ n s, b n s = c n s := fun n s => ((B n).reindex_apply _ _).trans (hB _ _)
  have hb' : ∀ n s i, basis α (b n) (s, i) = tmul α (c n s) (Pi.single i 1) := fun n s i => by
    rw [basis_apply, hb]
  refine ⟨fun n => basis α (b n), hb', fun n => ?_⟩
  refine Matrix.ext fun y x => (toMatrix_map α (b (n + 1)) (b n) _ x y).trans ?_
  have hd := hL.d_cellClass n x.1
  rw [hb, twistedBoundary_apply_eq_sum]
  refine (congrArg (fun z => (groupRingHom α ((b n).repr z y.1)).unop y.2 x.2) hd).trans ?_
  rw [map_sum, Finsupp.finsetSum_apply, map_sum, Finset.unop_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hρ]
  refine Eq.trans ?_ (groupRingHom_repr_smul α (b n) i _ (x.1.face i) y.1 y.2 x.2)
  rw [hb]

end Covering

end Checks.TwistedUniversalCover
