import Canon.AlgebraicTopology.TQFT.TopologicalOrder.QubitLiquid
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

universe u v

open Module Filter Set CategoryTheory MonoidalCategory
open scoped InnerProductSpace

noncomputable section

section Helpers

/-- The bowtie on `Fin 5`: triangles `{0,1,2}` and `{0,3,4}` meeting in the vertex `0`. -/
def bowtie : PreAbstractSimplicialComplex (Fin 5) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 3, 4})}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp (Finset.Subset.trans hts) (Finset.Subset.trans hts)⟩⟩

/-- The square on `Fin 4`: triangles `{0,1,2}` and `{0,1,3}` sharing the edge `{0,1}`. -/
def qubitLiquidSquare : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 1, 3})}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp (Finset.Subset.trans hts) (Finset.Subset.trans hts)⟩⟩

open scoped Classical in
/-- The matrix `J - I` on the configurations `S → Fin 2` (Pauli `X` when `S` is one qubit). -/
def flipMatrix (S : Type*) : Matrix (S → Fin 2) (S → Fin 2) ℂ :=
  Matrix.of fun c c' => if c = c' then 0 else 1

open scoped Classical in
/-- Pauli `X` on the qubit `q` and the identity on the others, supported on `{q}`. -/
def pauliXAt {ι : Type*} {K : PreAbstractSimplicialComplex ι} (q : K.dualGraph.edgeSet) :
    Matrix (K.dualGraph.edgeSet → Fin 2) (K.dualGraph.edgeSet → Fin 2) ℂ :=
  Matrix.of fun σ τ => if ∀ e ∉ ((({q} : Finset K.dualGraph.edgeSet)) : Set K.dualGraph.edgeSet),
    σ e = τ e then flipMatrix ((({q} : Finset K.dualGraph.edgeSet)) : Set K.dualGraph.edgeSet)
      (fun e => σ e) (fun e => τ e) else 0

open scoped Classical in
/-- The flip of every qubit, `X ⊗ ⋯ ⊗ X`, on the configurations `S → Fin 2` (a plaquette term). -/
def flipAll (S : Type*) : Matrix (S → Fin 2) (S → Fin 2) ℂ :=
  Matrix.of fun c c' => if ∀ e, c e ≠ c' e then 1 else 0

/-- `flipAll S` is Hermitian. -/
theorem flipAll_isHermitian (S : Type*) : (flipAll S).IsHermitian := by
  ext c c'
  simp only [flipAll, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h₁ h₂ h₂
  · exact star_one _
  · exact absurd (fun e => (h₁ e).symm) h₂
  · exact absurd (fun e => (h₂ e).symm) h₁
  · exact star_zero _

/-- `flipAll` is invariant under reindexing qubits along a surjection. -/
theorem flipAll_submatrix {S S' : Type*} {j : S → S'} (hj : Function.Surjective j) :
    (flipAll S).submatrix (· ∘ j) (· ∘ j) = flipAll S' := by
  ext c c'
  simp only [flipAll, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (fun y => (hj y).elim fun x hx => hx ▸ h₁ x) h₂
  · exact absurd (fun x => h₂ (j x)) h₁
  · rfl

/-- Along a simplicial isomorphism (the faces of `L'` are the images of those of `L`) the map of
dual graphs is onto the dual edges of `L'`. -/
theorem PreAbstractSimplicialComplex.dualGraphHom_mapEdgeSet_surjective {n m : ℕ}
    (e : Fin n ↪ Fin m) {L : PreAbstractSimplicialComplex (Fin n)}
    {L' : PreAbstractSimplicialComplex (Fin m)} (h : L'.faces = Finset.map e '' L.faces)
    (h' : ∀ s ∈ L.faces, s.map e ∈ L'.faces) :
    Function.Surjective (dualGraphHom e h').mapEdgeSet := by
  have lift : ∀ a : {t // t ∈ L'.faces ∧ t.card = 3}, ∃ b : {t // t ∈ L.faces ∧ t.card = 3},
      dualGraphHom e h' b = a := by
    rintro ⟨a, ha, hc⟩
    rw [h] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨⟨b, hb, (Finset.card_map e).symm.trans hc⟩, rfl⟩
  rintro ⟨x, hx⟩
  induction x using Sym2.ind with
  | h a b =>
    obtain ⟨a₀, rfl⟩ := lift a
    obtain ⟨b₀, rfl⟩ := lift b
    rw [SimpleGraph.mem_edgeSet] at hx
    obtain ⟨hne, f, hf, h₁, h₂⟩ := hx
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 h₁
    refine ⟨⟨s(a₀, b₀), fun hab => hne (congrArg (dualGraphHom e h') hab), u,
      (Finset.card_map e).symm.trans hf, hu, Finset.map_subset_map.1 h₂⟩, rfl⟩

open scoped Classical in
/-- The identity rule: the identity on the qubits of every closed star. -/
def identityRule : QubitLocalRule where
  rule _ _ := 1
  rule_map e _ _ h _ := (Matrix.submatrix_one _
    (PreAbstractSimplicialComplex.dualGraphHom_mapEdgeSet_surjective e h
      _).injective_comp_right).symm
  rule_isHermitian _ _ := Matrix.isHermitian_one

end Helpers

/-- Two triangles meeting only in a vertex are not adjacent in the dual graph.
Catalogue: qt-con-dual-trivalent-graph-of-a-triangulation-and-the-subdivision. -/
theorem bowtie_not_adj :
    ¬ bowtie.dualGraph.Adj ⟨{0, 1, 2}, ⟨by decide, Or.inl (by decide)⟩, by decide⟩
      ⟨{0, 3, 4}, ⟨by decide, Or.inr (by decide)⟩, by decide⟩ := by
  rintro ⟨-, e, he, h1, h2⟩
  have key : ∀ e : Finset (Fin 5), e ⊆ {0, 1, 2} → e ⊆ {0, 3, 4} → e.card ≠ 2 := by decide
  exact key e h1 h2 he

open scoped Classical in
/-- Every simplex contributes its term to the rule's Hamiltonian, whatever the size of its star:
for the identity rule, `𝓗_K` is the identity counted once per simplex of `K`.
Catalogue: qt-def-topological-qubit-liquid-realizing-a-modular-functor. -/
theorem QubitLocalRule.hamiltonian_identityRule {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    identityRule.hamiltonian K =
      ∑ᶠ _σ ∈ K.faces, (1 : Matrix (K.dualGraph.edgeSet → Fin 2) _ ℂ) := by
  unfold QubitLocalRule.hamiltonian
  refine finsum_mem_congr rfl fun σ _ => ?_
  ext c c'
  by_cases hcc : c = c'
  · subst hcc
    simp only [mem_range, Subtype.exists, not_exists, Subtype.forall, identityRule, Matrix.of_apply,
      implies_true, ↓reduceIte, Matrix.one_apply_eq]
  · rw [Matrix.of_apply, Matrix.one_apply_ne hcc, ite_eq_right_iff]
    refine fun h₁ => Matrix.one_apply_ne fun h₂ => hcc (funext fun e => ?_)
    exact (em (e ∈ Set.range _)).elim (fun ⟨x, hx⟩ => hx ▸ congrFun h₂ x) (h₁ e)

/-- An eigenvalue `E` of the rule's Hamiltonian on `K` is an energy level of the rule's system.
Catalogue: qt-def-topological-qubit-liquid-realizing-a-modular-functor. -/
theorem QubitLocalRule.mem_energyLevels_of_eigenvector (R : QubitLocalRule) {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} [Fintype K.dualGraph.edgeSet]
    [DecidableEq K.dualGraph.edgeSet] {ψ : EuclideanSpace ℂ (K.dualGraph.edgeSet → Fin 2)}
    {E : ℝ} (hψ : ψ ≠ 0) (h : Matrix.toEuclideanLin (R.hamiltonian K) ψ = (E : ℂ) • ψ) :
    E ∈ (R.system K).energyLevels :=
  Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 h, hψ⟩)

/-- The identity of `H_K` is the identity off the move from `K` to itself: every qubit of `K` is
common to both sides, and the operator acting on the (no) remaining qubits is `1`.
Catalogue: qt-def-topological-qubit-liquid-realizing-a-modular-functor. -/
theorem PreAbstractSimplicialComplex.isIdentityOffMove_id {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [Fintype K.dualGraph.edgeSet]
    [DecidableEq K.dualGraph.edgeSet] : K.IsIdentityOffMove id K LinearMap.id := by
  refine ⟨fun _ _ => 1, fun σ τ => ?_⟩
  simp only [LinearMap.id_coe, id_eq, PiLp.single_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · subst h₁
    refine absurd (fun e e' hee => ?_) h₂
    simp only [Finset.image_id] at hee
    exact congrArg σ (Subtype.ext (Sym2.map.injective Subtype.val_injective hee)).symm
  · exact absurd (funext fun e => h₂ e e (by simp only [Finset.image_id])) h₁
  · rfl

open scoped Classical in
/-- Pauli `X` on a qubit `q` common to both sides is not the identity off the move from `K` to
itself: it changes the qubit `q`, which the move leaves alone.
Catalogue: qt-def-topological-qubit-liquid-realizing-a-modular-functor. -/
theorem PreAbstractSimplicialComplex.not_isIdentityOffMove_pauliXAt {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) [Fintype K.dualGraph.edgeSet]
    (q : K.dualGraph.edgeSet) :
    ¬ K.IsIdentityOffMove id K (Matrix.toEuclideanLin (pauliXAt q)) := by
  rintro ⟨A, hA⟩
  have h := hA (Function.update 0 q 1) 0
  simp only [Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, Matrix.col_apply] at h
  rw [if_neg fun h' => absurd (h' q q (by simp only [Finset.image_id]))
    (by simp only [Function.update_self, Pi.zero_apply]; decide)] at h
  rw [pauliXAt, Matrix.of_apply, if_pos fun e he => Function.update_of_ne
    (fun h => he (Finset.mem_coe.2 (Finset.mem_singleton.2 h))) _ _, flipMatrix,
    Matrix.of_apply, if_neg fun h' => ?_] at h
  · exact one_ne_zero h
  · have h'' := congrFun h' ⟨q, Finset.mem_coe.2 (Finset.mem_singleton_self q)⟩
    simp only [Function.update_self, Pi.zero_apply] at h''
    exact absurd h'' (by decide)

/-- The diagonal flip of the square (edge `{0,1}` replaced by `{2,3}`) is a `2-2` Pachner move. -/
theorem square_isPachnerMove :
    qubitLiquidSquare.IsPachnerMove 2 2 (qubitLiquidSquare.bistellarFlip {0, 1} {2, 3}) := by
  refine ⟨{2, 3}, by decide, Function.Embedding.refl _, ?_, ?_⟩
  · rw [Finset.map_refl, Finset.map_refl, show ({2, 3}ᶜ : Finset (Fin 4)) = {0, 1} by decide]
    refine ⟨⟨by decide, Or.inl (by decide)⟩, by decide, by decide, ?_, ?_⟩
    · rintro ⟨-, h | h⟩ <;> exact absurd h (by decide)
    · show ∀ t : Finset (Fin 4), t.Nonempty → Disjoint {0, 1} t →
        (({0, 1} ∪ t).Nonempty ∧ ({0, 1} ∪ t ⊆ {0, 1, 2} ∨ {0, 1} ∪ t ⊆ {0, 1, 3}) ↔ t ⊂ {2, 3})
      decide
  · rw [Finset.map_refl, Finset.map_refl, show ({2, 3}ᶜ : Finset (Fin 4)) = {0, 1} by decide]

/-- The square's diagonal flip is a flip path of length one.
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem square_flipPath :
    Nonempty (PreAbstractSimplicialComplex.FlipPath qubitLiquidSquare
      (qubitLiquidSquare.bistellarFlip {0, 1} {2, 3})) :=
  ⟨.cons square_isPachnerMove (.nil _)⟩

section FMove

variable {ι : Type u} [DecidableEq ι] {G : PreAbstractSimplicialComplex ι → Type v}
  [∀ K, NormedAddCommGroup (G K)] [∀ K, InnerProductSpace ℂ (G K)]
  (F : ∀ {K L : PreAbstractSimplicialComplex ι},
    PreAbstractSimplicialComplex.IsPachnerMove 2 2 K L → G K ≃ₗᵢ[ℂ] G L)

/-- Along a single flip the F-move composite is that flip's F move (no extra phase).
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem PreAbstractSimplicialComplex.FlipPath.fMoveComposite_single
    {K L : PreAbstractSimplicialComplex ι} (h : IsPachnerMove 2 2 K L) :
    (FlipPath.cons h (.nil L)).fMoveComposite F = F h :=
  LinearIsometryEquiv.trans_refl _

/-- A flip followed by the reverse flip, whose F move is the inverse, acts as the identity.
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem PreAbstractSimplicialComplex.FlipPath.fMoveComposite_flip_unflip
    {K L : PreAbstractSimplicialComplex ι} (h : IsPachnerMove 2 2 K L)
    (h' : IsPachnerMove 2 2 L K) (hF : F h' = (F h).symm) (x : G K) :
    (FlipPath.cons h (.cons h' (.nil K))).fMoveComposite F x = x := by
  simp only [fMoveComposite, hF, LinearIsometryEquiv.trans_refl,
    LinearIsometryEquiv.self_trans_symm, LinearIsometryEquiv.coe_refl, id_eq]

/-- The F-move composite runs along the path in order: along `K → L → M` it is `F h₂ ∘ F h₁`.
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem PreAbstractSimplicialComplex.FlipPath.fMoveComposite_two
    {K L M : PreAbstractSimplicialComplex ι} (h₁ : IsPachnerMove 2 2 K L)
    (h₂ : IsPachnerMove 2 2 L M) (x : G K) :
    (FlipPath.cons h₁ (.cons h₂ (.nil M))).fMoveComposite F x = F h₂ (F h₁ x) :=
  rfl

/-- The loop unitary is the F-move composite followed by the identification `R`.
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem PreAbstractSimplicialComplex.FlipPath.loopUnitary_apply
    {K L : PreAbstractSimplicialComplex ι} (p : FlipPath K L) (R : G L ≃ₗᵢ[ℂ] G K) (x : G K) :
    p.loopUnitary F R x = R (p.fMoveComposite F x) :=
  rfl

/-- The empty loop with the identity identification has loop unitary the identity.
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem PreAbstractSimplicialComplex.FlipPath.loopUnitary_nil_refl
    (K : PreAbstractSimplicialComplex ι) (x : G K) :
    (FlipPath.nil K).loopUnitary F (LinearIsometryEquiv.refl ℂ (G K)) x = x :=
  rfl

end FMove

section GeometricFlipPath

variable {M : Type u} [TopologicalSpace M] {n : ℕ}

/-- Regression for condition (ii) of a qubit liquid: a geometric flip path that makes no flip (the
empty path) forces `Δ' = Δ`. So `Δ` re-embedded by a diffeomorphism (same scheme, every cell
moved) is not reached by the empty path, and at `p = nil` condition (ii) constrains only
diffeomorphisms carrying each cell of `Δ` onto a cell of `Δ` itself.
Catalogue: qt-def-topological-qubit-liquid-realizing-a-modular-functor. -/
theorem LabelledTriangulation.FlipPath.eq_of_forall_ne_cons {Δ Δ' : LabelledTriangulation M n}
    (p : LabelledTriangulation.FlipPath Δ Δ')
    (hp : ∀ (Δ₁ : LabelledTriangulation M n) (h : Δ.IsFlip Δ₁)
      (q : LabelledTriangulation.FlipPath Δ₁ Δ'), p ≠ .cons h q) :
    Δ' = Δ := by
  cases p with
  | nil => rfl
  | cons h q => exact absurd rfl (hp _ h q)

/-- A geometric flip path is empty, with `Δ' = Δ`, or begins with a flip of triangulations of `M`
(common faces spanning the same cells), not merely a `2-2` move of the vertex schemes.
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem LabelledTriangulation.FlipPath.eq_or_exists_isFlip {Δ Δ' : LabelledTriangulation M n}
    (p : LabelledTriangulation.FlipPath Δ Δ') :
    Δ' = Δ ∨ ∃ Δ₁, Δ.IsFlip Δ₁ ∧ Nonempty (LabelledTriangulation.FlipPath Δ₁ Δ') := by
  cases p with
  | nil => exact .inl rfl
  | cons h q => exact .inr ⟨_, h, ⟨q⟩⟩

/-- The F-move composite along the scheme path of a geometric flip path starts with the F move of
its first flip: the scheme path makes the same flips, in the same order.
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem LabelledTriangulation.FlipPath.fMoveComposite_schemePath_cons
    {G : PreAbstractSimplicialComplex (Fin n) → Type v} [∀ K, NormedAddCommGroup (G K)]
    [∀ K, InnerProductSpace ℂ (G K)]
    (F : ∀ {K L : PreAbstractSimplicialComplex (Fin n)},
      PreAbstractSimplicialComplex.IsPachnerMove 2 2 K L → G K ≃ₗᵢ[ℂ] G L)
    {Δ Δ₁ Δ₂ : LabelledTriangulation M n} (h : Δ.IsFlip Δ₁)
    (p : LabelledTriangulation.FlipPath Δ₁ Δ₂) :
    (LabelledTriangulation.FlipPath.cons h p).schemePath.fMoveComposite F =
      (F h.1).trans (p.schemePath.fMoveComposite F) :=
  rfl

/-- The empty path realizes `φ` with the identity permutation and relabelling exactly when `φ`
carries every cell of `Δ` onto itself.
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem LabelledTriangulation.FlipPath.realizes_nil_refl_iff (Δ : LabelledTriangulation M n)
    (φ : M ≃ₜ M) :
    (LabelledTriangulation.FlipPath.nil Δ).Realizes (Equiv.refl _) SimpleGraph.Iso.refl φ ↔
      ∀ s ∈ Δ.scheme.faces, φ '' Δ.cell s = Δ.cell s := by
  simp only [LabelledTriangulation.FlipPath.Realizes, Equiv.refl_toEmbedding, Finset.map_refl,
    RelIso.refl_apply, implies_true, and_true]
  exact ⟨fun h s hs => (h s hs).2, fun h s hs => ⟨hs, h s hs⟩⟩

/-- Realization composes: if `p : Δ → Δ'` realizes `φ` through `(ψ, e)` and `q : Δ' → Δ''`
realizes `χ` through `(ψ', e')`, then a flip path `Δ → Δ''` realizes `φ` followed by `χ`
through `(ψ.trans ψ', e.trans e')`.
Catalogue: qt-con-mapping-class-group-action-on-groundstates-via-diagonal-flip. -/
theorem LabelledTriangulation.FlipPath.Realizes.trans {Δ Δ' Δ'' : LabelledTriangulation M n}
    {p : LabelledTriangulation.FlipPath Δ Δ'} {q : LabelledTriangulation.FlipPath Δ' Δ''}
    (r : LabelledTriangulation.FlipPath Δ Δ'') {ψ ψ' : Equiv.Perm (Fin n)}
    {e : Δ.scheme.dualGraph ≃g Δ'.scheme.dualGraph}
    {e' : Δ'.scheme.dualGraph ≃g Δ''.scheme.dualGraph} {φ χ : M ≃ₜ M}
    (h : p.Realizes ψ e φ) (h' : q.Realizes ψ' e' χ) :
    r.Realizes (ψ.trans ψ') (e.trans e') (φ.trans χ) := by
  have hm : ∀ s : Finset (Fin n),
      s.map (ψ.trans ψ').toEmbedding = (s.map ψ.toEmbedding).map ψ'.toEmbedding := fun s => by
    rw [Finset.map_map]; rfl
  refine ⟨fun s hs => ?_, fun t => ?_⟩
  · obtain ⟨hs₁, hc₁⟩ := h.1 s hs
    obtain ⟨hs₂, hc₂⟩ := h'.1 _ hs₁
    refine ⟨hm s ▸ hs₂, ?_⟩
    rw [hm, ← hc₂, ← hc₁, Set.image_image]
    rfl
  · rw [show (e.trans e') t = e' (e t) from rfl, h'.2 (e t), h.2 t, hm]

end GeometricFlipPath

section Statistics

variable {V : ℕ → Type v} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℂ (V n)]
  [∀ n, CompleteSpace (V n)]

/-- Zero particles have trivial statistics: `C₀(X)` is a point, with trivial `π₁`.
Catalogue: qt-con-statistics-of-n-identical-topological-particles-via-the-conf. -/
theorem ParticleStatistics.rep_zero_eq_one {X : Type u} [TopologicalSpace X]
    (S : ParticleStatistics X V) (g : FundamentalGroup _ (S.basepoint 0)) : S.rep 0 g = 1 := by
  have : Subsingleton (UnorderedConfigurationSpace (Fin 0) X) :=
    ⟨fun a b => Quot.induction_on₂ a b fun f g =>
      congrArg (Quot.mk _) (Subtype.ext (Subsingleton.elim _ _))⟩
  have hall : ∀ a b : FundamentalGroup _ (S.basepoint 0), a = b := fun a b =>
    Quotient.inductionOn₂ (motive := fun a b => a = b) a b fun _ _ =>
      congrArg (Quotient.mk _) (Path.ext (funext fun _ => Subsingleton.elim _ _))
  rw [hall g 1, map_one]

/-- A one-point space carries no statistics: two distinct particles do not fit (`C₂(pt) = ∅`).
Catalogue: qt-con-statistics-of-n-identical-topological-particles-via-the-conf. -/
theorem ParticleStatistics.isEmpty_unit : IsEmpty (ParticleStatistics Unit V) :=
  ⟨fun S => Quot.inductionOn (motive := fun _ => False) (S.basepoint 2) fun f =>
    absurd (f.2 (Subsingleton.elim (f.1 0) (f.1 1))) (by decide)⟩

/-- Statistics with every `V_n` of dimension at most `1` (abelian anyons) are not non-abelian.
Catalogue: qt-def-non-abelian-anyon. -/
theorem ParticleStatistics.not_isNonAbelian_of_rank_le_one (S : ParticleStatistics (Fin 2 → ℝ) V)
    (h : ∀ n, Module.rank ℂ (V n) ≤ 1) : ¬ S.IsNonAbelian := by
  rintro ⟨n, hn⟩
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.1 (h n)
  have hs : ∀ A : V n ≃ₗᵢ[ℂ] V n, ∃ a : ℂ, ∀ x, A x = a • x := fun A => by
    obtain ⟨a, ha⟩ := hv₀ (A v₀)
    refine ⟨a, fun x => ?_⟩
    obtain ⟨r, rfl⟩ := hv₀ x
    rw [map_smul, ← ha, smul_comm]
  refine hn fun g g' => ?_
  obtain ⟨a, ha⟩ := hs (S.rep n g)
  obtain ⟨b, hb⟩ := hs (S.rep n g')
  show S.rep n g * S.rep n g' = S.rep n g' * S.rep n g
  refine LinearIsometryEquiv.ext fun x => ?_
  rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    Function.comp_apply, hb, ha, ha, hb, smul_smul, smul_smul, mul_comm]

end Statistics

section NonAbelianHelpers

/-- `n` distinct particles `(i, i)`, `i < n`, on the diagonal of the plane: a base configuration
of `C_n(ℝ²)`. -/
def planeDiagonalConfig (n : ℕ) : UnorderedConfigurationSpace (Fin n) (Fin 2 → ℝ) :=
  Quot.mk _ ⟨fun i _ => (i : ℝ), fun _ _ h =>
    Fin.ext (Nat.cast_injective (R := ℝ) (congrFun h 0))⟩

/-- Two unitaries acting by scalars commute. -/
theorem LinearIsometryEquiv.commute_of_forall_eq_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A B : E ≃ₗᵢ[ℂ] E} {a b : ℂ} (hA : ∀ x, A x = a • x)
    (hB : ∀ x, B x = b • x) : Commute A B := by
  show A * B = B * A
  refine LinearIsometryEquiv.ext fun x => ?_
  rw [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
    Function.comp_apply, hB x, hA (b • x), hA x, hB (a • x), smul_smul, smul_smul, mul_comm]

end NonAbelianHelpers

section NonAbelian

variable {V : ℕ → Type v} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℂ (V n)]
  [∀ n, CompleteSpace (V n)]

/-- Separating example: the trivial statistics on `V_n = ℂ²` (every loop of configurations acts as the
identity), at any base configurations, is not non-abelian: all its braid images are `{1}`,
abelian, although every `V_n` has dimension `2 > 1`.
Catalogue: qt-def-non-abelian-anyon. -/
theorem ParticleStatistics.trivialStats_not_isNonAbelian
    (c : ∀ n, UnorderedConfigurationSpace (Fin n) (Fin 2 → ℝ)) :
    ¬ (⟨c, fun _ => 1⟩ :
      ParticleStatistics (Fin 2 → ℝ) fun _ => EuclideanSpace ℂ (Fin 2)).IsNonAbelian := by
  rintro ⟨n, hn⟩
  exact hn fun g g' => by
    show Commute ((1 : _ →* _) g) ((1 : _ →* _) g')
    rw [MonoidHom.one_apply, MonoidHom.one_apply]

/-- Statistics whose braid images all commute, for every number of particles, are not
non-abelian.
Catalogue: qt-def-non-abelian-anyon. -/
theorem ParticleStatistics.not_isNonAbelian_of_commute (S : ParticleStatistics (Fin 2 → ℝ) V)
    (h : ∀ n g g', Commute (S.rep n g) (S.rep n g')) : ¬ S.IsNonAbelian :=
  fun ⟨n, hn⟩ => hn (h n)

/-- Statistics in which every loop acts by a phase `z` (`‖z‖ = 1`, a scalar unitary) are not
non-abelian: scalars commute.
Catalogue: qt-def-non-abelian-anyon. -/
theorem ParticleStatistics.not_isNonAbelian_of_scalar (S : ParticleStatistics (Fin 2 → ℝ) V)
    (h : ∀ n g, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, S.rep n g x = z • x) : ¬ S.IsNonAbelian :=
  S.not_isNonAbelian_of_commute fun n g g' =>
    (h n g).elim fun _ ha => (h n g').elim fun _ hb =>
      LinearIsometryEquiv.commute_of_forall_eq_smul ha.2 hb.2

/-- The dimensions `dim V_{2n} = 2^(n-1)` of the Moore–Read state do not alone make statistics
non-abelian: the trivial action on `V_m = ℂ^(2^(m/2 - 1))` has these dimensions and is not
non-abelian.
Catalogue: qt-def-non-abelian-anyon. -/
theorem ParticleStatistics.exists_rank_eq_two_pow_not_isNonAbelian :
    ∃ S : ParticleStatistics (Fin 2 → ℝ) fun m => EuclideanSpace ℂ (Fin (2 ^ (m / 2 - 1))),
      (∀ n, 1 ≤ n →
        Module.rank ℂ (EuclideanSpace ℂ (Fin (2 ^ (2 * n / 2 - 1)))) = 2 ^ (n - 1)) ∧
      ¬ S.IsNonAbelian := by
  refine ⟨⟨planeDiagonalConfig, fun _ => 1⟩, fun n _ => ?_, ?_⟩
  · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin,
      Nat.mul_div_cancel_left n two_pos, Nat.cast_pow, Nat.cast_ofNat]
  · refine ParticleStatistics.not_isNonAbelian_of_commute _ fun n g g' => ?_
    show Commute ((1 : _ →* _) g) ((1 : _ →* _) g')
    rw [MonoidHom.one_apply, MonoidHom.one_apply]

end NonAbelian

namespace ComplementaryLemmas.QubitLiquidSanity

open Set ComplementaryLemmas PreAbstractSimplicialComplex

/-- The ball of radius `0` about a simplex is its closed star. -/
theorem starBall_zero {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (σ : Finset ι) : starBall K σ 0 = K.star σ := rfl

/-- The ball of radius `1` about a simplex `s` contains every simplex that has a vertex in common
with `s`, in particular the triangles adjacent to a triangle. -/
theorem mem_starBall_one_of_inter_nonempty {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) {s t : Finset ι} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : (s ∩ t).Nonempty) : t ∈ (starBall K s 1).faces := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨hvs, hvt⟩ := Finset.mem_inter.1 hv
  exact ⟨ht, t, ht, subset_rfl, v, hvt,
    (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hvs) (Finset.singleton_nonempty v),
    by rwa [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hvs)]⟩

/-- In a complex of dimension at most `2` the closed star of a simplex `σ` never contains all the
qubits around a triangle `t`: the edge `f` of `t` opposite a vertex of `σ` lies in no second
triangle of the star. -/
theorem exists_edge_not_mem_star {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (hK : ∀ s ∈ K.faces, s.card ≤ 3) {σ t : Finset ι} (hσ : σ.Nonempty) (ht : t.card = 3)
    (hst : t ∈ (K.star σ).faces) :
    ∃ f ⊆ t, f.card = 2 ∧ ∀ t' ∈ (K.star σ).faces, t'.card = 3 → f ⊆ t' → t' = t := by
  obtain ⟨v, hv⟩ := hσ
  have key : ∀ u ∈ (K.star σ).faces, u.card = 3 → v ∈ u := fun u hu hc => by
    have h := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := σ) (s₂ := u))
      (hc ▸ hK _ hu.2)
    rw [h]
    exact Finset.mem_union_left _ hv
  refine ⟨t.erase v, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem (key t hst ht), ht],
    fun t' ht' hc hf => (Finset.eq_of_subset_of_card_le ?_ (hc.trans ht.symm).le).symm⟩
  rw [← Finset.insert_erase (key t hst ht)]
  exact Finset.insert_subset (key t' ht' hc) hf

/-- On a cone with apex `v` every ball contains `v`, and every ball of positive radius is
the whole cone. -/
lemma starBall_succ_eq_of_cone {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    {v : ι} (hv : ∀ s ∈ K.faces, insert v s ∈ K.faces) {σ : Finset ι} (hσ : σ ∈ K.faces) :
    ∀ r, {v} ∈ (starBall K σ r).faces ∧ starBall K σ (r + 1) = K := by
  have h0 : {v} ∈ K.faces :=
    (K.isRelLowerSet_faces (hv σ hσ)).2 (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty v)
  have key : ∀ r, {v} ∈ (starBall K σ r).faces → starBall K σ (r + 1) = K := fun r h =>
    PreAbstractSimplicialComplex.ext (Subset.antisymm (fun _ ht => ht.1) fun t ht =>
      ⟨ht, insert v t, hv t ht, Finset.subset_insert _ _, v, Finset.mem_insert_self _ _, h⟩)
  intro r
  induction r with
  | zero =>
    have h : {v} ∈ (starBall K σ 0).faces := ⟨h0, by
      rw [Finset.union_comm, ← Finset.insert_eq]; exact hv σ hσ⟩
    exact ⟨h, key 0 h⟩
  | succ r ih =>
    have h : {v} ∈ (starBall K σ (r + 1)).faces := by rw [ih.2]; exact h0
    exact ⟨h, key _ h⟩

/-- On a cone every ball of positive radius is everything, so for a positive range the Hamiltonian
is the sum of the operators that the rule assigns to the simplices of the whole complex. -/
theorem hamiltonian_of_cone (R : QubitLocalRule) (hR : R.range ≠ 0) {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) (v : Fin n)
    (hv : ∀ s ∈ K.faces, insert v s ∈ K.faces) :
    R.hamiltonian K = ∑ᶠ σ ∈ K.faces, R.rule K σ := by
  classical
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hR
  unfold QubitLocalRule.hamiltonian
  refine finsum_mem_congr rfl fun σ hσ => ?_
  have h : ∀ (L : PreAbstractSimplicialComplex (Fin n)) (hL : L = K)
      (h' : ∀ s ∈ L.faces, s.map (Function.Embedding.refl _) ∈ K.faces)
      (p : (K.dualGraph.edgeSet → Fin 2) → (K.dualGraph.edgeSet → Fin 2) → Prop)
      [∀ c c', Decidable (p c c')]
      (hp : ∀ c c', p c c' ↔ ∀ e ∉ Set.range (dualGraphHom
        (Function.Embedding.refl (Fin n)) h').mapEdgeSet, c e = c' e),
      (Matrix.of fun c c' => if p c c' then R.rule L σ
          (c ∘ (dualGraphHom (Function.Embedding.refl _) h').mapEdgeSet)
          (c' ∘ (dualGraphHom (Function.Embedding.refl _) h').mapEdgeSet)
        else 0) = R.rule K σ := by
    rintro L rfl h' p _ hp
    have hid : (dualGraphHom (Function.Embedding.refl (Fin n))
        h').mapEdgeSet = id := by
      funext e
      apply Subtype.ext
      show Sym2.map _ e.1 = e.1
      rw [show ⇑(dualGraphHom (Function.Embedding.refl (Fin n)) h') = id
        from funext fun t => Subtype.ext Finset.map_refl, Sym2.map_id, id]
    ext c c'
    rw [Matrix.of_apply, if_pos, hid]
    · rfl
    · rw [hp]
      intro e he
      exact absurd (by rw [hid]; exact ⟨e, rfl⟩) he
  refine h _ ?_ _ _ fun _ _ => Iff.rfl
  rw [hr]
  exact (starBall_succ_eq_of_cone K hv hσ r).2

/-- The tensor product of the `2 × 2` matrices `u e` over the qubits `e`. -/
def qubitProduct {Q : Type*} (u : Q → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Q → Fin 2) (Q → Fin 2) ℂ :=
  Matrix.of fun c c' => ∏ᶠ e, u e (c e) (c' e)

/-- A tensor product of Hermitian matrices is Hermitian. -/
lemma qubitProduct_isHermitian {Q : Type*} [Finite Q] {u : Q → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ e, (u e).IsHermitian) : (qubitProduct u).IsHermitian := by
  have := Fintype.ofFinite Q
  ext c c'
  rw [Matrix.conjTranspose_apply, qubitProduct, Matrix.of_apply, Matrix.of_apply,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, star_prod]
  exact Finset.prod_congr rfl fun e _ => (hu e).apply _ _

/-- Relabelling the qubits of a tensor product. -/
lemma qubitProduct_submatrix {Q Q' : Type*} (j : Q → Q') (hj : Function.Bijective j)
    (u : Q' → Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitProduct fun e => u (j e)).submatrix (· ∘ j) (· ∘ j) = qubitProduct u := by
  ext c c'
  exact finprod_eq_of_bijective j hj fun _ => rfl

/-- A tensor product with the factor `1` at all qubits outside the range of `j` is the
tensor product over the range extended by the identity. -/
lemma qubitProduct_extend {Q Q' : Type*} [Finite Q'] (j : Q → Q') (hj : Function.Injective j)
    (u : Q' → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ e ∉ Set.range j, u e = 1) (c c' : Q' → Fin 2)
    [Decidable (∀ e ∉ Set.range j, c e = c' e)] :
    (if ∀ e ∉ Set.range j, c e = c' e then qubitProduct (fun e => u (j e)) (c ∘ j) (c' ∘ j)
      else 0) = qubitProduct u c c' := by
  classical
  have := Fintype.ofFinite Q'
  have := Fintype.ofInjective j hj
  simp only [qubitProduct, Matrix.of_apply, finprod_eq_prod_of_fintype, Function.comp_apply]
  split_ifs with h
  · rw [← Finset.prod_image (s := Finset.univ) (g := j)
      (f := fun e => u e (c e) (c' e)) fun _ _ _ _ h => hj h]
    refine Finset.prod_subset (Finset.subset_univ _) fun e _ he => ?_
    have he' : e ∉ Set.range j := fun ⟨x, hx⟩ => he (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩)
    rw [hu e he', h e he', Matrix.one_apply_eq]
  · simp only [not_forall] at h
    obtain ⟨e, he, hne⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ e) (by rw [hu e he, Matrix.one_apply_ne hne])).symm

open Classical in
/-- The factors of the operators of the toric code on the dual graph of `L`: at a triangle `σ` the
matrix `σ^x` on the dual edges that end at `σ`, at a vertex `σ = {v}` the matrix `σ^z` on the dual
edges around `v`, that is, between triangles with the vertex `v`. -/
def toricCodeFactor {n : ℕ} (L : PreAbstractSimplicialComplex (Fin n)) (σ : Finset (Fin n))
    (e : L.dualGraph.edgeSet) : Matrix (Fin 2) (Fin 2) ℂ :=
  if σ.card = 3 then if ∃ t ∈ e.1, t.1 = σ then !![0, 1; 1, 0] else 1
  else if ∀ t ∈ e.1, σ ⊆ t.1 then !![1, 0; 0, -1] else 1

/-- The map of dual graphs of an inclusion of vertex sets is injective on dual edges. -/
lemma dualGraphHom_mapEdgeSet_injective {ι κ : Type*} (f : ι ↪ κ)
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (h : ∀ s ∈ K.faces, s.map f ∈ L.faces) :
    Function.Injective (dualGraphHom f h).mapEdgeSet :=
  SimpleGraph.Hom.mapEdgeSet.injective _ fun _ _ hst =>
    Subtype.ext (Finset.map_injective f (congrArg Subtype.val hst))

/-- The factors of the toric code do not depend on the labels of the vertices. -/
lemma toricCodeFactor_map {n m : ℕ} (f : Fin n ↪ Fin m) {L : PreAbstractSimplicialComplex (Fin n)}
    {L' : PreAbstractSimplicialComplex (Fin m)} (h : ∀ s ∈ L.faces, s.map f ∈ L'.faces)
    (σ : Finset (Fin n)) (e : L.dualGraph.edgeSet) :
    toricCodeFactor L' (σ.map f) ((dualGraphHom f h).mapEdgeSet e) =
      toricCodeFactor L σ e := by
  have h1 : (∃ t ∈ ((dualGraphHom f h).mapEdgeSet e).1,
      t.1 = σ.map f) ↔ ∃ t ∈ e.1, t.1 = σ := by
    constructor
    · rintro ⟨t, ht, hσ⟩
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 ht
      exact ⟨a, ha, Finset.map_injective f hσ⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, Sym2.mem_map.2 ⟨t, ht, rfl⟩, rfl⟩
  have h2 : (∀ t ∈ ((dualGraphHom f h).mapEdgeSet e).1,
      σ.map f ⊆ t.1) ↔ ∀ t ∈ e.1, σ ⊆ t.1 := by
    constructor
    · exact fun H t ht => Finset.map_subset_map.1 (H _ (Sym2.mem_map.2 ⟨t, ht, rfl⟩))
    · intro H t ht
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 ht
      exact Finset.map_subset_map.2 (H a ha)
  unfold toricCodeFactor
  rw [Finset.card_map]
  by_cases hσ : σ.card = 3
  · rw [if_pos hσ, if_pos hσ]
    by_cases h : ∃ t ∈ e.1, t.1 = σ
    · exact (if_pos (h1.2 h)).trans (if_pos h).symm
    · exact (if_neg fun h' => h (h1.1 h')).trans (if_neg h).symm
  · rw [if_neg hσ, if_neg hσ]
    by_cases h : ∀ t ∈ e.1, σ ⊆ t.1
    · exact (if_pos (h2.2 h)).trans (if_pos h).symm
    · exact (if_neg fun h' => h (h2.1 h')).trans (if_neg h).symm

/-- The toric code as a uniform local scheme of range `1`. -/
def toricCodeRule : QubitLocalRule where
  range := 1
  rule L σ := if σ.card = 3 ∨ σ.card = 1 then -qubitProduct (toricCodeFactor L σ) else 0
  rule_map e L L' h σ := by
    rw [Finset.card_map]
    split_ifs
    · rw [Matrix.submatrix_neg]
      refine congrArg _ ?_
      have h' : ∀ s ∈ L.faces, s.map e ∈ L'.faces := fun s hs => h ▸ ⟨s, hs, rfl⟩
      rw [← qubitProduct_submatrix (dualGraphHom e h').mapEdgeSet
        ⟨dualGraphHom_mapEdgeSet_injective e h',
          dualGraphHom_mapEdgeSet_surjective e h h'⟩]
      simp only [toricCodeFactor_map]
    · rfl
  rule_isHermitian L σ := by
    split_ifs
    · refine (qubitProduct_isHermitian fun e => ?_).neg
      unfold toricCodeFactor
      split_ifs <;> first
        | exact Matrix.isHermitian_one
        | ext a b; fin_cases a <;> fin_cases b <;> simp
    · exact Matrix.isHermitian_zero

/-- A dual edge of `K` between two triangles of a subcomplex `L` is a dual edge of `L`. -/
lemma mem_range_mapEdgeSet {ι : Type*} {L K : PreAbstractSimplicialComplex ι}
    (h : ∀ s ∈ L.faces, s.map (Function.Embedding.refl ι) ∈ K.faces) (e : K.dualGraph.edgeSet)
    (he : ∀ t ∈ e.1, t.1 ∈ L.faces) :
    e ∈ Set.range (dualGraphHom (Function.Embedding.refl ι)
      h).mapEdgeSet := by
  obtain ⟨x, hx⟩ := e
  induction x using Sym2.ind with
  | h a b =>
    have ha := he a (Sym2.mem_mk_left a b)
    have hb := he b (Sym2.mem_mk_right a b)
    rw [SimpleGraph.mem_edgeSet] at hx
    have hr : ∀ (t : {t // t ∈ K.faces ∧ t.card = 3}) (ht : t.1 ∈ L.faces),
        dualGraphHom (Function.Embedding.refl ι) h
          ⟨t.1, ht, t.2.2⟩ = t := fun t _ => Subtype.ext Finset.map_refl
    refine ⟨⟨s(⟨a.1, ha, a.2.2⟩, ⟨b.1, hb, b.2.2⟩), fun hab => hx.1 (Subtype.ext
      (congrArg (fun t => t.1) hab)), hx.2⟩, Subtype.ext ?_⟩
    exact congrArg₂ (fun x y => s(x, y)) (hr a ha) (hr b hb)

/-- On a complex `K` the term of `toricCodeRule` at a simplex is the operator of the whole
complex, for the ball of radius `1` contains all the dual edges at a triangle and all those around a
vertex. -/
lemma toricCodeRule_hamiltonian_eq {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    toricCodeRule.hamiltonian K = ∑ᶠ σ ∈ K.faces, toricCodeRule.rule K σ := by
  classical
  unfold QubitLocalRule.hamiltonian
  refine finsum_mem_congr rfl fun σ hσ => ?_
  ext c c'
  rw [Matrix.of_apply]
  by_cases hc : σ.card = 3 ∨ σ.card = 1
  · have h' : ∀ s ∈ (starBall K σ 1).faces, s.map (Function.Embedding.refl (Fin n)) ∈ K.faces :=
      fun s hs => by rw [Finset.map_refl]; exact starBall_faces_subset K σ 1 hs
    have hstar : ∀ v ∈ σ, {v} ∈ (starBall K σ 0).faces := fun v hv =>
      ⟨(K.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v),
        by rwa [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hv)]⟩
    have hball : ∀ t ∈ K.faces, ∀ v ∈ σ, v ∈ t → t ∈ (starBall K σ 1).faces := fun t ht v hv hvt =>
      ⟨ht, t, ht, subset_rfl, v, hvt, hstar v hv⟩
    have hu : ∀ e ∉ Set.range (dualGraphHom
        (Function.Embedding.refl (Fin n)) h').mapEdgeSet, toricCodeFactor K σ e = 1 := by
      intro e he
      by_contra hne
      refine he (mem_range_mapEdgeSet h' e ?_)
      unfold toricCodeFactor at hne
      split_ifs at hne with h3 hend haround
      · obtain ⟨x, hx⟩ := e
        obtain ⟨t, ht, rfl⟩ := hend
        obtain ⟨t', rfl⟩ := Sym2.mem_iff_exists.1 ht
        rw [SimpleGraph.mem_edgeSet] at hx
        obtain ⟨-, f, hf, hft, hft'⟩ := hx
        obtain ⟨v, hv⟩ := Finset.card_pos.1 (hf ▸ two_pos)
        intro u hu
        rcases Sym2.mem_iff.1 hu with rfl | rfl
        · exact hball _ u.2.1 v (hft hv) (hft hv)
        · exact hball _ u.2.1 v (hft hv) (hft' hv)
      · exact absurd rfl hne
      · obtain ⟨v, hv⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => by
          rw [h0] at hc; simp at hc)
        exact fun t ht => hball _ t.2.1 v hv (haround t ht hv)
      · exact absurd rfl hne
    have key := qubitProduct_extend _ (dualGraphHom_mapEdgeSet_injective _ h') _ hu c c'
    have hrule : ∀ L : PreAbstractSimplicialComplex (Fin n),
        toricCodeRule.rule L σ = -qubitProduct (toricCodeFactor L σ) := fun L => if_pos hc
    have hfac : (fun e => toricCodeFactor K σ ((dualGraphHom
        (Function.Embedding.refl (Fin n)) h').mapEdgeSet e)) =
          toricCodeFactor (starBall K σ 1) σ := by
      funext e
      have := toricCodeFactor_map (Function.Embedding.refl (Fin n)) h' σ e
      rwa [Finset.map_refl] at this
    rw [hfac] at key
    rw [hrule, hrule]
    refine Eq.trans ?_ (congrArg Neg.neg key)
    by_cases hp : ∀ e ∉ Set.range (dualGraphHom
        (Function.Embedding.refl (Fin n)) h').mapEdgeSet, c e = c' e
    · exact (if_pos hp).trans (congrArg Neg.neg (if_pos hp).symm)
    · exact (if_neg hp).trans (neg_zero.symm.trans (congrArg Neg.neg (if_neg hp).symm))
  · have hrule : ∀ L : PreAbstractSimplicialComplex (Fin n), toricCodeRule.rule L σ = 0 := fun L =>
      if_neg hc
    rw [hrule, hrule]
    exact ite_self _

/-- The Hamiltonian of the scheme `toricCodeRule` on any complex `K` is that of the toric code on
the dual graph of `K`: minus the sum of the products of the `σ^x` over the dual edges at the
triangles, minus the sum of the products of the `σ^z` over the dual edges around the vertices. -/
theorem toricCodeRule_hamiltonian {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    toricCodeRule.hamiltonian K =
      -(∑ᶠ t ∈ {t ∈ K.faces | t.card = 3}, qubitProduct (toricCodeFactor K t)) -
        ∑ᶠ v ∈ {v ∈ K.faces | v.card = 1}, qubitProduct (toricCodeFactor K v) := by
  have hfin : K.faces.Finite := Set.toFinite _
  rw [toricCodeRule_hamiltonian_eq, ← finsum_mem_neg_distrib _ (hfin.subset (Set.sep_subset _ _)),
    sub_eq_add_neg, ← finsum_mem_neg_distrib _ (hfin.subset (Set.sep_subset _ _)),
    ← finsum_mem_union (Set.disjoint_left.2 fun t ht ht' => by
      have := ht.2.symm.trans ht'.2; omega) (hfin.subset (Set.sep_subset _ _))
      (hfin.subset (Set.sep_subset _ _))]
  refine (finsum_mem_inter_support_eq' _ _ _ fun σ hσ => ?_).trans
    (finsum_mem_congr rfl fun σ hσ => if_pos (hσ.imp And.right And.right))
  have hc : σ.card = 3 ∨ σ.card = 1 := by
    by_contra hc
    exact hσ (if_neg hc)
  exact ⟨fun h => hc.imp (And.intro h) (And.intro h), fun h => h.elim And.left And.left⟩

end ComplementaryLemmas.QubitLiquidSanity

end
