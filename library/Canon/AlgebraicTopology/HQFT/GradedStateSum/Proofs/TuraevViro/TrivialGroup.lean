/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.CollaredMatrix
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Filling
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Mark
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TriangulatedBoundary
import Canon.Lemmas.DefectTQFT.HQFT.BasisReps
import Canon.Lemmas.DefectTQFT.HQFT.KernelProjection

/-!
# Fillings over a trivial group

Over a trivial group a triangulation of a surface is a mark and the value of a filling is a sum
over the simple objects and the bases of the state spaces, with the coefficients of Barrett and
Westbury's model.  The projection of a mark is the value of a filling of the cylinder.

## Main statements

* `HQFT.StateSum.Mark.ofTriangulation`
* `HQFT.StateSum.Mark.isoOfTriangulation`
* `HQFT.StateSum.Mark.colEquivSimples`
* `HQFT.StateSum.Filling.ofTriangulation`
* `HQFT.StateSum.Filling.edgeWeight_simples`
* `HQFT.StateSum.Filling.value_ofFamily`
* `HQFT.StateSum.CollarLaws.exists_cylValue_eq_idem`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Matrix
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A triangulation of an X-surface of class `C¹` is a mark, with some paths. -/
def Mark.ofTriangulation (M : XManifold.{u} X x 2) (T : TriangulationB M.M)
    (hT : T.IsOfClass (𝓡 2) 1) : Mark x M :=
  ⟨T, hT, fun v => (joined_charMap_basepoint M (T.vertex v)).somePath⟩

/-- A trivial fundamental group leaves one homotopy class of paths to the base point. -/
theorem homotopic_of_subsingleton [Subsingleton G] (φ : FundamentalGroup.Concat X x ≃* G) {a : X}
    (p q : Path a x) : p.Homotopic q := by
  have h : (Path.Homotopic.Quotient.mk (p.symm.trans q)) = Path.Homotopic.Quotient.mk (.refl x) :=
    congrArg FundamentalGroup.toPath (MulOpposite.op_injective
      (φ.injective (Subsingleton.elim (φ (FundamentalGroup.Concat.mk (p.symm.trans q)))
        (φ (FundamentalGroup.Concat.mk (.refl x))))))
  refine Path.Homotopic.Quotient.eq.1 ?_
  calc Path.Homotopic.Quotient.mk p
      = (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (p.symm.trans q)) := by
        rw [h, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    _ = Path.Homotopic.Quotient.mk q := by
        rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.refl_trans]

/-- Over a trivial group a renaming of the vertices that carries one triangulation to the other
is an isomorphism of marks, whatever their paths. -/
def Mark.isoOfTriangulation [Subsingleton G] (φ : FundamentalGroup.Concat X x ≃* G)
    {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}
    (e : Fin m.T.numVertices ≃ Fin m'.T.numVertices)
    (hlt : ∀ u v, u < v → {u, v} ∈ m.T.faces → e u < e v)
    (hmem : ∀ s : Finset (Fin m.T.numVertices), s.image e ∈ m'.T.faces ↔ s ∈ m.T.faces)
    (happly : ∀ (y : m.T.complex.stdRealization) (y' : m'.T.complex.stdRealization),
      (∀ v, (y' : Fin m'.T.numVertices → ℝ) (e v) = (y : Fin m.T.numVertices → ℝ) v) →
        m'.T.toHomeomorph y' = f.toDiffeomorph (m.T.toHomeomorph y)) : Mark.Iso f m m' where
  e := e
  lt := hlt
  mem_iff := hmem
  apply := happly
  path v := ⟨((f.charMap_comp _).symm).trans (congrArg N.charMap
      (vertex_eq_apply (f := ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩) happly e.injective
        v).symm),
    homotopic_of_subsingleton φ _ _⟩

/-- Over a trivial group a label is one of the neutral representatives. -/
def Mark.edgeEquivSimples [Subsingleton G] (R : Reps k γ) {M : XManifold.{u} X x 2} (m : Mark x M) :
    m.EdgeColouring φ R ≃ (m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → Fin (R.n 1)) :=
  Equiv.piCongrRight fun _ => finCongr (congrArg R.n (Subsingleton.elim _ 1))

/-- Over a trivial group the label of an edge is the neutral representative of its number. -/
theorem Mark.label_eq_simples [Subsingleton G] (R : Reps k γ) {M : XManifold.{u} X x 2}
    (m : Mark x M) (ℓ : m.EdgeColouring φ R)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    m.label φ R ℓ e = ⟨1, m.edgeEquivSimples R ℓ e⟩ :=
  Sigma.ext (Subsingleton.elim _ _)
    ((Fin.heq_ext_iff (congrArg R.n (Subsingleton.elim _ _))).2 rfl)

/-- Over a trivial group a colouring of a mark numbers a representative on every edge and a state
of every triangle. -/
def Mark.colEquivSimples [Subsingleton G] (R : Reps k γ) {M : XManifold.{u} X x 2} (m : Mark x M) :
    m.Col φ R ≃ Σ ℓ : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → Fin (R.n 1),
      ∀ t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        Fin (R.rank ⟨1, ℓ t.edge0⟩ ⟨1, ℓ t.edge1⟩ ⟨1, ℓ t.edge2⟩) :=
  Equiv.sigmaCongr (m.edgeEquivSimples R) fun ℓ => Equiv.piCongrRight fun t =>
    finCongr (by rw [m.label_eq_simples R, m.label_eq_simples R, m.label_eq_simples R])

/-- A triangulation of an X-cobordism with signs that extends the triangulations of two marks is
a filling, with paths that extend those of the marks. -/
def Filling.ofTriangulation [PathConnectedSpace X] {W : XCobordism.{u} X x 2}
    (m₀ : Mark x W.xBase₀) (m₁ : Mark x W.xBase₁) (T : TriangulationB W.W)
    (hT : T.IsOfClass (𝓡∂ 3) 1) (sign : T.Simplex 3 → ℤˣ)
    (hsign : Manifold.IsFundamentalCycle W.orientation.toOrientation (T.signedChain sign))
    (ι₀ : Fin m₀.T.numVertices → Fin T.numVertices) (ι₁ : Fin m₁.T.numVertices → Fin T.numVertices)
    (hi₀ : Function.Injective ι₀) (hi₁ : Function.Injective ι₁)
    (hlt₀ : ∀ u v, u < v → {u, v} ∈ m₀.T.faces → ι₀ u < ι₀ v)
    (hlt₁ : ∀ u v, u < v → {u, v} ∈ m₁.T.faces → ι₁ u < ι₁ v)
    (hmem₀ : ∀ s ∈ m₀.T.faces, s.image ι₀ ∈ T.faces)
    (hmem₁ : ∀ s ∈ m₁.T.faces, s.image ι₁ ∈ T.faces)
    (happly₀ : ∀ (y : m₀.T.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι₀ v) = (y : Fin m₀.T.numVertices → ℝ) v) →
        T.toHomeomorph y' = W.incl₀ (m₀.T.toHomeomorph y))
    (happly₁ : ∀ (y : m₁.T.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι₁ v) = (y : Fin m₁.T.numVertices → ℝ) v) →
        T.toHomeomorph y' = W.incl₁ (m₁.T.toHomeomorph y)) :
    Filling W m₀ m₁ :=
  have h₀ : ∀ a, W.incl₀ (m₀.T.vertex a) = T.vertex (ι₀ a) := fun a =>
    (vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) happly₀ hi₀ a).symm
  have h₁ : ∀ b, W.incl₁ (m₁.T.vertex b) = T.vertex (ι₁ b) := fun b =>
    (vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) happly₁ hi₁ b).symm
  have hp := exists_paths_extending m₀ m₁ hi₀ hi₁ (fun a => congrArg W.charMap (h₀ a))
    (fun b => congrArg W.charMap (h₁ b)) fun a b h => Sum.inl_ne_inr
      (W.isClosedEmbedding_sumElim_incl.injective (a₁ := Sum.inl _) (a₂ := Sum.inr _)
        ((h₀ a).trans ((congrArg T.vertex h).trans (h₁ b).symm)))
  { T := T
    isOfClass := hT
    sign := sign
    isFundamentalCycle := hsign
    ι₀ := ι₀
    ι₁ := ι₁
    injective₀ := hi₀
    injective₁ := hi₁
    lt₀ := hlt₀
    lt₁ := hlt₁
    mem₀ := hmem₀
    mem₁ := hmem₁
    apply₀ := happly₀
    apply₁ := happly₁
    path := hp.choose
    path₀ := fun a => ⟨congrArg W.charMap (h₀ a), hp.choose_spec.1 a⟩
    path₁ := fun b => ⟨congrArg W.charMap (h₁ b), hp.choose_spec.2 b⟩ }

variable (φ)

open Classical in
/-- Over a trivial group the weight of a label on an edge: at the incoming base it freezes the
number of the colouring with weight one, at the outgoing base with the dimension, and elsewhere
it is the dimension. -/
theorem Filling.edgeWeight_simples [Subsingleton G] (R : Reps k γ) {W : XCobordism.{u} X x 2}
    {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (F : Filling W m₀ m₁) (c₀ : m₀.Col φ R)
    (c₁ : m₁.Col φ R) (u v : Fin F.T.numVertices) (i : Fin (R.n 1)) :
    F.edgeWeight φ R c₀ c₁ u v ⟨1, i⟩ =
      Function.extend
        (fun e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
          (F.ι₀ e.1.1, F.ι₀ e.1.2))
        (fun e => if i = (m₀.colEquivSimples R c₀).1 e then 1 else 0)
        (Function.extend
          (fun e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge =>
            (F.ι₁ e.1.1, F.ι₁ e.1.2))
          (fun e => if i = (m₁.colEquivSimples R c₁).1 e then R.weight ⟨1, i⟩ else 0)
          fun _ => R.weight ⟨1, i⟩) (u, v) := by
  have h : ∀ {M : XManifold.{u} X x 2} (m : Mark x M) (c : m.Col φ R)
      (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge),
      ((⟨1, i⟩ : R.Label) = m.label φ R c.1 e) ↔ i = (m.colEquivSimples R c).1 e := fun m c e => by
    rw [m.label_eq_simples R]
    exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2,
      fun h => congrArg (Sigma.mk (1 : G)) h⟩
  unfold Filling.edgeWeight
  refine (Function.apply_extend (fun f : R.Label → k => f ⟨1, i⟩) _ _ _).trans (congrFun ?_ _)
  refine congrArg₂ (Function.extend _) (funext fun e => if_congr (h _ _ e) rfl rfl) ?_
  funext p
  rw [Function.comp_apply]
  refine (Function.apply_extend (fun f : R.Label → k => f ⟨1, i⟩) _ _ p).trans (congrFun ?_ p)
  exact congrArg₂ (Function.extend _) (funext fun e => if_congr (h _ _ e) rfl rfl)
    (funext fun _ => if_pos (Subsingleton.elim _ _))

open Classical in
/-- **Over a trivial group the value of a filling is a sum over the simple objects and the bases
of the state spaces.** -/
theorem Filling.value_ofFamily [Subsingleton G] (hγ : γ.IsGFusion k) {n : G → ℕ}
    {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
    (F : Filling W m₀ m₁) (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS))
    (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) :
    F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ =
      (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ (F.T.numVertices - m₀.T.numVertices) *
        ∑ᶠ ℓ : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge → Fin (n 1),
          (∑ᶠ s : ∀ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
              Fin (Module.finrank k (S 1 (ℓ t.edge1) ⟶ S 1 (ℓ t.edge0) ⊗ S 1 (ℓ t.edge2))),
            (∏ᶠ σ : F.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
              (_root_.StateSum.categoryModel k C).tetrahedronWeight
                (fun a b c => Module.finBasis k ((_root_.StateSum.categoryModel k C).H a b c))
                (F.T.signedOrderings fun s => -F.sign s)
                (fun e => ⟨S 1 (ℓ e), (hS 1).end_scalar (ℓ e)⟩) s σ) *
              ∏ᶠ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
                F.triangleWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ t.1.1 t.1.2.1 t.1.2.2 (s t)) *
            ∏ᶠ e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
              F.edgeWeight φ (Reps.ofFamily hγ n S hS) c₀ c₁ e.1.1 e.1.2 ⟨1, ℓ e⟩ := by
  refine congrArg _ (Reps.positionalSum_ofFamily hγ hS (fun t => ?_) _ _ _)
  obtain ⟨s, hs, hts, hcard⟩ := F.T.exists_tetrahedron_superset t.verts_mem
  obtain ⟨w, hws, hwt⟩ : ∃ w ∈ s, w ∉ t.verts := by
    by_contra h
    push Not at h
    have := Finset.card_le_card h
    rw [t.card_verts, hcard] at this
    omega
  obtain ⟨σ, -, hσ⟩ := exists_tetrahedron_of_insert t hwt
    ((F.T.complex.isRelLowerSet_faces hs).2
      (Finset.insert_subset hws hts) (Finset.insert_nonempty _ _))
  exact ⟨σ, hσ⟩

variable {φ} {R : Reps k γ}

open Classical in
/-- The projection of a mark is the value of a filling of the cylinder. -/
theorem CollarLaws.exists_cylValue_eq_idem (L : CollarLaws.{u} φ R) {M : XManifold.{u} X x 2}
    (m : Mark x M) :
    ∃ F : Filling M.cylinderCobordism m m, cylValue φ R F = m.idem φ R := by
  obtain ⟨F, hF⟩ := L.collar m
  obtain ⟨F', hF'⟩ := L.exists_value_eq_mul_pow F 4
  refine ⟨F', hF'.trans ?_⟩
  rw [show F.value φ R = m.collarValue φ R from hF, Mark.idem]
  exact (pow_succ' (m.collarValue φ R : Matrix (m.Col φ R) (m.Col φ R) k) 4).symm

end HQFT.StateSum

end
