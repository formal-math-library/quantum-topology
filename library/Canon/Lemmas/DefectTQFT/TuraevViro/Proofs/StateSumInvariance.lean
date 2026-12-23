import Canon.DefectTQFT.FusionStateSum.Bordism
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.Transport
import Canon.Lemmas.DefectTQFT.StateSum.ComplementaryBalls.Model
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.RimInvariance
import Canon.Lemmas.ShortProofs.TuraevViro.RelativeMoves.PatternIdentity
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismInvariance

/-!
# The Turaev–Viro state sum does not depend on the triangulation

The state sum of a triangulated bordism between triangulated surfaces depends only on the class of
the bordism and on the triangulations of the surfaces, for every finite semisimple spherical
category of non-zero dimension over any field.  It is a sum over labels and states at the middles
of the edges and triangles, with those on the boundary frozen, and such sums are invariant under
the moves of a triangulation inside a bordism.

## Main results

* `DefectTQFT.BordismTriangulation.stateSum_eq_of_mk_eq`: the invariance.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex Function StateSum
open FieldTheoryResults.RimSystem (IsRimFunctional edgePoint trianglePoint injective_edgePoint
  injective_trianglePoint)
open FieldTheoryResults.HQFTComparison (rimValue fintypeOrdEdge fintypeOrdTriangle fintypeOrdTetrahedron
  isChangeInvariant_rimValue)
open DefectTQFT.ComplementaryBalls (IsFinBasisModel exists_finBasisModel)
open scoped Manifold

universe u v₁ u₁

noncomputable section

namespace DefectTQFT

section Middles

variable {Z V : Type} [TopologicalSpace Z] [TopologicalSpace V] {Q : TriangulationB Z}
  {T : TriangulationB V} {i : Z → V} {κ : Fin Q.numVertices → Fin T.numVertices}
  (hκ : StrictMono κ) (hmem : ∀ s ∈ Q.faces, s.image κ ∈ T.faces)
  (happ : ∀ (y : Q.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ u, (y' : Fin T.numVertices → ℝ) (κ u) = (y : Fin Q.numVertices → ℝ) u) →
      T.toHomeomorph y' = i (Q.toHomeomorph y))

include hκ happ

/-- The middle of the image of an edge is the image of its middle. -/
theorem edgePoint_image {e : Q.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {e' : T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (he : e'.1 = (κ e.1.1, κ e.1.2)) : edgePoint T e' = i (edgePoint Q e) := by
  refine happ _ _ fun u => ?_
  have hf : (![e'.1.1, e'.1.2] : Fin 2 → Fin T.numVertices) = κ ∘ ![e.1.1, e.1.2] := by
    funext j
    rw [he]
    fin_cases j <;> rfl
  show (stdSimplex.map ![e'.1.1, e'.1.2] stdSimplex.barycenter : Fin T.numVertices → ℝ) (κ u) =
    (stdSimplex.map ![e.1.1, e.1.2] stdSimplex.barycenter : Fin Q.numVertices → ℝ) u
  simp only [hf, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, comp_apply,
    hκ.injective.eq_iff]

/-- The middle of the image of a triangle is the image of its middle. -/
theorem trianglePoint_image {f : Q.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    {f' : T.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    (he : f'.1 = (κ f.1.1, κ f.1.2.1, κ f.1.2.2)) :
    trianglePoint T f' = i (trianglePoint Q f) := by
  refine happ _ _ fun u => ?_
  have hf : (![f'.1.1, f'.1.2.1, f'.1.2.2] : Fin 3 → Fin T.numVertices) =
      κ ∘ ![f.1.1, f.1.2.1, f.1.2.2] := by
    funext j
    rw [he]
    fin_cases j <;> rfl
  show (stdSimplex.map ![f'.1.1, f'.1.2.1, f'.1.2.2] stdSimplex.barycenter :
      Fin T.numVertices → ℝ) (κ u) =
    (stdSimplex.map ![f.1.1, f.1.2.1, f.1.2.2] stdSimplex.barycenter : Fin Q.numVertices → ℝ) u
  simp only [hf, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, comp_apply,
    hκ.injective.eq_iff]

end Middles

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}} {N : ℕ}

/-- The labels and states at the middles of the edges and triangles of a triangulated space,
carried into another one, are those of a colouring. -/
def IsColouringAt {Z V : Type} [TopologicalSpace Z] {Q : TriangulationB Z} (i : Z → V)
    (c : Colouring k S Q.complex.toPreAbstractSimplicialComplex fun _ =>
      (Finset.univ : Finset (Fin n)))
    (χ : V → Fin n) (s : V → Fin N) : Prop :=
  (∀ e, χ (i (edgePoint Q e)) = (c.1 e).1) ∧ ∀ f, (s (i (trianglePoint Q f)) : ℕ) = c.2 f

/-- Read on a larger triangulation, the labels and states are those of the colouring if this is the
restriction. -/
theorem isColouringAt_extend_iff {Z V : Type} [TopologicalSpace Z] [TopologicalSpace V]
    {Q : TriangulationB Z} {T : TriangulationB V} {i : Z → V}
    {κ : Fin Q.numVertices → Fin T.numVertices} (hκ : StrictMono κ)
    (hmem : ∀ s ∈ Q.faces, s.image κ ∈ T.faces)
    (happ : ∀ (y : Q.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ u, (y' : Fin T.numVertices → ℝ) (κ u) = (y : Fin Q.numVertices → ℝ) u) →
        T.toHomeomorph y' = i (Q.toHomeomorph y))
    (c : Colouring k S T.complex.toPreAbstractSimplicialComplex fun _ =>
      (Finset.univ : Finset (Fin n)))
    (c₀ : Colouring k S Q.complex.toPreAbstractSimplicialComplex fun _ =>
      (Finset.univ : Finset (Fin n)))
    {l : T.complex.toPreAbstractSimplicialComplex.OrdEdge → Fin n} (hl : ∀ e, l e = (c.1 e).1)
    {s : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → Fin N}
    (hs : ∀ f, (s f : ℕ) = c.2 f) (b : V → Fin n) (b' : V → Fin N) :
    IsColouringAt i c₀ (extend (edgePoint T) l b) (extend (trianglePoint T) s b') ↔
      Restricts κ c c₀ := by
  refine and_congr ⟨fun h e e' he => ?_, fun h e => ?_⟩ ⟨fun h f f' hf => ?_, fun h f => ?_⟩
  · rw [← hl, ← h e, ← edgePoint_image hκ happ he, (injective_edgePoint T).extend_apply]
  · let e' : T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
      ⟨(κ e.1.1, κ e.1.2), hκ e.2.1, by simpa [Finset.image_insert] using hmem _ e.2.2⟩
    rw [← edgePoint_image hκ happ (e := e) (e' := e') rfl, (injective_edgePoint T).extend_apply, hl]
    exact h e e' rfl
  · rw [← hs, ← h f, ← trianglePoint_image hκ happ hf, (injective_trianglePoint T).extend_apply]
  · let f' : T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
      ⟨(κ f.1.1, κ f.1.2.1, κ f.1.2.2), hκ f.2.1, hκ f.2.2.1,
        by simpa [Finset.image_insert] using hmem _ f.2.2.2⟩
    rw [← trianglePoint_image hκ happ (f := f) (f' := f') rfl,
      (injective_trianglePoint T).extend_apply, hs]
    exact h f f' rfl

namespace BordismTriangulation

variable {X Y : BordismB.ClosedOrientedManifold 2} {W W' : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

open Classical in
/-- The indicator of two colourings of the ends at their middles. -/
def endsIndicator (N : ℕ) (W : BordismB X Y) (c₁ : τ₁.Colouring k S) (c₂ : τ₂.Colouring k S)
    (χ : W.carrier → Fin n) (s : W.carrier → Fin N) : k :=
  if IsColouringAt W.inEnd c₁ χ s ∧ IsColouringAt W.outEnd c₂ χ s then 1 else 0

/-- The indicator sees the boundary only. -/
theorem isRimFunctional_endsIndicator (c₁ : τ₁.Colouring k S) (c₂ : τ₂.Colouring k S) :
    IsRimFunctional ((𝓡∂ 3).boundary W.carrier) (endsIndicator N W c₁ c₂) := by
  intro χ χ' s s' h h'
  have h₁ : ∀ x, W.inEnd x ∈ (𝓡∂ 3).boundary W.carrier := fun x =>
    W.boundary_eq.symm ▸ Or.inl ⟨(Manifold.halfLineMk 0, x), by simp [Manifold.halfLineMk], rfl⟩
  have h₂ : ∀ x, W.outEnd x ∈ (𝓡∂ 3).boundary W.carrier := fun x =>
    W.boundary_eq.symm ▸ Or.inr ⟨(Manifold.halfLineMk 0, x), by simp [Manifold.halfLineMk], rfl⟩
  unfold endsIndicator IsColouringAt
  simp only [h (h₁ _), h (h₂ _), h' (h₁ _), h' (h₂ _)]
  congr

variable (t : BordismTriangulation W τ₁ τ₂)

open Classical in
/-- **The state sum as a sum over labels and states at the middles**, those on the boundary
frozen. -/
theorem sum_colouring_eq_rimValue [Nonempty (Fin n)] [Nonempty (Fin N)]
    {M : LabelModel.{u, 0, 0, v₁} k (Fin n) (Fin N)} (hM : IsFinBasisModel (fun j => (S j).2) M)
    (c₁ : τ₁.Colouring k S) (c₂ : τ₂.Colouring k S) (D : k) :
    D⁻¹ ^ t.toTriangulation.numVertices *
        (∑ c : t.Colouring k S, if Restricts t.inVertex c c₁ ∧ Restricts t.outVertex c c₂ then
          (∏ᶠ e, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)) *
            ∏ᶠ σ, (StateSum.categoryModel k C).tetrahedronWeight
              (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d))
              (t.toTriangulation.signedOrderings fun s => -t.sign s) (fun e => S (c.1 e).1) c.2 σ
        else 0) =
      rimValue M.gp M.gn (fun _ : PUnit.{1} => Finset.univ) (fun _ _ _ => Finset.univ) M.d D
        (endsIndicator N W c₁ c₂) t.toTriangulation t.sign fun _ _ => PUnit.unit := by
  set K := t.toTriangulation.complex.toPreAbstractSimplicialComplex
  unfold rimValue
  refine congrArg _ ?_
  simp only [Fintype.piFinset_univ, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let j : t.Colouring k S → (K.OrdEdge → Fin n) × (K.OrdTriangle → Fin N) :=
    fun c => (fun e => (c.1 e).1,
      fun f => Fin.castLE (hM.rank_le (c.1 f.edge0).1 (c.1 f.edge1).1 (c.1 f.edge2).1) (c.2 f))
  have hj : Function.Injective j := by
    rintro ⟨ℓ, s⟩ ⟨ℓ', s'⟩ h
    obtain rfl : ℓ = ℓ' := funext fun e => Subtype.ext (congrFun (congrArg Prod.fst h) e)
    refine Sigma.ext rfl (heq_of_eq (funext fun f => ?_))
    exact Fin.ext (congrArg (fun x : Fin N => (x : ℕ)) (congrFun (congrArg Prod.snd h) f))
  refine Fintype.sum_of_injective j hj _ _ (fun p hp => ?_) fun c => ?_
  · obtain ⟨f, hf⟩ : ∃ f : K.OrdTriangle, Module.finrank k
        ((S (p.1 f.edge1) : C) ⟶ (S (p.1 f.edge0) : C) ⊗ (S (p.1 f.edge2) : C)) ≤ (p.2 f : ℕ) := by
      by_contra! hlt
      exact hp ⟨⟨fun e => ⟨p.1 e, Finset.mem_univ _⟩, fun f => ⟨p.2 f, hlt f⟩⟩,
        Prod.ext rfl (funext fun f => Fin.ext rfl)⟩
    obtain ⟨q, hq, hfq, hcard⟩ := t.toTriangulation.exists_tetrahedron_superset f.verts_mem
    obtain ⟨w, hwq, hwf⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (hcard.symm ▸ f.card_verts.symm ▸ (by decide) : f.verts.card < q.card)
    obtain ⟨σ, -, hσ⟩ := exists_tetrahedron_of_insert f hwf
      ((t.toTriangulation.complex.isRelLowerSet_faces hq).2 (Finset.insert_subset hwq hfq)
        (Finset.insert_nonempty _ _))
    rw [Finset.prod_eq_zero (Finset.mem_univ σ)
      (hM.weight_eq_zero _ p.1 p.2 hσ hf), mul_zero, mul_zero]
  · have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
    have hin := isColouringAt_extend_iff (i := W.inEnd) t.strictMono_inVertex t.inVertex_mem
      (fun y y' hy => t.inVertex_apply y y' _ h0 hy) c c₁ (l := (j c).1) (fun _ => rfl)
      (s := (j c).2) fun _ => rfl
    have hout := isColouringAt_extend_iff (i := W.outEnd) t.strictMono_outVertex t.outVertex_mem
      (fun y y' hy => t.outVertex_apply y y' _ h0 hy) c c₂ (l := (j c).1) (fun _ => rfl)
      (s := (j c).2) fun _ => rfl
    unfold endsIndicator
    simp only [hin, hout]
    split_ifs
    · rw [one_mul, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
      exact congrArg₂ _ (Finset.prod_congr rfl fun e _ => (hM.d_eq _).symm)
        (Finset.prod_congr rfl fun σ _ => hM.weight_eq _ _ _ _ (fun _ => rfl) σ)
    · rw [zero_mul, mul_zero]

/-- **The state sum depends only on the class of the bordism and the triangulations of the
ends.** -/
theorem stateSum_eq_of_mk_eq (h : BordismB.Hom.mk W = BordismB.Hom.mk W')
    (hD : IsAdditiveSpherical.categoryDim k C ≠ 0) (t' : BordismTriangulation W' τ₁ τ₂) :
    t.stateSum S = t'.stateSum S := by
  classical
  suffices H : ∀ t' : BordismTriangulation W τ₁ τ₂, t.stateSum S = t'.stateSum S by
    obtain ⟨ψ, hψ, ⟨ε₁, hε₁, hin⟩, ε₂, hε₂, hout⟩ := Quotient.exact h.symm
    exact H (t'.transport ψ hψ (fun p hp => hin p (lt_of_eq_of_lt hp hε₁))
      fun p hp => hout p (lt_of_eq_of_lt hp hε₂))
  intro t'
  ext c₂ c₁
  unfold stateSum
  split_ifs with hC
  swap
  · rfl
  obtain ⟨hC, hS⟩ := hC
  obtain ⟨i, ⟨e⟩, -⟩ := hS (𝟙_ C) IsAdditiveSpherical.algebraMap_bijective
  obtain ⟨N, M, D, hM, hstar, h23, h14, hdim⟩ := exists_finBasisModel (S := fun i => (S i : C)) hC
    (fun i => (S i).2) (fun i j ⟨f⟩ => (hS _ (S i).2).unique ⟨Iso.refl _⟩ ⟨f⟩)
    fun Y hY => (hS Y hY).exists
  have : Nonempty (Fin n) := ⟨i⟩
  have : Nonempty (Fin N) := by
    let f : (S i : C) ≅ S i ⊗ S i := e.symm ≪≫ (λ_ (𝟙_ C)).symm ≪≫ (e ⊗ᵢ e)
    have : Nontrivial (End (S i : C)) := (S i).2.injective.nontrivial
    have := IsAdditiveSpherical.finite_hom (k := k) (S i : C) (S i ⊗ S i)
    have hf : f.hom ≠ 0 := fun h0 => one_ne_zero (α := End (S i : C)) <|
      f.hom_inv_id.symm.trans (by rw [h0, Limits.zero_comp])
    have : Nontrivial ((S i : C) ⟶ S i ⊗ S i) := ⟨_, _, hf⟩
    exact Fin.pos_iff_nonempty.1 (Module.finrank_pos.trans_le (hM.rank_le i i i))
  have hid := fun (P : Finset (Fin 5)) (hP : P.Nonempty) (hP' : Pᶜ.Nonempty) =>
    ShortProofs.TuraevViroRelative.isPatternIdentity_labelModel (G := PUnit.{1}) D hstar h23 h14
      hdim hD hP hP'
  have hΦ := isRimFunctional_endsIndicator (N := N) (W := W) c₁ c₂
  rw [sum_colouring_eq_rimValue t hM, sum_colouring_eq_rimValue t' hM,
    FieldTheoryResults.Orbifold.eq_of_isChangeInvariant
      (isChangeInvariant_rimValue hΦ (fun _ => Finset.univ_nonempty) hid) t' t]

end BordismTriangulation

end DefectTQFT

end
