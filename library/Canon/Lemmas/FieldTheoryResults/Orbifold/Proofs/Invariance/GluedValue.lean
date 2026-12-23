/-
The value of a glued system with weights is the value of a triangulation.
-/
import Canon.DefectTQFT.Proofs.PL.BoundaryFan
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Value
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedUnstar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeNumbering
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# Values of glued systems are values of triangulations

When three patterns have weighted balls and a tetrahedron has weighted pillows, there are moves
that keep values and free faces.  A system of the tetrahedra of a triangulation whose boundary
is carried by a set of vertices has a value of the triangulation.  So a glued system in a closed
bordism has the value of a triangulation.

## Main results

* `FieldTheoryResults.Orbifold.hasMove_glued`: the moves of the subdivisions.
* `FieldTheoryResults.Orbifold.isWeighting_iff_isCentreWeighting`,
  `FieldTheoryResults.Orbifold.vertexFactor_eq_systemFactor`: the weights of such a system.
* `FieldTheoryResults.Orbifold.isReindex_ofTriangulation`: a system of the tetrahedra of a triangulation.
* `FieldTheoryResults.Orbifold.mem_stateSet_of_simplices`: it has the value of the triangulation.
* `FieldTheoryResults.Orbifold.exists_mem_stateSet`: the triangulation with the value.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem AbstractSimplicialComplex
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- When a set of vertices carries the boundary, the weight of a simplex is that of each of its
inside points. -/
theorem boundaryWeight_eq_pointWeight {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] {T : TriangulationB M}
    {B₀ : Finset (Fin T.numVertices)} (hB₀ : IsBoundaryVertexSet (m := 2) T B₀)
    {e : Finset (Fin T.numVertices)} (z : T.complex.stdRealization)
    (hz : ∀ i, (z : Fin T.numVertices → ℝ) i ≠ 0 ↔ i ∈ e) :
    boundaryWeight T e = pointWeight ((𝓡∂ (2 + 1)).boundary M) (T.toHomeomorph z) := by
  classical
  refine if_congr ⟨fun h => h z ⟨T.complex.realization_subset_stdSimplex z.2, fun i hi =>
    not_not.1 fun h0 => hi ((hz i).1 h0)⟩, fun h y hy => ?_⟩ rfl rfl
  exact (hB₀ y).2 fun i hi => (hB₀ z).1 h i ((hz i).2 (not_not.1 fun hn => hi (hy.2 i hn)))

/-- The weight of a vertex is that of its point. -/
theorem boundaryWeight_singleton {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (T : TriangulationB M) (v : Fin T.numVertices) :
    boundaryWeight T {v} = pointWeight ((𝓡∂ (2 + 1)).boundary M) (T.vertex v) := by
  classical
  refine if_congr ⟨fun h => h (T.complex.vertex v)
    ⟨T.complex.realization_subset_stdSimplex (T.complex.vertex v).2, fun i hi => ?_⟩,
    fun h z hz => ?_⟩ rfl rfl
  · rw [AbstractSimplicialComplex.vertex_apply]
    exact if_neg fun e => hi (Finset.mem_singleton.2 e)
  · obtain rfl : z = T.complex.vertex v := Subtype.ext (funext fun i => by
      rw [AbstractSimplicialComplex.vertex_apply]
      split_ifs with hi
      · subst hi
        exact (Finset.sum_eq_single i (fun j _ hj => hz.2 j (by simpa using hj))
          (by simp)).symm.trans hz.1.2
      · exact hz.2 i (by simpa using hi))
    exact h

/-- Without boundary the empty set of vertices carries it. -/
theorem isBoundaryVertexSet_empty {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (T : TriangulationB M)
    (hclosed : (𝓡∂ (2 + 1)).boundary M = ∅) : IsBoundaryVertexSet (m := 2) T ∅ := fun y =>
  iff_of_false (fun h => notMem_empty _ (hclosed.subset h)) fun h => by
    have h0 : ∀ i, (y : Fin T.numVertices → ℝ) i = 0 := fun i =>
      by_contra fun hi => Finset.notMem_empty i (h i hi)
    have h1 := (T.complex.realization_subset_stdSimplex y.2).2
    simp [h0] at h1

section Vertices

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {S : TriangulationB W}
  {σ : Fin T.card ≃ S.Simplex 3}

/-- **The vertices of a system of the tetrahedra of a triangulation** are its vertices. -/
theorem vertexPoints_eq_image [DecidableEq W] (hσ : ∀ t, (σ t).toSingular = T.cell t)
    (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1) :
    vertexPoints T = Finset.univ.image S.vertex := by
  classical
  have hP : ∀ t a, T.cell t (stdSimplex.vertex a) = S.vertex ((σ t).vertex a) := fun t a => by
    rw [← hσ t]
    refine congrArg S.toHomeomorph (Subtype.ext ?_)
    show (stdSimplex.map (σ t).vertex (stdSimplex.vertex a) : Fin S.numVertices → ℝ) = _
    rw [stdSimplex.map_vertex, stdSimplex.vertex_coe]
    refine funext fun v => ?_
    rw [AbstractSimplicialComplex.vertex_apply]
    simp [Pi.single_apply]
  ext x
  simp only [mem_vertexPoints, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, a, rfl⟩
    exact ⟨_, (hP t a).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨t, ht⟩ := hcover {v} (S.singleton_mem v)
    have : v ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact ht (Finset.mem_singleton_self v)
    obtain ⟨a, rfl⟩ := this
    exact ⟨t, a, hP t a⟩

end Vertices

section Weights

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  {T : TetraSystem W ((𝓡∂ (2 + 1)).boundary W)} {S : TriangulationB W}
  {B₀ : Finset (Fin S.numVertices)} (hB₀ : IsBoundaryVertexSet (m := 2) S B₀)
  {σ : Fin T.card ≃ S.Simplex 3} (hσ : ∀ t, (σ t).toSingular = T.cell t)
  (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1)
include hB₀ hσ hcover

/-- **The weightings of a system of the tetrahedra of a triangulation** are its weightings. -/
theorem isWeighting_iff_isCentreWeighting {w : Fin T.card → Fin 4 → Fin 4 → ℕ} :
    IsWeighting S (fun s => w (σ.symm s)) ↔ IsCentreWeighting T w := by
  classical
  suffices key : ∀ (e : S.Simplex 1) (t₀ : Fin T.card) (a b : Fin 4), a < b →
      ({(σ t₀).vertex a, (σ t₀).vertex b} : Finset _) = e.1 →
        (∑ s, edgeShare S (fun s => w (σ.symm s)) e.1 s = boundaryWeight S e.1 ↔
          centreShare T w (T.edgeCentre t₀ a b) = pointWeight _ (T.edgeCentre t₀ a b)) by
    refine ⟨fun h x hx => ?_, fun h e => ?_⟩
    · obtain ⟨t₀, a, b, hab, rfl⟩ := T.mem_edgeCentres.1 hx
      exact (key ((σ t₀).edge a b hab) t₀ a b hab rfl).1 (h _)
    · obtain ⟨t₀, ht₀⟩ := hcover e.1 e.2.1
      obtain ⟨a, b, hab, he⟩ := exists_pair_of_subset ht₀ e.2.2
      exact (key e t₀ a b hab he).2 (h _ (T.mem_edgeCentres.2 ⟨t₀, a, b, hab, rfl⟩))
  intro e t₀ a b hab he
  refine iff_of_eq (congrArg₂ (· = ·) ((σ.sum_comp _).symm.trans ?_) ?_)
  swap
  · rw [TetraSystem.edgeCentre, ← hσ]
    refine boundaryWeight_eq_pointWeight hB₀ ⟨stdSimplex.map (σ t₀).vertex (edgeMiddle a b),
      S.complex.map_mem_realization _ (σ t₀).2.1 (Finset.orderEmbOfFin_mem _ _) _⟩ fun i => ?_
    by_cases hi : i ∈ range (σ t₀).vertex
    · obtain ⟨p, rfl⟩ := hi
      show (stdSimplex.map (σ t₀).vertex (edgeMiddle a b) : Fin S.numVertices → ℝ)
        ((σ t₀).vertex p) ≠ 0 ↔ _
      rw [map_apply_of_injective (σ t₀).vertex.injective, ← he, edgeMiddle_apply hab.ne]
      simp only [Finset.mem_insert, Finset.mem_singleton, (σ t₀).vertex.injective.eq_iff]
      split_ifs with hp <;> simp [hp]
    · refine iff_of_false (not_not.2 (by_contra fun hne => ?_)) fun hie => hi ?_
      · obtain ⟨p, hp, -⟩ := exists_weight_of_map_ne hne
        exact hi ⟨p, hp⟩
      · rw [← he] at hie
        rcases Finset.mem_insert.1 hie with rfl | hie
        exacts [⟨a, rfl⟩, ⟨b, (Finset.mem_singleton.1 hie).symm⟩]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Equiv.symm_apply_apply]
  refine if_congr (and_congr_right fun hc => ?_) rfl rfl
  rw [SurgeryHQFT.edgeCentre_eq_iff hσ hc hab, ← he]
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h₁ : (σ t).vertex c.1 ∈ ({(σ t₀).vertex a, (σ t₀).vertex b} : Finset _) :=
    h ▸ Finset.mem_insert_self _ _
  have h₂ : (σ t).vertex c.2 ∈ ({(σ t₀).vertex a, (σ t₀).vertex b} : Finset _) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hlt := (σ t).vertex.strictMono hc
  have hlt' := (σ t₀).vertex.strictMono hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd (h₁.trans h₂.symm) hlt.ne
  · exact ⟨h₁, h₂⟩
  · exact absurd hlt (by rw [h₁, h₂]; exact hlt'.not_gt)
  · exact absurd (h₁.trans h₂.symm) hlt.ne

omit hB₀ in
/-- **The weights of the vertices of a system of the tetrahedra of a triangulation** are those of
the triangulation. -/
theorem vertexFactor_eq_systemFactor {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ) :
    vertexFactor D S = systemFactor D T := by
  classical
  refine congrArg (fun m : ℕ => ((D.phi ^ m : kˣ) : k)) ?_
  rw [vertexPoints_eq_image hσ hcover, Finset.sum_image fun v _ v' _ e => S.vertex_injective e]
  exact Finset.sum_congr rfl fun v _ => boundaryWeight_singleton S v

end Weights

/-- **An oriented system whose tetrahedra are those of a triangulation** is the system of the
triangulation with its signs. -/
theorem isReindex_ofTriangulation {X Y : BordismB.ClosedOrientedManifold 2} {V : BordismB X Y}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hor : T.IsOriented V.orientation)
    {S : TriangulationB V.carrier} {σ : Fin T.card ≃ S.Simplex 3}
    (hσ : ∀ t, (σ t).toSingular = T.cell t) :
    ∃ hε : Manifold.IsFundamentalCycle V.orientation
        (S.signedChain fun s => if T.positive (σ.symm s) then -1 else 1),
      TetraSystem.IsReindex T (TetraSystem.ofTriangulation S _ hε.2.1)
        (σ.trans (Fintype.equivFin _)) := by
  set ε : S.Simplex 3 → ℤˣ := fun s => if T.positive (σ.symm s) then -1 else 1
  have hsign : ∀ t, ε (σ t) = if T.positive t then -1 else 1 := fun t => by simp [ε]
  have hchain : S.signedChain ε = T.chain := by
    refine (σ.sum_comp _).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [hsign, TriangulationB.Simplex.toSSet, hσ]
    cases T.positive t <;> rfl
  have hσ' : ∀ t, (Fintype.equivFin (S.Simplex 3)).symm (σ.trans (Fintype.equivFin _) t) = σ t :=
    fun t => Equiv.symm_apply_apply _ _
  refine ⟨(congrArg (Manifold.IsFundamentalCycle V.orientation) hchain).mpr hor, fun t =>
    ⟨(congrArg TriangulationB.Simplex.toSingular (hσ' t)).trans (hσ t), ?_⟩⟩
  show (ε ((Fintype.equivFin (S.Simplex 3)).symm (σ.trans (Fintype.equivFin _) t)) == -1) =
    T.positive t
  rw [hσ', hsign]
  cases T.positive t <;> rfl

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ D₀} {S₀ S₁ : DecoratedSurface C}
  {V : BordismB S₀.surface S₁.surface} {n : ℤ}

omit [IsAlgClosed k] in
/-- **A glued system whose tetrahedra are those of a triangulation has its value.** -/
theorem mem_stateSet_of_simplices
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {g : Z.obj S₀ ⟶ Z.obj S₁}
    (h : IsGluedValue D Z n T g) {S : TriangulationB V.carrier}
    {B₀ : Finset (Fin S.numVertices)} (hB₀ : IsBoundaryVertexSet (m := 2) S B₀)
    {σ : Fin T.card ≃ S.Simplex 3} (hσ : ∀ t, (σ t).toSingular = T.cell t)
    (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1) :
    g ∈ stateSet D Z V n S (fun s => if T.positive (σ.symm s) then -1 else 1)
      fun _ _ => PUnit.unit := by
  obtain ⟨hor, -, w, hw, hd, f, hf, rfl⟩ := h
  obtain ⟨hε, hre⟩ := isReindex_ofTriangulation hor hσ
  have hσ' : ∀ t, (Fintype.equivFin (S.Simplex 3)).symm (σ.trans (Fintype.equivFin _) t) = σ t :=
    fun t => Equiv.symm_apply_apply _ _
  refine ⟨hε, _, (isWeighting_iff_isCentreWeighting hB₀ hσ hcover).2 hw, hd.of_isReindex hre, f,
    hre.isGraphMap (fun _ => rfl) (fun t => ?_) hf,
    by rw [vertexFactor_eq_systemFactor hσ hcover D]⟩
  show Arrow.mk (datumCoupon D ((TetraSystem.ofTriangulation S _ hε.2.1).positive
    (σ.trans (Fintype.equivFin _) t)) (w (σ.symm ((Fintype.equivFin (S.Simplex 3)).symm
      (σ.trans (Fintype.equivFin _) t))))) = Arrow.mk (datumCoupon D (T.positive t) (w t))
  rw [hσ', Equiv.symm_apply_apply]
  exact congrArg (fun p => Arrow.mk (datumCoupon D p (w t))) (hre t).2

/-- **The moves of the subdivisions** keep values and free faces. -/
theorem hasMove_glued (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball₀₁ : ∀ σ, HasWeightedBall D hθ.1.2 σ {0, 1})
    (hball₁₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4})
    (hball₃₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {3, 4}) (g : Z.obj S₀ ⟶ Z.obj S₁)
    (Fr : Set (stdSimplex ℝ (Fin 3) → V.carrier)) {P : Finset (Fin 5)} (hlast : Fin.last 4 ∈ P)
    (hP : P ⊆ ({2, 3, 4} : Finset (Fin 5))) :
    HasMove (fun T => IsGluedValue (V := V) D Z n T g ∧ freeFaces T = Fr) P := by
  let Φ := fun T => IsGluedValue (V := V) D Z n T g ∧ freeFaces T = Fr
  have back : ∀ {P : Finset (Fin 5)}, 2 ≤ P.card → 2 ≤ Pᶜ.card →
      (∀ σ, HasWeightedBall D hθ.1.2 σ P) → HasMove Φ P ∧ HasMove Φ Pᶜ := fun hP hPc hball =>
    ⟨hasMove_of_hasBalancedBall Z hθ hD hP hPc (fun σ => (hball σ).hasBalancedBall) n g _,
      hasMove_of_hasBalancedBall Z hθ hD hPc (by rwa [compl_compl])
        (hasBalancedBall_compl hball) n g _⟩
  have h₄ : HasMove Φ {4} := hasMove_singleton hθ hD hpillow hball₁₄ n g _
  have h₄' : HasMove Φ ({4}ᶜ : Finset (Fin 5)) := hasMove_unstar hθ hD hpillow hball₁₄ n g _
  obtain ⟨h₀₁, h₂₃₄⟩ := back (P := {0, 1}) (by decide) (by decide) hball₀₁
  obtain ⟨h₁₄, h₀₂₃⟩ := back (P := {1, 4}) (by decide) (by decide) hball₁₄
  obtain ⟨h₃₄, h₀₁₂⟩ := back (P := {3, 4}) (by decide) (by decide) hball₃₄
  rw [show ({4}ᶜ : Finset (Fin 5)) = {0, 1, 2, 3} by decide] at h₄'
  rw [show ({0, 1}ᶜ : Finset (Fin 5)) = {2, 3, 4} by decide] at h₂₃₄
  rw [show ({1, 4}ᶜ : Finset (Fin 5)) = {0, 2, 3} by decide] at h₀₂₃
  rw [show ({3, 4}ᶜ : Finset (Fin 5)) = {0, 1, 2} by decide] at h₀₁₂
  have key : ∀ P : Finset (Fin 5), Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) →
      P = {4} ∨ P = {2, 4} ∨ P = {3, 4} ∨ P = {2, 3, 4} := by decide
  rcases key P hlast hP with rfl | rfl | rfl | rfl
  · exact h₄
  · exact HasMove.two_four h₄ h₄' h₀₁ h₁₄ h₃₄ h₀₁₂ h₀₂₃
  · exact h₃₄
  · exact h₂₃₄

/-- **The value of a glued system in a closed bordism is the value of a triangulation.** -/
theorem exists_mem_stateSet (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ)
    (hclosed : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball₀₁ : ∀ σ, HasWeightedBall D hθ.1.2 σ {0, 1})
    (hball₁₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4})
    (hball₃₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {3, 4})
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {g : Z.obj S₀ ⟶ Z.obj S₁}
    (h : IsGluedValue D Z n T g) :
    ∃ (S : TriangulationB V.carrier) (ε : S.Simplex 3 → ℤˣ),
      g ∈ stateSet D Z V n S ε fun _ _ => PUnit.unit := by
  obtain ⟨T', N, num, hT', hnum⟩ := exists_vertexNumbering
    (Φ := fun T' => IsGluedValue (V := V) D Z n T' g ∧ freeFaces T' = freeFaces T) hclosed
    (fun P h₁ h₂ => hasMove_glued hθ hD hpillow hball₀₁ hball₁₄ hball₃₄ g _ h₁ h₂) ⟨h, rfl⟩
  obtain ⟨S, σ, hσ, hcover⟩ := hnum.exists_triangulation hT'.1.2.1
  exact ⟨S, _, mem_stateSet_of_simplices hT'.1 (isBoundaryVertexSet_empty S hclosed) hσ hcover⟩

end FieldTheoryResults.Orbifold

end
