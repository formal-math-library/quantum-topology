/-
The sum of a filling on its completion by a ghost cone, for the gauge at a vertex.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Gauge
import Canon.Lemmas.SimplicialComplex.ConeCompletion
import Canon.Lemmas.StateSum.Graded.GhostCone

/-!
# The completed sum of a filling

The complex of a filling is read on `ℕ` and completed by the cone from the ghost `n`, its number
of vertices, over a subcomplex on base vertices; `n + 1` is then free for a new vertex.  The sum
of the filling at given degrees is the positional sum on the completion.  So the gauge at an
interior vertex with spherical link does not change the sum, as soon as the normalised completed
sum is unchanged by the moves that replace this vertex.

## Main results

* `HQFT.StateSum.Filling.degSum_eq_positionalSum`: the sum on the completion.
* `HQFT.StateSum.Filling.degSum_gaugeDeg_update_of_flips`: the gauge at a vertex, given the moves.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open StateSum (gaugeDeg IsFlatOn)
open Canon.Bistellar (vertexLink)
open Canon.Pachner (IsSphereTriangles)

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ) (F : Filling W m₀ m₁)

namespace Filling

/-- A pair of vertices of a filling as numbers. -/
def pairVal (p : Fin F.T.numVertices × Fin F.T.numVertices) : ℕ × ℕ :=
  (p.1, p.2)

/-- A triple of vertices of a filling as numbers. -/
def tripleVal (p : Fin F.T.numVertices × Fin F.T.numVertices × Fin F.T.numVertices) :
    ℕ × ℕ × ℕ :=
  (p.1, p.2.1, p.2.2)

/-- Reading pairs as numbers is injective. -/
theorem pairVal_injective : Function.Injective F.pairVal :=
  Fin.val_injective.prodMap Fin.val_injective

/-- Reading triples as numbers is injective. -/
theorem tripleVal_injective : Function.Injective F.tripleVal :=
  Fin.val_injective.prodMap (Fin.val_injective.prodMap Fin.val_injective)

open Classical in
/-- The weights of the labels on the completion: those of the filling, one label at the ghost,
the labels of the degree elsewhere. -/
def natWeight (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (j₀ : R.Label) (a b : ℕ) (g : G) :
    R.Label → k :=
  Function.extend F.pairVal (fun p g => F.edgeWeightAt φ R c₀ c₁ p.1 p.2 g)
    (fun p g j => if p.1 = F.T.numVertices ∨ p.2 = F.T.numVertices then
      (if j = j₀ then 1 else 0) else (if j.1 = g then R.weight j else 0)) (a, b) g

/-- The weights of the states on the completion: those of the filling, one state at the ghost,
one elsewhere. -/
def natTriangleWeight (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (a b c : ℕ) : ℕ → k :=
  Function.extend F.tripleVal (fun p => F.triangleWeight φ R c₀ c₁ p.1 p.2.1 p.2.2)
    (fun p i => if p.1 = F.T.numVertices ∨ p.2.1 = F.T.numVertices ∨ p.2.2 = F.T.numVertices then
      (if i = 0 then 1 else 0) else 1) (a, b, c)

/-- A pair with the ghost allows one label, with weight one. -/
theorem natWeight_ghost (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (j₀ : R.Label) {a b : ℕ}
    (h : a = F.T.numVertices ∨ b = F.T.numVertices) (g : G) :
    F.natWeight φ R c₀ c₁ j₀ a b g j₀ = 1 ∧
      ∀ j, j ≠ j₀ → F.natWeight φ R c₀ c₁ j₀ a b g j = 0 := by
  have hp : ¬ ∃ p, F.pairVal p = (a, b) := by
    rintro ⟨p, hp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact h.elim p.1.isLt.ne p.2.isLt.ne
  simp only [natWeight, Function.extend_apply' _ _ _ hp, if_pos h]
  simp +contextual

/-- A triple with the ghost allows one state, with weight one. -/
theorem natTriangleWeight_ghost (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) {a b c : ℕ}
    (h : a = F.T.numVertices ∨ b = F.T.numVertices ∨ c = F.T.numVertices) :
    F.natTriangleWeight φ R c₀ c₁ a b c 0 = 1 ∧
      ∀ i, i ≠ 0 → F.natTriangleWeight φ R c₀ c₁ a b c i = 0 := by
  have hp : ¬ ∃ p, F.tripleVal p = (a, b, c) := by
    rintro ⟨p, hp⟩
    simp only [tripleVal, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    rcases h with h | h | h
    exacts [p.1.isLt.ne h, p.2.1.isLt.ne h, p.2.2.isLt.ne h]
  simp only [natTriangleWeight, Function.extend_apply' _ _ _ hp, if_pos h]
  simp +contextual

/-- Degrees of a filling read on numbers, one outside. -/
def natDeg (h : Fin F.T.numVertices → Fin F.T.numVertices → G) (a b : ℕ) : G :=
  Function.extend F.pairVal (fun p => h p.1 p.2) 1 (a, b)

/-- On vertices of the filling the read degrees are the given ones. -/
theorem natDeg_val (h : Fin F.T.numVertices → Fin F.T.numVertices → G)
    (a b : Fin F.T.numVertices) : F.natDeg h a b = h a b :=
  F.pairVal_injective.extend_apply (fun p => h p.1 p.2) 1 (a, b)

/-- The complex of the filling on numbers, completed by the cone from the ghost over `L`. -/
def completion (L : PreAbstractSimplicialComplex (Fin F.T.numVertices)) :
    PreAbstractSimplicialComplex ℕ :=
  (F.T.complex.toPreAbstractSimplicialComplex.map Fin.val).coneCompletion (L.map Fin.val)
    F.T.numVertices

/-- The positive orderings of the completion. -/
def completionOrientation (L : PreAbstractSimplicialComplex (Fin F.T.numVertices)) :
    Set (Fin 4 → ℕ) :=
  coneOrientation (F.T.complex.toPreAbstractSimplicialComplex.map Fin.val) (L.map Fin.val)
    F.T.numVertices ((fun p => Fin.val ∘ p) '' F.T.signedOrderings fun s => -F.sign s)

/-- The ghost is no vertex of the filling. -/
theorem numVertices_notMem_map {s : Finset ℕ}
    (hs : s ∈ (F.T.complex.toPreAbstractSimplicialComplex.map Fin.val).faces) :
    F.T.numVertices ∉ s := by
  obtain ⟨t, -, rfl⟩ := mem_faces_map.1 hs
  exact fun h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    exact a.isLt.ne ha

variable {L : PreAbstractSimplicialComplex (Fin F.T.numVertices)}
  (hL : L ≤ F.T.complex.toPreAbstractSimplicialComplex)
include hL

/-- A face of the completion off the ghost is a face of the filling. -/
theorem exists_image_eq_of_mem_completion {s : Finset ℕ} (hs : s ∈ (F.completion L).faces)
    (hn : F.T.numVertices ∉ s) : ∃ t ∈ F.T.faces, t.image Fin.val = s := by
  refine mem_faces_map.1 ((mem_coneCompletion_of_notMem ?_ hn).1 hs)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, hL ht, rfl⟩

omit hL in
/-- The filling sits in its completion. -/
theorem isOrdEmbedding_completion (L : PreAbstractSimplicialComplex (Fin F.T.numVertices)) :
    IsOrdEmbedding Fin.val F.T.complex.toPreAbstractSimplicialComplex (F.completion L) :=
  ⟨Fin.val_injective, fun _ _ h _ => h, fun s hs => Or.inl ⟨s, hs, rfl⟩⟩

/-- **The sum of a filling is the sum on its completion.** -/
theorem degSum_eq_positionalSum (hfin : (F.completion L).faces.Finite) (c₀ : m₀.Col φ R)
    (c₁ : m₁.Col φ R) (j₀ : R.Label) (h : Fin F.T.numVertices → Fin F.T.numVertices → G) :
    F.degSum φ R c₀ c₁ h =
      _root_.StateSum.positionalSum R.gp R.gn {F.T.numVertices}
        (fun a b => F.natWeight φ R c₀ c₁ j₀ a b (F.natDeg h a b))
        (F.natTriangleWeight φ R c₀ c₁) (F.completion L) (F.completionOrientation L) := by
  classical
  have hf := F.isOrdEmbedding_completion L
  symm
  refine _root_.StateSum.positionalSum_eq_of_isOrdEmbedding hf hfin (fun y => ?_) (fun σ => ?_)
    (fun e => ?_) (fun t => ?_) (fun σ hσ => ?_) j₀ (fun e he => ?_) 0 (fun t ht => ?_)
  · exact iff_of_false y.isLt.ne (Set.notMem_empty y)
  · rw [completionOrientation, IsManifoldPair.mem_coneOrientation_of_notMem,
      Fin.val_injective.comp_left.mem_set_image]
    exact fun hn => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hn
      exact (σ.toFun i).isLt.ne hi
  · show F.natWeight φ R c₀ c₁ j₀ _ _ (F.natDeg h _ _) = _
    rw [natDeg_val]
    exact congrFun (F.pairVal_injective.extend_apply _ _ (e.1.1, e.1.2)) _
  · exact F.tripleVal_injective.extend_apply _ _ (t.1.1, t.1.2.1, t.1.2.2)
  · by_contra hQ
    push Not at hQ
    obtain ⟨s, hs, hs'⟩ := F.exists_image_eq_of_mem_completion hL σ.2.2.2.2 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm (hQ 0), Ne.symm (hQ 1), Ne.symm (hQ 2), Ne.symm (hQ 3)⟩)
    exact hσ (hf.exists_push_tetrahedron σ hs hs')
  · have hn : e.1.1 = F.T.numVertices ∨ e.1.2 = F.T.numVertices := by
      by_contra hn
      obtain ⟨s, hs, hs'⟩ := F.exists_image_eq_of_mem_completion hL e.2.2 (by
        simp only [not_or] at hn
        simp [Ne.symm hn.1, Ne.symm hn.2])
      exact he (hf.exists_push_edge e hs hs')
    exact F.natWeight_ghost φ R c₀ c₁ j₀ hn _
  · have hn : t.1.1 = F.T.numVertices ∨ t.1.2.1 = F.T.numVertices ∨
        t.1.2.2 = F.T.numVertices := by
      by_contra hn
      obtain ⟨s, hs, hs'⟩ := F.exists_image_eq_of_mem_completion hL t.2.2.2 (by
        simp only [not_or] at hn
        simp [Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2])
      exact ht (hf.exists_push_triangle t hs hs')
    exact F.natTriangleWeight_ghost φ R c₀ c₁ hn

/-- A face of the completion at a vertex outside `L` is a face of the filling. -/
theorem exists_image_eq_of_mem_completion_of_mem {v : Fin F.T.numVertices}
    (hv : ({v} : Finset _) ∉ L.faces) {f : Finset ℕ} (hf : f ∈ (F.completion L).faces)
    (hvf : (v : ℕ) ∈ f) : ∃ t ∈ F.T.faces, v ∈ t ∧ t.image Fin.val = f := by
  have hval : Function.Injective (Fin.val : Fin F.T.numVertices → ℕ) := Fin.val_injective
  have hnf : F.T.numVertices ∉ f := fun hnf => by
    have hg : ({F.T.numVertices} : Finset ℕ) ∉
        (F.T.complex.toPreAbstractSimplicialComplex.map Fin.val).faces :=
      fun hh => F.numVertices_notMem_map hh (Finset.mem_singleton_self F.T.numVertices)
    have hve : (v : ℕ) ∈ f.erase F.T.numVertices := Finset.mem_erase.2 ⟨v.isLt.ne, hvf⟩
    rw [← Finset.insert_erase hnf] at hf
    obtain ⟨t, ht, hte⟩ := mem_faces_map.1
      ((insert_mem_coneCompletion hg (Finset.notMem_erase _ f) ⟨_, hve⟩).1 hf)
    exact hv ((L.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2
      (hval.mem_finset_image.1 (hte ▸ hve))) (Finset.singleton_nonempty v))
  obtain ⟨t, ht, rfl⟩ := F.exists_image_eq_of_mem_completion hL hf hnf
  exact ⟨t, ht, hval.mem_finset_image.1 hvf, rfl⟩

/-- **The gauge at an interior vertex with spherical link does not change the sum**, if the
normalised completed sum is unchanged by the moves that replace the vertex. -/
theorem degSum_gaugeDeg_update_of_flips
    (hpair : IsManifoldPair F.T.complex.toPreAbstractSimplicialComplex L)
    (hor : F.T.complex.toPreAbstractSimplicialComplex.IsOrientation
      (F.T.signedOrderings fun s => -F.sign s))
    (j₀ : R.Label) {c : k} (hc : c ≠ 0) {c₀ : m₀.Col φ R} {c₁ : m₁.Col φ R}
    {v : Fin F.T.numVertices} (hsphere : ∀ S' : Finset (Finset ℕ),
      (∀ f, f ∈ S' ↔ f ∈ (F.completion L).faces ∧ f.card = 4) →
        IsSphereTriangles (vertexLink S' (v : ℕ)))
    (hv : ({v} : Finset _) ∉ L.faces)
    {h : Fin F.T.numVertices → Fin F.T.numVertices → G}
    (hh : ∀ f ∈ F.T.faces, IsFlatOn h f)
    (hflip : ∀ (S' : Finset (Finset ℕ)) (H : ℕ → ℕ → G),
      (∀ f, f ∈ S' ↔ f ∈ (F.completion L).faces ∧ f.card = 4) →
      (∀ f ∈ S', (v : ℕ) ∈ f → IsFlatOn H (insert (F.T.numVertices + 1) f : Finset ℕ)) →
      (∀ a b, a ≠ (v : ℕ) → a ≠ F.T.numVertices + 1 → b ≠ (v : ℕ) →
        b ≠ F.T.numVertices + 1 → H a b = F.natDeg h a b) →
      ∀ Y Z, Relation.ReflTransGen (IsVertexStarFlip S' (v : ℕ) (F.T.numVertices + 1))
          (F.completion L, F.completionOrientation L) Y →
        IsVertexStarFlip S' (v : ℕ) (F.T.numVertices + 1) Y Z →
        c⁻¹ ^ Y.1.vertices.ncard * _root_.StateSum.positionalSum R.gp R.gn {F.T.numVertices}
            (fun a b => F.natWeight φ R c₀ c₁ j₀ a b (H a b))
            (F.natTriangleWeight φ R c₀ c₁) Y.1 Y.2 =
          c⁻¹ ^ Z.1.vertices.ncard * _root_.StateSum.positionalSum R.gp R.gn {F.T.numVertices}
            (fun a b => F.natWeight φ R c₀ c₁ j₀ a b (H a b))
            (F.natTriangleWeight φ R c₀ c₁) Z.1 Z.2) (g : G) :
    F.degSum φ R c₀ c₁ (gaugeDeg (Function.update 1 v g) h) = F.degSum φ R c₀ c₁ h := by
  classical
  have hval : Function.Injective (Fin.val : Fin F.T.numVertices → ℕ) := Fin.val_injective
  have hg : ({F.T.numVertices} : Finset ℕ) ∉
      (F.T.complex.toPreAbstractSimplicialComplex.map Fin.val).faces :=
    fun hh => F.numVertices_notMem_map hh (Finset.mem_singleton_self F.T.numVertices)
  have hK := (hpair.map hval).isSingularManifold_coneCompletion hg
  have hP := (hpair.map hval).isOrientation_coneOrientation hg (hor.map_of_injOn hval.injOn)
  set S' := (hK.1.toFinset).filter fun f => f.card = 4 with hS'
  have hmem : ∀ f, f ∈ S' ↔ f ∈ (F.completion L).faces ∧ f.card = 4 := fun f => by
    rw [hS', Finset.mem_filter, Set.Finite.mem_toFinset]
    exact Iff.rfl
  obtain ⟨t, ht, hvt, h4⟩ := hpair.exists_tetrahedron {v} (F.T.singleton_mem v)
  have hvS : ∃ f ∈ S', (v : ℕ) ∈ f := ⟨t.image Fin.val, (hmem _).2 ⟨Or.inl ⟨t, ht, rfl⟩,
    by rw [Finset.card_image_of_injective _ hval, h4]⟩,
    Finset.mem_image_of_mem _ (hvt (Finset.mem_singleton_self v))⟩
  have hw : ({F.T.numVertices + 1} : Finset ℕ) ∉ (F.completion L).faces := fun hw' => by
    obtain ⟨s, -, hs⟩ := F.exists_image_eq_of_mem_completion hL hw' (by simp)
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_singleton_self (F.T.numVertices + 1))
    omega
  have key := _root_.StateSum.positionalSum_gaugeDeg_update (gp := R.gp) (gn := R.gn)
    (Q := {F.T.numVertices})
    (wt := F.natTriangleWeight φ R c₀ c₁) (fun a b => F.natWeight φ R c₀ c₁ j₀ a b) hc hK hP hmem
    hw hvS (hsphere S' hmem) (h := F.natDeg h) (fun f hf hvf => ?_)
    (fun H hag hH => hflip S' H hmem hH hag) g
  · rw [F.degSum_eq_positionalSum φ R hL hK.1 c₀ c₁ j₀,
      F.degSum_eq_positionalSum φ R hL hK.1 c₀ c₁ j₀]
    refine Eq.trans (_root_.StateSum.positionalSum_congr_weights fun e => ?_) key
    by_cases hne : e.1.1 = F.T.numVertices ∨ e.1.2 = F.T.numVertices
    · have hp : ¬ ∃ p, F.pairVal p = (e.1.1, e.1.2) := by
        rintro ⟨p, hp⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        rcases hne with hne | hne
        exacts [p.1.isLt.ne (h1.trans hne), p.2.isLt.ne (h2.trans hne)]
      simp only [natWeight, Function.extend_apply' _ _ _ hp, if_pos hne]
    · obtain ⟨s, hs, hs'⟩ := F.exists_image_eq_of_mem_completion hL e.2.2 (by
        simp only [not_or] at hne
        simp [Ne.symm hne.1, Ne.symm hne.2])
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs' ▸ Finset.mem_insert_self e.1.1 _)
      have hb' : e.1.2 ∈ s.image Fin.val := by rw [hs']; exact Finset.mem_insert_of_mem (by simp)
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hb'
      rw [← ha, ← hb, natDeg_val]
      simp only [gaugeDeg, natDeg_val, Function.update_apply, hval.eq_iff, Pi.one_apply]
  · obtain ⟨t, ht, -, rfl⟩ :=
      F.exists_image_eq_of_mem_completion_of_mem hL hv ((hmem f).1 hf).1 hvf
    intro a ha b hb d hd
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨d, hd', rfl⟩ := Finset.mem_image.1 hd
    simp only [natDeg_val]
    exact hh t ht a ha' b hb' d hd'

end Filling

end HQFT.StateSum

end
