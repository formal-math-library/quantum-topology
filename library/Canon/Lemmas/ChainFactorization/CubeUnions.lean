/-
Disjoint unions of finitely many unions of cubes, plain or marked.
-/
import Canon.ChainFactorization.MarkedCubes
import Canon.Lemmas.InfinityCat.DisjointUnion

/-!
# Disjoint unions of unions of cubes and of marked unions of cubes

Renumbering the cubes of finitely many unions as the cubes of one union exhibits it as their
disjoint union, both among unions of cubes and rectilinear embeddings and among unions of marked
and unmarked pieces when the marks are kept.

## Main results

* `ChainFactorization.isDisjointUnion_cubeObj`: unions of cubes.
* `ChainFactorization.MarkedCubes.isDisjointUnion_inclOf`: marked unions.
-/

open CategoryTheory Topology InfinityCat FactorizationHomology
open scoped unitInterval

noncomputable section

namespace ChainFactorization

variable {n : ℕ} {ι : Type} {k : ι → ℕ} {N : ℕ} (e : (Σ i, Fin (k i)) ≃ Fin N)

/-- The renumbered unions have disjoint images. -/
theorem disjoint_range_inclCubes {i i' : ι} (hne : i ≠ i') :
    Disjoint (Set.range (Emb1.inclCubes (n := n) e i).map)
      (Set.range (Emb1.inclCubes (n := n) e i').map) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
  exact hne (congrArg Sigma.fst (e.injective (congrArg Prod.fst hp))).symm

/-- The images of the renumbered unions cover the union. -/
theorem iUnion_range_inclCubes :
    ⋃ i, Set.range (Emb1.inclCubes (n := n) e i).map = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  obtain ⟨c, y⟩ := p
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective c
  exact Set.mem_iUnion.2 ⟨i, (a, y), rfl⟩

/-- An embedding of the union is recorded by its restrictions to the renumbered unions. -/
theorem isEmbedding_comp_inclCubes [Finite ι] (Q : Piece n) :
    IsEmbedding fun (g : Emb1 (Sum.inl N : Piece n) Q) (i : ι) =>
      g.comp (Emb1.inclCubes e i) := by
  let r : Emb1 (Sum.inl N : Piece n) Q → ∀ i, Emb1 (Sum.inl (k i) : Piece n) Q :=
    fun g i => g.comp (Emb1.inclCubes e i)
  have hr : Continuous r := continuous_pi fun i =>
    (Emb1.continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const)
  have hd : ∀ f : Set.range r, ∀ i i', i ≠ i' →
      Disjoint (Set.range (f.1 i).map) (Set.range (f.1 i').map) := by
    rintro ⟨_, g, rfl⟩ i i' h
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
    exact Set.disjoint_left.1 (disjoint_range_inclCubes e h) ⟨p, rfl⟩
      ⟨p', g.injective_map hp⟩
  have hl : ∀ g, Emb1.glueCubes e (r g) (hd ⟨r g, g, rfl⟩) = g := fun g =>
    (Emb1.eq_glueCubes e _ _ g fun _ => rfl).symm
  have hc : Continuous fun f : Set.range r => Emb1.glueCubes e f.1 (hd f) :=
    Emb1.continuous_glueCubes e _ hd fun i =>
      (continuous_apply i).comp continuous_subtype_val
  refine (IsEmbedding.subtypeVal (p := (· ∈ Set.range r))).comp
    (f := Set.rangeFactorization r)
    (Function.LeftInverse.isEmbedding (f := fun f : Set.range r => Emb1.glueCubes e f.1 (hd f))
      (g := Set.rangeFactorization r) hl hc ?_)
  exact hr.subtype_mk _

/-- Renumbering cubes exhibits a union of cubes as the disjoint union of finitely many. -/
theorem isDisjointUnion_cubeObj [Finite ι] (M : ι → CubeObj n) (S : CubeObj n)
    (e : (Σ i, Fin (M i).down) ≃ Fin S.down) :
    IsDisjointUnion (CubeObj.points n) M S
      fun i => ⟨Emb1.inclCubes e i, Emb1.isRect_inclCubes e i⟩ := by
  refine ⟨fun i => (Emb1.inclCubes e i).injective_map,
    fun i i' h => disjoint_range_inclCubes e h, iUnion_range_inclCubes e, fun Z => ?_,
    fun Z f _ hf => ⟨⟨Emb1.glueCubes e (fun i => (f i).1) hf,
      Emb1.isRect_glueCubes e _ hf fun i => (f i).2⟩,
      fun i => Subtype.ext (Emb1.glueCubes_comp_inclCubes e _ hf i)⟩⟩
  refine IsEmbedding.of_comp (g := fun (f : ∀ i, M i ⟶ Z) i => (f i).1) ?_ ?_ ?_
  · exact continuous_pi fun i => (CubeObj.continuous_comp _ _ _).comp
      (continuous_const.prodMk continuous_id)
  · exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  · exact (isEmbedding_comp_inclCubes e (Sum.inl Z.down)).comp IsEmbedding.subtypeVal

namespace MarkedCubes

variable {d : ℕ} {M : ι → MarkedCubes d n} {S : MarkedCubes d n}
  (e : (Σ i, Fin (M i).card) ≃ Fin S.card)
  (hS : ∀ i c, S.marked (e ⟨i, c⟩) = (M i).marked c)

/-- One of finitely many unions inside the union of all. -/
def inclOf (i : ι) : M i ⟶ S :=
  ⟨Emb1.inclCubes e i, fun p => by
    obtain ⟨c, y⟩ := p
    exact and_congr (Eq.congr_left (hS i c)) Iff.rfl,
    fun p _ t v hv => hv⟩

/-- Renumbering pieces with their marks exhibits a union as the disjoint union of finitely
many. -/
theorem isDisjointUnion_inclOf [Finite ι] :
    IsDisjointUnion (MarkedCubes.points d n) M S (inclOf e hS) := by
  refine ⟨fun i => (Emb1.inclCubes e i).injective_map,
    fun i i' h => disjoint_range_inclCubes e h, iUnion_range_inclCubes e, fun Z => ?_,
    fun Z f _ hf => ?_⟩
  · refine IsEmbedding.of_comp (g := fun (f : ∀ i, M i ⟶ Z) i => (f i).1) ?_ ?_ ?_
    · exact continuous_pi fun i => (MarkedCubes.continuous_comp _ _ _).comp
        (continuous_const.prodMk continuous_id)
    · exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    · exact (isEmbedding_comp_inclCubes e (Sum.inl Z.card)).comp IsEmbedding.subtypeVal
  · have h : ∀ i, (Emb1.glueCubes e (fun i => (f i).1) hf).comp (inclOf e hS i).1 = (f i).1 :=
      Emb1.glueCubes_comp_inclCubes e _ hf
    have hp : ∀ p : S.pts, ∃ i q, (inclOf e hS i).1.map q = p := by
      rintro ⟨c, y⟩
      obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective c
      exact ⟨i, (a, y), rfl⟩
    refine ⟨⟨Emb1.glueCubes e (fun i => (f i).1) hf, fun p => ?_, fun p hps t => ?_⟩,
      fun i => Subtype.ext (h i)⟩ <;> obtain ⟨i, q, rfl⟩ := hp p
    · refine Iff.trans ?_ ((inclOf e hS i).2.1 q).symm
      refine Iff.trans ?_ ((f i).2.1 q)
      rw [← h i]
      rfl
    · have h₁ := (f i).2.2 q (((inclOf e hS i).2.1 q).1 hps) t
      have hq := DFunLike.congr_fun (congrArg Emb1.path (h i)) (q, t)
      change _ * (1 : GLn n) = _ at hq
      rw [mul_one] at hq
      exact hq ▸ h₁

end MarkedCubes

open SliceExtension in
/-- The extension of a renumbering of `d`-cubes is the renumbering of the `n`-cubes. -/
theorem extendEmb_inclCubes {d : ℕ} (h : d ≤ n) (M : ι → CubeObj d) (S : CubeObj d)
    (e : (Σ i, Fin (M i).down) ≃ Fin S.down) (i : ι) :
    extendEmb (n := n) h (a := M i) (b := S)
        ⟨Emb1.inclCubes e i, Emb1.isRect_inclCubes e i⟩ = Emb1.inclCubes e i := by
  refine Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun p => ?_)
  · refine Prod.ext rfl (Subtype.ext ?_)
    exact pad_restrict_add_rest h p.2.1
  · exact map_one (extendGL h)

end ChainFactorization
