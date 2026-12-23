/-
The empty manifold among the one-member families.
-/
import Canon.Bridge.Proofs.StratifiedFactorization.OneMemberFamilies
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.CoherentChains
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily
import Canon.Lemmas.Topology.Conical.SecondCountable

/-!
# The empty manifold among the one-member families

Out of the empty manifold there is exactly one family of open embeddings into each manifold.  So
a coherent diagram of one-member families extends uniquely by the empty manifold as a first
vertex, and the empty manifold is strongly initial.

## Main results

* `Topology.SnglrFam.hom_heq_of_isEmpty`, `Topology.SnglrFam.emptyHom`: the morphisms out of
  the empty manifold.
* `Topology.exists_prepend`, `Topology.eq_of_isEmpty_first`.
* `Topology.isStronglyInitial_emptyVertex`.
-/

open CategoryTheory Opposite Simplicial SSet InfinityCat Set

noncomputable section

namespace Topology

/-- A family of maps out of the empty space is a family of open embeddings. -/
theorem isOpenEmbeddingFamily_of_isEmpty {X Y : ConicallySmoothStratifiedSpace}
    [IsEmpty X.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × X.carrier → Y.carrier) : IsOpenEmbeddingFamily E f := by
  have he : IsEmpty (E × X.carrier) := inferInstance
  refine Supplements.isOpenEmbeddingFamily_iff.2 ⟨?_, fun z => he.elim z,
    .of_local fun z _ => he.elim z, fun k _ => .of_local fun w hw => ?_⟩
  · exact .of_continuous_injective_isOpenMap (continuous_of_discreteTopology)
      (fun z => he.elim z) fun U _ => by
        rw [Set.eq_empty_of_isEmpty U, image_empty]
        exact isOpen_empty
  · obtain ⟨z, -⟩ := hw
    exact he.elim z

namespace SnglrFam

/-- Morphisms of one-member families out of the empty manifold are equal when none discards the
member. -/
theorem hom_heq_of_isEmpty {X X' Y Y' : SnglrFam} (eX : X = X') (eY : Y = Y')
    (hX : ∀ i, IsEmpty (X.mem i).space.carrier) (hY : Y.card = 1) {n : SimplexCategoryᵒᵖ}
    (f : HomSimplex X Y n) (g : HomSimplex X' Y' n) (hf : ∀ i, f.index i ≠ none)
    (hg : ∀ i, g.index i ≠ none) : HEq f g := by
  subst eX eY
  refine heq_of_eq (HomSimplex.ext' (funext fun i => ?_) fun i j e e' =>
    Subtype.ext (funext fun z => (hX i).elim z.2))
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (hg i)
  rw [hj, hj', show j = j' from Fin.ext (by omega)]

/-- The one-member family of the empty manifold. -/
abbrev emptyFam : SnglrFam :=
  singleFunctor.obj (Conical.emptySpace : SnglrInfty)

theorem isEmpty_emptyFam (i : Fin emptyFam.card) : IsEmpty (emptyFam.mem i).space.carrier :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The morphism from the empty manifold to a one-member family. -/
def emptyHom (Y : SnglrFam) (hY : Y.card = 1) (n : SimplexCategoryᵒᵖ) :
    HomSimplex emptyFam Y n :=
  ⟨⟨fun _ => some (Fin.cast hY.symm 0), fun i _ _ =>
      ⟨fun z => (isEmpty_emptyFam i).elim z.2,
        have := isEmpty_emptyFam i
        isOpenEmbeddingFamily_of_isEmpty _⟩⟩,
    fun i i' _ _ _ hne => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

/-- A composite of morphisms that discard no member discards none. -/
theorem index_compSimplex_ne_none {X Y Z : SnglrFam} {n : SimplexCategoryᵒᵖ}
    (f : HomSimplex X Y n) (g : HomSimplex Y Z n) (hf : ∀ i, f.index i ≠ none)
    (hg : ∀ i, g.index i ≠ none) (i : Fin X.card) : (compSimplex f g).index i ≠ none := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  show (f.index i).bind g.index ≠ none
  rw [hj]
  exact hg j

end SnglrFam

open SnglrFam CoherentNerve

/-- No path runs from a later vertex back to the first. -/
theorem false_of_chain_succ_zero {n : ℕ} {i : Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    (v : (Chains (⟨i.succ⟩ : ULift.{0} (Fin (n + 2))) ⟨0⟩).obj d) : False :=
  not_le.2 (Fin.succ_pos i) (SimplicialThickening.Path.le
    (i := (⟨i.succ⟩ : ULift.{0} (Fin (n + 2)))) (j := ⟨0⟩) (v.obj 0))

section Prepend

variable {n : ℕ} (τ : snglrTensorNerve _⦋n⦌) (hτ : IsOverPt 1 τ)

/-- The vertices of a simplex with the empty manifold in front. -/
def prependObj (a : ULift.{0} (Fin (n + 2))) : SnglrFam :=
  Fin.cases emptyFam (fun i => τ.obj ⟨⟨i⟩⟩) a.down

/-- Deleting the first vertex. -/
def dropFirst : ULift.{0} (Fin (n + 2)) →o ULift.{0} (Fin (n + 1)) where
  toFun a := ⟨Fin.cases 0 id a.down⟩
  monotone' a b hab := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    induction a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction b using Fin.cases with
      | zero => exact absurd (show i.succ ≤ 0 from hab) (not_le.2 (Fin.succ_pos i))
      | succ j => exact Fin.succ_le_succ_iff.1 (show i.succ ≤ j.succ from hab)

include hτ in
theorem card_prependObj (a : ULift.{0} (Fin (n + 2))) : (prependObj τ a).card = 1 := by
  obtain ⟨a⟩ := a
  induction a using Fin.cases with
  | zero => rfl
  | succ i => exact hτ.card _

/-- The values of a simplex with the empty manifold in front. -/
def prependApp (a b : ULift.{0} (Fin (n + 2))) (d : SimplexCategoryᵒᵖ)
    (v : (Chains a b).obj d) : HomSimplex (prependObj τ a) (prependObj τ b) d := by
  obtain ⟨a⟩ := a
  induction a using Fin.cases with
  | zero => exact emptyHom _ (card_prependObj τ hτ b) d
  | succ i =>
    obtain ⟨b⟩ := b
    induction b using Fin.cases with
    | zero =>
      exact (false_of_chain_succ_zero v).elim
    | succ j => exact (τ.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app d (Chains.push dropFirst v)

theorem index_prependApp (a b : ULift.{0} (Fin (n + 2))) (d : SimplexCategoryᵒᵖ)
    (v : (Chains a b).obj d) (k : Fin (prependObj τ a).card) :
    (prependApp τ hτ a b d v).index k ≠ none := by
  obtain ⟨a⟩ := a
  induction a using Fin.cases with
  | zero => exact Option.some_ne_none _
  | succ i =>
    obtain ⟨b⟩ := b
    induction b using Fin.cases with
    | zero =>
      exact (false_of_chain_succ_zero v).elim
    | succ j =>
      exact fun h => Option.some_ne_none _
        ((hτ.index ⟨i⟩ ⟨j⟩ d (Chains.push dropFirst v) k).symm.trans h)

/-- The simplex with the empty manifold in front. -/
def prependDiagram : Diagram (prependObj τ) where
  app := prependApp τ hτ
  app_map a b d d' θ v := by
    obtain ⟨a⟩ := a
    induction a using Fin.cases with
    | zero =>
      exact eq_of_heq (hom_heq_of_isEmpty rfl rfl isEmpty_emptyFam (card_prependObj τ hτ b) _ _
        (fun k => index_prependApp τ hτ ⟨0⟩ b d' _ k) (index_prependApp τ hτ ⟨0⟩ b d v))
    | succ i =>
      obtain ⟨b⟩ := b
      induction b using Fin.cases with
      | zero =>
        exact (false_of_chain_succ_zero v).elim
      | succ j => exact NatTrans.naturality_apply (τ.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩) θ (Chains.push dropFirst v)
  app_id a d := by
    obtain ⟨a⟩ := a
    induction a using Fin.cases with
    | zero =>
      exact eq_of_heq (hom_heq_of_isEmpty rfl rfl isEmpty_emptyFam rfl _ _
        (fun k => index_prependApp τ hτ ⟨0⟩ ⟨0⟩ d _ k) fun k => Option.some_ne_none k)
    | succ i =>
      have e : Chains.push dropFirst (Chains.id (⟨i.succ⟩ : ULift.{0} (Fin (n + 2))) d) =
          Chains.id (⟨i⟩ : ULift.{0} (Fin (n + 1))) d :=
        Chains.ext fun k => image_singleton
      exact (congrArg ((τ.map ⟨⟨i⟩⟩ ⟨⟨i⟩⟩).app d) e).trans (map_app_id τ _ d)
  app_comp a c b d s t := by
    obtain ⟨a⟩ := a
    induction a using Fin.cases with
    | zero =>
      exact eq_of_heq (hom_heq_of_isEmpty rfl rfl isEmpty_emptyFam (card_prependObj τ hτ b) _ _
        (fun k => index_prependApp τ hτ ⟨0⟩ b d _ k)
        (index_compSimplex_ne_none _ _ (index_prependApp τ hτ ⟨0⟩ c d s)
          (index_prependApp τ hτ c b d t)))
    | succ i =>
      obtain ⟨c⟩ := c
      induction c using Fin.cases with
      | zero =>
        exact (false_of_chain_succ_zero s).elim
      | succ k =>
        obtain ⟨b⟩ := b
        induction b using Fin.cases with
        | zero =>
          exact (false_of_chain_succ_zero t).elim
        | succ j =>
          have e : Chains.push dropFirst (Chains.comp s t) =
              Chains.comp (Chains.push dropFirst s) (Chains.push dropFirst t) :=
            Chains.ext fun l => image_union _ _ _
          exact (congrArg ((τ.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app d) e).trans (map_app_comp τ _ _)

end Prepend

open SSet.coneSlice (simplex_ext)

/-- A simplex over `⟨1⟩` extends by the empty manifold as a first vertex. -/
theorem exists_prepend {n : ℕ}
    (τ : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋n⦌) :
    ∃ S : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋n + 1⦌,
      (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}).δ 0 S = τ ∧
        S.1.obj ⟨⟨0⟩⟩ = emptyFam := by
  have hτ := isOverPt_of_mem τ.2
  let F := (prependDiagram τ.1 hτ).toFunctor
  have hF : IsOverPt 1 F := ⟨fun a => card_prependObj τ.1 hτ a, fun a b d v k => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (index_prependApp τ.1 hτ a b d v k)
    refine hj.trans (congrArg some (Fin.ext ?_))
    have := card_prependObj τ.1 hτ a
    have := card_prependObj τ.1 hτ b
    omega⟩
  refine ⟨⟨F, mem_of_isOverPt hF⟩, Subtype.ext (simplex_ext (m := op ⦋n⦌) (fun a => rfl)
    fun a b L p => heq_of_eq ?_), rfl⟩
  refine congrArg ((τ.1.map ⟨⟨a⟩⟩ ⟨⟨b⟩⟩).app L) (Chains.ext fun k => ?_)
  refine (Set.image_image _ _ _).trans ?_
  exact Set.image_id _

/-- Two simplices over `⟨1⟩` with the empty manifold as first vertex and one face opposite to it
are equal. -/
theorem eq_of_isEmpty_first {n : ℕ}
    {S S' : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋n + 1⦌}
    (h : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}).δ 0 S =
      (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}).δ 0 S')
    (h₀ : S.1.obj ⟨⟨0⟩⟩ = emptyFam) (h₀' : S'.1.obj ⟨⟨0⟩⟩ = emptyFam) : S = S' := by
  have hS := isOverPt_of_mem S.2
  have hS' := isOverPt_of_mem S'.2
  have hδ := congrArg Subtype.val h
  have ho : ∀ a : Fin (n + 2), S.1.obj ⟨⟨a⟩⟩ = S'.1.obj ⟨⟨a⟩⟩ := fun a => by
    induction a using Fin.cases with
    | zero => exact h₀.trans h₀'.symm
    | succ i => exact congrArg (fun σ : snglrTensorNerve _⦋n⦌ => σ.obj ⟨⟨i⟩⟩) hδ
  refine Subtype.ext (simplex_ext (m := op ⦋n + 1⦌) ho fun a b L p => ?_)
  induction a using Fin.cases with
  | zero =>
    refine hom_heq_of_isEmpty (ho 0) (ho b) (fun i => ?_) (hS.card _) _ _
      (fun i => by rw [hS.index ⟨0⟩ ⟨b⟩ L p i]; exact Option.some_ne_none _)
      (fun i => by rw [hS'.index ⟨0⟩ ⟨b⟩ L p i]; exact Option.some_ne_none _)
    revert i
    rw [h₀]
    exact isEmpty_emptyFam
  | succ i =>
    induction b using Fin.cases with
    | zero =>
      exact (false_of_chain_succ_zero p).elim
    | succ j =>
      have e : Chains.push (Fin.succAboveOrderEmb (0 : Fin (n + 2))).toOrderHom.uliftMap
          (Chains.push dropFirst p) = p := by
        refine Chains.ext fun k => ((Set.image_image _ _ _).trans ?_)
        refine (image_congr fun x hx => ?_).trans (Set.image_id _)
        obtain ⟨x⟩ := x
        induction x using Fin.cases with
        | zero =>
          exact absurd (show i.succ ≤ 0 from (p.obj k).left_le _ hx) (not_le.2 (Fin.succ_pos i))
        | succ l => rfl
      rw [← e]
      exact congr_arg_heq (fun σ : snglrTensorNerve _⦋n⦌ =>
        (σ.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app L (Chains.push dropFirst p)) hδ

/-- The vertex of the empty manifold. -/
def emptyVertex : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋0⦌ :=
  singleNerve.app (op ⦋0⦌) (nerveEquiv.symm (Conical.emptySpace : SnglrInfty))

theorem obj_emptyVertex : emptyVertex.1.obj ⟨⟨0⟩⟩ = emptyFam :=
  rfl

/-- The empty manifold is strongly initial among the one-member families. -/
theorem isStronglyInitial_emptyVertex : IsStronglyInitial emptyVertex := by
  intro n σ hσ
  let U : SSet.{1} := fibre snglrTensorNerve.proj (NFin.pt.{1} 1)
  let f : Fin (n + 2) → U _⦋n⦌ := fun j => yonedaEquiv (boundary.ι j ≫ σ)
  obtain ⟨S, hS, hS₀⟩ := exists_prepend (f 0)
  refine ⟨yonedaEquiv.symm S, boundary.hom_ext fun j => yonedaEquiv.injective ?_⟩
  rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
  refine (congrArg (U.δ j) (Equiv.apply_symm_apply yonedaEquiv S)).trans ?_
  induction j using Fin.cases with
  | zero => exact hS
  | succ j =>
    have hv : ∀ (z : Fin (n + 1)), z = 0 →
        (U.δ j.succ S).1.obj ⟨⟨z⟩⟩ = emptyFam ∧ (f j.succ).1.obj ⟨⟨z⟩⟩ = emptyFam := by
      rintro _ rfl
      refine ⟨?_, ?_⟩
      · refine Eq.trans (congrArg (fun a => S.1.obj ⟨⟨a⟩⟩)
          (show (j.succ).succAbove (0 : Fin (n + 1)) = 0 from
            Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j))) hS₀
      · have h : U.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (f j.succ) = emptyVertex := by
          refine Eq.trans ?_ hσ
          refine (NatTrans.naturality_apply (boundary.ι j.succ ≫ σ) _ _).symm.trans
            (congrArg (σ.app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun k => ?_)))
          obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)
        exact (congrArg (fun z : U _⦋0⦌ => z.1.obj ⟨⟨0⟩⟩) h).trans obj_emptyVertex
    obtain _ | n := n
    · exact Subtype.ext (SSet.coneSlice.vertex_ext ((hv 0 rfl).1.trans (hv 0 rfl).2.symm))
    refine eq_of_isEmpty_first ?_ (hv 0 rfl).1 (hv 0 rfl).2
    have key : U.δ 0 (f j.succ) = U.δ j (f 0) := by
      simp only [f, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      refine congrArg (fun a ↦ yonedaEquiv (a ≫ σ)) ((cancel_mono (∂Δ[n + 2]).ι).1 ?_)
      simp only [Category.assoc, boundary.ι_ι]
      exact stdSimplex.δ_comp_δ (Fin.zero_le j)
    rw [key]
    refine Eq.trans ?_ (congrArg (U.δ j) hS)
    exact U.δ_comp_δ_apply (Fin.zero_le j) S

end Topology

end
