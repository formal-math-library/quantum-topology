import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Basic
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Vertices
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FinPointedArrows
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.InfinityCat.NFinIsofibration

/-!
# The tuple of an algebra with a group action

The tuple `(A, …, A)` of a commutative algebra `A` with an action of a group `G` that permutes the
places freely and transitively is the relative product of copies of `A` indexed by `G`.

## Main definitions

* `ComplementaryLemmas.InducedTuple.algebraTuple`: the tuple.
* `ComplementaryLemmas.InducedTuple.algebraCone`: its projections.

## Main results

* `ComplementaryLemmas.InducedTuple.isProductOf_algebra`: the tuple is a relative product.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.InducedTuple

open InfinityCat (snoc snoc_castSucc snoc_last)

section Cone

variable {G : Type u}

variable (G) in
/-- The final object as a vertex. -/
def finalVertex : (nerve (Vertices G)) _⦋0⦌ :=
  ComposableArrows.mk₀ (C := Vertices G) none

/-- Simplices of the nerve of the vertices agree if their objects do. -/
theorem vertices_ext {Δ : SimplexCategoryᵒᵖ} {s t : (nerve (Vertices G)).obj Δ}
    (h : ∀ j, s.obj j = t.obj j) : s = t :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The vertices of a simplex of the covering with the final object. -/
def conePoint {Δ : SimplexCategoryᵒᵖ} (x : (cover G).obj Δ) (j : Fin (Δ.unop.len + 1 + 1)) :
    Vertices G :=
  Fin.lastCases (motive := fun _ => Vertices G) none (fun j => some (x j)) j

theorem conePoint_last {Δ : SimplexCategoryᵒᵖ} (x : (cover G).obj Δ) :
    conePoint x (Fin.last _) = none :=
  Fin.lastCases_last

theorem conePoint_castSucc {Δ : SimplexCategoryᵒᵖ} (x : (cover G).obj Δ)
    (j : Fin (Δ.unop.len + 1)) : conePoint x j.castSucc = some (x j) :=
  Fin.lastCases_castSucc _

theorem conePoint_monotone {Δ : SimplexCategoryᵒᵖ} (x : (cover G).obj Δ) :
    Monotone (conePoint x) := fun j k hjk => by
  induction j using Fin.lastCases with
  | last => rw [Fin.last_le_iff.1 hjk]
  | cast j =>
    intro h
    rw [conePoint_castSucc] at h
    exact nomatch h

/-- The cone over the covering. -/
def coverCone : cover G ⟶ slice (finalVertex G) where
  app Δ := ↾fun x => ⟨(conePoint_monotone x).functor, vertices_ext fun _ => conePoint_last x⟩
  naturality Δ Δ' θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (vertices_ext fun j => by
    change conePoint ((cover G).map θ x) j = conePoint x ((snoc θ.unop).toOrderHom j)
    induction j using Fin.lastCases with
    | last => rw [snoc_last, conePoint_last, conePoint_last]
    | cast j =>
      rw [snoc_castSucc, conePoint_castSucc, conePoint_castSucc]
      rfl)

/-- The covering in the nerve of the vertices. -/
def toVertices : cover G ⟶ nerve (Vertices G) where
  app Δ := ↾fun x => Monotone.functor (f := fun j => (some (x j) : Vertices G))
    fun _ _ _ h => nomatch h

theorem coverCone_body : coverCone (G := G) ≫ body _ = toVertices :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    vertices_ext fun j => conePoint_castSucc x j)

end Cone

variable {G : Type u} [Group G] {n : ℕ} (ρ : G →* Equiv.Perm (Fin n)) (i : Fin n)

/-- The nerve of the vertices over pointed sets and the classifying space. -/
def fromVertices : nerve (Vertices G) ⟶ finPointedNerve.{u} ⊗ nerve (SingleObj G) :=
  lift { app := fun _ => ↾fun x => ULift.up (x ⋙ toPointed ρ i), naturality := fun _ _ _ => rfl }
    { app := fun _ => ↾fun x => x ⋙ toGroup, naturality := fun _ _ _ => rfl }

theorem toVertices_comp : toVertices ≫ fromVertices ρ i =
    proj G ≫ lift (permNerveMap ρ) (𝟙 _) :=
  rfl

variable {O : SSet.{u}} (A : finPointedNerve.{u} ⊗ nerve (SingleObj G) ⟶ O)

/-- The tuple of an algebra with an action of the group. -/
def algebraTuple : nerve (SingleObj G) ⟶ O :=
  lift (permNerveMap ρ) (𝟙 _) ≫ A

/-- The projections of the tuple of an algebra to its underlying object. -/
def algebraCone : cover G ⟶ slice ((fromVertices ρ i ≫ A).app _ (finalVertex G)) :=
  coverCone ≫ sliceMap (fromVertices ρ i ≫ A) _

theorem algebraCone_body : algebraCone ρ i A ≫ body _ = proj G ≫ algebraTuple ρ A := by
  rw [algebraCone, Category.assoc, sliceMap_body, ← Category.assoc, coverCone_body,
    ← Category.assoc, toVertices_comp]
  rfl

variable {ρ i A} {q : O ⟶ finPointedNerve.{u}}

theorem isCocartesianEdge_iff {e : O _⦋1⦌} :
    IsCocartesianEdge q e ↔ InfinityCat.IsCoCartesianEdge q e :=
  ⟨fun h => InfinityCat.isCoCartesianEdge_of_iso (Iso.refl O) (Iso.refl _) (by simp) h,
    fun h => InfinityCat.isCocartesianEdge_of_iso (Iso.refl O) (Iso.refl _) (by simp) h⟩

/-- An algebra with an action sends inert maps to coCartesian edges, also when the group acts along
them. -/
theorem isCoCartesianEdge_algebra (hq : innerFibrations q)
    (hinert : ∀ (b : (nerve (SingleObj G)) _⦋0⦌) (f : finPointedNerve.{u} _⦋1⦌),
      FinPointed.inert f.down.hom → IsCocartesianEdge q (A.app _ (f, (nerve (SingleObj G)).σ 0 b)))
    {f : finPointedNerve.{u} _⦋1⦌} (hf : FinPointed.inert f.down.hom)
    (e : (nerve (SingleObj G)) _⦋1⦌) : InfinityCat.IsCoCartesianEdge q (A.app _ (f, e)) := by
  have hS : Quasicategory finPointedNerve.{u} :=
    quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)
  let t : (finPointedNerve.{u} ⊗ nerve (SingleObj G)) _⦋2⦌ :=
    (finPointedNerve.σ 1 f, (nerve (SingleObj G)).σ 0 e)
  have h₁ : O.δ 1 (A.app _ t) = A.app _ (f, e) :=
    (δ_naturality_apply A 1 t).symm.trans (congrArg (A.app _)
      (Prod.ext (δ_comp_σ_self_apply 1 f) (δ_comp_σ_succ_apply 0 e)))
  have h₂ : O.δ 2 (A.app _ t) = A.app _ (f, (nerve (SingleObj G)).σ 0 ((nerve _).δ 1 e)) :=
    (δ_naturality_apply A 2 t).symm.trans (congrArg (A.app _)
      (Prod.ext (δ_comp_σ_succ_apply 1 f) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e)))
  have h₀ : O.δ 0 (A.app _ t) = A.app _ (finPointedNerve.{u}.σ 0 (finPointedNerve.{u}.δ 0 f), e) :=
    (δ_naturality_apply A 0 t).symm.trans (congrArg (A.app _)
      (Prod.ext (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) f) (δ_comp_σ_self_apply 0 e)))
  rw [← h₁]
  refine InfinityCat.IsCoCartesianEdge.long_of_triangle ⟨hq⟩ (A.app _ t) ?_ ?_
  · rw [h₂]
    exact isCocartesianEdge_iff.1 (hinert _ f hf)
  · obtain ⟨I⟩ := (nerve.nonempty_invStruct_iff (Edge.mk' e)).2
      (inferInstanceAs (IsIso (C := SingleObj G) _))
    let s := finPointedNerve.{u}.δ 0 f
    have hs : (SSet.const s : nerve (SingleObj G) ⟶ _).app _ e = finPointedNerve.{u}.σ 0 s :=
      congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => finPointedNerve.{u}.map θ.op s) (Subsingleton.elim _ _)
    rw [h₀, ← hs]
    exact InfinityCat.isCoCartesianEdge_of_isInvertibleEdge ⟨hq⟩
      ((Edge.mk' e).map (lift (SSet.const s) (𝟙 _) ≫ A)) ⟨(I.map _).ofEq rfl⟩

omit [Group G] in
theorem coverCone_vertex (g : G) : (coverCone.app (op ⦋0⦌) fun _ => g).1 =
    ComposableArrows.mk₁ (C := Vertices G) (X₀ := some g) (X₁ := none)
      (homOfLE fun h => nomatch h) :=
  vertices_ext fun j => by
    induction j using Fin.lastCases with
    | last => exact conePoint_last (Δ := op ⦋0⦌) fun _ => g
    | cast j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact conePoint_castSucc (Δ := op ⦋0⦌) (fun _ => g) 0

/-- The projection of the tuple at an element of the group. -/
theorem algebraCone_vertex (g : G) : ((algebraCone ρ i A).app (op ⦋0⦌) fun _ => g).1 =
    A.app _ (finStarEdge (FinPointed.proj n (ρ g i)),
      ComposableArrows.mk₁ (C := SingleObj G) (X₀ := SingleObj.star G) (X₁ := SingleObj.star G)
        (1 * g⁻¹ : G)) := by
  refine (congrArg ((fromVertices ρ i ≫ A).app _) (coverCone_vertex g)).trans ?_
  refine congrArg (A.app _) (Prod.ext (ULift.ext _ _ ?_) ?_)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The tuple of an algebra is the product of the copies of its underlying object, indexed by the
group if this acts simply transitively. -/
theorem isProductOf_algebra (hq : IsInfinityOperad q) (hA : A ≫ q = fst _ _)
    (hinert : ∀ (b : (nerve (SingleObj G)) _⦋0⦌) (f : finPointedNerve.{u} _⦋1⦌),
      FinPointed.inert f.down.hom → IsCocartesianEdge q (A.app _ (f, (nerve (SingleObj G)).σ 0 b)))
    {ε : Fin n ≃ G} (hε : ∀ j, ρ (ε j) i = j) :
    IsProductOf q (algebraTuple ρ A) (algebraCone ρ i A) ε := by
  intro b
  refine hq.2.2.1 n _ _ ?_ fun j => ⟨?_, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hA _) _).trans ?_
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  · refine (congrArg (O.δ 1) (algebraCone_vertex _)).trans ?_
    refine (δ_naturality_apply A 1 _).symm.trans ?_
    exact congrArg (A.app _)
      (Prod.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) (ComposableArrows.ext₀ rfl))
  · rw [algebraCone_vertex, hε]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hA _) _
  · rw [algebraCone_vertex, hε]
    exact isCocartesianEdge_iff.2 (isCoCartesianEdge_algebra hq.1 hinert
      (FinPointed.inert_proj n j) _)

end ComplementaryLemmas.InducedTuple
