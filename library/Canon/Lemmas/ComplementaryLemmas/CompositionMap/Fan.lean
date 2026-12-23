import Canon.Lemmas.ComplementaryLemmas.CompositionMap.MappingSpace
import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.Lifting
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension

/-!
# Simplices of a quasicategory with a given first edge

Let `f : x ⟶ y` be an edge of a simplicial set `X` and `z` a vertex.  The simplices of `X` with
first edge `f` that are constant at `z` after it form a simplicial set `fan f z`.  Leaving out the
first vertex gives a map to `Hom^L_X(y, z)`, and leaving out the second one a map to
`Hom^L_X(x, z)`.  If `X` is a quasicategory, the first map is a trivial fibration, as it lifts
boundaries by fillers of inner horns.  If moreover `f` is invertible, so is the second one, by
fillers of outer horns.

See more: Lurie, *Higher topos theory*, Section 1.2.2 and Proposition 1.2.4.3.

## Main results

* `ComplementaryLemmas.CompositionMap.fan`, `ComplementaryLemmas.CompositionMap.face`: the simplices with first
  edge `f` and the two maps.
* `ComplementaryLemmas.CompositionMap.trivialFibrations_face_zero` and
  `ComplementaryLemmas.CompositionMap.trivialFibrations_face_one`: they are trivial fibrations.
-/

universe u

open CategoryTheory Simplicial Opposite SSet SimplexCategory
open FoundationalLemmas.CoCartesianSlice (initialEdge)

noncomputable section

namespace ComplementaryLemmas.CompositionMap

variable {X : SSet.{u}}

/-- Adding two first vertices keeps the edge between them. -/
theorem initialEdge_addBottom {m n : SimplexCategory} (θ : m ⟶ n) :
    initialEdge (m.len + 1) ≫ addBottom.map (addBottom.map θ) = initialEdge (n.len + 1) := by
  refine Hom.ext_one_left _ _ ?_ ?_ <;> rfl

/-- Adding two first vertices keeps the face opposite to them. -/
theorem δ_δ_addBottom {m n : SimplexCategory} (θ : m ⟶ n) :
    (δ (0 : Fin (m.len + 2)) ≫ δ (0 : Fin (m.len + 3))) ≫ addBottom.map (addBottom.map θ) =
      θ ≫ δ (0 : Fin (n.len + 2)) ≫ δ (0 : Fin (n.len + 3)) :=
  rfl

/-- The inclusion of the face opposite to one of two added vertices. -/
def skip (e : Fin 2) : addBottom ⟶ addBottom ⋙ addBottom where
  app n := δ (e.castLE (Nat.le_add_left 2 (n.len + 1)))
  naturality m n θ := by
    refine Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
    fin_cases e
    · rfl
    · induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl

variable (f : X _⦋1⦌) (z : X _⦋0⦌)

/-- The simplices with first edge `f` whose further vertices form a simplex constant at `z`. -/
def fan : Subcomplex ((addBottom ⋙ addBottom).op ⋙ X) where
  obj n := {s : X _⦋n.unop.len + 2⦌ | X.map (initialEdge (n.unop.len + 1)).op s = f ∧
    X.map (δ (0 : Fin (n.unop.len + 2)) ≫ δ (0 : Fin (n.unop.len + 3))).op s =
      X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op z}
  map {n m} θ s hs := by
    obtain ⟨h₁, h₂⟩ := hs
    refine ⟨?_, ?_⟩
    · refine Eq.trans ?_ h₁
      rw [← initialEdge_addBottom θ.unop]
      exact (Functor.map_comp_apply X _ _ s).symm
    · refine (Functor.map_comp_apply X _ _ s).symm.trans ?_
      refine (congrArg (fun g ↦ X.map g.op s) (δ_δ_addBottom θ.unop)).trans ?_
      refine (Functor.map_comp_apply X _ _ s).trans ((congrArg (X.map θ) h₂).trans ?_)
      exact (Functor.map_comp_apply X _ _ z).symm

/-- The first vertex of the face opposite to one vertex of the first edge is the other one. -/
theorem const_skip (e : Fin 2) (n : SimplexCategory) :
    SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0 ≫ (skip e).app n = δ e ≫ initialEdge (n.len + 1) := by
  refine Hom.ext_zero_left _ _ ?_
  fin_cases e <;> rfl

/-- The face opposite to the first two vertices is a face of the two faces opposite to one of
them. -/
theorem δ_skip (e : Fin 2) (n : SimplexCategory) :
    δ (0 : Fin (n.len + 2)) ≫ (skip e).app n =
      δ (0 : Fin (n.len + 2)) ≫ δ (0 : Fin (n.len + 3)) := by
  fin_cases e <;> rfl

/-- The face opposite to the vertex `e` of the first edge, as a simplex of the left mapping space
from the other end of this edge to `z`. -/
def face (e : Fin 2) : (fan f z : SSet.{u}) ⟶ homL X (X.δ e f) z :=
  Subcomplex.lift ((fan f z).ι ≫ Functor.whiskerRight (NatTrans.op (skip e)) X) (by
    rintro n _ ⟨⟨s, rfl, h₂⟩, rfl⟩
    refine ⟨?_, Eq.trans ?_ h₂⟩
    · refine (Functor.map_comp_apply X _ _ s).symm.trans ?_
      refine (congrArg (fun g ↦ X.map g.op s) (const_skip e n.unop)).trans ?_
      exact Functor.map_comp_apply X _ _ s
    · refine (Functor.map_comp_apply X _ _ s).symm.trans ?_
      exact congrArg (fun g ↦ X.map g.op s) (δ_skip e n.unop))

/-- The faces of a simplex with first edge `f`. -/
theorem fan_δ {n : ℕ} (j : Fin (n + 2)) (s : (fan f z : SSet.{u}) _⦋n + 1⦌) :
    (((fan f z : SSet.{u}).δ j s).1 : X _⦋n + 2⦌) = X.δ (j.succ.succ : Fin (n + 4)) s.1 :=
  congrArg (fun g : ⦋n + 2⦌ ⟶ ⦋n + 3⦌ ↦ X.map g.op s.1)
    ((congrArg addBottom.map (addBottom_map_δ j)).trans (addBottom_map_δ j.succ))

variable {f z}

/-- Lifts of a vertex along `face f z e` are fillers of triangles. -/
theorem hasLiftingProperty_face_zero (e : Fin 2)
    (fill : ∀ (A : X _⦋1⦌), X.δ 1 A = X.δ e f → ∃ s : X _⦋2⦌,
      X.δ (e.castLE (Nat.le_add_left 2 1)) s = A ∧ X.δ 2 s = f) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (face f z e) := by
  constructor
  intro u v sq
  obtain ⟨⟨A, h₁, h₂⟩, hA⟩ : ∃ A, A = SSet.yonedaEquiv v := ⟨_, rfl⟩
  obtain ⟨s, h₃, h₄⟩ := fill A (by
    refine Eq.trans ?_ h₁
    exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ X.map g.op A) (Hom.ext_zero_left _ _ rfl))
  let t : (fan f z : SSet.{u}) _⦋0⦌ := ⟨s, by
    refine Eq.trans ?_ h₄
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map g.op s) (Hom.ext_one_left _ _ rfl rfl), by
    refine Eq.trans ?_ h₂
    rw [← h₃]
    refine Eq.trans ?_ (Functor.map_comp_apply X _ _ s)
    exact congrArg (fun g ↦ X.map g.op s) (δ_skip e ⦋0⦌).symm⟩
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm t, fac_left := boundary.hom_ext₀,
             fac_right := SSet.yonedaEquiv.injective ?_ }⟩⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← hA]
  exact Subtype.ext h₃

/-- Lifts of a boundary along `face f z e` are fillers of horns. -/
theorem hasLiftingProperty_face_succ (e : Fin 2) (k : ℕ)
    (fill : ∀ (A : X _⦋k + 2⦌) (B : Fin (k + 2) → X _⦋k + 2⦌),
      (∀ i, X.δ i.succ A = X.δ (e.castLE (Nat.le_add_left 2 (k + 1))) (B i)) →
      (∀ (i l : Fin (k + 2)) (hil : i < l), X.δ l.succ (B i) = X.δ (i.succ.succ.castPred
          (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 hil)))) (B l)) →
      (∀ i, X.map (initialEdge (k + 1)).op (B i) = f) →
      ∃ s : X _⦋k + 3⦌, X.δ (e.castLE (Nat.le_add_left 2 (k + 2))) s = A ∧
        ∀ i, X.δ i.succ.succ s = B i) :
    HasLiftingProperty (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι (face f z e) := by
  constructor
  intro u v sq
  let b := SSet.yonedaEquiv v
  let η : Fin (k + 2) → (fan f z : SSet.{u}) _⦋k⦌ := fun i ↦ SSet.yonedaEquiv (boundary.ι i ≫ u)
  have hη : ∀ i, (face f z e).app _ (η i) = (homL X (X.δ e f) z : SSet.{u}).δ i b := fun i ↦ by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, boundary.ι_ι_assoc,
      InfinityCat.yonedaEquiv_δ_comp]
  have hηη : ∀ (i l : Fin (k + 1)), i ≤ l →
      X.δ l.succ.succ ((η i.castSucc).1 : X _⦋k + 2⦌) =
        X.δ (i.succ.succ : Fin (k + 3)) (η l.succ).1 := by
    intro i l hil
    obtain _ | k := k
    · obtain rfl : i = 0 := by fin_cases i; rfl
      obtain rfl : l = 0 := by fin_cases l; rfl
      have e : δ ((0 : Fin 1).succ.succ) = initialEdge 1 := Hom.ext_one_left _ _ rfl rfl
      exact ((congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map g.op (η (Fin.castSucc 0)).1) e).trans
        (η (Fin.castSucc 0)).2.1).trans
        ((congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map g.op (η (Fin.succ 0)).1) e).trans
          (η (Fin.succ 0)).2.1).symm
    · refine (fan_δ f z l (η i.castSucc)).symm.trans
        ((congrArg Subtype.val ?_).trans (fan_δ f z i (η l.succ)))
      rw [← InfinityCat.yonedaEquiv_δ_comp, ← InfinityCat.yonedaEquiv_δ_comp]
      congr 1
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, boundary.ι_ι,
        boundary.ι_ι]
      exact (stdSimplex.δ_comp_δ hil).symm
  obtain ⟨s, h₁, h₂⟩ := fill b.1 (fun i ↦ (η i).1) (fun i ↦ by
      refine (homL_δ i b).symm.trans ((congrArg Subtype.val (hη i)).symm.trans ?_)
      rfl) (fun i l hil ↦ by
      obtain ⟨l, rfl⟩ := l.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hil)
      obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hil)
      refine (hηη i l (Fin.castSucc_lt_succ_iff.1 hil)).trans ?_
      exact congrArg (fun j : Fin (k + 3) ↦ X.δ j ((η l.succ).1 : X _⦋k + 2⦌)) (Fin.ext rfl))
    fun i ↦ (η i).2.1
  let t : (fan f z : SSet.{u}) _⦋k + 1⦌ := ⟨s, by
    refine Eq.trans ?_ (η (Fin.last _)).2.1
    rw [← h₂]
    refine Eq.trans ?_ (Functor.map_comp_apply X _ _ s)
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋k + 3⦌ ↦ X.map g.op s) (Hom.ext_one_left _ _ rfl rfl), by
    refine Eq.trans ?_ b.2.2
    rw [← h₁]
    refine Eq.trans ?_ (Functor.map_comp_apply X _ _ s)
    exact congrArg (fun g ↦ X.map g.op s) (δ_skip e ⦋k + 1⦌).symm⟩
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm t, fac_left := boundary.hom_ext fun i ↦
               SSet.yonedaEquiv.injective ?_,
             fac_right := SSet.yonedaEquiv.injective ?_ }⟩⟩
  · rw [boundary.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact Subtype.ext ((fan_δ f z i t).trans (h₂ i))
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact Subtype.ext h₁

/-- Fillers of the horns without the face opposite to the second vertex. -/
theorem exists_filler_one [Quasicategory X] {n : ℕ} (A : X _⦋n + 1⦌)
    (B : Fin (n + 1) → X _⦋n + 1⦌) (hAB : ∀ i, X.δ i.succ A = X.δ 0 (B i))
    (hBB : ∀ (i l : Fin (n + 1)) (hil : i < l), X.δ l.succ (B i) = X.δ (i.succ.succ.castPred
      (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 hil)))) (B l)) :
    ∃ s : X _⦋n + 2⦌, X.δ 0 s = A ∧ ∀ i, X.δ i.succ.succ s = B i := by
  obtain ⟨s, hs, -⟩ := SatakeTheory.DisjointAction.exists_simplex_of_faces
    (p := stdSimplex.isTerminalObj₀.from X) (i := 1) (Fin.cases A (Fin.cases A B))
    (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
    (fun j k hj hk h ↦ by
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero fun e ↦ hk (congrArg Fin.succ e)
      induction j using Fin.cases with
      | zero => exact hAB k
      | succ j =>
        obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero fun e ↦ hj (congrArg Fin.succ e)
        exact hBB j k (Fin.succ_lt_succ_iff.1 (Fin.succ_lt_succ_iff.1 h)))
    (fun j hj ↦ stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
    fun σ₀ _ _ ↦ by
      obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (Fin.succ_pos 0)
        (Fin.succ_lt_succ_iff.2 Fin.last_pos) σ₀
      exact ⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨s, hs 0 (Fin.succ_ne_zero 0).symm,
    fun i ↦ hs _ fun e ↦ Fin.succ_ne_zero i (Fin.succ_injective _ e)⟩

variable (f z)

/-- The simplices with first edge `f` are a trivial fibration over those without the first
vertex. -/
theorem trivialFibrations_face_zero [Quasicategory X] : trivialFibrations (face f z 0) := by
  rw [trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨_ | n⟩
  · refine hasLiftingProperty_face_zero 0 fun A hA ↦ ?_
    obtain ⟨s, h₁, h₂⟩ := exists_filler_one A (fun _ ↦ f) (fun i ↦ by fin_cases i; exact hA)
      (fun i l hil ↦ absurd hil (by fin_cases i; fin_cases l; exact lt_irrefl _))
    exact ⟨s, h₁, h₂ 0⟩
  · exact hasLiftingProperty_face_succ 0 n fun A B hAB hBB _ ↦ exists_filler_one A B hAB hBB

variable {f}

/-- If `f` is invertible, the simplices with first edge `f` are also a trivial fibration over
those without the second vertex. -/
theorem trivialFibrations_face_one [Quasicategory X] (hf : X.IsInvertibleEdge f) :
    trivialFibrations (face f z 1) := by
  have h := InfinityCat.isCoCartesianEdge_of_invertible hf
  have e {n : ℕ} (T T' : Δ[0] _⦋n⦌) : T = T' :=
    stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  rw [trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨_ | n⟩
  · refine hasLiftingProperty_face_zero 1 fun A hA ↦ ?_
    obtain ⟨s, h₁, h₂, -⟩ := FoundationalLemmas.CoCartesianSlice.exists_filler h A (fun _ ↦ f)
      (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) (fun i ↦ by fin_cases i; exact hA)
      (fun i l hil ↦ absurd hil (by fin_cases i; fin_cases l; exact lt_irrefl _))
      (by
        rw [show initialEdge 0 = 𝟙 _ from Hom.ext_one_left _ _ rfl rfl]
        simp) (e _ _) fun i ↦ e _ _
    exact ⟨s, h₁, h₂ 0⟩
  · refine hasLiftingProperty_face_succ 1 n fun A B hAB hBB hB ↦ ?_
    obtain ⟨s, h₁, h₂, -⟩ := FoundationalLemmas.CoCartesianSlice.exists_filler h A B
      (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) hAB hBB (hB _) (e _ _) fun i ↦ e _ _
    exact ⟨s, h₁, h₂⟩

end ComplementaryLemmas.CompositionMap
