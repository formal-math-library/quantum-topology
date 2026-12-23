import Canon.AlgebraicTopology.SimplicialSpace.SemiSegal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

universe u

open CategoryTheory Opposite Simplicial SimplexCategory

namespace SemiSegalRegimeExamples

/-- On the regime (the nerve of a category, a quasicategory), the core keeps an edge `f` exactly
when `f` is an isomorphism: an invertible edge of the nerve is an isomorphism, and for an
isomorphism every edge of the simplex (`f` and the identities at its ends) is invertible.
Catalogue: qt-con-classifying-spaces-x-n-of-k-morphisms-in-an-1-category. -/
theorem edgeMk_mem_invEdgeCore_nerve_iff {D : Type u} [Category.{u} D] {x y : D} (f : x ⟶ y) :
    (nerve.edgeMk f).edge ∈ (nerve D).invEdgeCore.obj (op ⦋1⦌) ↔ IsIso f := by
  have key : ∀ (a b : ComposableArrows D 0) (e : (nerve D).Edge a b),
      IsIso e.edge.hom → Nonempty e.InvStruct := by
    intro a b e hiso
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    have : IsIso g := hiso
    have h₁ := ((nerve.nonempty_compStruct_iff g (inv g) (𝟙 a)).2 (IsIso.hom_inv_id g)).some
    have h₂ := ((nerve.nonempty_compStruct_iff (inv g) g (𝟙 b)).2 (IsIso.inv_hom_id g)).some
    rw [nerve.edgeMk_id] at h₁ h₂
    exact ⟨⟨nerve.edgeMk (inv g), h₁, h₂⟩⟩
  constructor
  · intro h
    obtain ⟨x₀, x₁, e, he, ⟨I⟩⟩ := h (𝟙 _)
    have I' := I.ofEq (show e.edge = (nerve.edgeMk f).edge from he)
    have h₁ := nerve.homEquiv_comp I'.homInvId
    have h₂ := nerve.homEquiv_comp I'.invHomId
    rw [nerve.homEquiv_edgeMk, nerve.homEquiv_id] at h₁ h₂
    exact ⟨⟨_, h₁, h₂⟩⟩
  · intro hf α
    have hall : ∀ (i j : Fin 2) (k : i ⟶ j), IsIso ((ComposableArrows.mk₁ f).map k) := by
      intro i j k
      fin_cases i <;> fin_cases j
      · change IsIso (𝟙 x)
        infer_instance
      · change IsIso f
        exact hf
      · exact absurd (leOfHom k) (by decide)
      · change IsIso (𝟙 y)
        infer_instance
    refine ⟨_, _, SSet.Edge.mk' _, rfl, key _ _ _ ?_⟩
    apply hall
    exact homOfLE (α.toOrderHom.monotone (Fin.zero_le _))

/-- On the regime: every simplex of the nerve of a groupoid lies in the core, so the core of the
nerve of a groupoid is the whole nerve.
Catalogue: qt-con-classifying-spaces-x-n-of-k-morphisms-in-an-1-category. -/
theorem mem_invEdgeCore_nerve_groupoid {G : Type u} [Groupoid.{u} G] (n : SimplexCategoryᵒᵖ)
    (σ : (nerve G).obj n) : σ ∈ (nerve G).invEdgeCore.obj n := by
  have key : ∀ (a b : ComposableArrows G 0) (e : (nerve G).Edge a b), Nonempty e.InvStruct := by
    intro a b e
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    have h₁ := ((nerve.nonempty_compStruct_iff g (inv g) (𝟙 a)).2 (IsIso.hom_inv_id g)).some
    have h₂ := ((nerve.nonempty_compStruct_iff (inv g) g (𝟙 b)).2 (IsIso.inv_hom_id g)).some
    rw [nerve.edgeMk_id] at h₁ h₂
    exact ⟨⟨nerve.edgeMk (inv g), h₁, h₂⟩⟩
  intro α
  exact ⟨_, _, SSet.Edge.mk' _, rfl, key _ _ _⟩

/-- Off the regime: the horn `Λ[2, 1]` is not a quasicategory (the identity of `Λ[2, 1]` has no
filler, since the top simplex of `Δ[2]` does not lie in the horn), and its core drops the edge
`0 → 1`, which has no inverse edge.
Catalogue: qt-con-classifying-spaces-x-n-of-k-morphisms-in-an-1-category. -/
theorem horn_not_quasicategory_and_edge_not_mem_invEdgeCore :
    ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{0}) ∧
      SSet.horn.edge 2 1 0 1 (Fin.zero_le _) (of_decide_eq_true rfl) ∉
        (Λ[2, 1] : SSet.{0}).invEdgeCore.obj (op ⦋1⦌) := by
  constructor
  · intro hQ
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (S := (Λ[2, 1] : SSet.{0})) (n := 2)
      (i := 1) (by decide) (by decide) (𝟙 _)
    obtain ⟨j, -, hj⟩ := (SSet.mem_horn_iff_notMem_range _ _).1 (SSet.yonedaEquiv σ).2
    apply hj
    refine ⟨j, ?_⟩
    let v : (Λ[2, 1] : SSet.{0}) _⦋0⦌ := SSet.horn.const 0 1 j (op ⦋0⦌)
    have hv : v = σ.app (op ⦋0⦌) (Λ[2, 1].ι.app (op ⦋0⦌) v) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) v) hσ
    have e₁ := SSet.stdSimplex.map_objEquiv_op_apply (SSet.yonedaEquiv σ)
      (Λ[2, 1].ι.app (op ⦋0⦌) v)
    rw [Equiv.symm_apply_apply] at e₁
    rw [← e₁] at hv
    exact (congrArg (fun x : (Λ[2, 1] : SSet.{0}) _⦋0⦌ => x.val 0) hv).symm
  · intro h
    obtain ⟨x₀, x₁, e, he, ⟨I⟩⟩ := h (𝟙 _)
    have I' := I.map Λ[2, 1].ι
    have hE : (e.map Λ[2, 1].ι).edge =
        (SSet.horn.edge 2 1 0 1 (Fin.zero_le _) (of_decide_eq_true rfl) :
          (Λ[2, 1] : SSet.{0}) _⦋1⦌).val := by
      rw [SSet.Edge.map_edge, he]
      rfl
    have key := (SSet.stdSimplex.objEquiv I'.inv.edge).toOrderHom.monotone
      (show (0 : Fin 2) ≤ 1 by decide)
    have h₁ := congrArg (fun x => (SSet.stdSimplex.objEquiv x).toOrderHom 0) I'.inv.src_eq
    have h₀ := congrArg (fun x => (SSet.stdSimplex.objEquiv x).toOrderHom 0) I'.inv.tgt_eq
    have g₁ : (SSet.stdSimplex.objEquiv (Λ[2, 1].ι.app _ x₁)).toOrderHom 0 = 1 := by
      rw [← (e.map Λ[2, 1].ι).tgt_eq, hE]
      rfl
    have g₀ : (SSet.stdSimplex.objEquiv (Λ[2, 1].ι.app _ x₀)).toOrderHom 0 = 0 := by
      rw [← (e.map Λ[2, 1].ι).src_eq, hE]
      rfl
    have : (1 : Fin 3) ≤ 0 := g₁ ▸ g₀ ▸ h₁ ▸ h₀ ▸ key
    exact absurd this (by decide)

/-- On the regime: the core functor, applied to the map of nerves of a functor `F`, sends the
invertible edge of an isomorphism `f` to the invertible edge of `F f` (restriction of maps).
Catalogue: qt-con-classifying-spaces-x-n-of-k-morphisms-in-an-1-category. -/
theorem invEdgeCoreFunctor_map_nerveMap {D E : Type u} [Category.{u} D] [Category.{u} E]
    (F : D ⥤ E) {x y : D} (f : x ⟶ y) [IsIso f] :
    ((SSet.invEdgeCoreFunctor.map (nerveMap F)).app (op ⦋1⦌)
      ⟨(nerve.edgeMk f).edge, (edgeMk_mem_invEdgeCore_nerve_iff f).2 inferInstance⟩).val =
      (nerve.edgeMk (F.map f)).edge :=
  nerveMap_app_mk₁ F f

/-- On the regime: for a quasicategory `C`, each `Fun(Δ[n], C)` is again a quasicategory, and the
value of the classifying diagram at `[n]` is its core `invEdgeCore`.
Catalogue: qt-con-classifying-spaces-x-n-of-k-morphisms-in-an-1-category. -/
theorem classifyingDiagram_obj_of_quasicategory (C : SSet.{u}) [SSet.Quasicategory C] (n : ℕ) :
    SSet.Quasicategory ((ihom (Δ[n] : SSet.{u})).obj C) ∧
      C.classifyingDiagram.obj (op ⦋n⦌) =
        (((ihom (Δ[n] : SSet.{u})).obj C).invEdgeCore : SSet.{u}) :=
  ⟨inferInstance, rfl⟩

/-- The vertices of `τ_{I,σ}` are pairwise distinct, for the source's data
`I = {i₋ < i_m < ⋯ < i₁ < i₊} ⊆ [n]`: the interior points lie strictly between `i₋` and `i₊` and
are strictly decreasing.
Catalogue: qt-not-cordier-s-simplicial-thickening-c. -/
theorem chainSimplex_obj_injective {n m : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    (v : Fin m → Fin (n + 1)) (hanti : StrictAnti v) (hin : ∀ l, i < v l ∧ v l < j)
    (σ : Equiv.Perm (Fin m)) :
    Function.Injective fun k => ((SimplicialThickening.chainSimplex hij v
      (fun l => ⟨(hin l).1.le, (hin l).2.le⟩) σ).obj k).I := by
  have one : ∀ k k' : Fin (m + 1), k < k' →
      ((SimplicialThickening.chainSimplex hij v
        (fun l => ⟨(hin l).1.le, (hin l).2.le⟩) σ).obj k).I ≠
      ((SimplicialThickening.chainSimplex hij v
        (fun l => ⟨(hin l).1.le, (hin l).2.le⟩) σ).obj k').I := by
    intro k k' hlt h
    have hk : (k : ℕ) < m := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ k'.isLt)
    have mem : v (σ ⟨k, hk⟩) ∈ ((SimplicialThickening.chainSimplex hij v
        (fun l => ⟨(hin l).1.le, (hin l).2.le⟩) σ).obj k').I :=
      Or.inr ⟨⟨k, hk⟩, hlt, rfl⟩
    rw [← h] at mem
    rcases mem with (h₁ | h₂) | ⟨l, hl, hvl⟩
    · exact (hin _).1.ne' h₁
    · exact (hin _).2.ne (Set.mem_singleton_iff.mp h₂)
    · have := σ.injective (hanti.injective hvl)
      rw [this] at hl
      exact lt_irrefl _ (show (k : ℕ) < k from hl)
  intro k k' h
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd h (one k k' hlt)
  · exact heq
  · exact absurd h.symm (one k' k hgt)

/-- Off the source's data (a repeated interior point, which no subset `I ⊆ [n]` has): with
`v = (1, 1)` between `0` and `2`, vertices `1` and `2` of the chain coincide.
Catalogue: qt-not-cordier-s-simplicial-thickening-c. -/
theorem chainSimplex_repeated_obj_one_eq_two :
    ((SimplicialThickening.chainSimplex (J := ℕ) (i := 0) (j := 2) (Nat.zero_le 2) ![1, 1]
      (of_decide_eq_true rfl) 1).obj 1).I =
    ((SimplicialThickening.chainSimplex (J := ℕ) (i := 0) (j := 2) (Nat.zero_le 2) ![1, 1]
      (of_decide_eq_true rfl) 1).obj 2).I := by
  ext x
  simp [SimplicialThickening.chainSimplex]
  omega

end SemiSegalRegimeExamples
