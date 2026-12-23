import Canon.Export.Higher.EquivalenceHornFillers
import Canon.Lemmas.Export.Higher.AsymmetricHornFillers
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Tests for fillers of horns with an invertible extreme edge

* `hasEquivalenceHornFillers_of_kanComplex`: Kan complexes fill these horns.
* `hasLeftEquivalenceHornFillers_iff_isInvertibleEdge`: in a quasicategory the hypothesis is
  that the edge is invertible.
* `hasEquivalenceHornFillers_of_isEmpty`: a simplicial set with no vertex fills them.
* `le_of_isIso_homMk`: in the nerve of a preorder an edge is an equivalence only if it goes both
  ways.
* `hasEquivalenceHornFillers_nerve`, `hasLeftEquivalenceHornFillers_nerve`: the nerve of any
  preorder fills these horns.
* `hasLeftEquivalenceHornFillers_nerve_and_exists_horn`: that of `0 < 1` fills the special left
  horns and not all left horns.
* `not_hasEquivalenceHornFillers_asymmetric`: left fillers alone do not give the right ones.
* `exists_horn_without_filler_nerve`: the nerve of `0 < 1` has an unfillable horn `Λ[2, 0]`; its
  edge `0 → 1` is not an equivalence.
* `not_hasLeftEquivalenceHornFillers_atMostThreeValues`: the simplices with at most three
  distinct entries in the nerve of the indiscrete category on four objects have inverses for
  every edge but do not fill every such horn of dimension three.
-/

namespace Export.EquivalenceHornFillersSanity

open CategoryTheory SSet Simplicial Opposite InfinityCat

universe u

/-- A Kan complex fills special outer horns. -/
theorem hasEquivalenceHornFillers_of_kanComplex (S : SSet.{u}) [KanComplex S] :
    HasEquivalenceHornFillers S := by
  refine ⟨fun n f _ ↦ ?_, fun n f _ ↦ ?_⟩ <;>
  · obtain ⟨g, hg⟩ := KanComplex.hornFilling f
    exact ⟨g, hg.symm⟩

/-- In a quasicategory the hypothesis on the first edge says that it is an invertible edge. -/
theorem hasLeftEquivalenceHornFillers_iff_isInvertibleEdge (S : SSet.{u}) [Quasicategory S] :
    HasLeftEquivalenceHornFillers S ↔ ∀ (n : ℕ) (f : (Λ[n + 2, 0] : SSet.{u}) ⟶ S),
      S.IsInvertibleEdge (f.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (Nat.le_add_left 2 n)))) →
      ∃ g : Δ[n + 2] ⟶ S, Λ[n + 2, 0].ι ≫ g = f :=
  forall₂_congr fun _ _ ↦ imp_congr_left (isInvertibleEdge_iff_isIso_homMk (Edge.mk' _)).symm

/-- A simplicial set without vertices has no horn, so fills the special ones. -/
theorem hasEquivalenceHornFillers_of_isEmpty (S : SSet.{u}) [IsEmpty (S _⦋0⦌)] :
    HasEquivalenceHornFillers S :=
  ⟨fun n f _ ↦ isEmptyElim (f.app _ (horn.const n 0 0 (op ⦋0⦌))),
    fun n f _ ↦ isEmptyElim (f.app _ (horn.const n (Fin.last (n + 2)) 0 (op ⦋0⦌)))⟩

variable {P : Type u} [Preorder P]

/-- An edge of the nerve of a preorder whose class is invertible goes both ways. -/
theorem le_of_isIso_homMk {x y : (nerve P) _⦋0⦌} (e : Edge x y)
    (h : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated)) :
    nerveEquiv y ≤ nerveEquiv x := by
  let F : ((truncation 2).obj (nerve P)).HomotopyCategory ⥤ P :=
    Truncated.HomotopyCategory.lift (fun v ↦ nerveEquiv (C := P) v)
      (fun {_ _} e ↦ nerve.homEquiv (Edge.ofTruncated e))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
  exact leOfHom (F.map (inv (Truncated.HomotopyCategory.homMk e.toTruncated)))

/-- The vertices of a horn in the nerve of a preorder are monotone along its edges. -/
lemma le_of_card_le (n : ℕ) (i : Fin (n + 3)) (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ nerve P)
    (a b : Fin (n + 3)) (hab : a ≤ b) (H : Finset.card {i, a, b} ≤ n + 2) :
    nerveEquiv (σ.app _ (hornVertex n i a)) ≤ nerveEquiv (σ.app _ (hornVertex n i b)) := by
  obtain ⟨e, he₁, he₀⟩ := exists_horn_edge n i a b hab H
  rw [← he₁, ← he₀]
  exact nerve_le_of_edge σ e

/-- The face at the end points of an edge of a horn. -/
lemma δ_horn_edge (n : ℕ) (i a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card {i, a, b} ≤ n + 2) :
    (Λ[n + 2, i] : SSet.{u}).δ 1 (horn.edge (n + 2) i a b hab H) = hornVertex n i a ∧
      (Λ[n + 2, i] : SSet.{u}).δ 0 (horn.edge (n + 2) i a b hab H) = hornVertex n i b := by
  constructor <;> refine Subtype.ext (stdSimplex.ext _ _ fun j ↦ ?_) <;> fin_cases j <;> rfl

/-- The nerve of a preorder fills special outer horns. -/
theorem hasEquivalenceHornFillers_nerve : HasEquivalenceHornFillers (nerve P) := by
  constructor
  · intro n f hf
    have h10 : nerveEquiv (f.app _ (hornVertex n 0 1)) ≤
        nerveEquiv (f.app _ (hornVertex n 0 0)) := by
      have := le_of_isIso_homMk _ hf
      have hn : ∀ (k : Fin 2) e, (nerve P).δ k (f.app (op ⦋1⦌) e) =
          f.app (op ⦋0⦌) ((Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).δ k e) :=
        fun k e ↦ (NatTrans.naturality_apply f _ e).symm
      rw [hn, hn] at this
      exact (congrArg (fun v ↦ nerveEquiv (f.app _ v))
          (δ_horn_edge n 0 0 1 (Fin.zero_le _) _).2).symm.le.trans
        (this.trans (congrArg (fun v ↦ nerveEquiv (f.app _ v))
          (δ_horn_edge n 0 0 1 (Fin.zero_le _) _).1).le)
    obtain ⟨g, hg⟩ := exists_horn_extension_nerve n 0 f fun a b hab ↦ by
      have h0 : ∀ c, nerveEquiv (f.app _ (hornVertex n 0 0)) ≤
          nerveEquiv (f.app _ (hornVertex n 0 c)) := fun c ↦
        le_of_card_le n 0 f 0 c (Fin.zero_le _) (by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
          exact Finset.card_le_two.trans (by omega))
      obtain _ | n := n
      · have cases : ∀ a b : Fin (0 + 3), a ≤ b →
            a = b ∨ a = 0 ∨ (a = 1 ∧ b = 2) := by decide
        obtain rfl | rfl | ⟨rfl, rfl⟩ := cases a b hab
        · exact le_rfl
        · exact h0 b
        · exact h10.trans (h0 2)
      · exact le_of_card_le _ 0 f a b hab (Finset.card_le_three.trans (by omega))
    exact ⟨g, hg⟩
  · intro n f hf
    have hl : nerveEquiv (f.app _ (hornVertex n (Fin.last (n + 2)) (Fin.last (n + 2)))) ≤
        nerveEquiv (f.app _ (hornVertex n (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc)) := by
      have := le_of_isIso_homMk _ hf
      have hn : ∀ (k : Fin 2) e, (nerve P).δ k (f.app (op ⦋1⦌) e) =
          f.app (op ⦋0⦌) ((Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).δ k e) :=
        fun k e ↦ (NatTrans.naturality_apply f _ e).symm
      rw [hn, hn] at this
      exact (congrArg (fun v ↦ nerveEquiv (f.app _ v))
          (δ_horn_edge n (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
            (Fin.le_last _) _).2).symm.le.trans
        (this.trans (congrArg (fun v ↦ nerveEquiv (f.app _ v))
          (δ_horn_edge n (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
            (Fin.le_last _) _).1).le)
    obtain ⟨g, hg⟩ := exists_horn_extension_nerve n (Fin.last (n + 2)) f fun a b hab ↦ by
      have h0 : ∀ c, nerveEquiv (f.app _ (hornVertex n (Fin.last (n + 2)) c)) ≤
          nerveEquiv (f.app _ (hornVertex n (Fin.last (n + 2)) (Fin.last (n + 2)))) := fun c ↦
        le_of_card_le n (Fin.last (n + 2)) f c (Fin.last (n + 2)) (Fin.le_last _) (by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
          exact Finset.card_le_two.trans (by omega))
      obtain _ | n := n
      · have cases : ∀ a b : Fin (0 + 3), a ≤ b →
            a = b ∨ b = Fin.last (0 + 2) ∨ (a = 0 ∧ b = (Fin.last (0 + 1)).castSucc) := by decide
        obtain rfl | rfl | ⟨rfl, rfl⟩ := cases a b hab
        · exact le_rfl
        · exact h0 a
        · exact (h0 0).trans hl
      · exact le_of_card_le _ (Fin.last _) f a b hab (Finset.card_le_three.trans (by omega))
    exact ⟨g, hg⟩

/-- The nerve of `0 < 1` has a horn `Λ[2, 0]` with vertices `0, 1, 0`, and no filler. -/
theorem exists_horn_without_filler_nerve :
    ∃ f : (Λ[2, (0 : Fin 3)] : SSet.{0}) ⟶ nerve (Fin 2),
      ∀ g : Δ[2] ⟶ nerve (Fin 2), Λ[2, (0 : Fin 3)].ι ≫ g ≠ f := by
  let v : (Λ[2, (0 : Fin 3)] : SSet.{0}) _⦋0⦌ → Fin 2 := fun w ↦
    ![0, 1, 0] (stdSimplex.obj₀Equiv.{0} w.1)
  have hv : ∀ e : (Λ[2, (0 : Fin 3)] : SSet.{0}) _⦋1⦌,
      v ((Λ[2, (0 : Fin 3)] : SSet.{0}).δ 1 e) ≤ v ((Λ[2, (0 : Fin 3)] : SSet.{0}).δ 0 e) := by
    rintro ⟨e, he⟩
    have key : ∀ x y : Fin 3, x ≤ y → ¬ (x = 1 ∧ y = 2) → ![(0 : Fin 2), 1, 0] x ≤
        ![(0 : Fin 2), 1, 0] y := by decide
    refine key _ _ ((stdSimplex.asOrderHom e).monotone (Fin.zero_le 1)) ?_
    rintro ⟨h₁, h₂⟩
    refine he (Set.eq_univ_iff_forall.2 fun j ↦ ?_)
    fin_cases j
    · exact Or.inr rfl
    · exact Or.inl ⟨0, h₁⟩
    · exact Or.inl ⟨1, h₂⟩
  refine ⟨nerveHomMk v hv, fun g hg ↦ ?_⟩
  have hk : ∀ k : Fin 3, nerveEquiv (g.app _ (stdSimplex.obj₀Equiv.symm k)) =
      (![0, 1, 0] : Fin 3 → Fin 2) k := fun k ↦
    (congrArg nerveEquiv (congrFun (congrArg (fun φ : (Λ[2, (0 : Fin 3)] : SSet.{0}) ⟶
      nerve (Fin 2) ↦ (φ.app (op ⦋0⦌) : _ → _)) hg) (hornVertex 0 0 k))).trans
      ((congrArg nerveEquiv (nerveHomMk_app_zero v hv _)).trans
        ((nerveEquiv.apply_symm_apply _).trans
          (congrArg ![(0 : Fin 2), 1, 0] (stdSimplex.obj₀Equiv.{0}.apply_symm_apply k))))
  have := nerve_le_of_vertex_le g (show (1 : Fin 3) ≤ 2 by decide)
  rw [hk 1, hk 2] at this
  exact absurd this (by decide)

/-- The nerve of a preorder, a quasicategory most of whose edges have no inverse, fills the special
left horns. -/
theorem hasLeftEquivalenceHornFillers_nerve : HasLeftEquivalenceHornFillers (nerve P) :=
  hasEquivalenceHornFillers_nerve.1

/-- The nerve of `0 < 1` fills the special left horns, but not every left horn: the condition on the
first edge is needed. -/
theorem hasLeftEquivalenceHornFillers_nerve_and_exists_horn :
    HasLeftEquivalenceHornFillers (nerve (Fin 2)) ∧
      ∃ f : (Λ[2, (0 : Fin 3)] : SSet.{0}) ⟶ nerve (Fin 2),
        ∀ g : Δ[2] ⟶ nerve (Fin 2), Λ[2, (0 : Fin 3)].ι ≫ g ≠ f :=
  ⟨hasLeftEquivalenceHornFillers_nerve, exists_horn_without_filler_nerve⟩

/-- The simplices with at most three distinct entries in the nerve of the indiscrete category on
four objects. -/
def atMostThreeValues : SSet.{0} where
  obj n := {x : Fin (n.unop.len + 1) → Fin 4 // (Finset.univ.image x).card ≤ 3}
  map φ := ↾fun x ↦ ⟨x.1 ∘ φ.unop.toOrderHom,
    le_trans (Finset.card_le_card fun _ ↦ by
      simp only [Finset.mem_image, Function.comp_apply]
      rintro ⟨i, -, rfl⟩
      exact ⟨_, Finset.mem_univ _, rfl⟩) x.2⟩

/-- Invertibility of the class of an edge does not depend on how its end points are named. -/
lemma isIso_homMk_mk' {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y)
    (h : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated)) :
    IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' e.edge).toTruncated) := by
  suffices H : ∀ (s : X _⦋1⦌) {x y : X _⦋0⦌} (hx : X.δ 1 s = x) (hy : X.δ 0 s = y),
      IsIso (Truncated.HomotopyCategory.homMk (Edge.mk s hx hy).toTruncated) →
        IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated) from
    H e.edge e.src_eq e.tgt_eq h
  intro s x y hx hy h
  subst hx hy
  exact h

/-- The simplices with at most three distinct entries fail to fill a left horn of dimension three
whose edge `0 → 1` is an equivalence. -/
theorem not_hasLeftEquivalenceHornFillers_atMostThreeValues :
    ¬ HasLeftEquivalenceHornFillers atMostThreeValues := by
  intro H
  let f : (Λ[1 + 2, (0 : Fin (1 + 3))] : SSet.{0}) ⟶ atMostThreeValues :=
    { app := fun n ↦ ↾fun s ↦ ⟨fun k ↦ stdSimplex.asOrderHom s.1 k, by
        obtain ⟨j, hj⟩ := Set.ne_univ_iff_exists_notMem _ |>.1 s.2
        exact (Finset.card_le_card (t := Finset.univ.erase j) fun y hy ↦ by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
          exact Finset.mem_erase.2 ⟨fun h ↦ hj (Or.inl ⟨k, h⟩), Finset.mem_univ _⟩).trans
          (by simp)⟩
      naturality := fun _ _ _ ↦ rfl }
  let vx (a : Fin 4) : atMostThreeValues _⦋0⦌ :=
    ⟨fun _ ↦ a, Finset.card_image_le.trans (by simp)⟩
  let ed (a b : Fin 4) : Edge (vx a) (vx b) :=
    .mk ⟨![a, b], Finset.card_image_le.trans (by simp)⟩
      (Subtype.ext (funext fun k : Fin 1 ↦ by fin_cases k; rfl))
      (Subtype.ext (funext fun k : Fin 1 ↦ by fin_cases k; rfl))
  let tri (a b c : Fin 4) : Edge.CompStruct (ed a b) (ed b c) (ed a c) :=
    .mk ⟨![a, b, c], Finset.card_image_le.trans (by simp)⟩
      (Subtype.ext (funext fun k : Fin 2 ↦ by fin_cases k <;> rfl))
      (Subtype.ext (funext fun k : Fin 2 ↦ by fin_cases k <;> rfl))
      (Subtype.ext (funext fun k : Fin 2 ↦ by fin_cases k <;> rfl))
  have hid (a : Fin 4) : (ed a a).toTruncated = Truncated.Edge.id _ :=
    Truncated.Edge.ext (Subtype.ext (funext fun k : Fin 2 ↦ by fin_cases k <;> rfl))
  have h₁ : ∀ a b, Truncated.HomotopyCategory.homMk (ed a b).toTruncated ≫
      Truncated.HomotopyCategory.homMk (ed b a).toTruncated = 𝟙 _ := fun a b ↦ by
    rw [Truncated.HomotopyCategory.homMk_comp_homMk (tri a b a).toTruncated, hid]
    exact Truncated.HomotopyCategory.homMk_id _
  have hiso : IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (ed 0 1).edge).toTruncated) := by
    have : IsIso (Truncated.HomotopyCategory.homMk (ed 0 1).toTruncated) := ⟨_, h₁ 0 1, h₁ 1 0⟩
    exact isIso_homMk_mk' _ this
  obtain ⟨g, hg⟩ := H 1 f (by
    convert hiso using 6
    all_goals rfl)
  have hv : ∀ a : Fin 4, (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a)).1 0 = a := fun a ↦
    congrArg (fun φ ↦ (φ.app (op ⦋0⦌) (hornVertex 1 0 a)).1 0) hg
  have hx := (g.app (op ⦋3⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))).2
  have hs : (Finset.univ : Finset (Fin 4)) ⊆
      Finset.univ.image (g.app (op ⦋3⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))).1 := by
    intro a _
    refine Finset.mem_image.2 ⟨a, Finset.mem_univ _, ?_⟩
    have h := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋3⦌ a).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋3⦌))
    refine ((congrArg (fun z ↦ z.1 0) h).symm.trans ?_)
    refine Eq.trans ?_ (hv a)
    exact congrArg (fun z ↦ (g.app (op ⦋0⦌) z).1 0) (stdSimplex.ext _ _ fun _ ↦ rfl)
  exact absurd ((Finset.card_le_card hs).trans hx) (by simp)

/-- The simplicial set of the relation `a → c`, `b ⇄ c` fills the special left horns. -/
theorem hasLeftEquivalenceHornFillers_asymmetric :
    HasLeftEquivalenceHornFillers asymmetricComplex :=
  exists_left_horn_extension_asymmetricComplex

/-- It does not fill the special right horns. -/
theorem not_hasEquivalenceHornFillers_asymmetric :
    ¬ HasEquivalenceHornFillers asymmetricComplex := fun h ↦
  exists_right_horn_without_extension_asymmetricComplex h.2

end Export.EquivalenceHornFillersSanity
