/-
Symmetries of fine subdivisions and of attached patterns.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Attach
import Mathlib.Algebra.Order.Group.End

/-!
# Groups of symmetries of fine patterns

A group of automorphisms of a complex acts on its fine subdivision, and on an attached pattern if
boundary and labels are equivariant. If the group has no element of order two and no element but
`1` fixes a vertex, none fixes a vertex of the subdivision either, so the new faces have trivial
stabilisers.

## Main results

* `FinePattern.fineHom`, `FinePattern.map_cliques`, `FinePattern.attachHom`.
* `FinePattern.fineHom_free`: a free action stays free.
-/

universe u v w z

namespace FinePattern

variable {V : Type u} {π : Type z} [Group π]

section Fine

variable [DecidableEq V] {K : Set (Finset V)} (φ : π →* Equiv.Perm V)

theorem Node.map_one (x : Node V) : x.map (fun a => a) = x := by
  cases x <;> simp [Node.map]

theorem Node.map_map (f g : V → V) (x : Node V) :
    (x.map g).map f = x.map (fun a => f (g a)) := by
  cases x <;> simp [Node.map, Finset.image_image, Function.comp_def]

variable (hφ : ∀ g : π, ∀ s ∈ K, s.image (φ g) ∈ K)

/-- The permutation of the fine vertices that a symmetry of the complex gives. -/
def finePerm (g : π) : Equiv.Perm (FineVertex K) where
  toFun := fineMap (φ g).toEmbedding (hφ g)
  invFun := fineMap (φ g⁻¹).toEmbedding (hφ g⁻¹)
  left_inv x := Subtype.ext <| (Node.map_map _ _ _).trans <| by
    simpa [map_inv] using Node.map_one x.1
  right_inv x := Subtype.ext <| (Node.map_map _ _ _).trans <| by
    simpa [map_inv] using Node.map_one x.1

theorem fineGraph_adj_finePerm (g : π) (x y : FineVertex K) :
    (fineGraph K).Adj (finePerm φ hφ g x) (finePerm φ hφ g y) ↔ (fineGraph K).Adj x y := by
  refine ⟨fun h => ?_, fun h => (fineMap (φ g).toEmbedding (hφ g)).map_rel h⟩
  have h' := (fineMap (φ g⁻¹).toEmbedding (hφ g⁻¹)).map_rel h
  rwa [show fineMap (φ g⁻¹).toEmbedding (hφ g⁻¹) (finePerm φ hφ g x) = x from
      (finePerm φ hφ g).left_inv x,
    show fineMap (φ g⁻¹).toEmbedding (hφ g⁻¹) (finePerm φ hφ g y) = y from
      (finePerm φ hφ g).left_inv y] at h'

/-- The action of a group of symmetries of a complex on the fine subdivision. -/
def fineHom : π →* (fineGraph K ≃g fineGraph K) where
  toFun g := ⟨finePerm φ hφ g, fun {x y} => fineGraph_adj_finePerm φ hφ g x y⟩
  map_one' := RelIso.ext fun x => Subtype.ext <| by
    show x.1.map (φ 1) = x.1
    rw [map_one]
    exact Node.map_one x.1
  map_mul' g h := RelIso.ext fun x => Subtype.ext <| by
    show x.1.map (φ (g * h)) = (x.1.map (φ h)).map (φ g)
    rw [Node.map_map, map_mul]
    rfl

theorem coe_fineHom_apply (g : π) (x : FineVertex K) :
    (fineHom φ hφ g x).1 = x.1.map (φ g) := rfl

/-- A group without elements of order two that moves every vertex moves every vertex of the fine
subdivision. -/
theorem fineHom_free (hsq : ∀ g : π, g ^ 2 = 1 → g = 1) (hfree : ∀ g a, φ g a = a → g = 1)
    (g : π) (x : FineVertex K) (h : fineHom φ hφ g x = x) : g = 1 := by
  obtain ⟨s, ⟨a, ha⟩, hs₂, hs⟩ :=
    exists_finset_image_eq_of_map_eq x.2 ((coe_fineHom_apply φ hφ g x).symm.trans
      (congrArg Subtype.val h))
  have hg : ∀ c ∈ s, φ g c ∈ s := fun c hc => hs.subset (Finset.mem_image_of_mem _ hc)
  have h₂ : φ (g ^ 2) a = a := by
    rw [pow_two, map_mul, Equiv.Perm.mul_apply]
    by_contra hne
    have h₁ : φ g a ≠ a := fun e => hne (by rw [e, e])
    have h₃ : φ g (φ g a) ≠ φ g a := fun e => h₁ ((φ g).injective e)
    have h₄ : ({a, φ g a, φ g (φ g a)} : Finset V) ⊆ s := by
      simp [Finset.insert_subset_iff, ha, hg a ha, hg _ (hg a ha)]
    have h₅ := Finset.card_le_card h₄
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm h₁, Ne.symm hne]),
      Finset.card_insert_of_notMem (by simp [Ne.symm h₃]), Finset.card_singleton] at h₅
    omega
  exact hsq g (hfree _ _ h₂)

end Fine

/-- An automorphism of a graph keeps its cliques. -/
theorem map_cliques [DecidableEq V] {G : SimpleGraph V} (e : G ≃g G) :
    ∀ s ∈ cliques G, s.image e ∈ cliques G := fun s hs => by
  refine ⟨Finset.card_image_le.trans hs.1, ?_⟩
  simp only [Finset.coe_image]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  exact e.map_rel_iff.2 (hs.2 ha hb fun h => hne (congrArg e h))

section Attach

variable {T : Type v} {P : Type u} {X : Type w} {G : SimpleGraph T} {H : SimpleGraph P}
  {b : X → P} {σ : Equiv.Perm X} {l : X → T}
  (φT : π →* (G ≃g G)) (φP : π →* (H ≃g H)) (φX : π →* Equiv.Perm X)
  (hσ : ∀ g x, φX g (σ x) = σ (φX g x)) (hb : ∀ g x, b (φX g x) = φP g (b x))
  (hl : ∀ g x, l (φX g x) = φT g (l x))

include hσ hb hl

theorem Touches.map (g : π) {p : P} {t : T} (h : Touches b σ l p t) :
    Touches b σ l (φP g p) (φT g t) := by
  obtain ⟨x, rfl, h⟩ := h
  refine ⟨φX g x, by rw [← hσ, hb], ?_⟩
  rw [← hσ, hl, hl]
  exact h.imp (congrArg (φT g)) (congrArg (φT g))

theorem attach_adj_map (g : π) {a c : T ⊕ P} (h : (attach G H b σ l).Adj a c) :
    (attach G H b σ l).Adj (Sum.map (φT g) (φP g) a) (Sum.map (φT g) (φP g) c) := by
  rcases a with s | p <;> rcases c with t | q
  · exact (φT g).map_rel_iff.2 h
  · exact Touches.map φT φP φX hσ hb hl g h
  · exact Touches.map φT φP φX hσ hb hl g h
  · exact (φP g).map_rel_iff.2 h

/-- The action on an attached pattern. -/
def attachHom : π →* (attach G H b σ l ≃g attach G H b σ l) where
  toFun g :=
    { toEquiv := Equiv.sumCongr (φT g).toEquiv (φP g).toEquiv
      map_rel_iff' := fun {a c} => by
        refine ⟨fun h => ?_, attach_adj_map φT φP φX hσ hb hl g⟩
        have h' := attach_adj_map φT φP φX hσ hb hl g⁻¹ h
        rcases a with s | p <;> rcases c with t | q <;>
          simpa [map_inv, RelIso.inv_apply_self] using h' }
  map_one' := RelIso.ext fun a => by cases a <;> simp
  map_mul' g h := RelIso.ext fun a => by cases a <;> simp

end Attach

end FinePattern
