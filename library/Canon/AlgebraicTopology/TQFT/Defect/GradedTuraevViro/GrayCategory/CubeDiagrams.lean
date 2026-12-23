import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory

open CategoryTheory MonoidalCategory PivotalCategory Computad
open scoped TensorProduct DirectSum

noncomputable section

universe v u₁ u₂ u₃ w w' v₀ u u₀

namespace CategoryTheory.GrayCategory

variable (𝒢 : GrayCategory.{w, v₀, u, u₀})

/-- The interface of the basic morphisms of `Cube(G^pre)`: a family of diagram types from the
inner boundaries `L` to the outer one, with the identity diagram, insertion into an inner
boundary, reordering of the inner boundaries, and the laws of a symmetric coloured operad (unit,
nested and disjoint associativity, action, equivariance in the inserted and in the outer
diagram).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14.
Catalogue: qt-con-category-cube-g-pre-of-stratified-g-decorated-cubes. -/
structure CubeDiagrams where
  /-- The diagrams from inner boundaries `L` to the outer boundary `X`. -/
  Diagram : List 𝒢.Cube → 𝒢.Cube → Type w'
  /-- The diagram with one vertex filling the cube. -/
  id (X : 𝒢.Cube) : Diagram [X] X
  /-- Insertion of `Δ` into the `i`-th inner boundary of `Γ`. -/
  insert {L M : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : Diagram L X) (i : Fin L.length)
    (Δ : Diagram M (L.get i)) : Diagram (L.take i ++ M ++ L.drop (i + 1)) X
  /-- Reordering of the inner boundaries (the symmetry). -/
  perm {L : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : Diagram L X) (σ : Equiv.Perm (Fin L.length)) :
    Diagram (List.ofFn (L.get ∘ σ)) X
  /-- Left unit law: inserting `Δ` into the identity diagram gives `Δ`. -/
  id_insert {M : List 𝒢.Cube} {X : 𝒢.Cube} (Δ : Diagram M X) :
    HEq (insert (id X) ⟨0, Nat.one_pos⟩ Δ) Δ
  /-- Right unit law: inserting the identity diagram into an inner boundary of `Γ` gives `Γ`. -/
  insert_id {L : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : Diagram L X) (i : Fin L.length) :
    HEq (insert Γ i (id (L.get i))) Γ
  /-- Nested associativity: inserting `Θ` into the `j`-th inner boundary of `Δ`, then the result
  into the `i`-th of `Γ`, is inserting `Δ` first and then `Θ` into slot `k = i + j` of the result
  (`Θ'` is `Θ` read at that slot). -/
  insert_assoc {L M N : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : Diagram L X) (i : Fin L.length)
    (Δ : Diagram M (L.get i)) (j : Fin M.length) (Θ : Diagram N (M.get j))
    (k : Fin (L.take i ++ M ++ L.drop (i + 1)).length) (hk : (k : ℕ) = i + j)
    (Θ' : Diagram N ((L.take i ++ M ++ L.drop (i + 1)).get k)) (hΘ : HEq Θ' Θ) :
    HEq (insert (insert Γ i Δ) k Θ') (insert Γ i (insert Δ j Θ))
  /-- Insertions into disjoint slots `i < j` commute: after inserting `Θ` at `j`, slot `i` is
  still `i'= i`; after inserting `Δ` at `i`, slot `j` has moved to `j' = j + |M| - 1`. -/
  insert_comm {L M N : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : Diagram L X) (i j : Fin L.length)
    (hij : i < j) (Δ : Diagram M (L.get i)) (Θ : Diagram N (L.get j))
    (i' : Fin (L.take j ++ N ++ L.drop (j + 1)).length) (hi' : (i' : ℕ) = i)
    (Δ' : Diagram M ((L.take j ++ N ++ L.drop (j + 1)).get i')) (hΔ : HEq Δ' Δ)
    (j' : Fin (L.take i ++ M ++ L.drop (i + 1)).length) (hj' : (j' : ℕ) + 1 = j + M.length)
    (Θ' : Diagram N ((L.take i ++ M ++ L.drop (i + 1)).get j')) (hΘ : HEq Θ' Θ) :
    HEq (insert (insert Γ j Θ) i' Δ') (insert (insert Γ i Δ) j' Θ')
  /-- Reordering by the identity permutation fixes a diagram. -/
  perm_one {L : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : Diagram L X) : HEq (perm Γ 1) Γ
  /-- Reordering is an action: reordering by `σ` and then by `τ` is reordering by `σ * τ`
  (`τ₀` is `τ` read on `Fin L.length`). -/
  perm_mul {L : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : Diagram L X) (σ : Equiv.Perm (Fin L.length))
    (τ : Equiv.Perm (Fin (List.ofFn (L.get ∘ σ)).length)) (τ₀ : Equiv.Perm (Fin L.length))
    (hτ : ∀ (a : Fin (List.ofFn (L.get ∘ σ)).length) (b : Fin L.length), (a : ℕ) = b →
      (τ a : ℕ) = τ₀ b) :
    HEq (perm (perm Γ σ) τ) (perm Γ (σ * τ₀))
  /-- Equivariance of insertion: inserting `Δ` reordered by `τ` is inserting `Δ` and reordering
  by the block permutation `ρ`, which is `τ` on the slots of `Δ` and the identity elsewhere. -/
  insert_perm {L M : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : Diagram L X) (i : Fin L.length)
    (Δ : Diagram M (L.get i)) (τ : Equiv.Perm (Fin M.length))
    (ρ : Equiv.Perm (Fin (L.take i ++ M ++ L.drop (i + 1)).length))
    (hρ : ∀ (a : Fin (L.take i ++ M ++ L.drop (i + 1)).length) (b : Fin M.length),
      (a : ℕ) = i + b → (ρ a : ℕ) = i + τ b)
    (hρ' : ∀ a : Fin (L.take i ++ M ++ L.drop (i + 1)).length,
      (a : ℕ) < i ∨ i + M.length ≤ a → ρ a = a) :
    HEq (insert Γ i (perm Δ τ)) (perm (insert Γ i Δ) ρ)
  /-- Equivariance in the outer diagram: inserting `Δ` into slot `i` of `Γ` reordered by `σ` is
  inserting `Δ` (read as `Δ'`) into slot `j = σ i` of `Γ` and reordering by the block permutation
  `ρ`, which sends the slots of `Δ` to the block at `j` and every other slot, holding `σ c'`, to
  the slot of `σ c'` (shifted by `|M| - 1` past the block). -/
  perm_insert {L M : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : Diagram L X) (σ : Equiv.Perm (Fin L.length))
    (i : Fin (List.ofFn (L.get ∘ σ)).length) (j : Fin L.length)
    (hj : ∀ c : Fin L.length, (c : ℕ) = i → j = σ c)
    (Δ : Diagram M ((List.ofFn (L.get ∘ σ)).get i)) (Δ' : Diagram M (L.get j)) (hΔ : HEq Δ Δ')
    (ρ : Equiv.Perm (Fin (L.take j ++ M ++ L.drop (j + 1)).length))
    (hρ : ∀ (a : Fin (L.take j ++ M ++ L.drop (j + 1)).length) (b : Fin M.length),
      (a : ℕ) = i + b → (ρ a : ℕ) = j + b)
    (hρ' : ∀ (a : Fin (L.take j ++ M ++ L.drop (j + 1)).length) (c c' : Fin L.length),
      (a : ℕ) < i ∧ (c' : ℕ) = a ∨ (i : ℕ) < c' ∧ (a : ℕ) + 1 = c' + M.length → c = σ c' →
        ((c : ℕ) < j → (ρ a : ℕ) = c) ∧ ((j : ℕ) < c → (ρ a : ℕ) + 1 = c + M.length)) :
    HEq (insert (perm Γ σ) i Δ) (perm (insert Γ j Δ') ρ)

variable (k : Type*) [Field k] [∀ a b (f g : 𝒢.Hom a b), Preadditive (f ⟶ g)]
  [∀ a b (f g : 𝒢.Hom a b), Linear k (f ⟶ g)]

/-- The interface of `evalG` on basic morphisms: an evaluation of the abstract diagrams of `D`,
multilinear in the 3-morphisms in its inner cubes, unital, functorial under insertion
(substitution) and equivariant under reordering.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, Remark 3.14.
Catalogue: qt-con-evaluation-functor-evalg-cube-g-pre-vectk. -/
structure CubeEvaluation (D : 𝒢.CubeDiagrams) where
  /-- The evaluation of `Γ`. -/
  eval {L : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : D.Diagram L X) :
    MultilinearMap k (fun i : Fin L.length => (L.get i).bottom ⟶ (L.get i).top) (X.bottom ⟶ X.top)
  /-- The identity diagram evaluates to its decoration. -/
  eval_id (X : 𝒢.Cube) (φ : ∀ i : Fin 1, ([X].get i).bottom ⟶ ([X].get i).top) :
    eval (D.id X) φ = φ 0
  /-- Functoriality: evaluating `insert Γ i Δ` at `φ` is evaluating `Γ` at the substitution `ψ`,
  which is `eval Δ χ` in slot `i` (`χ` the entries of `φ` in the slots of `Δ`) and the remaining
  entries of `φ` elsewhere. -/
  eval_insert {L M : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : D.Diagram L X) (i : Fin L.length)
    (Δ : D.Diagram M (L.get i))
    (φ : ∀ a : Fin (L.take i ++ M ++ L.drop (i + 1)).length,
      ((L.take i ++ M ++ L.drop (i + 1)).get a).bottom ⟶
        ((L.take i ++ M ++ L.drop (i + 1)).get a).top)
    (χ : ∀ b : Fin M.length, (M.get b).bottom ⟶ (M.get b).top)
    (ψ : ∀ a : Fin L.length, (L.get a).bottom ⟶ (L.get a).top)
    (hχ : ∀ (a : Fin (L.take i ++ M ++ L.drop (i + 1)).length) (b : Fin M.length),
      (a : ℕ) = i + b → HEq (φ a) (χ b))
    (hψ : ∀ (a : Fin L.length) (a' : Fin (L.take i ++ M ++ L.drop (i + 1)).length),
      (a : ℕ) < i → (a' : ℕ) = a → HEq (φ a') (ψ a))
    (hψ' : ∀ (a : Fin L.length) (a' : Fin (L.take i ++ M ++ L.drop (i + 1)).length),
      (i : ℕ) < a → (a' : ℕ) + 1 = a + M.length → HEq (φ a') (ψ a))
    (hψi : ψ i = eval Δ χ) :
    eval (D.insert Γ i Δ) φ = eval Γ ψ
  /-- Symmetry: evaluating `perm Γ σ` at `φ` is evaluating `Γ` with the entries of `φ` moved back
  along `σ`. -/
  eval_perm {L : List 𝒢.Cube} {X : 𝒢.Cube} (Γ : D.Diagram L X) (σ : Equiv.Perm (Fin L.length))
    (φ : ∀ a : Fin (List.ofFn (L.get ∘ σ)).length,
      ((List.ofFn (L.get ∘ σ)).get a).bottom ⟶ ((List.ofFn (L.get ∘ σ)).get a).top)
    (ψ : ∀ a : Fin L.length, (L.get a).bottom ⟶ (L.get a).top)
    (hψ : ∀ (a : Fin (List.ofFn (L.get ∘ σ)).length) (b c : Fin L.length),
      (c : ℕ) = a → b = σ c → HEq (φ a) (ψ b)) :
    eval (D.perm Γ σ) φ = eval Γ ψ

end CategoryTheory.GrayCategory
