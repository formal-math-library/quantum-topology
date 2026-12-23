import Canon.AlgebraicTopology.Theta.Morphism

universe u

namespace CategoryTheory.Theta

open CategoryTheory Opposite Simplicial

/-- In the module `Canon.AlgebraicTopology.Theta.Morphism`: on the representable presheaf of
`c_{k+1}`, the source of the identity `(k+1)`-cell is the face `c_k → c_{k+1}` taken with the
flag `false`, the face at the vertex `0`.
Catalogue: qt-def-source-target-map. -/
theorem source_cellPresheaf_id (n k : ℕ) (h : k + 1 ≤ n) :
    source (cellPresheaf.{u} n (k + 1) h) k h (ULift.up (𝟙 _)) =
      ULift.up (cellFace n k h false) := by
  change ULift.up (cellFace n k h false ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- In the module `Canon.AlgebraicTopology.Theta.Morphism`: on the representable presheaf of
`c_{k+1}`, the target of the identity `(k+1)`-cell is the face `c_k → c_{k+1}` taken with the
flag `true`, the face at the vertex `1`.
Catalogue: qt-def-source-target-map. -/
theorem target_cellPresheaf_id (n k : ℕ) (h : k + 1 ≤ n) :
    target (cellPresheaf.{u} n (k + 1) h) k h (ULift.up (𝟙 _)) =
      ULift.up (cellFace n k h true) := by
  change ULift.up (cellFace n k h true ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- In the module `Canon.AlgebraicTopology.Theta.Morphism`: on the representable presheaf of
`c_1 = [1]` in `Θ_{n+1}`, the source of the identity `1`-cell is the vertex `0` of `[1]`.
Catalogue: qt-def-source-target-map. -/
theorem source_cellPresheaf_one_vertex (n : ℕ) :
    (toWreathHom (ULift.down (α := cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) 1 (by omega))
      (source (cellPresheaf.{u} (n + 1) 1 (by omega)) 0 (by omega)
        (ULift.up (𝟙 _))))).base.unop.toOrderHom 0 = 0 := by
  rw [source_cellPresheaf_id]
  rfl

/-- In the module `Canon.AlgebraicTopology.Theta.Morphism`: on the representable presheaf of
`c_1 = [1]` in `Θ_{n+1}`, the target of the identity `1`-cell is the vertex `1` of `[1]`.
Catalogue: qt-def-source-target-map. -/
theorem target_cellPresheaf_one_vertex (n : ℕ) :
    (toWreathHom (ULift.down (α := cell (n + 1) 0 (Nat.zero_le _) ⟶ cell (n + 1) 1 (by omega))
      (target (cellPresheaf.{u} (n + 1) 1 (by omega)) 0 (by omega)
        (ULift.up (𝟙 _))))).base.unop.toOrderHom 0 = 1 := by
  rw [target_cellPresheaf_id]
  rfl

/-- In the module `Canon.AlgebraicTopology.Theta.Morphism`: the dictionary on the representable
presheaf of `c_1 = [1]` in `Θ_1`: the source of the identity `1`-cell is the vertex `0` and its
target is the vertex `1`.
Catalogue: qt-def-source-target-map. -/
theorem source_target_cellPresheaf_one_vertex :
    (toWreathHom (ULift.down (α := cell 1 0 (Nat.zero_le 1) ⟶ cell 1 1 le_rfl)
      (source (cellPresheaf.{u} 1 1 le_rfl) 0 le_rfl
        (ULift.up (𝟙 _))))).base.unop.toOrderHom 0 = 0 ∧
    (toWreathHom (ULift.down (α := cell 1 0 (Nat.zero_le 1) ⟶ cell 1 1 le_rfl)
      (target (cellPresheaf.{u} 1 1 le_rfl) 0 le_rfl
        (ULift.up (𝟙 _))))).base.unop.toOrderHom 0 = 1 :=
  ⟨source_cellPresheaf_one_vertex.{u} 0, target_cellPresheaf_one_vertex.{u} 0⟩

/-- In the module `Canon.AlgebraicTopology.Theta.Morphism`: after suspension, on the
representable presheaf of `c_{k+2} = [1](c_{k+1})` in `Θ_{n+1}`, the source of the identity
`(k+2)`-cell is the suspension of the source of the identity `(k+1)`-cell of `c_{k+1}` in `Θ_n`.
Catalogue: qt-def-source-target-map. -/
theorem source_cellPresheaf_id_suspend (n k : ℕ) (h : k + 2 ≤ n + 1) :
    ULift.down (source (cellPresheaf.{u} (n + 1) (k + 2) h) (k + 1) h (ULift.up (𝟙 _))) =
      (suspend n).map (ULift.down
        (source (cellPresheaf.{u} n (k + 1) (by omega)) k (by omega) (ULift.up (𝟙 _)))) := by
  rw [source_cellPresheaf_id, source_cellPresheaf_id]
  rfl

/-- In the module `Canon.AlgebraicTopology.Theta.Morphism`: after suspension, on the
representable presheaf of `c_{k+2} = [1](c_{k+1})` in `Θ_{n+1}`, the target of the identity
`(k+2)`-cell is the suspension of the target of the identity `(k+1)`-cell of `c_{k+1}` in `Θ_n`.
Catalogue: qt-def-source-target-map. -/
theorem target_cellPresheaf_id_suspend (n k : ℕ) (h : k + 2 ≤ n + 1) :
    ULift.down (target (cellPresheaf.{u} (n + 1) (k + 2) h) (k + 1) h (ULift.up (𝟙 _))) =
      (suspend n).map (ULift.down
        (target (cellPresheaf.{u} n (k + 1) (by omega)) k (by omega) (ULift.up (𝟙 _)))) := by
  rw [target_cellPresheaf_id, target_cellPresheaf_id]
  rfl

end CategoryTheory.Theta
