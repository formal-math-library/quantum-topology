import Canon.AlgebraicTopology.TQFT.CobordismHypothesis.Delooping

namespace DeloopingChecks

open CategoryTheory Opposite Simplicial CategoryTheory.SpecialSegalGammaObject

/-- Segal's `Γ^op`, as in the module. -/
local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

/-- The object `⟨l⟩` of `Γᵒᵖ`, as the image of `[l]` under Segal's functor. -/
abbrev gob (l : ℕ) : Γᵒᵖ := gammaOfSimplexOp.obj (op ⦋l⦌)

/-- The fold `⟨2⟩ → ⟨1⟩`: both non-base points to the non-base point. -/
def foldHom : gob 2 ⟶ gob 1 :=
  InducedCategory.homMk ⟨fun x : Option (Fin 2) => x.map fun _ => (0 : Fin 1), rfl⟩

/-- The collapse `δ_i : ⟨2⟩ → ⟨1⟩` keeping the point `i`, spelled as in the `special` field. -/
def collapseHom (i : Fin 2) : gob 2 ⟶ gob 1 :=
  InducedCategory.homMk ⟨fun x : Option (Fin 2) =>
    x.bind fun j => if j = i then some (0 : Fin 1) else none, rfl⟩

/-- The inner face `d¹ : [1] → [2]` goes to the fold `⟨2⟩ → ⟨1⟩` (Calaque–Scheimbauer,
pdf p. 29: `X̃⁽¹⁾` is a Segal space, with composition the monoidal product). -/
theorem gammaOfSimplexOp_map_δ_one :
    (gammaOfSimplexOp.map (SimplexCategory.δ (n := 1) 1).op : gob 2 ⟶ gob 1) = foldHom :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by revert x; decide))

/-- The outer face `d⁰ : [1] → [2]` goes to the collapse keeping the second edge (pdf p. 29:
`f` sends the maps `g_β` to the Segal morphisms `γ_β`). -/
theorem gammaOfSimplexOp_map_δ_zero :
    (gammaOfSimplexOp.map (SimplexCategory.δ (n := 1) 0).op : gob 2 ⟶ gob 1) = collapseHom 1 :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by revert x; decide))

/-- The outer face `d² : [1] → [2]` goes to the collapse keeping the first edge. -/
theorem gammaOfSimplexOp_map_δ_two :
    (gammaOfSimplexOp.map (SimplexCategory.δ (n := 1) 2).op : gob 2 ⟶ gob 1) = collapseHom 0 :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by revert x; decide))

/-- The fold is not a collapse: the inner face is not sent to a Segal projection. -/
theorem foldHom_ne_collapseHom (i : Fin 2) : foldHom ≠ collapseHom i := by
  intro h
  have h' := congrArg (fun g : gob 2 ⟶ gob 1 => g.hom.toFun
    (show Option (Fin 2) from some (i + 1))) h
  clear h
  revert i h'
  decide

/-- The inner face map `BC_{[2],k} → BC_{[1],k}` of the delooping is the multiplication
`C(fold) : C⟨2⟩_k → C⟨1⟩_k` (composition of 1-morphisms of `BC` is the monoidal product). -/
theorem delooping_map_innerFace {n : ℕ} (C : SpecialSegalGammaObject.{0} n)
    (k : Fin n → SimplexCategoryᵒᵖ) :
    C.delooping.map (show Fin.cons (op ⦋2⦌) k ⟶ Fin.cons (op ⦋1⦌) k from
      Fin.cons (SimplexCategory.δ (n := 1) 1).op fun j => 𝟙 (k j)) =
      (C.toGamma.map foldHom).app k := by
  change (C.toGamma.map (gammaOfSimplexOp.map (SimplexCategory.δ (n := 1) 1).op)).app k ≫
    (C.toGamma.obj (gob 1)).map (𝟙 k) = _
  rw [gammaOfSimplexOp_map_δ_one, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The outer face `d⁰` of the delooping is the Segal projection `C(δ_1) : C⟨2⟩_k → C⟨1⟩_k`. -/
theorem delooping_map_outerFace {n : ℕ} (C : SpecialSegalGammaObject.{0} n)
    (k : Fin n → SimplexCategoryᵒᵖ) :
    C.delooping.map (show Fin.cons (op ⦋2⦌) k ⟶ Fin.cons (op ⦋1⦌) k from
      Fin.cons (SimplexCategory.δ (n := 1) 0).op fun j => 𝟙 (k j)) =
      (C.toGamma.map (collapseHom 1)).app k := by
  change (C.toGamma.map (gammaOfSimplexOp.map (SimplexCategory.δ (n := 1) 0).op)).app k ≫
    (C.toGamma.obj (gob 1)).map (𝟙 k) = _
  rw [gammaOfSimplexOp_map_δ_zero, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The objects-level `([0], k)` of the delooping is weakly contractible: `BC` has one object up
to equivalence (Calaque–Scheimbauer, pdf p. 29: `X̃⁽¹⁾` is connected). -/
theorem delooping_objects_weaklyContractible {n : ℕ} (C : SpecialSegalGammaObject.{0} n)
    (k : Fin n → SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences
      (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩) :
        C.delooping.obj (Fin.cons (op ⦋0⦌) k) ⟶ DeltaGenerated.of PUnit.{1}) :=
  C.special_zero k

end DeloopingChecks
