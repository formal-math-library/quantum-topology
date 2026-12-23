import Canon.Lemmas.AlgebraicTopology.FirstVertexPath

/-!
# Loops at zero in a simplicial object

The loops of a simplicial object of an abelian category are the kernel of the end of paths; their
normalised homology is that of the object, one degree lower.

## Main definitions

* `CategoryTheory.SimplicialObject.loopObject`

## Main results

* `CategoryTheory.SimplicialObject.loopObjectHomologyIso`
-/

universe v u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

noncomputable section

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [Abelian C] (X : SimplicialObject C)

/-- The loops at zero. -/
def loopObject : SimplicialObject C :=
  kernel (pathEnd X)

/-- A loop as a path. -/
def loopIncl : loopObject X ⟶ pathObject X :=
  kernel.ι _

instance : Mono (loopIncl X) :=
  inferInstanceAs (Mono (kernel.ι _))

/-- A loop is a path that ends at zero. -/
@[reassoc (attr := simp)]
theorem loopIncl_pathEnd : loopIncl X ≫ pathEnd X = 0 :=
  kernel.condition _

/-- A loop as a simplex of one dimension more. -/
def loopSimplex (n : ℕ) : (loopObject X) _⦋n⦌ ⟶ X _⦋n + 1⦌ :=
  (loopIncl X).app (op ⦋n⦌) ≫ pathSimplex X n

instance (n : ℕ) : Mono (loopSimplex X n) :=
  inferInstanceAs (Mono (_ ≫ _))

/-- The zeroth face of a loop is zero. -/
@[reassoc]
theorem loopSimplex_δ_zero (n : ℕ) : loopSimplex X n ≫ X.δ 0 = 0 := by
  rw [loopSimplex, Category.assoc, ← pathEnd_app]
  exact NatTrans.congr_app (loopIncl_pathEnd X) (op ⦋n⦌)

/-- The first vertex of a loop is zero. -/
@[reassoc]
theorem loopSimplex_vertex (n : ℕ) :
    loopSimplex X n ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op = 0 := by
  rw [loopSimplex, Category.assoc, pathSimplex_vertex, comp_zero]

/-- The faces of a loop. -/
@[reassoc]
theorem loopObject_δ {n : ℕ} (i : Fin (n + 2)) :
    (loopObject X).δ i ≫ loopSimplex X n = loopSimplex X (n + 1) ≫ X.δ i.succ := by
  rw [loopSimplex, loopSimplex, ← Category.assoc, δ_naturality, Category.assoc, pathObject_δ,
    Category.assoc]

/-- A map to the loops. -/
def liftLoop {T : C} {n : ℕ} (g : T ⟶ X _⦋n + 1⦌) (h₀ : g ≫ X.δ 0 = 0)
    (hg : g ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op = 0) :
    T ⟶ (loopObject X) _⦋n⦌ :=
  ((KernelFork.mapIsLimit _ (kernelIsKernel (pathEnd X))
    ((evaluation SimplexCategoryᵒᵖ C).obj (op ⦋n⦌))).lift (KernelFork.ofι (liftPath X g hg) (by
      change liftPath X g hg ≫ (pathEnd X).app (op ⦋n⦌) = 0
      rw [pathEnd_app, liftPath_simplex_assoc, h₀])) :)

/-- A lifted loop, as a simplex of one dimension more. -/
@[reassoc (attr := simp)]
theorem liftLoop_simplex {T : C} {n : ℕ} (g : T ⟶ X _⦋n + 1⦌) (h₀ : g ≫ X.δ 0 = 0)
    (hg : g ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op = 0) :
    liftLoop X g h₀ hg ≫ loopSimplex X n = g := by
  let L := KernelFork.mapIsLimit _ (kernelIsKernel (pathEnd X))
    ((evaluation SimplexCategoryᵒᵖ C).obj (op ⦋n⦌))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pathSimplex X n) ?_).trans
    (liftPath_simplex X g hg))
  exact L.fac _ WalkingParallelPair.zero

section Homology

/-- The normalised chains of a simplicial object. -/
abbrev mooreChains (Y : SimplicialObject C) : ChainComplex C ℕ :=
  (normalizedMooreComplex C).obj Y

/-- A cycle is killed by all faces. -/
theorem iCycles_mooreSimplex_δ {n : ℕ} (i : Fin (n + 2)) :
    (mooreChains X).iCycles (n + 1) ≫ mooreSimplex X (n + 1) ≫ X.δ i = 0 := by
  cases i using Fin.cases with
  | zero =>
    rw [← d_mooreSimplex, HomologicalComplex.iCycles_d_assoc, zero_comp]
  | succ i => rw [mooreSimplex_δ_succ, comp_zero]

/-- A loop cycle as a simplex of one dimension more is killed by all faces. -/
theorem iCycles_loopSimplex_δ : ∀ (n : ℕ) (i : Fin (n + 2)),
    (mooreChains (loopObject X)).iCycles n ≫ mooreSimplex (loopObject X) n ≫ loopSimplex X n ≫ X.δ i = 0
  | n, ⟨0, _⟩ => by
    erw [loopSimplex_δ_zero, comp_zero, comp_zero]
  | 0, ⟨j + 1, hj⟩ => by
    obtain rfl : j = 0 := by omega
    have h : X.δ (1 : Fin 2) = X.map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0).op :=
      congrArg (fun g => X.map g) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          obtain rfl := Fin.eq_zero j
          rfl))))
    erw [h, loopSimplex_vertex, comp_zero, comp_zero]
  | m + 1, ⟨j + 1, hj⟩ => by
    have e := loopObject_δ X (n := m) ⟨j, by omega⟩
    erw [← e, ← Category.assoc, ← Category.assoc, Category.assoc _ _ ((loopObject X).δ _),
      iCycles_mooreSimplex_δ, zero_comp]

/-- A cycle of loops as a cycle of one dimension more. -/
def loopCycles (n : ℕ) : (mooreChains (loopObject X)).cycles n ⟶ (mooreChains X).cycles (n + 1) :=
  (mooreChains X).liftCycles
    (toMoore X ((mooreChains (loopObject X)).iCycles n ≫ mooreSimplex (loopObject X) n ≫ loopSimplex X n)
      (factors_objX X _ fun i => by
        rw [Category.assoc, Category.assoc, iCycles_loopSimplex_δ]))
    n (by simp) (by
      rw [← cancel_mono (mooreSimplex X n), Category.assoc, d_mooreSimplex, toMoore_simplex_assoc,
        zero_comp, Category.assoc, Category.assoc, iCycles_loopSimplex_δ])

/-- A cycle of loops as a simplex. -/
@[reassoc]
theorem loopCycles_simplex (n : ℕ) :
    loopCycles X n ≫ (mooreChains X).iCycles (n + 1) ≫ mooreSimplex X (n + 1) =
      (mooreChains (loopObject X)).iCycles n ≫ mooreSimplex (loopObject X) n ≫ loopSimplex X n := by
  rw [loopCycles, HomologicalComplex.liftCycles_i_assoc, toMoore_simplex]

/-- The simplex of a cycle of one dimension more, as loops. -/
def cyclesToLoop (n : ℕ) : (mooreChains X).cycles (n + 1) ⟶ (loopObject X) _⦋n⦌ :=
  liftLoop X ((mooreChains X).iCycles (n + 1) ≫ mooreSimplex X (n + 1))
    (by rw [Category.assoc, iCycles_mooreSimplex_δ])
    (vertex_eq_zero X _ (by rw [Category.assoc, iCycles_mooreSimplex_δ]))

/-- The simplex of a cycle of one dimension more has vanishing faces as a loop. -/
theorem cyclesToLoop_δ (n : ℕ) (i : Fin (n + 2)) :
    cyclesToLoop X (n + 1) ≫ (loopObject X).δ i = 0 := by
  rw [← cancel_mono (loopSimplex X n), Category.assoc, loopObject_δ, zero_comp, cyclesToLoop,
    liftLoop_simplex_assoc, Category.assoc, iCycles_mooreSimplex_δ]

/-- The simplex of a cycle of one dimension more, as a normalised loop. -/
theorem factors_cyclesToLoop : ∀ n,
    (NormalizedMooreComplex.objX (loopObject X) n).Factors (cyclesToLoop X n)
  | 0 => Subobject.top_factors _
  | n + 1 => factors_objX _ _ fun i => cyclesToLoop_δ X n i.succ

/-- A cycle of one dimension more as a cycle of loops. -/
def cyclesLoop (n : ℕ) : (mooreChains X).cycles (n + 1) ⟶ (mooreChains (loopObject X)).cycles n :=
  (mooreChains (loopObject X)).liftCycles (toMoore _ (cyclesToLoop X n) (factors_cyclesToLoop X n))
    ((ComplexShape.down ℕ).next n) rfl (by
      cases n with
      | zero => rw [HomologicalComplex.shape _ _ _ (by simp), comp_zero]
      | succ n =>
        rw [ChainComplex.next_nat_succ, ← cancel_mono (mooreSimplex _ n), Category.assoc,
          d_mooreSimplex, toMoore_simplex_assoc, cyclesToLoop_δ, zero_comp])

/-- A cycle of one dimension more, as a simplex. -/
@[reassoc]
theorem cyclesLoop_simplex (n : ℕ) :
    cyclesLoop X n ≫ (mooreChains (loopObject X)).iCycles n ≫ mooreSimplex (loopObject X) n ≫
        loopSimplex X n = (mooreChains X).iCycles (n + 1) ≫ mooreSimplex X (n + 1) := by
  rw [cyclesLoop, HomologicalComplex.liftCycles_i_assoc, toMoore_simplex_assoc, cyclesToLoop,
    liftLoop_simplex]

/-- The boundary of a loop is, up to sign, that of a corrected chain. -/
theorem toCycles_loopCycles (n : ℕ) :
    ∃ w, (mooreChains (loopObject X)).toCycles (n + 1) n ≫ loopCycles X n =
      w ≫ (mooreChains X).toCycles (n + 2) (n + 1) := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = mooreSimplex (loopObject X) (n + 1) ≫ loopSimplex X (n + 1) :=
    ⟨_, rfl⟩
  have hone : X.δ (1 : Fin (n + 3)) ≫ X.σ 0 ≫ X.δ 1 = X.δ 1 := by
    rw [show X.σ (n := n + 1) 0 ≫ X.δ 1 = 𝟙 _ from X.δ_comp_σ_succ (i := 0), Category.comp_id]
  let c : (mooreChains (loopObject X)).X (n + 1) ⟶ X _⦋n + 2⦌ := g ≫ X.δ 1 ≫ X.σ 0 - g
  refine ⟨-(toMoore X (-c) (factors_objX X _ fun i => ?_)), ?_⟩
  · cases i using Fin.cases with
    | zero =>
      change (-(g ≫ X.δ 1 ≫ X.σ 0 - g)) ≫ X.δ 1 = 0
      rw [Preadditive.neg_comp, Preadditive.sub_comp, Category.assoc g, Category.assoc]
      rw [hone, sub_self, neg_zero]
    | succ i =>
      have hg : g ≫ X.δ i.succ.succ = 0 := by
        rw [hgdef, Category.assoc, ← loopObject_δ, mooreSimplex_δ_succ_assoc, zero_comp]
      rw [Preadditive.neg_comp, Preadditive.sub_comp, Category.assoc g, Category.assoc, hg]
      rw [show X.σ (n := n + 1) 0 ≫ X.δ i.succ.succ = X.δ i.succ ≫ X.σ 0 from
        X.δ_comp_σ_of_gt (i := i.succ) (j := 0) (Fin.succ_pos i)]
      rw [show X.δ (n := n + 1) 1 ≫ X.δ i.succ ≫ X.σ 0 = X.δ i.succ.succ ≫ X.δ 1 ≫ X.σ 0 by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ X.σ 0) (X.δ_comp_δ (n := n) (i := 1) (j := i.succ)
          (Fin.le_def.2 (by simp))).symm]
      rw [reassoc_of% hg, zero_comp, sub_zero, neg_zero]
  · rw [← cancel_mono ((mooreChains X).iCycles (n + 1)), ← cancel_mono (mooreSimplex X (n + 1))]
    simp only [Category.assoc, loopCycles_simplex, HomologicalComplex.toCycles_i_assoc,
      d_mooreSimplex, d_mooreSimplex_assoc, Preadditive.neg_comp, toMoore_simplex_assoc, neg_neg]
    rw [loopObject_δ]
    change _ = c ≫ X.δ 0
    rw [Preadditive.sub_comp, Category.assoc g, Category.assoc,
      show X.σ (n := n + 1) 0 ≫ X.δ 0 = 𝟙 _ from X.δ_comp_σ_self (i := 0), Category.comp_id,
      hgdef, Category.assoc, Category.assoc, loopSimplex_δ_zero, comp_zero, sub_zero]
    rfl

/-- The boundary of a chain of one dimension more is that of a corrected loop, up to sign. -/
theorem toCycles_cyclesLoop (n : ℕ) :
    ∃ w, (mooreChains X).toCycles (n + 2) (n + 1) ≫ cyclesLoop X n =
      w ≫ (mooreChains (loopObject X)).toCycles (n + 1) n := by
  let g := mooreSimplex X (n + 2)
  let c : (mooreChains X).X (n + 2) ⟶ X _⦋n + 2⦌ := g ≫ X.δ 0 ≫ X.σ 0 - g
  have h₀ : c ≫ X.δ 0 = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc,
      show X.σ (n := n + 1) 0 ≫ X.δ 0 = 𝟙 _ from X.δ_comp_σ_self (i := 0), Category.comp_id,
      sub_self]
  have hone : c ≫ X.δ 1 = g ≫ X.δ 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc,
      show X.σ (n := n + 1) 0 ≫ X.δ 1 = 𝟙 _ from X.δ_comp_σ_succ (i := 0), Category.comp_id,
      show g ≫ X.δ 1 = 0 from mooreSimplex_δ_succ X 0, sub_zero]
  have hhigh (i : Fin (n + 1)) : c ≫ X.δ i.succ.succ = 0 := by
    have hg : g ≫ X.δ i.succ.succ = 0 := mooreSimplex_δ_succ X i.succ
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hg, sub_zero,
      show X.σ (n := n + 1) 0 ≫ X.δ i.succ.succ = X.δ i.succ ≫ X.σ 0 from
        X.δ_comp_σ_of_gt (i := i.succ) (j := 0) (Fin.succ_pos i),
      show X.δ (n := n + 1) 0 ≫ X.δ i.succ ≫ X.σ 0 = X.δ i.succ.succ ≫ X.δ 0 ≫ X.σ 0 by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ X.σ 0) (X.δ_comp_δ (n := n) (i := 0) (j := i.succ)
          (Fin.zero_le _)).symm,
      reassoc_of% hg, zero_comp]
  let y := liftLoop X c h₀ (vertex_eq_zero X c (hhigh (Fin.last n)))
  refine ⟨toMoore _ y (factors_objX _ _ fun i => ?_), ?_⟩
  · rw [← cancel_mono (loopSimplex X n), Category.assoc, loopObject_δ, liftLoop_simplex_assoc,
      hhigh, zero_comp]
  · rw [← cancel_mono ((mooreChains (loopObject X)).iCycles n), ← cancel_mono (mooreSimplex _ n),
      ← cancel_mono (loopSimplex X n)]
    simp only [Category.assoc, cyclesLoop_simplex, HomologicalComplex.toCycles_i_assoc,
      d_mooreSimplex, toMoore_simplex_assoc]
    rw [loopObject_δ, liftLoop_simplex_assoc]
    exact hone.symm

/-- A cycle of loops, carried forth and back, is itself. -/
@[reassoc]
theorem loopCycles_cyclesLoop (n : ℕ) : loopCycles X n ≫ cyclesLoop X n = 𝟙 _ := by
  rw [← cancel_mono ((mooreChains (loopObject X)).iCycles n),
    ← cancel_mono (mooreSimplex (loopObject X) n), ← cancel_mono (loopSimplex X n)]
  simp only [Category.assoc, Category.id_comp, cyclesLoop_simplex, loopCycles_simplex]

/-- A cycle of one dimension more, carried forth and back, is itself. -/
@[reassoc]
theorem cyclesLoop_loopCycles (n : ℕ) : cyclesLoop X n ≫ loopCycles X n = 𝟙 _ := by
  rw [← cancel_mono ((mooreChains X).iCycles (n + 1)), ← cancel_mono (mooreSimplex X (n + 1))]
  simp only [Category.assoc, Category.id_comp, loopCycles_simplex, cyclesLoop_simplex]

/-- Loop cycles carried to homology kill boundaries. -/
theorem toCycles_loopCycles_homologyπ (n : ℕ) :
    (mooreChains (loopObject X)).toCycles (n + 1) n ≫ loopCycles X n ≫
      (mooreChains X).homologyπ (n + 1) = 0 := by
  obtain ⟨w, hw⟩ := toCycles_loopCycles X n
  rw [reassoc_of% hw, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

/-- Cycles carried to the homology of loops kill boundaries. -/
theorem toCycles_cyclesLoop_homologyπ (n : ℕ) :
    (mooreChains X).toCycles (n + 2) (n + 1) ≫ cyclesLoop X n ≫
      (mooreChains (loopObject X)).homologyπ n = 0 := by
  obtain ⟨w, hw⟩ := toCycles_cyclesLoop X n
  rw [reassoc_of% hw, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

/-- The map on homology given by raising the dimension of loop cycles. -/
def loopHomologyHom (n : ℕ) :
    (mooreChains (loopObject X)).homology n ⟶ (mooreChains X).homology (n + 1) :=
  ((mooreChains (loopObject X)).homologyIsCokernel (n + 1) n (by simp)).desc
    (CokernelCofork.ofπ _ (toCycles_loopCycles_homologyπ X n))

/-- Raising the dimension on classes is raising it on cycles. -/
@[reassoc]
theorem homologyπ_loopHomologyHom (n : ℕ) :
    (mooreChains (loopObject X)).homologyπ n ≫ loopHomologyHom X n =
      loopCycles X n ≫ (mooreChains X).homologyπ (n + 1) :=
  ((mooreChains (loopObject X)).homologyIsCokernel (n + 1) n (by simp)).fac _
    WalkingParallelPair.one

/-- The map on homology given by lowering the dimension of cycles. -/
def loopHomologyInv (n : ℕ) :
    (mooreChains X).homology (n + 1) ⟶ (mooreChains (loopObject X)).homology n :=
  ((mooreChains X).homologyIsCokernel (n + 2) (n + 1) (by simp)).desc
    (CokernelCofork.ofπ _ (toCycles_cyclesLoop_homologyπ X n))

/-- Lowering the dimension on classes is lowering it on cycles. -/
@[reassoc]
theorem homologyπ_loopHomologyInv (n : ℕ) :
    (mooreChains X).homologyπ (n + 1) ≫ loopHomologyInv X n =
      cyclesLoop X n ≫ (mooreChains (loopObject X)).homologyπ n :=
  ((mooreChains X).homologyIsCokernel (n + 2) (n + 1) (by simp)).fac _ WalkingParallelPair.one

/-- The homology of the loops is the homology in one degree more. -/
def loopObjectHomologyIso (n : ℕ) :
    (mooreChains (loopObject X)).homology n ≅ (mooreChains X).homology (n + 1) where
  hom := loopHomologyHom X n
  inv := loopHomologyInv X n
  hom_inv_id := by
    rw [← cancel_epi ((mooreChains (loopObject X)).homologyπ n), homologyπ_loopHomologyHom_assoc,
      homologyπ_loopHomologyInv, loopCycles_cyclesLoop_assoc, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi ((mooreChains X).homologyπ (n + 1)), homologyπ_loopHomologyInv_assoc,
      homologyπ_loopHomologyHom, cyclesLoop_loopCycles_assoc, Category.comp_id]

end Homology

end CategoryTheory.SimplicialObject
