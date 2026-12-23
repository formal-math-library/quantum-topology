import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellFillers
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellIndex
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.DiscreteLines

/-!
# The classes of fillers are a product over the steps

For an n-uple Segal space with two indices and a strict Segal shape, the spaces of paths between
fillers over the rows are homotopy discrete at all indices as soon as they are at a step, and
a class over a cell is then a family of classes over its steps.

## Main results

* `HigherFusion.isWeakEquivalence_toComponents_cellPaths`
* `HigherFusion.isProductOverSteps_cellClassesπ`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

open Canon (MultiSimplex)

/-- The lines in the first direction. -/
def lineFst (b : ℕ) : SimplexCategory ⥤ MultiSimplex 2 where
  obj a := biIndex a.len b
  map θ := biHom (K := biIndex _ b) θ (𝟙 _)
  map_id _ := funext fun c => by fin_cases c <;> rfl
  map_comp _ _ := funext fun c => by fin_cases c <;> rfl

/-- The lines in the second direction. -/
def lineSnd (a : ℕ) : SimplexCategory ⥤ MultiSimplex 2 where
  obj b := biIndex a b.len
  map φ := biHom (K := biIndex a _) (𝟙 _) φ
  map_id _ := funext fun c => by fin_cases c <;> rfl
  map_comp _ _ := funext fun c => by fin_cases c <;> rfl

/-- The lines in the first direction are slices. -/
theorem lineFst_eq (b : ℕ) : lineFst b = sliceFunctor 0 (biIndex 0 b) :=
  Functor.pi_ext _ _ fun c => by fin_cases c <;> exact CategoryTheory.Functor.ext (fun _ => rfl)

/-- The lines in the second direction are slices. -/
theorem lineSnd_eq (a : ℕ) : lineSnd a = sliceFunctor 1 (biIndex a 0) :=
  Functor.pi_ext _ _ fun c => by fin_cases c <;> exact CategoryTheory.Functor.ext (fun _ => rfl)

/-- Every pair of simplices is one of two numbers. -/
theorem exists_eq_biIndex (K : MultiSimplex 2) : ∃ a b, K = biIndex a b :=
  ⟨(K 0).len, (K 1).len, funext fun c => by fin_cases c <;> exact (SimplexCategory.mk_len _).symm⟩

section Steps

variable {H : NUpleSimplicialSpace.{0} 2}

/-- A 2-uple Segal space that is homotopy discrete where an index is `0` and at a step is so at
all indices. -/
theorem isWeakEquivalence_toComponentsSSet_of_steps (hH : IsNUpleSegal H)
    (hzero : ∀ {k : MultiSimplex 2}, k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌ →
      IsWeakEquivalence (toComponentsSSet.app (H.obj (op k))))
    (hstep : IsWeakEquivalence (toComponentsSSet.app (H.obj (op (biIndex 1 1)))))
    (k : (MultiSimplex 2)ᵒᵖ) : IsWeakEquivalence (toComponentsSSet.app (H.obj k)) := by
  obtain ⟨k⟩ := k
  obtain ⟨a, b, rfl⟩ := exists_eq_biIndex k
  have h₁ : IsSegalSpace ((lineSnd 1).op ⋙ H) := by
    rw [lineSnd_eq]
    exact hH 1 _
  have h₂ : IsSegalSpace ((lineFst b).op ⋙ H) := by
    rw [lineFst_eq]
    exact hH 0 _
  exact isWeakEquivalence_toComponentsSSet_level h₂ (hzero (k := biIndex 0 b) (.inl rfl))
    (isWeakEquivalence_toComponentsSSet_level h₁ (hzero (k := biIndex 1 0) (.inr rfl)) hstep b) a

/-- For such a space over a strict Segal shape, bijectively where an index is `0`, a component
is a family of components over the steps. -/
theorem isProductOverSteps_components {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    (π : H ⋙ SSet.π₀Functor ⟶ S) (hH : IsNUpleSegal H) (hS : IsNUpleSegal (S ⋙ discrete))
    (hzero : ∀ {k : MultiSimplex 2}, k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌ →
      IsWeakEquivalence (toComponentsSSet.app (H.obj (op k))))
    (hstep : IsWeakEquivalence (toComponentsSSet.app (H.obj (op (biIndex 1 1)))))
    (hπ : ∀ {k : MultiSimplex 2}, k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌ → Function.Bijective (π.app (op k))) :
    IsProductOverSteps π := by
  intro K w x hx
  obtain ⟨a, b, rfl⟩ := exists_eq_biIndex K
  have hdis := isWeakEquivalence_toComponentsSSet_of_steps hH hzero hstep
  -- strict Segal sets along the lines
  have segFst : (componentsSet ((lineFst b).op ⋙ H)).IsStrictSegal ∧
      SSet.IsStrictSegal ((lineFst b).op ⋙ S) := by
    have h₁ : IsSegalSpace ((lineFst b).op ⋙ H) := by
      rw [lineFst_eq]; exact hH 0 _
    have h₂ : IsSegalSpace (((lineFst b).op ⋙ S) ⋙ discrete) := by
      rw [lineFst_eq]; exact hS 0 _
    exact ⟨isStrictSegal_componentsSet h₁ (hdis _) (hdis _),
      (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal _).1 h₂.2⟩
  have segSnd : (componentsSet ((lineSnd 1).op ⋙ H)).IsStrictSegal ∧
      SSet.IsStrictSegal ((lineSnd 1).op ⋙ S) := by
    have h₁ : IsSegalSpace ((lineSnd 1).op ⋙ H) := by
      rw [lineSnd_eq]; exact hH 1 _
    have h₂ : IsSegalSpace (((lineSnd 1).op ⋙ S) ⋙ discrete) := by
      rw [lineSnd_eq]; exact hS 1 _
    exact ⟨isStrictSegal_componentsSet h₁ (hdis _) (hdis _),
      (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal _).1 h₂.2⟩
  let col (i : Fin a) : biIndex 1 b ⟶ biIndex a b := (lineFst b).map (SimplexCategory.mkOfSucc i)
  have hcol : ∀ (i : Fin a) (r : Fin b),
      (lineSnd 1).map (SimplexCategory.mkOfSucc r) ≫ col i = stepAt (K := biIndex a b) i r :=
    fun i r => funext fun c => match c with
      | 0 => Category.id_comp (SimplexCategory.mkOfSucc i)
      | 1 => Category.comp_id (SimplexCategory.mkOfSucc r)
  have hmap : ∀ {C : (MultiSimplex 2)ᵒᵖ ⥤ Type} (i : Fin a) (r : Fin b)
      (z : C.obj (op (biIndex a b))),
      C.map (stepAt (K := biIndex a b) i r).op z =
        C.map ((lineSnd 1).map (SimplexCategory.mkOfSucc r)).op (C.map (col i).op z) :=
    fun {C} i r z => by
      exact (congrArg (fun f => C.map f.op z) (hcol i r).symm).trans (C.map_comp_apply _ _ z)
  have cols : ∀ i : Fin a, ∃! c, π.app (op (biIndex 1 b)) c = S.map (col i).op w ∧
      ∀ r : Fin b, (H ⋙ SSet.π₀Functor).map
        ((lineSnd 1).map (SimplexCategory.mkOfSucc r)).op c = x i r := fun i =>
    existsUnique_over_of_isStrictSegal segSnd.1 segSnd.2
      (Functor.whiskerLeft (lineSnd 1).op π) (hπ (k := biIndex 1 0) (.inr rfl))
      (S.map (col i).op w) (x i) fun r => (hx i r).trans (hmap i r w)
  choose c hc hu using fun i => cols i
  obtain ⟨y, ⟨hy, hy'⟩, huy⟩ := existsUnique_over_of_isStrictSegal segFst.1 segFst.2
    (Functor.whiskerLeft (lineFst b).op π) (hπ (k := biIndex 0 b) (.inl rfl))
    w c fun i => (hc i).1
  refine ⟨y, ⟨hy, fun i r => ?_⟩, fun z hz => huy z ⟨hz.1, fun i => ?_⟩⟩
  · refine (hmap (C := H ⋙ SSet.π₀Functor) i r y).trans ?_
    exact (congrArg _ (hy' i)).trans ((hc i).2 r)
  · refine hu i _ ⟨?_, fun r => (hmap (C := H ⋙ SSet.π₀Functor) i r z).symm.trans (hz.2 i r)⟩
    exact (ConcreteCategory.congr_hom (π.naturality (col i).op) z).trans
      (congrArg (fun t => S.map (col i).op t) hz.1 :)


end Steps

variable {X : NUpleSimplicialSpace.{0} 2} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  (μ μ' : S ⋙ discrete ⟶ X)
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)

/-- The spaces of paths between fillers over the rows form an n-uple Segal space. -/
theorem isNUpleSegal_cellPaths (hX : IsNUpleSegal X) (hS : IsNUpleSegal (S ⋙ discrete)) :
    IsNUpleSegal (cellPaths μ μ' h) :=
  have hG := isNUpleSegal_hoPullbackFunctor (rowsMap 0 X) (μ ≫ rowsMap 0 X) hX
    (isNUpleSegal_rowDiagram 0 hX) hS
  isNUpleSegal_hoPullbackFunctor _ _ hS
    (isNUpleSegal_hoPullbackFunctor _ _ hG (isNUpleSegal_rowDiagram 1 hG) hS) hS

/-- Where an index is `0` the spaces of paths between fillers over the rows are discrete. -/
theorem isWeakEquivalence_toComponents_cellPaths_zero (hX : IsNUpleSegal X)
    (hC : HasConstantColumns S) {k : MultiSimplex 2} (hk : k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌) :
    IsWeakEquivalence (toComponentsSSet.app ((cellPaths μ μ' h).obj (op k))) :=
  have hK := fun K : (MultiSimplex 2)ᵒᵖ => hX.kanComplex_obj 0 K.unop
  (isWeakEquivalence_toComponents_iff_exists _).2 ⟨_, _, isWeakEquivalence_fillerPaths_fst _ _ _ _
    (kanComplex_arrowFillers μ hK) (kanComplex_rowDiagram 1 (kanComplex_arrowFillers μ hK))
    (isWeakEquivalence_cellFillers_snd μ hK hC hk)⟩

/-- **The spaces of paths between fillers over the rows are discrete** at all indices, if at a
step. -/
theorem isWeakEquivalence_toComponents_cellPaths (hX : IsNUpleSegal X)
    (hS : IsNUpleSegal (S ⋙ discrete)) (hC : HasConstantColumns S)
    (hstep : IsWeakEquivalence (toComponentsSSet.app
      ((cellPaths μ μ' h).obj (op (biIndex 1 1))))) (k : (MultiSimplex 2)ᵒᵖ) :
    IsWeakEquivalence (toComponentsSSet.app ((cellPaths μ μ' h).obj k)) :=
  isWeakEquivalence_toComponentsSSet_of_steps (H := cellPaths μ μ' h)
    (isNUpleSegal_cellPaths μ μ' h hX hS)
    (fun hk => isWeakEquivalence_toComponents_cellPaths_zero μ μ' h hX hC hk) hstep k

/-- **A class of fillers is a family of classes over the steps.** -/
theorem isProductOverSteps_cellClassesπ (hX : IsNUpleSegal X)
    (hS : IsNUpleSegal (S ⋙ discrete)) (hC : HasConstantColumns S)
    (hstep : IsWeakEquivalence (toComponentsSSet.app
      ((cellPaths μ μ' h).obj (op (biIndex 1 1))))) :
    IsProductOverSteps (cellClassesπ μ μ' h) :=
  isProductOverSteps_components (H := cellPaths μ μ' h) (S := S) (cellClassesπ μ μ' h)
    (isNUpleSegal_cellPaths μ μ' h hX hS) hS
    (fun hk => isWeakEquivalence_toComponents_cellPaths_zero μ μ' h hX hC hk) hstep
    fun hk => bijective_cellClassesπ μ μ' h (fun K => hX.kanComplex_obj 0 K.unop) hC hk

end HigherFusion
