import Canon.HigherCat.Morita.Witnesses.Delooping
import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.LabelledRows
import Canon.Lemmas.InfinityCat.PointedObjects

/-!
# A symmetric monoidal `(∞, 2)`-category whose rows depend on their index

The natural numbers with their order and addition, with a 2-morphism for every natural number
from the identity of a positive number to itself, form a symmetric monoidal 2-category.  Its
levels are discrete: at `([a], [b])` they hold the chains of `a` morphisms of families labelled
in the differences along `[b]`.  It is a complete 2-fold Segal space at every `⟨k⟩`, its unit `0`
is initial in every row, so every row is its own row of pointed objects, and with no
multiplication it is its own Morita category and its own pointed Morita category.

## Main definitions and results

* `HigherCat.cellsType N`: the chains of families of `N` numbers at all levels.
* `HigherCat.isPointedMoritaRows_labelledCells`, `HigherCat.isPointedMoritaGamma_labelledCells`,
  `HigherCat.isEvenHigherMoritaGamma_labelledCells`
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace Differences

/-- A label is determined by its values on the consecutive pairs. -/
theorem ext_succ {q : ℕ} {D E : Differences ⦋q⦌}
    (h : ∀ i : Fin q, D.1 i.castSucc i.succ = E.1 i.castSucc i.succ) : D = E := by
  have h₀ : ∀ j : Fin (q + 1), D.1 0 j = E.1 0 j := fun j => by
    induction j using Fin.induction with
    | zero => exact (apply_self D 0).trans (apply_self E 0).symm
    | succ i ih =>
      exact (D.2.1 0 i.castSucc i.succ).symm.trans
        ((congrArg₂ (· + ·) ih (h i)).trans (E.2.1 0 i.castSucc i.succ))
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  linear_combination D.2.1 0 i j - E.2.1 0 i j - h₀ i + h₀ j

/-- The partial sums of the values of consecutive labels. -/
def steps {q : ℕ} (d : Fin q → Differences ⦋1⦌) (j : Fin (q + 1)) : ℤ :=
  ∑ i : Fin q, if i.castSucc < j then (d i).1 0 1 else 0

/-- The step from one partial sum to the next. -/
theorem steps_succ {q : ℕ} (d : Fin q → Differences ⦋1⦌) (i : Fin q) :
    steps d i.succ = steps d i.castSucc + (d i).1 0 1 := by
  have h : ∀ j : Fin q, (if j.castSucc < i.succ then (d j).1 0 1 else 0) =
      (if j.castSucc < i.castSucc then (d j).1 0 1 else 0) +
        if j = i then (d j).1 0 1 else 0 := fun j => by
    simp only [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp [hj.le, hj, hj.ne]
    · simp
    · simp [hj.not_ge, hj.not_gt, hj.ne']
  rw [steps, steps, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i fun j => (d j).1 0 1, if_pos (Finset.mem_univ i)]

/-- The label with given consecutive labels. -/
def ofSteps {q : ℕ} (d : Fin q → Differences ⦋1⦌) : Differences ⦋q⦌ :=
  ⟨fun i j => steps d j - steps d i, fun _ _ _ => sub_add_sub_cancel' _ _ _,
    fun _ _ h => sub_nonneg.2 (Finset.sum_le_sum fun a _ => by
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact absurd (h₁.trans_le h) h₂
      · exact (d a).2.2 0 1 (Fin.zero_le _)
      · exact le_rfl)⟩

/-- Restricting the label with given consecutive labels gives them back. -/
theorem restrict_ofSteps {q : ℕ} (d : Fin q → Differences ⦋1⦌) (i : Fin q) :
    restrict (SimplexCategory.mkOfSucc i) (ofSteps d) = d i :=
  ext_succ (q := 1) fun a => by
    obtain rfl : a = 0 := Subsingleton.elim _ _
    change steps d i.succ - steps d i.castSucc = (d i).1 0 1
    rw [steps_succ, add_sub_cancel_left]

/-- A label at `[2]` whose restriction to the long edge vanishes vanishes on the first edge. -/
theorem restrict_δ_two_eq_zero (D : Differences ⦋2⦌)
    (h : restrict (SimplexCategory.δ 1) D = 0) : restrict (SimplexCategory.δ 2) D = 0 :=
  ext_succ (q := 1) fun a => by
    obtain rfl : a = 0 := Subsingleton.elim _ _
    have h₁ : D.1 0 2 = 0 := congrArg (fun E : Differences ⦋1⦌ => E.1 0 1) h
    have h₂ := D.2.1 0 1 2
    have h₃ := D.2.2 0 1 (Fin.zero_le _)
    have h₄ := D.2.2 1 2 (by decide)
    change D.1 0 1 = 0
    omega

end Differences

namespace LabFam

variable {A : Type} [AddCommMonoid A] {N p : ℕ}

/-- Two morphisms between equal families with the same labels agree. -/
theorem eq_eqToHom_conj {a a' b b' : Fibre A N} (h : a = a') (h' : b = b') (f : a ⟶ b)
    (g : a' ⟶ b') (hl : f.1.lab = g.1.lab) : f = eqToHom h ≫ g ≫ eqToHom h'.symm := by
  subst h h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Subtype.ext (hom_ext (f.2.trans g.2.symm) hl)

/-- A chain is determined by its families and the labels of its steps. -/
theorem chain_ext {x y : ComposableArrows (Fibre A N) p}
    (hm : ∀ r, (x.obj r).mem = (y.obj r).mem)
    (hl : ∀ (r : ℕ) (hr : r < p),
      (x.map' r (r + 1)).1.lab = (y.map' r (r + 1)).1.lab) : x = y :=
  ComposableArrows.ext (fun r => Fibre.ext (hm r))
    fun r hr => eq_eqToHom_conj (Fibre.ext (hm _)) (Fibre.ext (hm _)) _ _ (hl r hr)

/-- An equality of a family of positive numbers, with one label at every member. -/
def labelHom (x : Fibre A N) (hx : ∀ n, x.mem n ≠ 0) (D : A) : x ⟶ x :=
  ⟨⟨some, fun n => (congrFun (SumFam.push_some x.mem) n).le, fun _ => D,
    fun n hn => absurd ⟨congrFun (SumFam.push_some x.mem) n, hx n⟩ hn⟩, rfl⟩

end LabFam

end InfinityCat

namespace HigherCat

open InfinityCat LabFam

/-- At `([a], [b])`, the chains of `a` morphisms of families of `N` numbers labelled in the
differences along `[b]`. -/
def cellsType (N : ℕ) : (Fin (0 + 1 + 1) → SimplexCategory)ᵒᵖ ⥤ Type where
  obj K := ComposableArrows (Fibre (Differences (K.unop 1)) N) (K.unop 0).len
  map {K K'} f := (nerve (Fibre (Differences (K.unop 1)) N)).map (f.unop 0).op ≫
    (nerveMap (mapFibre (Differences.restrict (f.unop 1)) N)).app (op (K'.unop 0))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The values of the rows with discrete levels are the discrete levels of chains. -/
noncomputable def labelledCellsIso (k : SegalGamma) :
    labelledCells.obj k ≅ cellsType (powerCard k) ⋙ discrete :=
  NatIso.ofComponents
    (fun K => discrete.mapIso
      ((labelledPowerIso (op ((dropFunctor (0 + 1) 1).obj K.unop)) k).app (op (K.unop 0))))
    fun {K K'} f => by
      let l := op ((dropFunctor (0 + 1) 1).obj K.unop)
      let l' := op ((dropFunctor (0 + 1) 1).obj K'.unop)
      change (discrete.map ((((rowPower labelledRows isCoCartesianEdge_labelledRows).map
          ((dropFunctor (0 + 1) 1).map f.unop).op).app k).app (op (K.unop 0))) ≫
          discrete.map ((deltaPower (labelledRows.app l') 0 k : SSet.{0}).map (f.unop 0).op)) ≫
          discrete.map ((labelledPowerIso l' k).hom.app (op (K'.unop 0))) =
        discrete.map ((labelledPowerIso l k).hom.app (op (K.unop 0))) ≫
          discrete.map ((cellsType (powerCard k)).map f)
      refine ((congrArg (· ≫ _) (discrete.map_comp _ _).symm).trans
        (discrete.map_comp _ _).symm).trans ((congrArg discrete.map
          (ConcreteCategory.hom_ext _ _ fun x => ?_)).trans (discrete.map_comp _ _))
      refine (NatTrans.naturality_apply (labelledPowerIso l' k).hom (f.unop 0).op _).trans ?_
      refine (congrArg ((nerve _).map (f.unop 0).op) (congrArg
        (fun φ => φ.app (op (K.unop 0)) x)
        (labelledPowerIso_natural ((dropFunctor (0 + 1) 1).map f.unop).op k))).trans ?_
      exact (NatTrans.naturality_apply
        (nerveMap (mapFibre (Differences.restrict (f.unop 1)) (powerCard k))) (f.unop 0).op _).symm

variable (N : ℕ) (K : Fin (0 + 1 + 1) → SimplexCategory)

/-- With the second index fixed, the chains form the nerve of a category. -/
def cellsSliceZeroIso :
    nerve (Fibre (Differences (K 1)) N) ≅ (sliceFunctor 0 K).op ⋙ cellsType N :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- In the first direction the levels of chains are complete Segal spaces: every isomorphism
of families is an identity. -/
theorem isCompleteSegalSpace_cells_zero :
    IsCompleteSegalSpace (((sliceFunctor 0 K).op ⋙ cellsType N) ⋙ discrete) :=
  IsCompleteSegalSpace.of_iso (Functor.isoWhiskerRight (cellsSliceZeroIso N K) discrete)
    ((isCompleteSegalSpace_nerve_comp_discrete_iff _).2 fun a b f hf =>
      fibre_iso_eq_eqToHom Differences.eq_zero_of_add_eq_zero a b f hf)

/-- With the first index fixed, a cell is determined by its consecutive labels and every
sequence of them occurs. -/
theorem isStrictSegal_cells_one :
    SSet.IsStrictSegal ((sliceFunctor 1 K).op ⋙ cellsType N) := by
  refine ⟨fun q => ⟨fun x y h => ?_, fun g => ?_⟩⟩
  · refine chain_ext (fun r => ?_) fun r hr => funext fun n => Differences.ext_succ fun i => ?_
    · exact congrArg (fun g : SSet.Path _ q => (((g.vertex 0 :) :
        ComposableArrows (Fibre (Differences ⦋0⦌) N) (K 0).len).obj r).mem) h
    · exact congrArg (fun g : SSet.Path _ q => ((((g.arrow i :) :
        ComposableArrows (Fibre (Differences ⦋1⦌) N) (K 0).len).map' r (r + 1)).1.lab n).1 0 1) h
  · let v : Fin (q + 1) → ComposableArrows (Fibre (Differences ⦋0⦌) N) (K 0).len := g.vertex
    let w : Fin q → ComposableArrows (Fibre (Differences ⦋1⦌) N) (K 0).len := g.arrow
    have hs : ∀ i r, ((w i).obj r).mem = ((v i.castSucc).obj r).mem := fun i r =>
      congrArg (fun c : ComposableArrows (Fibre (Differences ⦋0⦌) N) (K 0).len => (c.obj r).mem)
        (g.arrow_src i)
    have ht : ∀ i r, ((w i).obj r).mem = ((v i.succ).obj r).mem := fun i r =>
      congrArg (fun c : ComposableArrows (Fibre (Differences ⦋0⦌) N) (K 0).len => (c.obj r).mem)
        (g.arrow_tgt i)
    have hv : ∀ j r, ((v j).obj r).mem = ((v 0).obj r).mem := fun j r => by
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih => exact (ht i r).symm.trans ((hs i r).trans ih)
    have hw : ∀ i r, ((w i).obj r).mem = ((v 0).obj r).mem := fun i r =>
      (hs i r).trans (hv _ r)
    let o : Fin ((K 0).len + 1) → Fibre (Differences ⦋q⦌) N := fun r => ⟨((v 0).obj r).mem⟩
    let x : ComposableArrows (Fibre (Differences ⦋q⦌) N) (K 0).len :=
      ComposableArrows.mkOfObjOfMapSucc o fun r =>
        ⟨⟨some, fun b => (congrFun (congrArg (SumFam.push · _)
            ((v 0).map' r.val (r.val + 1)).2) b).ge.trans
              (((v 0).map' r.val (r.val + 1)).1.push_le b),
          fun n => Differences.ofSteps fun i => ((w i).map' r.val (r.val + 1)).1.lab n,
          fun b hb => Differences.ext_succ fun i => ?_⟩, rfl⟩
    · have hmem : ∀ r, (x.obj r).mem = ((v 0).obj r).mem := fun r => rfl
      refine ⟨x, SSet.Path.ext (funext fun j => chain_ext (fun r => (hv j r).symm)
        fun _ _ => funext fun _ => Subsingleton.elim (α := Differences ⦋0⦌) _ _)
        (funext fun i => chain_ext (fun r => (hw i r).symm)
          fun r hr => funext fun n => ?_)⟩
      refine (congrArg (Differences.restrict (SimplexCategory.mkOfSucc i))
        (congrArg
          (fun f : o ⟨r, Nat.lt_succ_of_lt hr⟩ ⟶ o ⟨r + 1, Nat.succ_lt_succ hr⟩ => f.1.lab n)
          (ComposableArrows.mkOfObjOfMapSucc_map_succ o _ r hr))).trans ?_
      exact Differences.restrict_ofSteps _ i
    · have hb' : ((w i).map' r.val (r.val + 1)).1.lab b = 0 := by
        refine ((w i).map' r.val (r.val + 1)).1.supp b ?_
        rw [((w i).map' r.val (r.val + 1)).2]
        simp only [hw]
        exact hb
      change Differences.steps _ i.succ - Differences.steps _ i.castSucc = 0
      rw [Differences.steps_succ, add_sub_cancel_left, hb']
      rfl

/-- In the second direction the levels of chains are complete Segal spaces: no label but `0`
has a negative, so only the cells with no labels are invertible. -/
theorem isCompleteSegalSpace_cells_one :
    IsCompleteSegalSpace (((sliceFunctor 1 K).op ⋙ cellsType N) ⋙ discrete) := by
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible _).2
    ⟨isStrictSegal_cells_one N K, fun e => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨g, ⟨c⟩⟩ := ((isInvertible_comp_discrete_iff_exists_compStruct _ e).1 h).1
    refine ⟨((sliceFunctor 1 K).op ⋙ cellsType N).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e,
      chain_ext (fun _ => rfl) fun r hr => funext fun n => ?_⟩
    let t : ComposableArrows (Fibre (Differences ⦋2⦌) N) (K 0).len := c.simplex
    have h₁ : Differences.restrict (SimplexCategory.δ 1) ((t.map' r (r + 1)).1.lab n) = 0 :=
      (congrArg (fun z : ComposableArrows (Fibre (Differences ⦋1⦌) N) (K 0).len =>
        (z.map' r (r + 1)).1.lab n) c.d₁).trans
        ((congrArg _ (Subsingleton.elim _ (0 : Differences ⦋0⦌))).trans (map_zero _))
    have h₂ : Differences.restrict (SimplexCategory.δ 2) ((t.map' r (r + 1)).1.lab n) =
        (((e :) : ComposableArrows (Fibre (Differences ⦋1⦌) N) (K 0).len).map'
          r (r + 1)).1.lab n :=
      congrArg (fun z : ComposableArrows (Fibre (Differences ⦋1⦌) N) (K 0).len =>
        (z.map' r (r + 1)).1.lab n) c.d₂
    exact ((congrArg _ (Subsingleton.elim _ (0 : Differences ⦋0⦌))).trans (map_zero _)).trans
      ((Differences.restrict_δ_two_eq_zero _ h₁).symm.trans h₂)
  · rintro ⟨v, rfl⟩
    exact isInvertible_σ_zero (((sliceFunctor 1 K).op ⋙ cellsType N) ⋙ discrete) v

/-- The levels behind an index `0` do not depend on the later indices. -/
theorem bijective_cells_freeze (i : Fin (0 + 1 + 1)) (L : Fin (0 + 1 + 1) → SimplexCategory) :
    Function.Bijective ((cellsType N).map ((freezeFunctor i K).map (toZero L)).op) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine ⟨fun x y h => chain_ext (fun r => ?_) fun r hr => absurd hr (Nat.not_lt_zero r),
      fun y => ?_⟩
    · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
      have h' := congrArg
        (fun z : ComposableArrows (Fibre (Differences (L 1)) N) 0 => (z.obj 0).mem) h
      exact h'
    · let z : Fibre (Differences ⦋0⦌) N :=
        ⟨(((y :) : ComposableArrows (Fibre (Differences (L 1)) N) 0).obj 0).mem⟩
      refine ⟨ComposableArrows.mk₀ z,
        chain_ext (fun r => ?_) fun r hr => absurd hr (Nat.not_lt_zero r)⟩
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  · have : IsIso ((freezeFunctor 1 K).map (toZero L)) :=
      (isIso_pi_iff _).2 (Fin.forall_fin_two.2
        ⟨(inferInstance : IsIso (𝟙 (K 0))), (inferInstance : IsIso (𝟙 (⦋0⦌ : SimplexCategory)))⟩)
    exact (isIso_iff_bijective _).1 inferInstance

/-- The discrete levels of chains form a complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_cells : IsCompleteNFoldSegal (cellsType N ⋙ discrete) := by
  have hc : ∀ (i : Fin (0 + 1 + 1)) (K : Fin (0 + 1 + 1) → SimplexCategory),
      IsCompleteSegalSpace (((sliceFunctor i K).op ⋙ cellsType N) ⋙ discrete) :=
    Fin.forall_fin_two.2 ⟨isCompleteSegalSpace_cells_zero N, isCompleteSegalSpace_cells_one N⟩
  exact ⟨(isNFoldSegal_comp_discrete_iff _).2 ⟨fun i K =>
      ((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible _).1 (hc i K)).1,
      fun i K L => bijective_cells_freeze N K i L⟩,
    fun K => discrete_kanComplex _, fun i =>
      (satisfiesCSS_comp_discrete_iff _ i).2 fun K => hc i (zeroAfter i K)⟩

/-- The values of the labelled cells are complete 2-fold Segal spaces. -/
theorem isCompleteNFoldSegal_labelledCells (k : SegalGamma) :
    IsCompleteNFoldSegal (labelledCells.obj k) :=
  (isCompleteNFoldSegal_cells (powerCard k)).of_iso (labelledCellsIso k).symm

/-- The objects of the labelled cells at `⟨k⟩` are the families of `k` natural numbers. -/
theorem nonempty_objEquiv_labelledCells (k : ℕ) :
    Nonempty ((labelledCells.obj k).Obj ≃ (Fin k → ℕ)) := by
  have hk : powerCard (k : SegalGamma) = k := Nat.mul_one k
  exact ⟨(((labelledCellsIso k).app (op (zeroIndex _))).app (op ⦋0⦌)).toEquiv.trans
    ({  toFun := fun x i => (x.obj 0).mem (Fin.cast hk.symm i)
        invFun := fun v => ComposableArrows.mk₀ ⟨fun i => v (Fin.cast hk i)⟩
        left_inv := fun x => chain_ext (fun r => by
          obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
          rfl) fun r hr => absurd hr (Nat.not_lt_zero r)
        right_inv := fun _ => rfl } :
      ComposableArrows (Fibre (Differences ⦋0⦌) (powerCard (k : SegalGamma))) 0 ≃
        (Fin k → ℕ))⟩

/-- The difference `a` on the unit interval. -/
def constantDifference (a : ℕ) : Differences ⦋1⦌ :=
  ⟨fun i j => a * ((j : ℕ) - (i : ℕ) : ℤ),
    fun i j p => by rw [← mul_add, sub_add_sub_cancel'],
    fun i j h => mul_nonneg (by omega) (sub_nonneg.2 (by exact_mod_cast h))⟩

/-- The value of a constant difference on the unit interval. -/
theorem constantDifference_apply (a : ℕ) : (constantDifference a).1 0 1 = a := by
  simp [constantDifference]

/-- A constant difference determines its number. -/
theorem constantDifference_injective : Function.Injective constantDifference := fun a b h =>
  Int.ofNat_inj.1 (((constantDifference_apply a).symm.trans
    (congrArg (fun D : Differences ⦋1⦌ => D.1 0 1) h)).trans (constantDifference_apply b))

/-- Constant differences add up. -/
theorem constantDifference_add (a b : ℕ) :
    constantDifference (a + b) = constantDifference a + constantDifference b :=
  Differences.ext_succ (q := 1) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (constantDifference_apply (a + b)).trans ((Nat.cast_add a b).trans (congrArg₂ (· + ·)
      (constantDifference_apply a).symm (constantDifference_apply b).symm))

/-- A simplicial space that is the slice of the levels of chains of families of at least one
number has, over the identity of a family of ones, one cell for every natural number, with the
same boundaries and composed by addition. -/
theorem exists_cells_of_iso (N : ℕ) (hN : 0 < N) {X : SimplicialObject SSet.{0}}
    (e : X ≅ ((sliceFunctor (1 : Fin (0 + 1 + 1)) fun _ => ⦋1⦌).op ⋙ cellsType N) ⋙ discrete) :
    ∃ c : ℕ → (X _⦋1⦌) _⦋0⦌, Function.Injective c ∧
      (∀ (a b : ℕ) (i : Fin 2), (X.δ i).app (op ⦋0⦌) (c a) = (X.δ i).app (op ⦋0⦌) (c b)) ∧
      ∀ a b : ℕ, ∃ t : (X _⦋2⦌) _⦋0⦌, (X.δ 2).app (op ⦋0⦌) t = c a ∧
        (X.δ 0).app (op ⦋0⦌) t = c b ∧ (X.δ 1).app (op ⦋0⦌) t = c (a + b) := by
  let W := (sliceFunctor (1 : Fin (0 + 1 + 1)) fun _ => ⦋1⦌).op ⋙ cellsType N
  let one := constantDifference
  let w {q : ℕ} (D : Differences ⦋q⦌) : W _⦋q⦌ :=
    ComposableArrows.mk₁ (labelHom ⟨fun _ => 1⟩ (fun _ => one_ne_zero) D)
  have hw : ∀ {q q' : ℕ} (φ : ⦋q'⦌ ⟶ ⦋q⦌) (D : Differences ⦋q⦌),
      W.map φ.op (w D) = w (Differences.restrict φ D) := fun φ D =>
    chain_ext (fun r => by fin_cases r <;> rfl) fun r hr => by
      obtain rfl : r = 0 := Nat.lt_one_iff.1 hr
      rfl
  let c {q : ℕ} (D : Differences ⦋q⦌) := (e.inv.app (op ⦋q⦌)).app (op ⦋0⦌) (w D)
  have hc : ∀ {q q' : ℕ} (φ : ⦋q'⦌ ⟶ ⦋q⦌) (D : Differences ⦋q⦌),
      (X.map φ.op).app (op ⦋0⦌) (c D) =
        c (Differences.restrict φ D) := fun φ D =>
    (congrArg (fun g => g.app (op ⦋0⦌) (w D)) (e.inv.naturality φ.op)).symm.trans
      (congrArg ((e.inv.app _).app (op ⦋0⦌)) (hw φ D))
  refine ⟨fun a => c (one a), fun a b h => ?_, fun a b i => ?_, fun a b =>
    ⟨c (Differences.ofSteps ![one a, one b]), ?_, ?_, ?_⟩⟩
  · have h' : w (one a) = w (one b) :=
      ((isIso_iff_bijective ((e.inv.app (op ⦋1⦌)).app (op ⦋0⦌))).1 inferInstance).1 h
    have h₂ := congrArg (fun z : ComposableArrows (Fibre (Differences ⦋1⦌) N) 1 =>
      ((z.map' 0 1).1.lab ⟨0, hN⟩).1 0 1) h'
    exact_mod_cast (constantDifference_apply a).symm.trans (h₂.trans (constantDifference_apply b))
  · exact (hc (SimplexCategory.δ i) _).trans
      ((congrArg c (Subsingleton.elim (α := Differences ⦋0⦌) _ _)).trans
        (hc (SimplexCategory.δ i) _).symm)
  all_goals
    refine (hc (SimplexCategory.δ _) _).trans (congrArg c (Differences.ext_succ fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
  · exact (congrArg (fun D : Differences ⦋1⦌ => D.1 0 1)
      (Differences.restrict_ofSteps ![one a, one b] 0) :)
  · exact (congrArg (fun D : Differences ⦋1⦌ => D.1 0 1)
      (Differences.restrict_ofSteps ![one a, one b] 1) :)
  · change Differences.steps _ 2 - Differences.steps _ 0 = (one (a + b)).1 0 1
    simp [one, Differences.steps, Fin.sum_univ_two, constantDifference_apply, Fin.lt_def]

/-- Over the identity of the object `1` the labelled cells have one 2-cell for every natural
number, with all boundaries the same, and 2-cells compose by addition. -/
theorem exists_cells_labelledCells :
    ∃ c : ℕ → (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌) _⦋1⦌) _⦋0⦌,
      Function.Injective c ∧
      (∀ (a b : ℕ) (i : Fin 2),
        (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c a) =
          (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c b)) ∧
      ∀ a b : ℕ, ∃ t : (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌) _⦋2⦌) _⦋0⦌,
        (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ 2).app (op ⦋0⦌) t = c a ∧
        (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ 0).app (op ⦋0⦌) t = c b ∧
        (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ 1).app (op ⦋0⦌) t = c (a + b) :=
  exists_cells_of_iso 1 Nat.one_pos (Functor.isoWhiskerLeft _ (labelledCellsIso (1 : ℕ)))

/-- The rows present the labelled cells. -/
theorem isRowPresentation_labelledCells :
    IsRowPresentation (m := 1) labelledRows labelledCells :=
  isRowPresentation_of_isAlgRows (fun _ => isSymmetricMonoidal_proj) isAlgRows_labelledCells

/-- The maps of the row `[k]` between its algebras are all maps of that row, with their
labels, not only those that come from the row at `0`. -/
theorem rowAlg_labelledRows_eq_top (k : SegalGamma) (I : Fin 0 → SimplexCategory)
    (l : Fin 1 → SimplexCategory) : rowAlg labelledRows 0 k I l = ⊤ :=
  rowAlg_zero_eq_top labelledRows isCoCartesianEdge_labelledRows k l
    (labelledPowerIso (op l) k).symm (labelledPowerIso (op (zeroIndex 1)) k).symm
    (surjective_labelledPower_map l k) I

/-- With no multiplication the labelled cells are the Morita `Γ`-object of their rows. -/
theorem isMoritaRows_labelledCells : IsMoritaRows labelledRows 0 labelledCells :=
  ⟨hasGoodRelativeTensorProducts_labelledRows, labelledCells,
    Functor.whiskerLeft labelledCells (underlyingSegalCounit (0 + 1 + 1)),
    isAlgRows_labelledCells, fun k =>
      isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_labelledCells k)⟩

/-- The rows are their own rows of pointed objects, so with no multiplication the labelled
cells are their pointed Morita `Γ`-object. -/
theorem isPointedMoritaRows_labelledCells :
    IsPointedMoritaRows labelledRows labelledRows (𝟙 _) 0 labelledCells :=
  ⟨fun l => have : InfinityCat.IsSymmetricMonoidal (labelledRows.app l) := isSymmetricMonoidal_proj
    (InfinityCat.isPointedObjects_id_iff _).2 exists_isStronglyInitial_unit,
    isMoritaRows_labelledCells⟩

/-- With no multiplication the labelled cells are their own pointed Morita category. -/
theorem isPointedMoritaGamma_labelledCells :
    IsPointedMoritaGamma (m := 1) labelledCells 0 labelledCells :=
  ⟨_, _, labelledRows, labelledRows, 𝟙 _, isRowPresentation_labelledCells,
    isPointedMoritaRows_labelledCells⟩

/-- With no multiplication the labelled cells are their own Morita category. -/
theorem isEvenHigherMoritaGamma_labelledCells :
    IsEvenHigherMoritaGamma (m := 1) labelledCells 0 labelledCells :=
  ⟨_, labelledRows, isRowPresentation_labelledCells, isMoritaRows_labelledCells⟩

end HigherCat
