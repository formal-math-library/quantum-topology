import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.ExtendedSingularHomotopy
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.ToConstGamma
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The spaces of intervals and Kan complexes

The level `0` of the simplicial space `HigherBord.Int` of smooth families of intervals is a Kan
complex, since a single interval is given by its left end point and the logarithm of its length,
which are arbitrary. The levels with two or more intervals are not Kan complexes
(`HigherBord.Int.not_kanComplex`). The continuous families of tuples of intervals do form Kan
complexes, the singular complexes of the topological spaces of these tuples, and the inclusion of
the smooth families in the continuous ones is a weak homotopy equivalence in every level.

As all levels are weakly contractible, every simplicial space with Kan levels that receives a
levelwise weak homotopy equivalence from `Int` is a complete Segal space, and likewise for the
powers `Int^n`.

## Main results

* `HigherBord.Int.kanComplex_zero`: the level `0` of `Int` is a Kan complex.
* `HigherBord.Int.isWeakEquivalence_toContinuous_app`: the inclusion in the continuous families is
  a levelwise weak homotopy equivalence.
* `HigherBord.Int.isCompleteSegalSpace_of_isWeakEquivalence`,
  `HigherBord.IntN.isCompleteNFoldSegal_of_isWeakEquivalence`: replacements with Kan levels are
  complete Segal spaces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped ContDiff

namespace HigherCat

/-- A simplicial space whose levels are weakly contractible Kan complexes is a complete Segal
space. -/
theorem isCompleteSegalSpace_of_isWeakEquivalence_toUnit (Y : SimplicialObject SSet.{u})
    (hY : ∀ K, SSet.KanComplex (Y.obj K)) (h : ∀ K, IsWeakEquivalence (toUnit (Y.obj K))) :
    IsCompleteSegalSpace Y :=
  (isCompleteSegalSpace_iff_of_isWeakEquivalence
    ({ app := fun K => toUnit (Y.obj K) } : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (𝟙_ SSet.{u}))
    (fun _ => h _) (fun _ => hY _) fun _ => kanComplex_tensorUnit).2
    ((isCompleteSegalSpace_const_iff _).2 kanComplex_tensorUnit)

/-- An n-uple simplicial space whose levels are weakly contractible Kan complexes is a complete
n-fold Segal space. -/
theorem isCompleteNFoldSegal_of_isWeakEquivalence_toUnit {n : ℕ} (Y : NUpleSimplicialSpace.{u} n)
    (hY : ∀ K, SSet.KanComplex (Y.obj K)) (h : ∀ K, IsWeakEquivalence (toUnit (Y.obj K))) :
    IsCompleteNFoldSegal Y :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence
    ({ app := fun K => toUnit (Y.obj K) } : Y ⟶ NUpleSimplicialSpace.const n (𝟙_ SSet.{u}))
    h hY fun _ => kanComplex_tensorUnit).2 (isCompleteNFoldSegal_const_of_kanComplex n _)

/-- The extended singular complex of a contractible space is weakly contractible. -/
theorem extSing.isWeakEquivalence_toUnit (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    IsWeakEquivalence (toUnit (ContinuousMap.yonedaPresheaf extSimplexTop X)) := by
  obtain ⟨x, h⟩ := id_nullhomotopic X
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.const ((extSing.vertexEquiv X).symm x)) ?_
    (congrArg HomotopyClass.mk (toUnit_unique _ _))
  exact (extSing.homotopyClass_map_eq h).symm.trans (congrArg HomotopyClass.mk extSing.map_id)

end HigherCat

namespace HigherBord

open HigherCat

/-! ### Single intervals -/

/-- The logarithm of a positive smooth function on an extended simplex is smooth. -/
theorem ExtSimplex.IsSmooth.log {l : ℕ} {g : ExtSimplex l → ℝ} (hg : IsSmooth g)
    (h : ∀ s, 0 < g s) : IsSmooth fun s => Real.log (g s) := by
  obtain ⟨G, hG, hGg⟩ := hg
  let p : (Fin (l + 1) → ℝ) → Fin (l + 1) → ℝ := fun x => x + Pi.single 0 (1 - ∑ i, x i)
  have hp : ∀ x, ∑ i, p x i = 1 := fun x => by simp [p, Finset.sum_add_distrib]
  have hc : ContDiff ℝ ∞ p := contDiff_id.add ((ContinuousLinearMap.single ℝ (fun _ => ℝ)
    (0 : Fin (l + 1))).contDiff.comp
      (contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)))
  refine ⟨fun x => Real.log (G (p x)), (hG.comp hc).log fun x => ?_, fun s => ?_⟩
  · exact (hGg ⟨p x, hp x⟩).trans_ne (h _).ne'
  · have e : p s.1 = s.1 := by simp [p, s.2]
    exact congrArg Real.log ((congrArg G e).trans (hGg s))

/-- The simplicial abelian group of smooth maps from the extended simplices to the plane. -/
def smoothPlaneMaps : SimplicialObject AddCommGrpCat.{0} where
  obj L := AddCommGrpCat.of
    ({ carrier := {g | ExtSimplex.IsSmooth g}
       add_mem' := fun hg hh => hg.add hh
       zero_mem' := ExtSimplex.isSmooth_const 0
       neg_mem' := fun {g} hg => by
         simpa [Pi.neg_def] using (ExtSimplex.isSmooth_const 0).sub hg } :
      AddSubgroup (ExtSimplex L.unop.len → ℝ × ℝ))
  map f := AddCommGrpCat.ofHom
    { toFun := fun g => ⟨fun s => g.1 (ExtSimplex.map f.unop.toOrderHom s), g.2.comp_map _⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id L := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun g =>
    Subtype.ext (funext fun s => congrArg g.1 (ExtSimplex.map_id s))
  map_comp f f' := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun g => Subtype.ext (funext fun s =>
    congrArg g.1 (ExtSimplex.map_comp f'.unop.toOrderHom f.unop.toOrderHom s))

/-- The level `0` of `Int` is the simplicial set of smooth maps to the plane: a family of single
intervals is given by its left end point and the logarithm of its length. -/
noncomputable def Int.zeroIso :
    smoothPlaneMaps ⋙ forget AddCommGrpCat ≅ Int.obj (.op (.mk 0)) :=
  NatIso.ofComponents (fun L => Equiv.toIso
    { toFun := fun g : {g : ExtSimplex L.unop.len → ℝ × ℝ // ExtSimplex.IsSmooth g} =>
        { a := fun _ s => (g.1 s).1
          b := fun _ s => (g.1 s).1 + Real.exp (g.1 s).2
          smooth_a := fun _ => by
            obtain ⟨G, hG, h⟩ := g.2
            exact ⟨fun x => (G x).1, hG.fst, fun s => congrArg Prod.fst (h s)⟩
          smooth_b := fun _ => by
            obtain ⟨G, hG, h⟩ := g.2
            exact ⟨fun x => (G x).1 + Real.exp (G x).2, hG.fst.add hG.snd.exp,
              fun s => congrArg (fun p : ℝ × ℝ => p.1 + Real.exp p.2) (h s)⟩
          lt := fun _ s => lt_add_of_pos_right _ (Real.exp_pos _)
          a_mono := fun i j _ s => le_rfl
          b_mono := fun i j _ s => le_rfl }
      invFun := fun I => ⟨fun s => (I.a 0 s, Real.log (I.b 0 s - I.a 0 s)), by
        obtain ⟨G, hG, h⟩ := I.smooth_a 0
        obtain ⟨H, hH, h'⟩ := ((I.smooth_b 0).sub (I.smooth_a 0)).log fun s => sub_pos.2 (I.lt 0 s)
        exact ⟨fun x => (G x, H x), hG.prodMk hH, fun s => Prod.ext (h s) (h' s)⟩⟩
      left_inv := fun g => Subtype.ext (funext fun s => Prod.ext rfl (by simp))
      right_inv := fun I => IntSimplex.ext
        (funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0])
        (funext fun j => funext fun s => by
          rw [Subsingleton.elim (α := Fin 1) j 0]
          exact (congrArg _ (Real.exp_log (sub_pos.2 (I.lt 0 s)))).trans (add_sub_cancel _ _)) })
    fun f => rfl

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The level `0` of the simplicial space of closed intervals is a Kan complex. -/
theorem Int.kanComplex_zero : SSet.KanComplex (Int.obj (.op (.mk 0))) :=
  have := DerivedGeometry.kanComplex_simplicialAddCommGrp smoothPlaneMaps
  have : Fibration Int.zeroIso.inv :=
    ⟨by rw [fibrations_eq]; exact MorphismProperty.rlp_of_isIso _ _⟩
  isFibrant_of_fibration Int.zeroIso.inv

/-! ### Continuous families -/

/-- The topological space of ordered `(k + 1)`-tuples of closed intervals `[a_0, b_0] ≤ ⋯ ≤
[a_k, b_k]` with non-empty interior, a subspace of the space of their end points. -/
def IntTuple (k : ℕ) : Type :=
  {p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) //
    (∀ j, p.1 j < p.2 j) ∧ Monotone p.1 ∧ Monotone p.2}
deriving TopologicalSpace

/-- The space of ordered tuples of closed intervals is contractible, as a convex set. -/
instance (k : ℕ) : ContractibleSpace (IntTuple k) := by
  have h : Convex ℝ {p : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
      (∀ j, p.1 j < p.2 j) ∧ Monotone p.1 ∧ Monotone p.2} := by
    rintro p ⟨h₁, h₂, h₃⟩ q ⟨h₁', h₂', h₃'⟩ s t hs ht hst
    refine ⟨fun j => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · have e := (convex_Ioi (0 : ℝ)) (sub_pos.2 (h₁ j)) (sub_pos.2 (h₁' j)) hs ht hst
      simp only [Set.mem_Ioi, smul_eq_mul] at e
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.snd_add, Prod.smul_snd]
      linarith
    · exact add_le_add (mul_le_mul_of_nonneg_left (h₂ hij) hs)
        (mul_le_mul_of_nonneg_left (h₂' hij) ht)
    · exact add_le_add (mul_le_mul_of_nonneg_left (h₃ hij) hs)
        (mul_le_mul_of_nonneg_left (h₃' hij) ht)
  exact h.contractibleSpace ⟨(fun _ => 0, fun _ => 1), fun _ => one_pos, fun _ _ _ => le_rfl,
    fun _ _ _ => le_rfl⟩

/-- The simplicial space of continuous families of ordered closed intervals: its level `k` is the
simplicial set of continuous maps from the extended simplices to the space of ordered
`(k + 1)`-tuples of closed intervals. -/
def intContinuous : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  { obj := fun K => TopCat.of (IntTuple K.unop.len)
    map := fun g => TopCat.ofHom
      ⟨fun p => ⟨(p.1.1 ∘ g.unop.toOrderHom, p.1.2 ∘ g.unop.toOrderHom),
        fun j => p.2.1 _, p.2.2.1.comp g.unop.toOrderHom.monotone,
        p.2.2.2.comp g.unop.toOrderHom.monotone⟩, by fun_prop⟩ } ⋙ extSing.functor

/-- The levels of the simplicial space of continuous families of intervals are Kan complexes. -/
theorem kanComplex_intContinuous_obj (K : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (intContinuous.obj K) :=
  extSing.kanComplex _

/-- The inclusion of the smooth families of ordered closed intervals in the continuous ones. -/
def Int.toContinuous : Int ⟶ intContinuous where
  app K :=
    { app L := TypeCat.ofHom fun I => (⟨fun s => ⟨(fun j => I.a j s, fun j => I.b j s),
        fun j => I.lt j s, fun i j h => I.a_mono i j h s, fun i j h => I.b_mono i j h s⟩, by
          have h : ∀ {g : ExtSimplex L.unop.len → ℝ}, ExtSimplex.IsSmooth g → Continuous g := by
            rintro g ⟨G, hG, h⟩
            exact (hG.continuous.comp continuous_subtype_val).congr h
          exact ((continuous_pi fun j => h (I.smooth_a j)).prodMk
            (continuous_pi fun j => h (I.smooth_b j))).subtype_mk _⟩ :
        C(ExtSimplex L.unop.len, IntTuple K.unop.len))
      naturality L L' f := rfl }
  naturality K K' g := rfl

/-- The inclusion of the smooth families in the continuous ones is injective on simplices. -/
theorem Int.toContinuous_app_app_injective (K L : SimplexCategoryᵒᵖ) :
    Function.Injective ((Int.toContinuous.app K).app L) := fun I J h => by
  have e : ∀ s, ((fun j => I.a j s, fun j => I.b j s) : _ × _) =
      (fun j => J.a j s, fun j => J.b j s) := fun s =>
    congrArg Subtype.val (congrArg (fun f : C(ExtSimplex L.unop.len, IntTuple K.unop.len) => f s) h)
  exact IntSimplex.ext (funext fun j => funext fun s => congrFun (congrArg Prod.fst (e s)) j)
    (funext fun j => funext fun s => congrFun (congrArg Prod.snd (e s)) j)

/-- The inclusion of the smooth families in the continuous ones is a weak homotopy equivalence in
every level. -/
theorem Int.isWeakEquivalence_toContinuous_app (K : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (Int.toContinuous.app K) :=
  IsWeakEquivalence.of_comp_right (extSing.isWeakEquivalence_toUnit (IntTuple K.unop.len))
    (Int.isWeakEquivalence_toUnit K)

/-! ### Replacements by Kan complexes -/

/-- A simplicial space with Kan levels that receives a levelwise weak homotopy equivalence from
`Int` is a complete Segal space. -/
theorem Int.isCompleteSegalSpace_of_isWeakEquivalence {Y : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (w : Int ⟶ Y) (hw : ∀ K, IsWeakEquivalence (w.app K)) (hY : ∀ K, SSet.KanComplex (Y.obj K)) :
    IsCompleteSegalSpace Y :=
  isCompleteSegalSpace_of_isWeakEquivalence_toUnit Y hY fun K =>
    IsWeakEquivalence.of_comp_left (hw K) (Int.isWeakEquivalence_toUnit K)

/-- An n-uple simplicial space with Kan levels that receives a levelwise weak homotopy equivalence
from `Int^n` is a complete n-fold Segal space. -/
theorem IntN.isCompleteNFoldSegal_of_isWeakEquivalence {n : ℕ} {Y : NUpleSimplicialSpace.{0} n}
    (w : IntN n ⟶ Y) (hw : ∀ K, IsWeakEquivalence (w.app K))
    (hY : ∀ K, SSet.KanComplex (Y.obj K)) : IsCompleteNFoldSegal Y :=
  isCompleteNFoldSegal_of_isWeakEquivalence_toUnit Y hY fun K =>
    IsWeakEquivalence.of_comp_left (hw K) (IntN.isWeakEquivalence_toUnit n K)

end HigherBord
