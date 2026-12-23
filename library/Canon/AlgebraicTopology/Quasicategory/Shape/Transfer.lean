import Canon.AlgebraicTopology.Quasicategory.Presentable.Categories
import Canon.AlgebraicTopology.Quasicategory.Shape.LocallyConstant
import Canon.AlgebraicTopology.Quasicategory.Shape.Exodromy
import Canon.AlgebraicTopology.Quasicategory.Shape.ExitPath
import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Canon.Topology.Sheaves.Characteristic
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.Topology.Sets.Compacts

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite
open Topology (WithUpperSet)
open Topology.WithUpperSet (toUpperSet)

namespace PreAbstractSimplicialComplex

/-- `(V, S)` is locally finite: each simplex lies in only finitely many simplices.
See more: Lurie, Higher Algebra, Definition A.6.6 (locally finite).
Catalogue: ht-def-locally-finite-simplicial-complex. -/
def IsLocallyFinite {V : Type u} (K : PreAbstractSimplicialComplex V) : Prop :=
  ∀ σ ∈ K.faces, {τ | τ ∈ K.faces ∧ σ ⊆ τ}.Finite

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- The barycentric subdivision `sd K`: vertices are the simplices of `K`, simplices the nonempty
chains `σ₀ ⊂ ⋯ ⊂ σ_k`, so that `|sd K| = |N(S)|`.
See more: Lurie, Higher Algebra, Remark A.6.11.
Catalogue: ht-con-barycentric-subdivision-2. -/
def barycentricSubdivision : AbstractSimplicialComplex K.faces where
  faces := {c | c.Nonempty ∧ IsChain (· ≤ ·) (c : Set K.faces)}
  isRelLowerSet_faces := by
    intro c hc
    exact ⟨hc.1, fun d hdc hd => ⟨hd, hc.2.mono (Finset.coe_subset.2 hdc)⟩⟩
  singleton_mem σ := ⟨Finset.singleton_nonempty σ, by
    rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.isChain⟩

/-- The barycenter `w_σ ∈ |K|` of a simplex `σ`, the class of Mathlib's `stdSimplex.barycenter`
(weight `1/n` on each of the `n` vertices of `σ`); the image of vertex `σ` of `sd K`.
See more: Lurie, Higher Algebra, Remark A.6.11.
Catalogue: ht-con-barycentric-subdivision-2. -/
noncomputable def barycenter (σ : K.faces) : K.realization :=
  haveI : Nonempty σ.1 := (K.isRelLowerSet_faces σ.2).1.to_subtype
  Quot.mk _ ⟨σ, stdSimplex.barycenter⟩

open Classical in
/-- The point `Σ tᵢ w_{σᵢ}` of the simplex of `τ`, for simplices `σᵢ ⊆ τ` and weights
`t`.
See more: Lurie, Higher Algebra, Remark A.6.11.
Catalogue: ht-con-barycentric-subdivision-2. -/
noncomputable def affineComb {ι : Type*} [Fintype ι] (σ : ι → K.faces) (τ : K.faces)
    (hσ : ∀ i, σ i ≤ τ) (t : stdSimplex ℝ ι) : stdSimplex ℝ τ.1 :=
  ⟨fun v => ∑ i, t.1 i * if v.1 ∈ (σ i).1 then ((σ i).1.card : ℝ)⁻¹ else 0,
    fun v => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) (by split_ifs <;> positivity), by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans t.2.2
      have h : ((σ i).1.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (K.isRelLowerSet_faces (σ i).2).1.card_pos.ne'
      have hf : {v ∈ τ.1 | v ∈ (σ i).1} = (σ i).1 := Finset.ext fun v =>
        ⟨fun hv => (Finset.mem_filter.1 hv).2, fun hv => Finset.mem_filter.2 ⟨hσ i hv, hv⟩⟩
      rw [← Finset.mul_sum, Finset.sum_coe_sort τ.1
          (fun v => if v ∈ (σ i).1 then ((σ i).1.card : ℝ)⁻¹ else 0),
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hf, nsmul_eq_mul,
        mul_inv_cancel₀ h, mul_one]⟩

open Classical in
/-- The simplex `⋃ c` of `K` spanned by a simplex `c` of `sd K`, a chain `σ₀ ⊂ ⋯ ⊂ σ_k`:
its largest element `σ_k`.
See more: Lurie, Higher Algebra, Remark A.6.11.
Catalogue: ht-con-barycentric-subdivision-2. -/
noncomputable def chainTop (c : K.barycentricSubdivision.faces) : K.faces :=
  ⟨c.1.sup Subtype.val, by
    obtain ⟨τ, hτ, hmax⟩ := Finset.exists_max_image c.1 (fun σ : K.faces => σ.1.card) c.2.1
    have hle : ∀ σ ∈ c.1, σ.1 ⊆ τ.1 := fun σ hσ =>
      (c.2.2.total (Finset.mem_coe.2 hσ) (Finset.mem_coe.2 hτ)).elim id fun h =>
        (Finset.eq_of_subset_of_card_le h (hmax σ hσ)).symm.subset
    rw [le_antisymm (Finset.sup_le hle) (Finset.le_sup (f := Subtype.val) hτ)]
    exact τ.2⟩

open Classical in
/-- The affine map `|sd K| → |K|`: the point `t` of the simplex of a chain `σ₀ ⊂ ⋯ ⊂
σ_k` goes to `Σ tᵢ w_{σᵢ}`; vertex `σ` goes to `w_σ`. It is the homeomorphism `|N(S)| →
|Δ_(V,S)|`.
See more: Lurie, Higher Algebra, Remark A.6.11.
Catalogue: ht-con-barycentric-subdivision-2. -/
noncomputable def sdToRealization : C(K.barycentricSubdivision.realization, K.realization) where
  toFun := Quot.lift (fun a => Quot.mk _ ⟨K.chainTop a.1, K.affineComb (fun i : a.1.1 => i.1)
      (K.chainTop a.1) (fun i => Finset.le_sup (f := Subtype.val) i.2) a.2⟩)
    fun a b ⟨hsub, hw⟩ => by
    let g (x : K.barycentricSubdivision.SimplexSum) (σ : K.faces) : ℝ :=
      if h : σ ∈ x.1.1 then x.2.1 ⟨σ, h⟩ else 0
    have hg : g a = g b := funext fun σ => by
      by_cases hb : σ ∈ b.1.1
      · by_cases ha : σ ∈ a.1.1
        · simp only [g, dif_pos ha, dif_pos hb, (hw ⟨σ, hb⟩).1 ha]
        · simp only [g, dif_neg ha, dif_pos hb, (hw ⟨σ, hb⟩).2 ha]
      · simp only [g, dif_neg hb, dif_neg (fun ha => hb (hsub ha))]
    have hs (x : K.barycentricSubdivision.SimplexSum) (v : V) :
        ∑ i : x.1.1, x.2.1 i * (if v ∈ i.1.1 then ((i.1.1.card : ℝ))⁻¹ else 0) =
          ∑ σ ∈ x.1.1, g x σ * (if v ∈ σ.1 then ((σ.1.card : ℝ))⁻¹ else 0) :=
      (Finset.sum_congr rfl fun i _ => by simp only [g, dif_pos i.2]).trans
        (Finset.sum_coe_sort x.1.1 fun σ =>
          g x σ * (if v ∈ σ.1 then ((σ.1.card : ℝ))⁻¹ else 0))
    have hab (v : V) :
        ∑ σ ∈ b.1.1, g b σ * (if v ∈ σ.1 then ((σ.1.card : ℝ))⁻¹ else 0) =
        ∑ σ ∈ a.1.1, g a σ * (if v ∈ σ.1 then ((σ.1.card : ℝ))⁻¹ else 0) := by
      rw [← hg]
      exact (Finset.sum_subset hsub fun σ _ hσ => by simp only [g, dif_neg hσ, zero_mul]).symm
    refine Quot.sound ⟨Finset.sup_mono hsub, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (hs b w.1).trans ((hab w.1).trans (hs a w.1).symm)
    · refine (hs b w.1).trans ((hab w.1).trans (Finset.sum_eq_zero fun σ hσ => ?_))
      rw [if_neg fun hv => h (Finset.mem_sup.2 ⟨σ, hσ, hv⟩), mul_zero]
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun c =>
    continuous_quot_mk.comp <| (continuous_sigmaMk (σ := fun τ : K.faces => stdSimplex ℝ τ.1)
      (i := K.chainTop c)).comp <| (continuous_induced_rng.2 <| continuous_pi fun _ =>
        continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp continuous_subtype_val).mul continuous_const :
        Continuous fun t : stdSimplex ℝ c.1 => K.affineComb (fun i : c.1 => i.1) (K.chainTop c)
          (fun i => Finset.le_sup (f := Subtype.val) i.2) t)

open Classical in
/-- The support `Supp(t) = {v : t(v) ≠ 0}` of a point `t` of a simplex of `K`, a simplex of `K`.
See more: Lurie, Higher Algebra, Definition A.6.7.
Catalogue: ht-def-s-stratification-of-delta-v-s. -/
noncomputable def simplexSupport (a : K.SimplexSum) : K.faces :=
  ⟨a.1.1.filter fun v => ∃ h : v ∈ a.1.1, a.2.1 ⟨v, h⟩ ≠ 0, by
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [a.2.2.2]; exact one_ne_zero : ∑ w, a.2.1 w ≠ 0)
    exact (K.isRelLowerSet_faces a.1.2).2 (Finset.filter_subset _ _)
      ⟨w.1, Finset.mem_filter.2 ⟨w.2, w.2, hw⟩⟩⟩

open Classical in
/-- The `S`-stratification `|Δ_(V,S)| → S`, `t ↦ Supp(t)`, continuous for the upper-set
topology.
See more: Lurie, Higher Algebra, Definition A.6.7.
Catalogue: ht-def-s-stratification-of-delta-v-s. -/
noncomputable def supportStratification : C(K.realization, WithUpperSet K.faces) where
  toFun := Quot.lift (fun a => toUpperSet (K.simplexSupport a)) fun a b ⟨hsub, hw⟩ =>
    congrArg toUpperSet <| Subtype.ext <| Finset.ext fun v => by
      simp only [simplexSupport, Finset.mem_filter]
      constructor
      · rintro ⟨hva, h', hne⟩
        exact ⟨hsub hva, hsub hva, by rwa [(hw ⟨v, hsub hva⟩).1 h']⟩
      · rintro ⟨hvb, h', hne⟩
        by_cases hva : v ∈ a.1.1
        · exact ⟨hva, hva, by rwa [(hw ⟨v, h'⟩).1 hva] at hne⟩
        · exact absurd ((hw ⟨v, h'⟩).2 hva) hne
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun σ => by
    refine continuous_def.2 fun s hs => isOpen_iff_forall_mem_open.2 fun x hx =>
      ⟨{y | ∀ w, x.1 w ≠ 0 → y.1 w ≠ 0}, fun y hy => ?_, ?_, fun w hw => hw⟩
    · refine Topology.IsUpperSet.isOpen_iff_isUpperSet.1 hs (?_ : toUpperSet _ ≤ toUpperSet _) hx
      intro v hv
      obtain ⟨hvσ, h, hne⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨hvσ, h, hy _ hne⟩
    · rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun w => ?_
      by_cases h : x.1 w = 0
      · simp only [h, ne_eq, not_true_eq_false, IsEmpty.forall_iff, Set.ofPred_true, isOpen_univ]
      · have e : {y : stdSimplex ℝ σ.1 | x.1 w ≠ 0 → y.1 w ≠ 0} = {y | y.1 w ≠ 0} := by
          ext y
          simp only [ne_eq, h, not_false_eq_true, forall_const, Set.mem_ofPred_eq]
        rw [e]
        exact isOpen_ne_fun ((continuous_apply w).comp continuous_subtype_val) continuous_const

open Classical in
/-- `φ : N(S) → Sing^S(|Δ_(V,S)|)`: the chain `σ₀ ⊆ ⋯ ⊆ σₙ` goes to the singular
simplex `t ↦ Σ tᵢ w_{σᵢ}`, an exit path for the `S`-stratification; a section of `q =
exitPathProj`.
See more: Lurie, Higher Algebra, Remark A.6.11.
Catalogue: ht-con-barycentric-subdivision-2. -/
noncomputable def nerveToExitPath : nerve K.faces ⟶
    (AlexandrovStratified.exitPath (X := TopCat.of K.realization) K.supportStratification :
      SSet.{u}) :=
  SSet.Subcomplex.lift
    { app n := ↾fun (a : ComposableArrows K.faces n.unop.len) =>
        (TopCat.toSSetObjEquiv (TopCat.of K.realization) n).symm
          ⟨fun t => Quot.mk _ ⟨a.obj (Fin.last _), K.affineComb a.obj (a.obj (Fin.last _))
            (fun i => a.monotone (Fin.le_last i)) t⟩,
          continuous_quot_mk.comp <| (continuous_sigmaMk
            (σ := fun τ : K.faces => stdSimplex ℝ τ.1) (i := a.obj (Fin.last _))).comp <|
            (continuous_induced_rng.2 <| continuous_pi fun _ =>
              continuous_finsetSum Finset.univ fun i _ =>
              ((continuous_apply i).comp continuous_subtype_val).mul continuous_const :
            Continuous fun t => K.affineComb a.obj (a.obj (Fin.last _))
              (fun i => a.monotone (Fin.le_last i)) t)⟩
      naturality m n g := ConcreteCategory.hom_ext _ _ fun a => by
        apply (TopCat.toSSetObjEquiv _ n).injective
        ext t
        have hs (j) : (stdSimplex.map g.unop.toOrderHom t).1 j =
            ∑ k ∈ Finset.univ.filter (g.unop.toOrderHom · = j), t.1 k := by
          show FunOnFinite.linearMap ℝ ℝ g.unop.toOrderHom t.1 j = _
          rw [FunOnFinite.linearMap_apply_apply]
        have key (F : K.faces → ℝ) :
            ∑ j, (stdSimplex.map g.unop.toOrderHom t).1 j * F (a.obj j) =
            ∑ k, t.1 k * F (a.obj (g.unop.toOrderHom k)) := by
          simp_rw [hs, Finset.sum_mul]
          rw [← Finset.sum_fiberwise Finset.univ g.unop.toOrderHom
            fun k => t.1 k * F (a.obj (g.unop.toOrderHom k))]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => by
            rw [(Finset.mem_filter.1 hk).2]
        refine (Quot.sound (r := K.FaceRel)
          (a := ⟨_, K.affineComb ((nerve K.faces).map g a).obj _
            (fun k => ((nerve K.faces).map g a).monotone (Fin.le_last k)) t⟩)
          (b := ⟨_, K.affineComb a.obj _ (fun i => a.monotone (Fin.le_last i))
            (stdSimplex.map g.unop.toOrderHom t)⟩)
          ⟨a.monotone (Fin.le_last _), fun w => ⟨fun _ => ?_, fun h => ?_⟩⟩)
        · exact key fun σ => if w.1 ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0
        · refine (key fun σ => if w.1 ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0).trans
            (Finset.sum_eq_zero fun k _ => ?_)
          exact mul_eq_zero_of_right _
            (if_neg fun hw => h (((nerve K.faces).map g a).monotone (Fin.le_last k) hw)) }
    (by
      rintro n _ ⟨a, rfl⟩
      have hsupp (t : stdSimplex ℝ (Fin (n.unop.len + 1))) : K.simplexSupport
          ⟨a.obj (Fin.last _), K.affineComb a.obj _ (fun i => a.monotone (Fin.le_last i)) t⟩ =
            a.obj (stdSimplex.lastSupportVertex t) := by
        have hl := (Finset.mem_filter.1 (Finset.max'_mem _ _ :
          stdSimplex.lastSupportVertex t ∈ Finset.univ.filter fun i => t.1 i ≠ 0)).2
        refine Subtype.ext (Finset.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
        · obtain ⟨-, _, hne⟩ := Finset.mem_filter.1 hv
          obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
            (f := fun i => t.1 i * if v ∈ (a.obj i).1 then ((a.obj i).1.card : ℝ)⁻¹ else 0)
            hne
          have hvi : v ∈ (a.obj i).1 := by
            by_contra h
            exact hi (mul_eq_zero_of_right _ (if_neg h))
          exact a.monotone (Finset.le_max' _ i
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, left_ne_zero_of_mul hi⟩)) hvi
        · have hvl : v ∈ (a.obj (Fin.last _)).1 := a.monotone (Fin.le_last _) hv
          refine Finset.mem_filter.2 ⟨hvl, hvl, (Finset.sum_pos'
            (fun i _ => mul_nonneg (t.2.1 i) (by split_ifs <;> positivity))
            ⟨stdSimplex.lastSupportVertex t, Finset.mem_univ _, mul_pos
              (lt_of_le_of_ne (t.2.1 _) (Ne.symm hl)) ?_⟩).ne'⟩
          rw [if_pos hv]
          exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨v, hv⟩))
      exact ⟨a, (TopCat.toSSetObjEquiv _ n).injective
        (ContinuousMap.ext fun t => congrArg toUpperSet (hsupp t).symm)⟩)

end AbstractSimplicialComplex

namespace TopologicalSpace

/-- An object `(i, S)` of Lurie's poset `M`: `i ∈ [2]`, `S ⊆ X` compact if `i = 0` and with
compact complement if `i = 2`.
See more: Lurie, Higher Algebra, Notation 5.5.5.5 and Remark 5.5.5.6.
Catalogue: ht-not-poset-m-interpolating-compact-and-co-compact-subsets. -/
@[ext]
structure VerdierInterpolation (X : Type u) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] where
  /-- The level `i ∈ [2] = {0, 1, 2}`. -/
  level : Fin 3
  /-- The subset `S ⊆ X`. -/
  set : Set X
  /-- `S` is compact at level `0`. -/
  isCompact_of_eq_zero : level = 0 → IsCompact set
  /-- `X - S` is compact at level `2`. -/
  isCompact_compl_of_eq_two : level = 2 → IsCompact setᶜ

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- The order of `M`: `(i, S) ≤ (j, T)` iff `i ≤ j` and `S ⊆ T`, or `i = 0` and `j = 2`.
See more: Lurie, Higher Algebra, Notation 5.5.5.5 and Remark 5.5.5.6.
Catalogue: ht-not-poset-m-interpolating-compact-and-co-compact-subsets. -/
instance [LocallyCompactSpace X] : PartialOrder (VerdierInterpolation X) where
  le a b := (a.level ≤ b.level ∧ a.set ⊆ b.set) ∨ (a.level = 0 ∧ b.level = 2)
  le_refl _ := Or.inl ⟨le_rfl, subset_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hbc with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
    · rw [h3] at h1; exact Or.inr ⟨by revert h1; generalize a.level = i; decide +revert, h4⟩
    · rw [h2] at h3; exact Or.inr ⟨h1, by revert h3; generalize c.level = i; decide +revert⟩
    · rw [h2] at h3; exact absurd h3 (by decide)
  le_antisymm a b hab hba := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hba with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact VerdierInterpolation.ext (le_antisymm h1 h3) (h2.antisymm h4)
    all_goals first
      | (rw [h3, h4] at h1; exact absurd h1 (by decide))
      | (rw [h1, h2] at h3; exact absurd h3 (by decide))
      | (rw [h2] at h3; exact absurd h3 (by decide))

/-- The projection `φ : M → [2]`, `(i, S) ↦ i`; its fibres are `M₀, M₁, M₂`.
See more: Lurie, Higher Algebra, Notation 5.5.5.5 and Remark 5.5.5.6.
Catalogue: ht-not-poset-m-interpolating-compact-and-co-compact-subsets. -/
def VerdierInterpolation.levelHom [LocallyCompactSpace X] : VerdierInterpolation X →o Fin 3 :=
  ⟨level, fun a b h => by
    rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
    exacts [h, by rw [h1, h2]; decide]⟩

variable {C : Type v} [Category.{w} C]

/-- The cocone `F(K') → F(K)` over the compacts `K'` containing a neighbourhood of `K`, for `X`
locally compact Hausdorff, so that the index is nonempty (HTT 7.3.4.1).
See more: Lurie, Higher Topos Theory, 7.3.4.1, pp. 991-992.
Catalogue: ht-def-k-sheaf. -/
def Compacts.nbhdCocone [LocallyCompactSpace X] (F : (Compacts X)ᵒᵖ ⥤ C) (K : Compacts X) :
    Cocone ((Monotone.functor (f := fun K' : {K' : Compacts X // (K : Set X) ⊆ interior K'} =>
      K'.1) (Subtype.mono_coe _)).op ⋙ F) where
  pt := F.obj (op K)
  ι := { app := fun K' => F.map (homOfLE (K'.unop.2.trans interior_subset : K ≤ K'.unop.1)).op
         naturality := fun _ _ _ => by
           exact (F.map_comp _ _).symm.trans (Category.comp_id _).symm }

/-- A `C`-valued K-sheaf: `F(∅)` is final, `F(K ∪ K') → F(K) ×_{F(K ∩ K')} F(K')` is a
pullback, and `colim_{K' ⊇ nbhd K} F(K') → F(K)` is a colimit. `X` is locally compact
Hausdorff (HTT 7.3.4.1) (off this regime the index of the
colimit clause is empty at a compact with no compact neighbourhood).
See more: Lurie, Higher Topos Theory, 7.3.4.1, pp. 991-992.
Catalogue: ht-def-k-sheaf. -/
structure IsKSheaf [LocallyCompactSpace X] (F : (Compacts X)ᵒᵖ ⥤ C) : Prop where
  isTerminal_bot : Nonempty (IsTerminal (F.obj (op ⊥)))
  isPullback (K K' : Compacts X) :
    IsPullback (F.map (homOfLE (le_sup_left : K ≤ K ⊔ K')).op) (F.map (homOfLE le_sup_right).op)
      (F.map (homOfLE (inf_le_left : K ⊓ K' ≤ K)).op) (F.map (homOfLE inf_le_right).op)
  isColimit (K : Compacts X) : Nonempty (IsColimit (Compacts.nbhdCocone F K))

variable (X C) in
/-- `Shv_K(X; C)`, the full subcategory of presheaves on `Compacts X` cut out by `IsKSheaf`,
for `X` locally compact Hausdorff (HTT 7.3.4.1).
See more: HTT 7.3.4.1, pp. 991-992.
Catalogue: ht-def-k-sheaf. -/
abbrev KSheaf [LocallyCompactSpace X] : Type _ :=
  ObjectProperty.FullSubcategory (IsKSheaf (X := X) (C := C))

end TopologicalSpace

namespace TopCat.Presheaf

variable {X : TopCat.{u}} {C : Type v} [Category.{w} C]

/-- The open `U - K` for a compact `K` of the Hausdorff space `X`, locally compact
(HA 5.5.5.9).
See more: Lurie, Higher Algebra, Definition 5.5.5.9.
Catalogue: ht-def-compactly-supported-sections-compactly-supported-cohomology. -/
def diffCompact [T2Space X] [LocallyCompactSpace X] (U : Opens X) (K : Compacts X) : Opens X :=
  ⟨U \ K, U.isOpen.sdiff K.isCompact.isClosed⟩

variable [T2Space X] [LocallyCompactSpace X] [HasZeroMorphisms C] [HasKernels C]

/-- `Γ_K(U; F) = F(U) ×_{F(U - K)} 0`, the kernel of the restriction `F(U) → F(U - K)`, for `X`
locally compact Hausdorff (HA 5.5.5.9).
See more: Lurie, Higher Algebra, Definition 5.5.5.9.
Catalogue: ht-def-compactly-supported-sections-compactly-supported-cohomology. -/
noncomputable abbrev sectionsSupportedIn (F : X.Presheaf C) (U : Opens X) (K : Compacts X) : C :=
  kernel (F.map (homOfLE (show diffCompact U K ≤ U from Set.sdiff_subset)).op)

/-- The diagram `K ↦ Γ_K(U; F)` over the compacts `K ⊆ U`, for `X` locally compact Hausdorff
(HA 5.5.5.9).
See more: Lurie, Higher Algebra, Definition 5.5.5.9.
Catalogue: ht-def-compactly-supported-sections-compactly-supported-cohomology. -/
noncomputable def supportedSectionsDiagram (F : X.Presheaf C) (U : Opens X) :
    {K : Compacts X // (K : Set X) ⊆ U} ⥤ C where
  obj K := sectionsSupportedIn F U K.1
  map {K K'} h := kernel.map _ _ (𝟙 _) (F.map (homOfLE
      (show diffCompact U K'.1 ≤ diffCompact U K.1 from
        Set.sdiff_subset_sdiff_right (leOfHom h))).op)
    (by rw [Category.id_comp, ← F.map_comp]; rfl)
  map_id _ := equalizer.hom_ext (by
    simp only [homOfLE_leOfHom, homOfLE_refl, op_id, CategoryTheory.Functor.map_id, kernel.map_id,
      equalizer_as_kernel, Category.id_comp])
  map_comp _ _ := equalizer.hom_ext (by
    simp only [homOfLE_leOfHom, equalizer_as_kernel, kernel.lift_ι, Category.comp_id,
      Category.assoc])

/-- The inclusion `{K ⊆ U} → {K ⊆ U'}` of posets of compacts, for opens `U ⊆ U'`.
See more: Lurie, Higher Algebra, Definition 5.5.5.9.
Catalogue: ht-def-compactly-supported-sections-compactly-supported-cohomology. -/
def compactsInclusion {U U' : Opens X} (h : U ≤ U') :
    {K : Compacts X // (K : Set X) ⊆ U} ⥤ {K : Compacts X // (K : Set X) ⊆ U'} :=
  Monotone.functor (f := fun K => ⟨K.1, K.2.trans h⟩) fun _ _ hK => hK

/-- `Γ_c(U; F) = colim_{K ⊆ U} Γ_K(X; F)`, compactly supported sections over `U`. The source's
`Γ_K(M; F)` is read here as `Γ_K(X; F)` (cf. HA §5.5.6). `X` is locally compact Hausdorff
(HA 5.5.5.9).
See more: Lurie, Higher Algebra, Definition 5.5.5.9.
Catalogue: ht-def-compactly-supported-sections-compactly-supported-cohomology. -/
noncomputable def compactlySupportedSections [HasColimitsOfSize.{u, u} C] (F : X.Presheaf C)
    (U : Opens X) : C :=
  colimit (compactsInclusion (le_top : U ≤ ⊤) ⋙ supportedSectionsDiagram F ⊤)

/-- The functor `Γ_c(•; F) : U(X) → C`: `U ⊆ U'` enlarges the index poset of the colimit; `X`
locally compact Hausdorff (HA 5.5.5.9).
See more: Lurie, Higher Algebra, Definition 5.5.5.9.
Catalogue: ht-def-compactly-supported-sections-compactly-supported-cohomology. -/
noncomputable def compactlySupportedSectionsFunctor [HasColimitsOfSize.{u, u} C]
    (F : X.Presheaf C) : Opens X ⥤ C where
  obj U := compactlySupportedSections F U
  map {_ U'} h :=
    colimit.pre (compactsInclusion (le_top : U' ≤ ⊤) ⋙ supportedSectionsDiagram F ⊤)
      (compactsInclusion (leOfHom h))
  map_id _ := colimit.hom_ext fun _ => (colimit.ι_pre _ _ _).trans (Category.comp_id _).symm
  map_comp {_ U' U''} f g := colimit.hom_ext fun j => (colimit.ι_pre _ _ j).trans
    ((colimit.ι_pre_assoc
      (compactsInclusion (le_top : U' ≤ ⊤) ⋙ supportedSectionsDiagram F ⊤)
      (compactsInclusion (leOfHom f)) j _).trans (colimit.ι_pre
        (compactsInclusion (le_top : U'' ≤ ⊤) ⋙ supportedSectionsDiagram F ⊤)
        (compactsInclusion (leOfHom g)) _)).symm

end TopCat.Presheaf

namespace TopCat.Presheaf

variable {X : TopCat.{u}}

/-- The characteristic sheaf `χ_W`: `χ_W(W') = *` if `W' ⊆ W` and `∅` otherwise. It is the
sheaf of sets `TopCat.Sheaf.characteristic W` composed with the constant (discrete) simplicial-set
functor.
See more: Lurie, Higher Algebra, §A.2, unnumbered (inside the proof of Proposition A.2.1).
Catalogue: ht-con-characteristic-sheaf-w-of-an-open-subset. -/
def characteristicSheaf (W : Opens X) : X.Presheaf SSet.{u} :=
  (TopCat.Sheaf.characteristic W).obj ⋙ Functor.const SimplexCategoryᵒᵖ

end TopCat.Presheaf

namespace CategoryTheory

variable {C : Type v} [Category.{w} C]

/-- The fibre `X_{X//X}` of `Fun(Δ²/Δ^{0,2}, C) → C` over `X`: retract diagrams `X → X' →
X`.
See more: Barwick, Spectral Mackey functors I, Notation C.2.
Catalogue: ht-con-retract-diagram-fibration-over-an-topos-with-transfer-and-re. -/
abbrev RetractiveObject (X : C) : Type _ := Over (Under.mk (𝟙 X))

/-- `f_! : X_{X//X} → X_{Y//Y}`, `X' ↦ Y ∪_X X'` (cocartesian transport along `f`).
See more: Barwick, Spectral Mackey functors I, Notation C.2.
Catalogue: ht-con-retract-diagram-fibration-over-an-topos-with-transfer-and-re. -/
noncomputable def RetractiveObject.pushforward [HasPushouts C] {X Y : C} (f : X ⟶ Y) :
    RetractiveObject X ⥤ RetractiveObject Y :=
  Over.post (Under.pushout f) ⋙
    Over.map (Under.homMk (pushout.desc f (𝟙 Y) (by
      simp only [Under.mk_right, Under.mk_hom, Category.id_comp, Category.comp_id]))
      (pushout.inr_desc _ _ _))

/-- `f^* : X_{Y//Y} → X_{X//X}`, `Y' ↦ Y' ×_Y X` (cartesian transport along `f`): precompose
the section with `f`, then pull back in `Under X` (computed in `C`) along `f : (X = X) → (X →
Y)`.
See more: Barwick, Spectral Mackey functors I, Notation C.2.
Catalogue: ht-con-retract-diagram-fibration-over-an-topos-with-transfer-and-re. -/
noncomputable def RetractiveObject.pullback [HasPullbacks C] {X Y : C} (f : X ⟶ Y) :
    RetractiveObject Y ⥤ RetractiveObject X :=
  Over.post (Under.map f) ⋙
    Over.pullback (Under.homMk f (by
      simp only [Under.map_obj_right, Under.mk_right, Under.mk_hom, Category.id_comp,
        Under.map_obj_hom, Category.comp_id]) :
      Under.mk (𝟙 X) ⟶ (Under.map f).obj (Under.mk (𝟙 Y)))

/-- The total category `Fun(Δ²/Δ^{0,2}, C)` of retract diagrams `X → X' → X` (composite
`𝟙`): an object of `C` and a retract diagram over it.
See more: Barwick, Spectral Mackey functors I, Notation C.2.
Catalogue: ht-con-retract-diagram-fibration-over-an-topos-with-transfer-and-re. -/
structure RetractDiagram (C : Type v) [Category.{w} C] where
  /-- The object `X`. -/
  base : C
  /-- The retract diagram `X → X' → X`. -/
  diagram : RetractiveObject base

/-- A map of retract diagrams: `X → Y` and `X' → Y'` commuting with inclusions and retractions.
See more: Barwick, Spectral Mackey functors I, Notation C.2.
Catalogue: ht-con-retract-diagram-fibration-over-an-topos-with-transfer-and-re. -/
@[ext]
structure RetractDiagram.Hom (a b : RetractDiagram C) where
  /-- The map `X → Y` of bases. -/
  base : a.base ⟶ b.base
  /-- The map `X' → Y'` of total objects. -/
  total : a.diagram.left.right ⟶ b.diagram.left.right
  comm_incl : a.diagram.left.hom ≫ total = base ≫ b.diagram.left.hom
  comm_retr : total ≫ b.diagram.hom.right = a.diagram.hom.right ≫ base

/-- Retract diagrams and their maps form a category.
See more: Barwick, Spectral Mackey functors I, Notation C.2.
Catalogue: ht-con-retract-diagram-fibration-over-an-topos-with-transfer-and-re. -/
instance : Category (RetractDiagram C) where
  Hom := RetractDiagram.Hom
  id a := ⟨𝟙 _, 𝟙 _, (Category.comp_id _).trans (Category.id_comp _).symm,
    (Category.id_comp _).trans (Category.comp_id _).symm⟩
  comp f g := ⟨f.base ≫ g.base, f.total ≫ g.total, by
      rw [← Category.assoc, f.comm_incl, Category.assoc, g.comm_incl, Category.assoc], by
      rw [Category.assoc, g.comm_retr, ← Category.assoc, f.comm_retr, Category.assoc]⟩
  id_comp _ := RetractDiagram.Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := RetractDiagram.Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := RetractDiagram.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The fibration `p : Fun(Δ²/Δ^{0,2}, C) → C`, `(X → X' → X) ↦ X`.
See more: Barwick, Spectral Mackey functors I, Notation C.2.
Catalogue: ht-con-retract-diagram-fibration-over-an-topos-with-transfer-and-re. -/
def RetractDiagram.proj : RetractDiagram C ⥤ C where
  obj a := a.base
  map f := f.base

/-- The inclusion of the fibre `X_{X//X}` of `p` over `X`: maps of retract diagrams over `𝟙 X`.
See more: Barwick, Spectral Mackey functors I, Notation C.2.
Catalogue: ht-con-retract-diagram-fibration-over-an-topos-with-transfer-and-re. -/
def RetractiveObject.toRetractDiagram (X : C) : RetractiveObject X ⥤ RetractDiagram C where
  obj E := ⟨X, E⟩
  map φ := ⟨𝟙 X, φ.left.right, (Under.w φ.left).trans (Category.id_comp _).symm,
    (congrArg CommaMorphism.right (Over.w φ)).trans (Category.comp_id _).symm⟩
  map_id _ := RetractDiagram.Hom.ext rfl rfl
  map_comp _ _ := RetractDiagram.Hom.ext (Category.comp_id _).symm rfl

namespace Adjunction

variable {𝒳 : Type*} [Category 𝒳] [HasPullbacks C] [HasPullbacks 𝒳]
  {L : 𝒳 ⥤ C} {R : C ⥤ 𝒳}

/-- The push-pull map `π_!(π^*A ×_{π^*B} Z) → A ×_B π_!Z` for `π_! ⊣ π^*`, `α : A →
B`, `β : Z → π^*B`.
See more: Lurie, Higher Algebra, §A.1, unnumbered (prose preceding Proposition A.1.9).
Catalogue: ht-con-push-pull-morphism-for-an-topos-of-constant-shape. -/
noncomputable def pushPull (adj : L ⊣ R) {A B : C} (α : A ⟶ B) {Z : 𝒳}
    (β : Z ⟶ R.obj B) :
    L.obj (pullback (R.map α) β) ⟶ pullback α (L.map β ≫ adj.counit.app B) :=
  pullback.lift (L.map (pullback.fst _ _) ≫ adj.counit.app A) (L.map (pullback.snd _ _)) (by
    rw [Category.assoc, ← adj.counit_naturality, ← L.map_comp_assoc, pullback.condition,
      L.map_comp_assoc])

end Adjunction

end CategoryTheory
