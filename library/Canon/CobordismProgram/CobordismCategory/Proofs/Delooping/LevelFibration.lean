import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.NullLevels
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Shift
import Canon.Lemmas.HigherCat.KanFibration
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Cutting at the first level is a Kan fibration

In each degree the families bounded below with chains of empty levels are pairs of a family below
the first level and one above it.  So cutting there is a Kan fibration whose fibres are the
spaces of families below the first levels, and an operator acts on fibres by adding a slab
member, which is a weak equivalence.

## Main results

* `CobordismProgram.Delooping.fibration_lowerToUpper`
* `CobordismProgram.Delooping.isPullback_levelFibre`: the fibres.
* `CobordismProgram.Delooping.isWeakEquivalence_fibre_transition`
-/

open CategoryTheory Limits Simplicial Opposite Set Filter HomotopicalAlgebra
open CobordismProgram.Submanifolds
open Canon (TopologicalSimplex)
open scoped Topology SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {i : Fin N} {d : ℕ}
  {P : Type} [TopologicalSpace P] {v w : P → Member D} {a : ℝ}

/-- The parts below an empty level of a family bounded below form a family below it. -/
theorem isMember_below_cutBelow (hv : (lowerClass D i d).IsMember v)
    (ha : ∀ s, EmptyAt (height i) a (v s)) :
    (belowClass D i d a).IsMember fun s => cutBelow (height i) a (v s) := by
  have hsub : ∀ s, carrier (cutBelow (height i) a (v s)) ⊆ carrier (v s) := fun s =>
    carrier_cutBelow.trans_subset inter_subset_left
  have he : ∀ μ : Member D, cutAbove (-height i) (-a) μ = cutBelow (height i) a μ := fun μ => by
    simp [cutAbove, cutBelow]
  refine ⟨⟨?_, isConfined_of_bounded (hv.1.2.of_carrier_subset hsub) (fun s₀ R => ?_)
    fun _ _ => ⟨a, Eventually.of_forall fun _ _ he _ => (carrier_cutBelow.le he).2.le⟩⟩,
    fun s e he => (carrier_cutBelow.le he).2⟩
  · simp only [← he]
    exact hv.1.1.cutAbove fun s e he' h => ha s e he' (neg_injective h)
  · obtain ⟨c, hc⟩ := hv.2 s₀ R
    exact ⟨c, hc.mono fun s hs e he => hs e (hsub s he)⟩

/-- Unions of families below a level and families above it are families with levels bounded
below. -/
theorem isMember_levels_join {p : ℕ} {c : Fin (p + 1) →o ℝ}
    (hv : (belowClass D i d (c 0)).IsMember v)
    (hw : (upperClass (nullClass D i d) (height i) c).IsMember w) :
    (levelClass (lowerClass D i d) (EmptyAt (height i)) c).IsMember
      fun s => joinMember (v s) (w s) := by
  refine ⟨⟨isMember_joinMember ⟨hv.1.1, hv.1.2.mono (Nat.le_succ _)⟩ hw.1.1 fun s =>
    Set.disjoint_left.2 fun e h h' => ((hv.2 s e h).trans ((hw.2 s).1 e h')).false,
      fun s₀ R => ?_⟩, fun s k e he hek => ?_⟩
  · obtain ⟨b, hb⟩ := hv.1.2.isBoundedBelow s₀ R
    refine ⟨min b (c 0), hb.mono fun s hs e he hR => ?_⟩
    rw [carrier_joinMember] at he
    rcases he with he | he
    exacts [(min_le_left _ _).trans (hs e he hR), (min_le_right _ _).trans ((hw.2 s).1 e he).le]
  · rw [carrier_joinMember] at he
    rcases he with he | he
    exacts [(((hv.2 s e he).trans_le (c.monotone (Fin.zero_le k))).trans_eq hek.symm).false,
      (hw.2 s).2 k e he hek]

/-- Cutting the union gives back the upper member. -/
theorem cutAbove_joinMember {μ ν : Member D} (hμ : ∀ e ∈ carrier μ, e i < a)
    (hν : EmptyUpTo (height i) a ν) : cutAbove (height i) a (joinMember μ ν) = ν := by
  funext e
  by_cases he : a < e i
  · refine (restrict_of_mem _ (show e ∈ {e | a < height i e} from he)).trans ?_
    exact joinMember_of_notMem_left fun h => ((hμ e h).trans he).false
  · refine (restrict_of_notMem _ (show e ∉ {e | a < height i e} from he)).trans ?_
    exact (eq_none_of_notMem fun h => he (hν e h)).symm

variable (D i d)

/-- Cutting at the first level is a Kan fibration in each degree. -/
theorem fibration_lowerToUpper (p : SimplexCategoryᵒᵖ) :
    Fibration ((lowerToUpper D i d).app p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  let c : Fin (p.unop.len + 1) →o ℝ := (SSet.yonedaEquiv v).1
  have hv : ∀ L y, (v.app L y).1 = c := fun L y => by
    obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
    exact congrArg Sigma.fst (((congrArg (v.app L) (SSet.stdSimplex.objEquiv.injective
      (Category.comp_id g).symm)).trans (NatTrans.naturality_apply v g.op _)))
  have hsq : ∀ L (x : (SSet.horn (n + 1) k).toSSet.obj L),
      ((lowerToUpper D i d).app p).app L (u.app L x) = v.app L x.1 :=
    fun L x => ConcreteCategory.congr_hom (NatTrans.congr_app sq.w L) x
  have hu : ∀ L (x : (SSet.horn (n + 1) k).toSSet.obj L), (u.app L x).1 = c := fun L x =>
    ((congrArg Sigma.fst (hsq L x)).trans (hv L x.1) : _)
  let K : (SSet.horn (n + 1) k).toSSet ⟶ (belowClass D i d (c 0)).space :=
    { app := fun L => ↾fun x => ⟨fun s => cutBelow (height i) (c 0) ((u.app L x).2.1 s),
        isMember_below_cutBelow (u.app L x).2.2.1 fun s => hu L x ▸ (u.app L x).2.2.2 s 0⟩
      naturality := fun L L' α => by
        ext x
        refine Subtype.ext (funext fun s => ?_)
        show cutBelow _ _ ((u.app L' ((SSet.horn (n + 1) k).toSSet.map α x)).2.1 s) = _
        rw [NatTrans.naturality_apply u α x]
        rfl }
  have := (belowClass D i d (c 0)).kanComplex_space
  obtain ⟨K', hK'⟩ := SSet.KanComplex.hornFilling K
  have hw : ∀ L y, (upperClass (nullClass D i d) (height i) c).IsMember (v.app L y).2.1 :=
    fun L y => hv L y ▸ (v.app L y).2.2
  let l : (Δ[n + 1] : SSet.{0}) ⟶ (levels (lowerClass D i d) (EmptyAt (height i))).obj p :=
    { app := fun L => ↾fun y =>
        ⟨c, fun s => joinMember ((K'.app L y).1 s) ((v.app L y).2.1 s),
          isMember_levels_join (K'.app L y).2 (hw L y)⟩
      naturality := fun L L' α => by
        ext y
        refine sigmaSpace_ext rfl (funext fun s => ?_)
        exact congrArg₂ joinMember
          (congrFun (congrArg Subtype.val (NatTrans.naturality_apply K' α y)) s)
          (congrFun (congrArg (fun z : Σ _, _ => z.2.1) (NatTrans.naturality_apply v α y)) s) }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext L x
    refine sigmaSpace_ext (hu L x).symm (funext fun s => ?_)
    have hK : (K'.app L x.1).1 s = cutBelow (height i) (c 0) ((u.app L x).2.1 s) :=
      (congrFun (congrArg Subtype.val (ConcreteCategory.congr_hom
        (NatTrans.congr_app hK' L) x)) s).symm
    have hup : cutAbove (height i) ((u.app L x).1 0) ((u.app L x).2.1 s) = (v.app L x.1).2.1 s :=
      congrFun (congrArg (fun z : Σ _, _ => z.2.1) (hsq L x)) s
    show joinMember ((K'.app L x.1).1 s) ((v.app L x.1).2.1 s) = _
    rw [hK, ← hup, congrArg (fun q : Fin (p.unop.len + 1) →o ℝ => q 0) (hu L x)]
    exact joinMember_cut (hu L x ▸ (u.app L x).2.2.2 s 0)
  · ext L y
    refine sigmaSpace_ext (hv L y).symm (funext fun s => ?_)
    exact cutAbove_joinMember ((K'.app L y).2.2 s) ((hw L y).2 s).1

variable {D i d} {p : SimplexCategoryᵒᵖ}
  (b : Δ[0] ⟶ (upperLevels (isCuttable_nullClass D i d)).obj p)

/-- The levels of a vertex of the families above a level. -/
def vertexLevels : Fin (p.unop.len + 1) →o ℝ := (SSet.yonedaEquiv b).1

/-- The member of a vertex of the families above a level. -/
def vertexMember : Member D := (SSet.yonedaEquiv b).2.1 (stdSimplex.vertex 0)

/-- A simplex of a vertex has the levels and the member of the vertex. -/
theorem vertex_app (L : SimplexCategoryᵒᵖ) (y : (Δ[0] : SSet.{0}).obj L) :
    (b.app L y).1 = vertexLevels b ∧ ∀ s, (b.app L y).2.1 s = vertexMember b := by
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
  have e : b.app L (SSet.stdSimplex.objEquiv.symm g) =
      ((upperLevels (isCuttable_nullClass D i d)).obj p).map g.op (SSet.yonedaEquiv b) :=
    (congrArg (b.app L) (SSet.stdSimplex.objEquiv.injective (Category.comp_id g).symm)).trans
      (NatTrans.naturality_apply b g.op _)
  refine ⟨congrArg Sigma.fst e, fun s => ?_⟩
  refine (congrFun (congrArg (fun z : Σ _, _ => z.2.1) e) s).trans ?_
  have : Subsingleton (TopologicalSimplex 0) := inferInstanceAs (Subsingleton
      (stdSimplex ℝ (Fin 1)))
  exact congrArg (SSet.yonedaEquiv b).2.1 (Subsingleton.elim (α := TopologicalSimplex 0) _ _)

/-- The member of a vertex is in the upper class at its levels. -/
theorem isMember_vertexMember :
    (upperClass (nullClass D i d) (height i) (vertexLevels b)).IsMember
      fun _ : Unit => vertexMember b :=
  FamilyClass.comp _ (SSet.yonedaEquiv b).2.2
    (ContinuousMap.const Unit (stdSimplex.vertex 0 : TopologicalSimplex 0))

/-- The fibre over a vertex: the families below its first level. -/
def levelFibre : (belowClass D i d (vertexLevels b 0)).space ⟶
    (levels (lowerClass D i d) (EmptyAt (height i))).obj p where
  app _ := ↾fun v => ⟨vertexLevels b, fun s => joinMember (v.1 s) (vertexMember b),
    isMember_levels_join v.2
      (FamilyClass.comp _ (isMember_vertexMember b) (ContinuousMap.const _ ()))⟩
  naturality _ _ _ := rfl

/-- The fibre over a vertex is a pullback. -/
theorem isPullback_levelFibre :
    IsPullback (levelFibre b) (SSet.stdSimplex.isTerminalObj₀.from _)
      ((lowerToUpper D i d).app p) b := by
  have hup := ((isMember_vertexMember b).2 ()).1
  refine IsPullback.of_forall_isPullback_app fun L => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y h => ?_, fun z y h => ?_⟩
  · ext x
    refine sigmaSpace_ext (vertex_app b L _).1.symm (funext fun s => ?_)
    exact (cutAbove_joinMember (x.2.2 s) hup).trans ((vertex_app b L _).2 s).symm
  · refine Subtype.ext (funext fun s => ?_)
    have hxy := congrArg (cutBelow (height i) (vertexLevels b 0))
      (congrFun (congrArg (fun z : Σ _, _ => z.2.1) h.1) s)
    have hcut : ∀ (μ : Member D), (∀ e ∈ carrier μ, e i < vertexLevels b 0) →
        cutBelow (height i) (vertexLevels b 0) (joinMember μ (vertexMember b)) = μ := fun μ hμ => by
      funext e
      by_cases he : e i < vertexLevels b 0
      · refine (restrict_of_mem _ (show e ∈ {e | height i e < _} from he)).trans ?_
        exact joinMember_of_notMem_right fun h' => ((hup e h').trans he).false
      · refine (restrict_of_notMem _ (show e ∉ {e | height i e < _} from he)).trans ?_
        exact (eq_none_of_notMem fun h' => he (hμ e h')).symm
    exact (hcut _ (x.2.2 s)).symm.trans (hxy.trans (hcut _ (y.2.2 s)))
  · have h₁ : z.1 = vertexLevels b := (congrArg Sigma.fst h).trans (vertex_app b L y).1
    have hz : ∀ s, EmptyAt (height i) (vertexLevels b 0) (z.2.1 s) := fun s => h₁ ▸ z.2.2.2 s 0
    refine ⟨⟨fun s => cutBelow (height i) (vertexLevels b 0) (z.2.1 s),
      isMember_below_cutBelow z.2.2.1 hz⟩, sigmaSpace_ext h₁.symm (funext fun s => ?_),
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
    have h₂ : cutAbove (height i) (z.1 0) (z.2.1 s) = vertexMember b :=
      (congrFun (congrArg (fun z : Σ _, _ => z.2.1) h) s).trans ((vertex_app b L y).2 s)
    show joinMember _ (vertexMember b) = _
    rw [← h₂, congrArg (fun q : Fin (p.unop.len + 1) →o ℝ => q 0) h₁]
    exact joinMember_cut (hz s)

variable (D i d) in
/-- Operators act on the fibres by weak equivalences. -/
theorem isWeakEquivalence_fibre_transition (hi : 0 < (i : ℕ)) {p' : SimplexCategoryᵒᵖ}
    (θ : p ⟶ p') :
    Canon.IsWeakEquivalence (pullback.map ((lowerToUpper D i d).app p) b
      ((lowerToUpper D i d).app p') (b ≫ (upperLevels (isCuttable_nullClass D i d)).map θ)
      ((levels (lowerClass D i d) (EmptyAt (height i))).map θ) (𝟙 _)
      ((upperLevels (isCuttable_nullClass D i d)).map θ)
      ((lowerToUpper D i d).naturality θ).symm (Category.id_comp _).symm) := by
  set b' := b ≫ (upperLevels (isCuttable_nullClass D i d)).map θ with hb'
  have hlev : vertexLevels b' 0 = vertexLevels b (θ.unop.toOrderHom 0) := rfl
  have hmem : vertexMember b' = cutAbove (height i) (vertexLevels b' 0) (vertexMember b) := rfl
  have hab : vertexLevels b 0 ≤ vertexLevels b' 0 :=
    hlev ▸ (vertexLevels b).monotone (Fin.zero_le _)
  have hb := isMember_vertexMember b
  have hempty : EmptyAt (height i) (vertexLevels b' 0) (vertexMember b) :=
    hlev ▸ (hb.2 ()).2 _
  have hW : (slotClass D i d (vertexLevels b 0) (vertexLevels b' 0)).IsMember fun _ : Unit =>
      cutBelow (height i) (vertexLevels b' 0) (vertexMember b) := by
    have h := isMember_below_cutBelow (a := vertexLevels b' 0)
      (v := fun _ : Unit => vertexMember b)
      ⟨hb.1.1, fun _ _ => ⟨vertexLevels b 0,
        Eventually.of_forall fun _ e he _ => ((hb.2 ()).1 e he).le⟩⟩ fun _ => hempty
    exact ⟨h.1, fun s e he => ⟨(hb.2 ()).1 e (carrier_cutBelow.le he).1, h.2 s e he⟩⟩
  let e := (isPullback_levelFibre b).isoPullback
  let e' := (isPullback_levelFibre b').isoPullback
  refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso e.hom)).1 ?_
  have hsq : shiftHom hab hW ≫ levelFibre b' =
      levelFibre b ≫ (levels (lowerClass D i d) (EmptyAt (height i))).map θ := by
    ext L v
    refine sigmaSpace_ext rfl (funext fun s => ?_)
    show joinMember (joinMember (v.1 s) _) (vertexMember b') = joinMember (v.1 s) (vertexMember b)
    rw [joinMember_assoc, hmem, joinMember_cut hempty]
  convert (isWeakEquivalence_shiftHom hab hW hi).comp (Canon.IsWeakEquivalence.of_isIso e'.hom)
    using 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.map, pullback.lift_fst, e,
      IsPullback.isoPullback_hom_fst_assoc]
    refine hsq.symm.trans ?_
    congr 1
    exact (IsPullback.isoPullback_hom_fst _).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end CobordismProgram.Delooping
