import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Transfer
import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.TimedExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge

/-!
# Sections on the collage are determined by partial grids

Read backwards, the collage of partial grids and little discs lies over the nerve of finite
pointed sets, with arrows from discs into partial grids. Two sections over it which agree on
partial grids and invert inert arrows into partial grids are equivalent.

## Main results

* `Canon.PartialGrid.isEquivalentTo_of_eq_on_grids`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.PartialGrid

open RelativeExtension RelativeJoin

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

variable (n) in
/-- The collage read backwards. -/
noncomputable abbrev revCollage : SSet.{0} := (collage n : SSet.{0}).op

variable (n) in
/-- The pointed sets under the collage read backwards. -/
noncomputable def revCollageBase : revCollage n ⟶ nerve SegalGamma where
  app m := ↾fun x ↦ reverseChain
    ((collageBase n).app m (SSet.opObjEquiv (X := (collage n : SSet.{0})) x) :
      ComposableArrows SegalGammaᵒᵖ m.unop.len)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    let y := SSet.opObjEquiv (X := (collage n : SSet.{0})) x
    have hg : SimplexCategory.rev.map (SimplexCategory.rev.map g.unop) = g.unop :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
        (Fin.rev_rev _).trans (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
    have h := NatTrans.naturality_apply (collageBase n) (SimplexCategory.rev.map g.unop).op y
    have h' := reverseChain_map (SimplexCategory.rev.map g.unop).op ((collageBase n).app m y)
    rw [Quiver.Hom.unop_op, hg] at h'
    refine Eq.trans ?_ h'
    show reverseChain ((collageBase n).app m'
      (SSet.opObjEquiv ((collage n : SSet.{0}).op.map g x))) = _
    rw [SSet.op_map, Equiv.apply_symm_apply]
    exact congrArg reverseChain h

/-- A vertex of the collage read backwards which is a partial grid. -/
def IsRevGrid (v : (revCollage n) _⦋0⦌) : Prop :=
  IsGrid (SSet.opObjEquiv (X := (collage n : SSet.{0})) v)

/-- Partial grids in the collage read backwards. -/
noncomputable def revGrid {m : SimplexCategoryᵒᵖ} (c : (nerve (PartialGrid n)).obj m) :
    (revCollage n).obj m :=
  SSet.opObjEquiv.symm
    ((gridsIncl n).app m (opChain (c : ComposableArrows (PartialGrid n) m.unop.len)))

/-- The map out of the collage of a section over it read backwards. -/
noncomputable def collageMap (s : NerveSection (revCollageBase n) S.diagram) :
    upCollage.{u} n ⟶ valueSpace S where
  app m := ↾fun y ↦ SSet.opObjEquiv.symm
    ((RelativeNerve.sectionEquiv s).1.app m ⟨SSet.opObjEquiv.symm y.down⟩)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun y ↦ by
    have h := NatTrans.naturality_apply (RelativeNerve.sectionEquiv s).1
      (SimplexCategory.rev.map g.unop).op
      (⟨SSet.opObjEquiv.symm y.down⟩ :
        (SSet.uliftFunctor.{u, 0}.obj (revCollage n)).obj m)
    show SSet.opObjEquiv.symm ((RelativeNerve.sectionEquiv s).1.app m'
        ⟨SSet.opObjEquiv.symm ((collage n : SSet.{0}).map g y.down)⟩) =
      (relativeNerve S.diagram).op.map g (SSet.opObjEquiv.symm _)
    rw [SSet.op_map, Equiv.apply_symm_apply]
    refine congrArg SSet.opObjEquiv.symm (Eq.trans ?_ h)
    refine congrArg (fun w ↦ (RelativeNerve.sectionEquiv s).1.app m' w) (congrArg ULift.up ?_)
    show _ = (collage n : SSet.{0}).op.map _ (SSet.opObjEquiv.symm y.down)
    rw [SSet.op_map, Equiv.apply_symm_apply, Quiver.Hom.unop_op]
    have hg : SimplexCategory.rev.map (SimplexCategory.rev.map g.unop) = g.unop :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
        (Fin.rev_rev _).trans (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
    rw [hg]
    rfl

theorem collageMap_base (s : NerveSection (revCollageBase n) S.diagram) :
    collageMap s ≫ RelativeNerve.reversedBase S.diagram =
      SSet.uliftFunctor.{u, 0}.map (collageBase n) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y⟩ ↦ ULift.ext _ _ ?_
  have h := (RelativeNerve.sectionEquiv s).2 m ⟨SSet.opObjEquiv.symm y⟩
  show opChain (SSet.opObjEquiv (X := relativeNerve S.diagram)
    (SSet.opObjEquiv.symm _)).base = _
  rw [Equiv.apply_symm_apply]
  refine (congrArg opChain h).trans ?_
  exact opChain_reverseChain _

/-- A section inverting inert arrows into partial grids gives coCartesian edges at inert arrows
out of partial grids. -/
theorem isCocartesianEdge_collageMap (s : NerveSection (revCollageBase n) S.diagram)
    (hs : ∀ e : (revCollage n) _⦋1⦌,
      IsRevGrid ((revCollage n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) →
      SegalGamma.IsInert (NerveSection.chain (revCollageBase n) e).hom →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app e)))
    (y : (upCollage.{u} n) _⦋1⦌)
    (h₀ : IsUpGrid.{u} n ((upCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op y))
    (hinert : SegalGamma.IsInert
      ((collageBase n).app _ y.down : ComposableArrows SegalGammaᵒᵖ 1).hom.unop) :
    RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv ((collageMap s).app (op ⦋1⦌) y)) := by
  let e : (revCollage n) _⦋1⦌ := SSet.opObjEquiv.symm y.down
  have hsq : SSet.opObjEquiv ((collageMap s).app (op ⦋1⦌) y) =
      (RelativeNerve.sectionEquiv s).1.app (op ⦋1⦌) ⟨e⟩ := Equiv.apply_symm_apply _ _
  rw [hsq]
  refine (RelativeNerve.isCocartesianEdge_iff_lastValue _
    (Functor.congr_obj ((RelativeNerve.sectionEquiv s).2 (op ⦋1⦌) ⟨e⟩) _)).2 ?_
  rw [RelativeNerve.lastValue_sectionEquiv s e]
  refine hs e ?_ hinert
  show IsGrid (SSet.opObjEquiv ((collage n : SSet.{0}).op.map _ (SSet.opObjEquiv.symm y.down)))
  rw [SSet.op_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h₀

/-- The time of a simplex of the interval, read backwards, in a larger universe. -/
def revTime {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj m) : (Δ[1] : SSet.{u}).obj m :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.rev.map (SSet.stdSimplex.objEquiv t))

theorem revTime_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (t : (Δ[1] : SSet.{0}).obj m) :
    revTime.{u} ((Δ[1] : SSet.{0}).map g t) =
      (Δ[1] : SSet.{u}).map (SimplexCategory.rev.map g.unop).op (revTime t) :=
  SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.rev.map_comp g.unop (SSet.stdSimplex.objEquiv t))

/-- A map out of the collage times the interval, read backwards. -/
noncomputable def timedRev (H : timedCollage.{u} n ⟶ valueSpace S) :
    SSet.uliftFunctor.{u, 0}.obj (revCollage n ⊗ (Δ[1] : SSet.{0})) ⟶ relativeNerve S.diagram where
  app m := ↾fun z ↦ SSet.opObjEquiv (X := relativeNerve S.diagram)
    (H.app m (⟨SSet.opObjEquiv (X := (collage n : SSet.{0})) z.down.1⟩, revTime z.down.2))
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    let w : (timedCollage.{u} n).obj m :=
      (⟨SSet.opObjEquiv (X := (collage n : SSet.{0})) z.down.1⟩, revTime z.down.2)
    have h := NatTrans.naturality_apply H (SimplexCategory.rev.map g.unop).op w
    have hg : SimplexCategory.rev.map (SimplexCategory.rev.map g.unop) = g.unop :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
        (Fin.rev_rev _).trans (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
    show SSet.opObjEquiv (H.app m'
        (⟨SSet.opObjEquiv ((collage n : SSet.{0}).op.map g z.down.1)⟩,
          revTime ((Δ[1] : SSet.{0}).map g z.down.2))) =
      (relativeNerve S.diagram).map g (SSet.opObjEquiv (H.app m w))
    rw [SSet.op_map, Equiv.apply_symm_apply, revTime_map]
    refine (congrArg SSet.opObjEquiv h).trans ?_
    rw [SSet.op_map, Equiv.apply_symm_apply, Quiver.Hom.unop_op, hg]
    rfl

theorem timedRev_base {H : timedCollage.{u} n ⟶ valueSpace S}
    (hH : H ≫ RelativeNerve.reversedBase S.diagram =
      fst _ _ ≫ SSet.uliftFunctor.{u, 0}.map (collageBase n))
    (m : SimplexCategoryᵒᵖ)
    (z : (SSet.uliftFunctor.{u, 0}.obj (revCollage n ⊗ (Δ[1] : SSet.{0}))).obj m) :
    ((timedRev H).app m z).base =
      NerveSection.chain (fst (revCollage n) (Δ[1] : SSet.{0}) ≫ revCollageBase n) z.down := by
  have h := congrArg (fun v : (SSet.uliftFunctor.{u, 0}.obj (nerve SegalGammaᵒᵖ)).obj m ↦
    reverseChain (v.down : ComposableArrows SegalGammaᵒᵖ m.unop.len))
    (ConcreteCategory.congr_hom (NatTrans.congr_app hH m)
      ((⟨SSet.opObjEquiv (X := (collage n : SSet.{0})) z.down.1⟩, revTime z.down.2) :
        (timedCollage.{u} n).obj m))
  exact (reverseChain_opChain _).symm.trans h

/-- The homotopy of sections of a map out of the collage times the interval. -/
noncomputable def timedSection {H : timedCollage.{u} n ⟶ valueSpace S}
    (hH : H ≫ RelativeNerve.reversedBase S.diagram =
      fst _ _ ≫ SSet.uliftFunctor.{u, 0}.map (collageBase n)) :
    NerveSection (fst (revCollage n) (Δ[1] : SSet.{0}) ≫ revCollageBase n) S.diagram :=
  RelativeNerve.sectionEquiv.symm ⟨timedRev H, timedRev_base hH⟩

/-- Where the map out of the product takes the values of a section, so does the homotopy. -/
theorem timedSection_app {H : timedCollage.{u} n ⟶ valueSpace S}
    (hH : H ≫ RelativeNerve.reversedBase S.diagram =
      fst _ _ ≫ SSet.uliftFunctor.{u, 0}.map (collageBase n))
    (s : NerveSection (revCollageBase n) S.diagram) {m : SimplexCategoryᵒᵖ}
    (x : (revCollage n).obj m) (t : (Δ[1] : SSet.{0}).obj m)
    (h : H.app m (⟨SSet.opObjEquiv (X := (collage n : SSet.{0})) x⟩, revTime t) =
      (collageMap s).app m ⟨SSet.opObjEquiv (X := (collage n : SSet.{0})) x⟩) :
    (timedSection hH).app (m := m) (x, t) = s.app x := by
  show RelativeNerve.lastValue ((timedRev H).app m ⟨(x, t)⟩) _ = _
  refine (RelativeNerve.lastValue_congr (?_ : _ = (RelativeNerve.sectionEquiv s).1.app m ⟨x⟩) _
    (Functor.congr_obj ((RelativeNerve.sectionEquiv s).2 m ⟨x⟩) _)).trans
      (RelativeNerve.lastValue_sectionEquiv s x _)
  refine (congrArg SSet.opObjEquiv h).trans ?_
  show SSet.opObjEquiv (SSet.opObjEquiv.symm ((RelativeNerve.sectionEquiv s).1.app m
    ⟨SSet.opObjEquiv.symm (SSet.opObjEquiv x)⟩)) = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Every finite pointed set is the set of occupied cells of a partial grid. -/
theorem exists_size_eq (hn : 1 ≤ n) (m : SegalGamma) : ∃ X : PartialGrid n, X.size = m := by
  let K : ℝ := 2 * (n : ℝ) * ((m.card : ℝ) + 1) + 1
  have hK : 0 < K := by positivity
  refine ⟨{ index := fun _ ↦ ⦋m.card⦌
            coord := fun _ e ↦ (e : ℕ) * (2 * K⁻¹)
            radius := K⁻¹
            radius_pos := inv_pos.2 hK
            spaced := fun i e e' h ↦ ?_
            size := m
            cell := fun s ↦ finPiFinEquiv fun _ ↦ s
            cell_injective := fun s s' h ↦
              congrFun (finPiFinEquiv.injective h) ⟨0, hn⟩
            inside := fun s ↦ ?_ }, rfl⟩
  · have : ((e : ℕ) : ℝ) + 1 ≤ ((e' : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
    nlinarith [inv_pos.2 hK]
  · have hs : ((s : ℕ) : ℝ) ≤ m.card := by exact_mod_cast s.isLt.le
    have hnorm : ‖(WithLp.toLp 2 fun i : Fin n ↦
        ((finPiFinEquiv.symm (finPiFinEquiv fun _ : Fin n ↦ s) i : ℕ) : ℝ) * (2 * K⁻¹) :
          EuclideanSpace ℝ (Fin n))‖ ≤ (n : ℝ) * ((m.card : ℝ) * (2 * K⁻¹)) := by
      simp only [Equiv.symm_apply_apply]
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h₁ : ((s : ℕ) : ℝ) * (2 * K⁻¹) ≤ (m.card : ℝ) * (2 * K⁻¹) := by gcongr
      have h₂ : 0 ≤ ((s : ℕ) : ℝ) * (2 * K⁻¹) := by positivity
      have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ h₁ 2)
        (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have h₄ := mul_nonneg (mul_nonneg (sub_nonneg.2 hn') (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
        (sq_nonneg ((m.card : ℝ) * (2 * K⁻¹)))
      nlinarith
    refine (add_le_add_left hnorm _).trans ?_
    have : K * K⁻¹ = 1 := mul_inv_cancel₀ hK.ne'
    simp only [K] at this ⊢
    nlinarith [inv_pos.2 hK, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Vertices of discs over the same pointed set are equal. -/
theorem eq_of_not_isGrid {v w : (collage n : SSet.{0}) _⦋0⦌} (hv : ¬ IsGrid v) (hw : ¬ IsGrid w)
    (h : ((collageBase n).app (op ⦋0⦌) v : ComposableArrows SegalGammaᵒᵖ 0).right =
      ((collageBase n).app (op ⦋0⦌) w : ComposableArrows SegalGammaᵒᵖ 0).right) : v = w :=
  congrArg ULift.down ((eq_discsPoint.{0} ⟨v⟩ hv).trans
    ((congrArg (fun q : SegalGammaᵒᵖ ↦ discsPoint.{0} n q.unop) h).trans
      (eq_discsPoint.{0} ⟨w⟩ hw).symm))

/-- An edge of two levels of one partial grid. -/
noncomputable def levelsEdge (X : PartialGrid n) : (collage n : SSet.{0}) _⦋1⦌ :=
  (levelsIncl n).app (op ⦋1⦌) (ComposableArrows.mk₁ (X₀ := (op X, (0 : Fin 2)))
    (X₁ := (op X, (1 : Fin 2))) (𝟙 (op X), homOfLE (Fin.zero_le _)))

theorem collageBase_levelsEdge (X : PartialGrid n) :
    (collageBase n).app (op ⦋1⦌) (levelsEdge X) =
      (ComposableArrows.mk₁ (X₀ := (op X, (0 : Fin 2))) (X₁ := (op X, (1 : Fin 2)))
        (𝟙 (op X), homOfLE (Fin.zero_le _)) ⋙ CategoryTheory.Prod.fst _ _ ⋙ (occupied n).op :
        ComposableArrows SegalGammaᵒᵖ 1) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (levelsIncl_collageBase n) (op ⦋1⦌)) _

theorem not_isGrid_levelsEdge (X : PartialGrid n) :
    ¬ IsGrid ((collage n : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (levelsEdge X)) :=
  fun h ↦ h rfl

theorem collageBase_levelsEdge_one (X : PartialGrid n) :
    ((collageBase n).app (op ⦋0⦌)
      ((collage n : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (levelsEdge X)) :
        ComposableArrows SegalGammaᵒᵖ 0).right = op X.size := by
  rw [NatTrans.naturality_apply (collageBase n) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op,
    collageBase_levelsEdge]
  rfl

/-- From every vertex of discs an arrow over an identity leads into a partial grid. -/
theorem exists_edge_to_grid (hn : 1 ≤ n) (v : (revCollage n) _⦋0⦌) (hv : ¬ IsRevGrid v) :
    ∃ e : (revCollage n) _⦋1⦌,
      (revCollage n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = v ∧
      IsRevGrid ((revCollage n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) ∧
      IsIso (NerveSection.chain (revCollageBase n) e).hom := by
  obtain ⟨X, hX⟩ := exists_size_eq hn
    ((collageBase n).app (op ⦋0⦌) (SSet.opObjEquiv (X := (collage n : SSet.{0})) v) :
      ComposableArrows SegalGammaᵒᵖ 0).right.unop
  refine ⟨SSet.opObjEquiv.symm (levelsEdge X), ?_, ?_, ?_⟩
  · refine SSet.opObjEquiv.injective ?_
    have e : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
    rw [SSet.op_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Quiver.Hom.unop_op, e]
    refine eq_of_not_isGrid (not_isGrid_levelsEdge X) hv ?_
    rw [collageBase_levelsEdge_one, hX]
  · show IsGrid (SSet.opObjEquiv ((collage n : SSet.{0}).op.map _
      (SSet.opObjEquiv.symm (levelsEdge X))))
    rw [SSet.op_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact fun h ↦ nomatch (show WithTerminal.of (op X) = WithTerminal.star from h)
  · show IsIso (ComposableArrows.hom (n := 1) (reverseChain ((collageBase n).app _
      (SSet.opObjEquiv (SSet.opObjEquiv.symm (levelsEdge X))))))
    rw [Equiv.apply_symm_apply, collageBase_levelsEdge]
    show IsIso ((occupied n).map (𝟙 X))
    infer_instance

/-- An isomorphism of pointed sets is inert. -/
theorem isInert_of_isIso_gamma {A B : SegalGamma} (f : A ⟶ B) [IsIso f] :
    SegalGamma.IsInert f := fun j ↦ by
  have h₁ : ((inv f).toFun j).bind f.toFun = some j :=
    congrArg (fun k : B ⟶ B ↦ k.toFun j) (IsIso.inv_hom_id f)
  obtain ⟨i, hi, hij⟩ := Option.bind_eq_some_iff.1 h₁
  refine ⟨i, hij, fun i' hi' ↦ ?_⟩
  have h₂ : (f.toFun i').bind (inv f).toFun = some i' :=
    congrArg (fun k : A ⟶ A ↦ k.toFun i') (IsIso.hom_inv_id f)
  rw [hi', Option.bind_some, hi] at h₂
  exact (Option.some.inj h₂).symm

/-- A face of a chain of partial grids in the collage read backwards is one of partial grids. -/
theorem exists_revGrid_map {a b : SimplexCategory} (g : b ⟶ a)
    (τ : (nerve (PartialGrid n)ᵒᵖ).obj (op a)) :
    ∃ c : (nerve (PartialGrid n)).obj (op b),
      (revCollage n).map g.op (SSet.opObjEquiv.symm ((gridsIncl n).app (op a) τ)) = revGrid c := by
  let τ' : ComposableArrows (PartialGrid n)ᵒᵖ b.len :=
    (nerve (PartialGrid n)ᵒᵖ).map (SimplexCategory.rev.map g).op τ
  refine ⟨reverseChain τ', ?_⟩
  rw [SSet.op_map, Equiv.apply_symm_apply, Quiver.Hom.unop_op]
  refine congrArg SSet.opObjEquiv.symm ?_
  refine (NatTrans.naturality_apply (gridsIncl n) _ τ).symm.trans ?_
  exact congrArg ((gridsIncl n).app (op b)) (opChain_reverseChain τ').symm

/-- **Sections over the collage read backwards which agree on partial grids and invert inert
arrows into them are equivalent.** -/
theorem isEquivalentTo_of_eq_on_grids (hn : 1 ≤ n)
    (s₀ s₁ : NerveSection (revCollageBase n) S.diagram)
    (hgrids : ∀ {m : SimplexCategoryᵒᵖ} (c : (nerve (PartialGrid n)).obj m),
      s₀.app (revGrid c) = s₁.app (revGrid c))
    (hlegs₀ : ∀ e : (revCollage n) _⦋1⦌,
      IsRevGrid ((revCollage n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) →
      SegalGamma.IsInert (NerveSection.chain (revCollageBase n) e).hom →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s₀.app e)))
    (hlegs₁ : ∀ e : (revCollage n) _⦋1⦌,
      IsRevGrid ((revCollage n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) →
      SegalGamma.IsInert (NerveSection.chain (revCollageBase n) e).hom →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s₁.app e))) :
    s₀.IsEquivalentTo s₁.app := by
  have hF := fun X ↦ S.isQuasicategory X
  let Φs : Fin 2 → (upCollage.{u} n ⟶ valueSpace S) := ![collageMap s₁, collageMap s₀]
  have hgrids' : SSet.uliftFunctor.{u, 0}.map (gridsIncl n) ≫ Φs 0 =
      SSet.uliftFunctor.{u, 0}.map (gridsIncl n) ≫ Φs 1 := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨τ⟩ ↦ ?_
    show (collageMap s₁).app m ⟨(gridsIncl n).app m τ⟩ =
      (collageMap s₀).app m ⟨(gridsIncl n).app m τ⟩
    refine congrArg SSet.opObjEquiv.symm ?_
    refine RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    refine congrArg ((S.diagram.map _).app _) ?_
    let g := RelativeNerve.initialSegment (m := m.unop.len) j
    obtain ⟨c, e⟩ := exists_revGrid_map g τ
    rw [e]
    exact (hgrids c).symm
  obtain ⟨H, hH, hHkeep⟩ := exists_timedMap (Φs := Φs) hn
    (fun y h₀ hi ↦ isCocartesianEdge_collageMap s₁ hlegs₁ y h₀ hi)
    (fun t ↦ by
      obtain rfl | rfl : t = 0 ∨ t = 1 := Fin.exists_fin_two.1 ⟨t, rfl⟩
      exacts [collageMap_base s₁, collageMap_base s₀])
    hgrids'
  let T := timedSection hH
  let i₀₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hend₀ : ∀ {m : SimplexCategoryᵒᵖ} (x : (revCollage n).obj m),
      T.app (m := m) (x, SSet.stdSimplex.const 1 0 m) = s₀.app x := fun x ↦
    timedSection_app hH s₀ x _ (hHkeep (t := 1) _ fun l _ ↦ rfl)
  have hend₁ : ∀ {m : SimplexCategoryᵒᵖ} (x : (revCollage n).obj m),
      T.app (m := m) (x, SSet.stdSimplex.const 1 1 m) = s₁.app x := fun x ↦
    timedSection_app hH s₁ x _ (hHkeep (t := 0) _ fun l _ ↦ rfl)
  have hgrid : ∀ x : (revCollage n) _⦋0⦌, IsRevGrid x →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌)
        ((revCollage n).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, i₀₁))) := fun x hx ↦ by
    let e := (revCollage n).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
      (timedSection_app hH s₁ e i₀₁ (hHkeep (t := 0) _ fun l hl ↦ absurd ?_ hl)).symm
      (NerveSection.isEquivalenceEdge_app_degenerate s₁ x)
    show IsGrid ((collage n : SSet.{0}).map _
      (SSet.opObjEquiv ((collage n : SSet.{0}).op.map _ x)))
    rw [SSet.op_map, Equiv.apply_symm_apply]
    refine (congrArg IsGrid ((map_op_map_op (X := (collage n : SSet.{0})) _ _ _).trans ?_)).mpr hx
    exact (congrArg (fun φ ↦ (collage n : SSet.{0}).map φ (SSet.opObjEquiv x))
      (congrArg Quiver.Hom.op (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
        ((collage n : SSet.{0}).map_id_apply _ _)
  refine ⟨T, hend₀, hend₁, fun v ↦ ?_⟩
  by_cases hv : IsRevGrid v
  · exact hgrid v hv
  obtain ⟨e, he₀, he₁, hiso⟩ := exists_edge_to_grid hn v hv
  have hinert : SegalGamma.IsInert (NerveSection.chain (revCollageBase n) e).hom :=
    isInert_of_isIso_gamma _
  let Z : SSet.{0} := revCollage n ⊗ (Δ[1] : SSet.{0})
  let w : Z _⦋2⦌ := ((revCollage n).σ 1 e, (Δ[1] : SSet.{0}).σ 0 i₀₁)
  let w' : Z _⦋2⦌ := ((revCollage n).σ 0 e, (Δ[1] : SSet.{0}).σ 1 i₀₁)
  have a₁ : Z.δ 1 w = (e, i₀₁) := Prod.ext (SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) e)
    (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
  have a₀ : Z.δ 0 w = ((revCollage n).σ 0 ((revCollage n).δ 0 e), i₀₁) :=
    Prod.ext (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e)
      (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
  have a₂ : Z.δ 2 w = (e, SSet.stdSimplex.const 1 0 _) :=
    Prod.ext (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) e)
      (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
  have b₁ : Z.δ 1 w' = (e, i₀₁) := Prod.ext (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) e)
    (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
  have b₀ : Z.δ 0 w' = (e, SSet.stdSimplex.const 1 1 _) :=
    Prod.ext (SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) e)
      (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
  have b₂ : Z.δ 2 w' = ((revCollage n).σ 0 ((revCollage n).δ 1 e), i₀₁) :=
    Prod.ext (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) e)
      (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
  have hσ : ∀ x : (revCollage n) _⦋0⦌, (revCollage n).σ 0 x =
      (revCollage n).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := fun x ↦
    congrArg (fun k ↦ (revCollage n).map k x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hv₁ : (revCollage n).δ 0 e = (revCollage n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e :=
    congrArg (fun k ↦ (revCollage n).map k e) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))))
  have hv₀ : (revCollage n).δ 1 e = v := Eq.trans
    (congrArg (fun k ↦ (revCollage n).map k e) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))))) he₀
  -- the edge along both is inverted
  have hd : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌) (e, i₀₁))) := by
    refine NerveSection.isEquivalenceEdge_app_congr (s := T) a₁
      ((NerveSection.isEquivalenceEdge_δ_zero_iff hF T w ?_).1 ?_)
    · exact NerveSection.isEquivalenceEdge_app_congr (s := T) a₂.symm
        (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (hend₀ e).symm
          (hlegs₀ e he₁ hinert))
    · refine NerveSection.isEquivalenceEdge_app_congr (s := T) a₀.symm ?_
      rw [hσ]
      exact hgrid _ (hv₁ ▸ he₁)
  have hr := (NerveSection.isEquivalenceEdge_δ_one_iff hF T w'
    (NerveSection.isEquivalenceEdge_app_congr (s := T) b₀.symm
      (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (hend₁ e).symm
        (hlegs₁ e he₁ hinert)))).1
    (NerveSection.isEquivalenceEdge_app_congr (s := T) b₁.symm hd)
  let q := fst (revCollage n) (Δ[1] : SSet.{0}) ≫ revCollageBase n
  have : IsIso (NerveSection.lastHom q (SimplexCategory.δ (2 : Fin 3)).op w') := by
    have : IsIso ((NerveSection.chain q w').map
        (homOfLE (Fin.le_last ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (Fin.last 1))))) := by
      show IsIso (((revCollageBase n).app _ ((revCollage n).σ 0 e)).map
        (homOfLE (Fin.le_last (1 : Fin 3))))
      rw [SSet.σ_naturality_apply]
      exact hiso
    exact IsIso.comp_isIso
  have hfin := NerveSection.isEquivalenceEdge_app_congr (s := T) b₂
    ((@NerveSection.isEquivalenceEdge_map_iff _ _ S.diagram _ _ _ this _).1 hr)
  rw [hv₀, hσ] at hfin
  exact hfin

end Canon.PartialGrid
