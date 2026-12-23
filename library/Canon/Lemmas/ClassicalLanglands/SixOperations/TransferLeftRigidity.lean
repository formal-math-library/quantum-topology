import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.SixOperations.BimoduleRigidity
import Canon.Lemmas.ClassicalLanglands.SixOperations.Centre
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftFibreChartLocal

/-!
# Rigidity of the left transfer bimodule of a smooth morphism

In a fibre chart with irreducible source an endomorphism of the operators on functions commuting
with the operators on both sides multiplies the pullback of functions by a function killed by all
coordinate derivations, so, over an algebraically closed field, by a constant. Hence the
automorphisms of `D_{Y←X}` on non-empty irreducible opens of a chart are the non-zero constants,
each once.

## Main results

* `ClassicalLanglands.SixOperations.FibreChart.exists_map_pullbackOperator_eq`
* `ClassicalLanglands.SixOperations.FibreChart.existsUnique_eq_scalar`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The functions of an irreducible non-empty open of a smooth scheme form a domain. -/
theorem isDomain_sections_of_irreducible [Smooth X.hom] (U : X.left.Opens)
    (hU : IsPreirreducible (U : Set X.left)) (hne : (U : Set X.left).Nonempty) :
    IsDomain Γ(X.left, U) := by
  have : IsReduced X.left := isReduced_of_smooth X.hom
  have : Nonempty U := hne.to_subtype
  have : PreirreducibleSpace U.toScheme := Subtype.preirreducibleSpace hU
  have : IrreducibleSpace U.toScheme := ⟨inferInstanceAs (Nonempty U)⟩
  have : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsDomain Γ(U.toScheme, ⊤) := inferInstance
  exact MulEquiv.isDomain Γ(U.toScheme, ⊤) U.topIso.commRingCatIsoToRingEquiv.symm.toMulEquiv

variable (f : X ⟶ Y)

/-- The constants in `f⁻¹D_Y`. -/
def inverseImageScalars :
    k →+* (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj
      (op (⊤ : Opens X.left)) :=
  (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj)
    (U := (⊤ : Opens X.left)) (V := (⊤ : Opens Y.left)) le_top).comp
      (algebraMap k (differentialOperatorsOn Y ⊤))

/-- A constant in `f⁻¹D_Y` is given on every open by the constant operator. -/
theorem constantOn_inverseImageScalars {W : Opens X.left} {V : Opens Y.left}
    (h : W ≤ (Opens.map f.left.base).obj V) (a : k) :
    RelativeBimodule.constantOn (inverseImageScalars f) W a =
      toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) h
        (algebraMap k (differentialOperatorsOn Y V) a) := by
  refine Subtype.ext (funext fun y => ?_)
  refine Eq.trans ?_ (congrArg (germHom (differentialOperatorSheaf Y).obj (f.left.base y.1) (h y.2))
    ((restrictOperators Y (le_top : V ≤ ⊤)).commutes a))
  exact (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf Y).obj
    (homOfLE (le_top : V ≤ ⊤)) (f.left.base y.1) (h y.2)
      (algebraMap k (differentialOperatorsOn Y ⊤) a)).symm

/-- The constants are central in `f⁻¹D_Y`. -/
theorem commute_constantOn_inverseImageScalars (W : Opens X.left) (a : k)
    (s : (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj (op W)) :
    Commute (RelativeBimodule.constantOn (inverseImageScalars f) W a) s := by
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨W', V, P, hy, hW', hV, hs⟩ := s.2 y.1 y.2
  change (RelativeBimodule.constantOn (inverseImageScalars f) W a).1 y * s.1 y =
    s.1 y * (RelativeBimodule.constantOn (inverseImageScalars f) W a).1 y
  have e : (RelativeBimodule.constantOn (inverseImageScalars f) W a).1 y =
      germHom (differentialOperatorSheaf Y).obj (f.left.base y.1) (hV hy)
        (algebraMap k (differentialOperatorsOn Y V) a) := by
    refine Eq.trans ?_ (congrArg (germHom (differentialOperatorSheaf Y).obj (f.left.base y.1)
      (hV hy)) ((restrictOperators Y (le_top : V ≤ ⊤)).commutes a))
    exact (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf Y).obj
      (homOfLE (le_top : V ≤ ⊤)) (f.left.base y.1) (hV hy)
        (algebraMap k (differentialOperatorsOn Y ⊤) a)).symm
  rw [e, show s.1 y = germHom (differentialOperatorSheaf Y).obj (f.left.base y.1) (hV hy) P from
    hs y.1 hy]
  let Q : differentialOperatorsOn Y V := P
  exact
    (map_mul (germHom (differentialOperatorSheaf Y).obj (f.left.base y.1) (hV hy)) _ _).symm.trans
      ((congrArg _ (Algebra.commutes a Q)).trans
        (map_mul (germHom (differentialOperatorSheaf Y).obj (f.left.base y.1) (hV hy)) _ _))

namespace SixOperations.FibreChart

variable [CharZero k] {f} {d : ℕ} (c : FibreChart f d)

/-- A constant operator of the target is the multiplication by the constant function. -/
theorem algebraMap_eq_targetFrame_coeff (a : k) :
    algebraMap k (differentialOperatorsOn Y c.target) a =
      c.targetFrame.coeff (algebraMap k Γ(Y.left, c.target) a) := by
  rw [coe_differentialFrameOn_coeff]
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  change a • s = restrictSections Y V.2 (algebraMap k Γ(Y.left, c.target) a) * s
  rw [AlgHom.commutes, Algebra.smul_def]

/-- The constant operator of the target passes to the constant function. -/
theorem transferPrecompose_algebraMap (a : k) :
    transferPrecompose f c.source_le (algebraMap k (differentialOperatorsOn Y c.target) a)
        (pullbackOperator f c.source) =
      transferLeftAction f c.source (c.sourceFrame.coeff (algebraMap k Γ(X.left, c.source) a))
        (pullbackOperator f c.source) := by
  rw [c.algebraMap_eq_targetFrame_coeff, ← (pullbackSections f c.source_le).commutes a]
  exact (c.passes_coeff _).2.1

/-- The value on functions of a multiple of the pullback by a function. -/
theorem transferLeftAction_coeff_apply (g : Γ(X.left, c.source)) (s : Γ(Y.left, c.target)) :
    (transferLeftAction f c.source (c.sourceFrame.coeff g) (pullbackOperator f c.source)).1
        ⟨(c.target, c.source), le_rfl, c.source_le⟩ s =
      g * pullbackSections f c.source_le s := by
  refine (transferLeftAction_pullbackOperator_apply f c.source_le _ s).trans ?_
  rw [coe_differentialFrameOn_coeff]
  exact congrArg (· * pullbackSections f c.source_le s) (restrictSections_self X _ g)

/-- **An endomorphism commuting with the operators on both sides multiplies the pullback of
functions by a constant.** -/
theorem exists_map_pullbackOperator_eq [IsAlgClosed k] [IsDomain Γ(X.left, c.source)]
    (Φ : (functionSetting f).operators c.source →+ (functionSetting f).operators c.source)
    (hl : ∀ Q φ, Φ (transferLeftAction f c.source Q φ) = transferLeftAction f c.source Q (Φ φ))
    (hr : ∀ P φ, Φ (transferPrecompose f c.source_le P φ) =
      transferPrecompose f c.source_le P (Φ φ)) :
    ∃ a : k, Φ (pullbackOperator f c.source) = transferPrecompose f c.source_le
      (algebraMap k (differentialOperatorsOn Y c.target) a) (pullbackOperator f c.source) := by
  let p : OperatorIndex f.left.base c.source := ⟨(c.target, c.source), le_rfl, c.source_le⟩
  let F := Φ (pullbackOperator f c.source)
  let g : Γ(X.left, c.source) := F.1 p (1 : Γ(Y.left, c.target))
  -- functions of the target move through
  have hmove : ∀ (P : differentialOperatorsOn Y c.target)
      (b : differentialOperatorsOn X c.source) (_ : c.Passes P b) (s : Γ(Y.left, c.target)),
      F.1 p (P.1 ⟨c.target, le_rfl⟩ s) = b.1 ⟨c.source, le_rfl⟩ (F.1 p s) := fun P b hb s => by
    have e : transferPrecompose f c.source_le P F = transferLeftAction f c.source b F :=
      ((hr P _).symm.trans (congrArg Φ hb.2.1)).trans (hl b _)
    refine Eq.trans ?_ (congrArg (fun φ : (functionSetting f).operators c.source => φ.1 p s) e)
    refine Eq.symm ((transferPrecompose_apply f c.source_le P F p s).trans ?_)
    rw [← P.2.1 ⟨c.target, le_rfl⟩ ⟨c.target ⊓ c.target, inf_le_right⟩ inf_le_left]
    exact (F.2.1 p (OperatorSetting.shrink c.source_le p) inf_le_left le_rfl _).symm.trans
      (restrictSections_self X _ _)
  have hF : ∀ s : Γ(Y.left, c.target), F.1 p s = g * pullbackSections f c.source_le s :=
      fun s => by
    have h := hmove _ _ (c.passes_coeff s) 1
    rw [coe_differentialFrameOn_coeff, coe_differentialFrameOn_coeff] at h
    refine Eq.trans (congrArg (F.1 p) ?_) (h.trans ?_)
    · exact ((congrArg (· * (1 : Γ(Y.left, c.target))) (restrictSections_self Y _ s)).trans
        (mul_one s)).symm
    · exact (congrArg (· * g) (restrictSections_self X _ _)).trans (mul_comm _ _)
  have hder : ∀ i, c.sourceCoord.deriv i g = 0 := fun i => by
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · have h0 : F.1 p ((c.targetFrame.op j).1 ⟨c.target, le_rfl⟩ (1 : Γ(Y.left, c.target))) = 0 :=
        (congrArg (F.1 p) ((differentialFrameOn_op_apply Y c.isAffineOpen_target c.targetCoord j
          1).trans (Derivation.map_one_eq_zero _))).trans (map_zero (F.1 p))
      exact (differentialFrameOn_op_apply X c.isAffineOpen_source c.sourceCoord _ _).symm.trans
        ((hmove _ _ (c.passes_op j) 1).symm.trans h0)
    · have e : transferLeftAction f c.source (c.sourceFrame.op (Fin.natAdd c.dim l)) F = 0 :=
        (hl _ _).symm.trans ((congrArg Φ (c.transferLeftAction_ops l)).trans (map_zero Φ))
      refine (differentialFrameOn_op_apply X c.isAffineOpen_source c.sourceCoord _ _).symm.trans ?_
      exact congrArg (fun φ : (functionSetting f).operators c.source =>
        φ.1 p (1 : Γ(Y.left, c.target))) e
  obtain ⟨a, ha⟩ := c.sourceCoord.exists_algebraMap_eq_of_deriv_eq_zero hder
  refine ⟨a, functionSetting_ext_affine f c.isAffineOpen_target c.source_le
    (LinearMap.ext fun (s : Γ(Y.left, c.target)) => ?_)⟩
  rw [c.transferPrecompose_algebraMap, ha]
  exact (hF s).trans (c.transferLeftAction_coeff_apply g s).symm

variable [Smooth X.hom] [Smooth Y.hom]

/-- A constant acting from the left, in the frames. -/
theorem leftFrame_constantOn_smul (a : k)
    (t : (transferBimoduleLeft f).carrier.obj (op c.source)) :
    c.leftFrame le_rfl (RelativeBimodule.constantOn (inverseImageScalars f) c.source a • t) =
      transferPrecompose f c.source_le (algebraMap k (differentialOperatorsOn Y c.target) a)
        (c.leftFrame le_rfl t) := by
  refine (congrArg (fun s => c.leftFrame le_rfl (s • t))
    (constantOn_inverseImageScalars f c.source_le a)).trans ?_
  refine (congrArg (c.leftFrame le_rfl) ((formRelativeAction f).smul_toGerms c.source_le _ t)).trans
    ((transferFormEquiv_formPrecompose f c.isAffineOpen_source c.sourceCoord
      c.source_le_dimensionLocus c.isAffineOpen_target c.targetCoord c.target_le_dimensionLocus
      le_rfl c.source_le _ t).trans ?_)
  refine congrArg (fun P => transferPrecompose f c.source_le P (c.leftFrame le_rfl t)) ?_
  rw [c.algebraMap_eq_targetFrame_coeff]
  exact c.unop_transposeEquiv_targetCoeff _

/-- The operators of the target as sections of `f⁻¹D_Y` on the chart. -/
abbrev targetGerms : differentialOperatorsOn Y c.target →+*
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj (op c.source) :=
  toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) c.source_le

/-- An operator of the target acting from the left, in the frames. -/
theorem leftFrame_toGerms_smul (P : differentialOperatorsOn Y c.target)
    (t : (transferBimoduleLeft f).carrier.obj (op c.source)) :
    c.leftFrame le_rfl (c.targetGerms P • t) =
      transferPrecompose f c.source_le (c.targetFrame.transposeEquiv P).unop
        (c.leftFrame le_rfl t) :=
  (congrArg (c.leftFrame le_rfl) ((formRelativeAction f).smul_toGerms c.source_le P t)).trans
    (transferFormEquiv_formPrecompose f c.isAffineOpen_source c.sourceCoord
      c.source_le_dimensionLocus c.isAffineOpen_target c.targetCoord c.target_le_dimensionLocus
      le_rfl c.source_le P t)

/-- An automorphism of the left transfer bimodule, in the frames, commutes with the operators of
the source. -/
theorem leftFrame_app_transferLeftAction {U : X.left.Opens} (hU : c.source ≤ U)
    (e : RelativeBimodule.IsoOn (transferBimoduleLeft f) (transferBimoduleLeft f) U)
    (Q : differentialOperatorsOn X c.source) (φ : (functionSetting f).operators c.source) :
    c.leftFrame le_rfl (e.app c.source hU
        ((c.leftFrame le_rfl).symm (transferLeftAction f c.source Q φ))) =
      transferLeftAction f c.source Q
        (c.leftFrame le_rfl (e.app c.source hU ((c.leftFrame le_rfl).symm φ))) := by
  have h₁ : (c.leftFrame le_rfl).symm (transferLeftAction f c.source Q φ) =
      (transferBimoduleLeft f).rightMul (c.adjointOperator Q) ((c.leftFrame le_rfl).symm φ) :=
    (c.leftFrame le_rfl).injective <| ((c.leftFrame le_rfl).apply_symm_apply _).trans
      ((c.leftFrame_rightMul _ _).trans (congrArg₂ (fun R ψ => transferLeftAction f c.source R ψ)
        (c.adjointOperator_adjointOperator Q) ((c.leftFrame le_rfl).apply_symm_apply φ))).symm
  refine (congrArg (fun u => c.leftFrame le_rfl (e.app c.source hU u)) h₁).trans ?_
  refine (congrArg (c.leftFrame le_rfl)
    (e.app_act hU (W := c.source) (fun _ hy => hy) (c.adjointOperator Q) _)).trans ?_
  exact (c.leftFrame_rightMul _ _).trans (congrArg (fun R => transferLeftAction f c.source R _)
    (c.adjointOperator_adjointOperator Q))

/-- An automorphism of the left transfer bimodule, in the frames, commutes with the operators of
the target. -/
theorem leftFrame_app_transferPrecompose {U : X.left.Opens} (hU : c.source ≤ U)
    (e : RelativeBimodule.IsoOn (transferBimoduleLeft f) (transferBimoduleLeft f) U)
    (P : differentialOperatorsOn Y c.target) (φ : (functionSetting f).operators c.source) :
    c.leftFrame le_rfl (e.app c.source hU
        ((c.leftFrame le_rfl).symm (transferPrecompose f c.source_le P φ))) =
      transferPrecompose f c.source_le P
        (c.leftFrame le_rfl (e.app c.source hU ((c.leftFrame le_rfl).symm φ))) := by
  let P' := (c.targetFrame.transposeEquiv P).unop
  have hP : (c.targetFrame.transposeEquiv P').unop = P :=
    c.targetFrame.transposeEquiv_unop_transposeEquiv P
  have h₁ : (c.leftFrame le_rfl).symm (transferPrecompose f c.source_le P φ) =
      c.targetGerms P' • (c.leftFrame le_rfl).symm φ :=
    (c.leftFrame le_rfl).injective <| ((c.leftFrame le_rfl).apply_symm_apply _).trans
      ((c.leftFrame_toGerms_smul _ _).trans
        (congrArg₂ (fun R ψ => transferPrecompose f c.source_le R ψ) hP
          ((c.leftFrame le_rfl).apply_symm_apply φ))).symm
  refine (congrArg (fun u => c.leftFrame le_rfl (e.app c.source hU u)) h₁).trans ?_
  refine (congrArg (c.leftFrame le_rfl) (e.app_smul hU _ _)).trans ?_
  exact (c.leftFrame_toGerms_smul _ _).trans
    (congrArg (fun R => transferPrecompose f c.source_le R _) hP)

/-- An automorphism of the left transfer bimodule multiplies the generator by a constant. -/
theorem exists_app_leftGenerator_eq [IsAlgClosed k] {U : X.left.Opens} (hU : c.source ≤ U)
    (hirr : IsPreirreducible (c.source : Set X.left)) (hne : (c.source : Set X.left).Nonempty)
    (e : RelativeBimodule.IsoOn (transferBimoduleLeft f) (transferBimoduleLeft f) U) :
    ∃ a : k, e.app c.source hU c.leftGenerator =
      RelativeBimodule.constantOn (inverseImageScalars f) c.source a • c.leftGenerator := by
  have := isDomain_sections_of_irreducible c.source hirr hne
  let Φ : (functionSetting f).operators c.source →+ (functionSetting f).operators c.source :=
    ((c.leftFrame le_rfl).toAddMonoidHom.comp (e.app c.source hU).toAddMonoidHom).comp
      (c.leftFrame le_rfl).symm.toAddMonoidHom
  obtain ⟨a, ha⟩ := c.exists_map_pullbackOperator_eq Φ
    (fun Q φ => c.leftFrame_app_transferLeftAction hU e Q φ)
    (fun P φ => c.leftFrame_app_transferPrecompose hU e P φ)
  refine ⟨a, (c.leftFrame le_rfl).injective ?_⟩
  refine Eq.trans ?_ (ha.trans ?_)
  · exact congrArg (fun u => c.leftFrame le_rfl (e.app c.source hU u))
      ((c.leftFrame le_rfl).eq_symm_apply.2 c.leftFrame_leftGenerator)
  · rw [c.leftFrame_constantOn_smul, c.leftFrame_leftGenerator]

/-- The constants act faithfully on the generator near a point of the chart. -/
theorem eq_of_constantOn_smul_eq {W : X.left.Opens} (hW : W ≤ c.source)
    (hne : (W : Set X.left).Nonempty) {a b : k}
    (h : RelativeBimodule.constantOn (inverseImageScalars f) W a •
        (transferBimoduleLeft f).res (homOfLE hW) c.leftGenerator =
      RelativeBimodule.constantOn (inverseImageScalars f) W b •
        (transferBimoduleLeft f).res (homOfLE hW) c.leftGenerator) : a = b := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨g, h', hle, hxg, hgW, -⟩ := c.exists_basicOpen_mem (V := ⊤) (hW hx) hx trivial
  let c' := c.basicOpen g h' hle
  have : Nonempty (X.left.basicOpen g) := ⟨⟨x, hxg⟩⟩
  have : Nontrivial Γ(X.left, c'.source) :=
    inferInstanceAs (Nontrivial Γ(X.left, X.left.basicOpen g))
  have e := congrArg ((transferBimoduleLeft f).res (homOfLE hgW)) h
  rw [RelativeBimodule.res_smul, RelativeBimodule.res_smul, ← RelativeBimodule.res_comp] at e
  have hc : ∀ a : k, (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.map
      (homOfLE hgW).op (RelativeBimodule.constantOn (inverseImageScalars f) W a) =
      RelativeBimodule.constantOn (inverseImageScalars f) c'.source a := fun _ => rfl
  rw [show homOfLE hgW ≫ homOfLE hW = homOfLE (X.left.basicOpen_le g) from Subsingleton.elim _ _,
    c.leftGenerator_basicOpen g h' hle] at e
  have e' : RelativeBimodule.constantOn (inverseImageScalars f) c'.source a • c'.leftGenerator =
      RelativeBimodule.constantOn (inverseImageScalars f) c'.source b • c'.leftGenerator := e
  have e₂ := congrArg (c'.leftFrame le_rfl) e'
  rw [c'.leftFrame_constantOn_smul, c'.leftFrame_constantOn_smul, c'.leftFrame_leftGenerator,
    c'.transferPrecompose_algebraMap, c'.transferPrecompose_algebraMap] at e₂
  have e₃ := congrArg (fun φ : (functionSetting f).operators c'.source =>
    φ.1 ⟨(c'.target, c'.source), le_rfl, c'.source_le⟩ (1 : Γ(Y.left, c'.target))) e₂
  rw [c'.transferLeftAction_coeff_apply, c'.transferLeftAction_coeff_apply, map_one, mul_one,
    mul_one] at e₃
  exact (algebraMap k Γ(X.left, c'.source)).injective e₃

/-- Restricting a constant multiple. -/
theorem res_constantOn_smul {W W' : X.left.Opens} (h : W' ≤ W) (a : k)
    (t : (transferBimoduleLeft f).carrier.obj (op W)) :
    (transferBimoduleLeft f).res (homOfLE h)
        (RelativeBimodule.constantOn (inverseImageScalars f) W a • t) =
      RelativeBimodule.constantOn (inverseImageScalars f) W' a •
        (transferBimoduleLeft f).res (homOfLE h) t :=
  (transferBimoduleLeft f).res_smul _ _ t

/-- **The automorphisms of `D_{Y←X}` on a non-empty irreducible open of a chart are the non-zero
constants.** -/
theorem existsUnique_eq_scalar [IsAlgClosed k] {U : X.left.Opens} (hU : U ≤ c.source)
    (hirr : IsPreirreducible (U : Set X.left)) (hne : (U : Set X.left).Nonempty)
    (e : RelativeBimodule.IsoOn (transferBimoduleLeft f) (transferBimoduleLeft f) U) :
    ∃! a : kˣ, e = RelativeBimodule.IsoOn.scalar (inverseImageScalars f)
      (commute_constantOn_inverseImageScalars f) a U := by
  let T := transferBimoduleLeft f
  let β := inverseImageScalars f
  -- the constant of each smaller chart
  have hloc : ∀ x ∈ U, ∃ (W : X.left.Opens) (hW : W ≤ U) (a : k), x ∈ W ∧
      e.app W hW (T.res (homOfLE (hW.trans hU)) c.leftGenerator) =
        RelativeBimodule.constantOn β W a • T.res (homOfLE (hW.trans hU)) c.leftGenerator := by
    intro x hx
    obtain ⟨g, h, hle, hxg, hgU, -⟩ := c.exists_basicOpen_mem (V := ⊤) (hU hx) hx trivial
    obtain ⟨a, ha⟩ := (c.basicOpen g h hle).exists_app_leftGenerator_eq hgU
      (hirr.open_subset (X.left.basicOpen g).isOpen hgU) ⟨x, hxg⟩ e
    exact ⟨X.left.basicOpen g, hgU, a, hxg, by rw [c.leftGenerator_basicOpen g h hle]; exact ha⟩
  choose W hW a hxW ha using hloc
  obtain ⟨x₀, hx₀⟩ := hne
  have haeq : ∀ x hx, a x hx = a x₀ hx₀ := fun x hx => by
    obtain ⟨y, hy⟩ := hirr (W x hx) (W x₀ hx₀) (W x hx).isOpen (W x₀ hx₀).isOpen
      ⟨x, hx, hxW x hx⟩ ⟨x₀, hx₀, hxW x₀ hx₀⟩
    let O : X.left.Opens := W x hx ⊓ W x₀ hx₀
    refine c.eq_of_constantOn_smul_eq (W := O) ((inf_le_left.trans (hW x hx)).trans hU)
      ⟨y, hy.2⟩ ?_
    have e₁ := congrArg (T.res (homOfLE (inf_le_left : O ≤ W x hx))) (ha x hx)
    have e₂ := congrArg (T.res (homOfLE (inf_le_right : O ≤ W x₀ hx₀))) (ha x₀ hx₀)
    rw [← e.app_res, res_constantOn_smul, ← RelativeBimodule.res_comp] at e₁ e₂
    exact e₁.symm.trans e₂
  let lam := a x₀ hx₀
  have key : ∀ (V : X.left.Opens) (hV : V ≤ U) (t : T.carrier.obj (op V)),
      e.app V hV t = RelativeBimodule.constantOn β V lam • t := fun V hV t =>
    (formRelativeAction f).ext_nhds fun x hx => by
      obtain ⟨O, hO, hxO, r, hr⟩ := c.isRightGeneratedBy_leftGenerator (hV.trans hU) t x hx
      have hx' : x ∈ O ⊓ W x (hV hx) := ⟨hxO, hxW _ _⟩
      let O' : X.left.Opens := O ⊓ W x (hV hx)
      refine ⟨O', homOfLE (inf_le_left.trans hO), hx', ?_⟩
      change T.res (homOfLE (inf_le_left.trans hO : O' ≤ V)) (e.app V hV t) =
        T.res (homOfLE (inf_le_left.trans hO : O' ≤ V))
          (RelativeBimodule.constantOn β V lam • t)
      rw [← e.app_res, res_constantOn_smul]
      have ht := T.res_translate (inf_le_left : O' ≤ O) hr
      have e₁ := congrArg (T.res (homOfLE (inf_le_right : O' ≤ W x (hV hx)))) (ha x (hV hx))
      rw [← e.app_res, res_constantOn_smul, ← RelativeBimodule.res_comp, haeq] at e₁
      rw [← ht]
      refine (e.app_act (V := O') _ (W := O') (fun _ hy => hy) _ _).trans ?_
      refine Eq.trans ?_ (((T.act (U := O') (V := O') fun _ hy => hy) _).map_smul _ _)
      exact congrArg _ e₁
  have hlam : lam ≠ 0 := fun h0 => by
    have hv := key (W x₀ hx₀) (hW x₀ hx₀) (T.res (homOfLE ((hW x₀ hx₀).trans hU)) c.leftGenerator)
    rw [h0, map_zero, zero_smul, AddEquiv.map_eq_zero_iff] at hv
    refine one_ne_zero (α := k) (c.eq_of_constantOn_smul_eq ((hW x₀ hx₀).trans hU)
      ⟨x₀, hxW x₀ hx₀⟩ ?_)
    rw [hv, smul_zero, smul_zero]
  refine ⟨Units.mk0 lam hlam, RelativeBimodule.IsoOn.ext (funext fun V => funext fun hV =>
    AddEquiv.ext (key V hV)), fun b hb => Units.ext ?_⟩
  refine c.eq_of_constantOn_smul_eq ((hW x₀ hx₀).trans hU) ⟨x₀, hxW x₀ hx₀⟩ ?_
  refine Eq.trans ?_ (key (W x₀ hx₀) (hW x₀ hx₀) _)
  rw [hb]
  rfl

end SixOperations.FibreChart

end ClassicalLanglands
