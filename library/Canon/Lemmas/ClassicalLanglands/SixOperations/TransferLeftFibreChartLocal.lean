import Canon.Lemmas.ClassicalLanglands.DerivedTensor.OverInverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TopBimoduleTransferClosedTranslate
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftFibreChart

/-!
# The left transfer bimodule near the points of a chart adapted to a smooth morphism

Near every point of a fibre chart the left transfer bimodule is generated from the right by the
generator of the chart, the germs of the annihilator are the right ideal of the fibre derivations,
and a section of `f⁻¹D_Y` passes through both transfer bimodules to the same operator commuting
with those derivations. These are the properties that determine the bimodule on the chart.

## Main results

* `ClassicalLanglands.SixOperations.FibreChart.isRightGeneratedBy_leftGenerator`
* `ClassicalLanglands.SixOperations.FibreChart.moduleGerm_leftGenerator_eq_zero_iff`
* `ClassicalLanglands.SixOperations.FibreChart.exists_translate_leftGenerator`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands.SixOperations

attribute [local instance] sectionsAlgebra

open DerivedTensor (moduleGerm moduleGerm_res)
open SheafRightQuotient (stalkSMul stalkSMul_germ exists_germ_le resElts resRing)

namespace FibreChart

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  {d : ℕ} (c : FibreChart f d)

omit [CharZero k] in
/-- Near every point there is a smaller chart on a basic open inside given opens. -/
theorem exists_basicOpen_mem {W : X.left.Opens} {V : Y.left.Opens} {x : X.left}
    (hxc : x ∈ c.source) (hxW : x ∈ W) (hxV : f.left x ∈ V) :
    ∃ (g : Γ(X.left, c.source)) (h : Γ(Y.left, c.target))
      (_ : X.left.basicOpen g ≤ f.left ⁻¹ᵁ Y.left.basicOpen h),
      x ∈ X.left.basicOpen g ∧ X.left.basicOpen g ≤ W ∧ Y.left.basicOpen h ≤ V := by
  obtain ⟨h, hhV, hxh⟩ := c.isAffineOpen_target.exists_basicOpen_le (V := V)
    ⟨f.left x, hxV⟩ (c.source_le hxc)
  obtain ⟨g, hg, hxg⟩ := c.isAffineOpen_source.exists_basicOpen_le
    (V := W ⊓ f.left ⁻¹ᵁ Y.left.basicOpen h) ⟨x, hxW, hxh⟩ hxc
  exact ⟨g, h, hg.trans inf_le_right, hxg, hg.trans inf_le_left, hhV⟩

variable [Smooth X.hom] [Smooth Y.hom]

/-- **The generator generates from the right near every point of the chart.** -/
theorem isRightGeneratedBy_leftGenerator :
    (transferBimoduleLeft f).IsRightGeneratedBy c.leftGenerator := fun W hW t x hx => by
  obtain ⟨g, h, hle, hxg, hgW, -⟩ :=
    c.exists_basicOpen_mem (V := ⊤) (hW hx) hx trivial
  obtain ⟨Q, hQ⟩ := (c.basicOpen g h hle).exists_rightMul_leftGenerator_eq
    ((transferBimoduleLeft f).res (homOfLE hgW) t)
  refine ⟨X.left.basicOpen g, hgW, hxg, Q, ?_⟩
  rw [← hQ]
  exact congrArg ((transferBimoduleLeft f).rightMul Q) (c.leftGenerator_basicOpen g h hle)

omit [Smooth X.hom] [Smooth Y.hom] in
/-- The fibre derivations of the chart, restricted. -/
theorem resElts_ops {W : X.left.Opens} (hW : W ≤ c.source) (l : Fin d) :
    resElts (differentialOperatorSheaf X) c.ops hW l =
      restrictOperators X hW (c.sourceFrame.op (Fin.natAdd c.dim l)) :=
  rfl

/-- A fibre derivation kills the generator. -/
theorem rightMul_ops_leftGenerator (l : Fin d) :
    (transferBimoduleLeft f).rightMul (c.sourceFrame.op (Fin.natAdd c.dim l)) c.leftGenerator =
      0 := by
  classical
  refine (c.rightMul_leftGenerator_eq_zero_iff _).2 ⟨Pi.single l 1, ?_⟩
  rw [Finset.sum_eq_single l (fun l' _ hl' => ?_) (fun h => absurd (Finset.mem_univ l) h),
    Pi.single_eq_same, mul_one]
  rw [Pi.single_eq_of_ne hl', mul_zero]

/-- **The germs of the annihilator of the generator are the right ideal of the fibre
derivations.** -/
theorem moduleGerm_leftGenerator_eq_zero_iff {W : X.left.Opens} (hW : W ≤ c.source)
    (r : (differentialOperatorSheaf X).obj.obj (op W)) {x : X.left} (hx : x ∈ W) :
    moduleGerm (transferBimoduleLeft f).carrier W x hx
        ((transferBimoduleLeft f).rightMul r
          ((transferBimoduleLeft f).res (homOfLE hW) c.leftGenerator)) = 0 ↔
      SheafOfModules.stalkGerm (SheafOfModules.unit (differentialOperatorSheaf X)) W x hx r ∈
        ⨆ l : {l : Fin d // l.1 < d}, (stalkSMul (differentialOperatorSheaf X) c.ops (hW hx)
          (SheafOfModules.unit (differentialOperatorSheaf X)) l).range := by
  let R := differentialOperatorSheaf X
  let M := SheafOfModules.unit R
  let T := transferBimoduleLeft f
  constructor
  · intro h0
    obtain ⟨O, hxO, i, j, he⟩ := TopCat.Presheaf.germ_eq T.carrier.presheaf x hx hx _ 0
      (h0.trans (map_zero (moduleGerm T.carrier W x hx)).symm)
    obtain ⟨g, h, hle, hxg, hgO, -⟩ :=
      c.exists_basicOpen_mem (V := ⊤) (hW hx) hxO trivial
    have hgW : X.left.basicOpen g ≤ W := hgO.trans i.le
    have h1 : T.rightMul (resRing R hgW r) (c.basicOpen g h hle).leftGenerator = 0 := by
      rw [← c.leftGenerator_basicOpen g h hle]
      have e := congrArg (T.res (homOfLE hgO)) (he.trans (map_zero _))
      refine Eq.trans ?_ (e.trans (map_zero _))
      change _ = T.res (homOfLE hgO) (T.res i _)
      rw [← T.res_comp, show homOfLE hgO ≫ i = homOfLE hgW from Subsingleton.elim _ _,
        T.res_rightMul hgW, ← T.res_comp]
      rfl
    obtain ⟨s, hs⟩ := ((c.basicOpen g h hle).rightMul_leftGenerator_eq_zero_iff _).1 h1
    let F : Fin d → M.val.obj (op (X.left.basicOpen g)) := fun l =>
      (c.basicOpen g h hle).sourceFrame.op (Fin.natAdd c.dim l) * s l
    rw [show SheafOfModules.stalkGerm M W x hx r =
        ∑ l, SheafOfModules.stalkGerm M (X.left.basicOpen g) x hxg (F l) from
      (TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE hgW) x hxg r).symm.trans
        ((congrArg (SheafOfModules.stalkGerm M (X.left.basicOpen g) x hxg) hs).trans
          (map_sum (SheafOfModules.stalkGerm M (X.left.basicOpen g) x hxg) F Finset.univ))]
    refine AddSubgroup.sum_mem _ fun l _ => AddSubgroup.mem_iSup_of_mem ⟨l, l.2⟩
      ⟨SheafOfModules.stalkGerm M (X.left.basicOpen g) x hxg (s l), ?_⟩
    refine (stalkSMul_germ R c.ops (hW hx) M l (hgW.trans hW) hxg (s l)).trans (congrArg _ ?_)
    exact congrArg (fun q : differentialOperatorsOn X (c.basicOpen g h hle).source => q * s l)
      (c.ops_basicOpen g h hle l).symm
  · exact SheafRightQuotient.moduleGerm_rightMul_eq_zero_of_mem c.rightMul_ops_leftGenerator hW hx r

/-- **A section of `f⁻¹D_Y` passes through both transfer bimodules to the same operator, which
commutes with the fibre derivations.** -/
theorem exists_translate_leftGenerator
    (hsheaf : TopCat.Presheaf.IsSheaf (transferBimodule f).carrier.presheaf) {W : X.left.Opens}
    (hW : W ≤ c.source) (s : (inverseImageRing f.left.base
      (differentialOperatorSheaf Y).obj).obj.obj (op W)) {x : X.left} (hx : x ∈ W) :
    ∃ (W' : X.left.Opens) (h : W' ≤ W) (b : (differentialOperatorSheaf X).obj.obj (op W')),
      x ∈ W' ∧ (∀ l, Commute b (resElts (differentialOperatorSheaf X) c.ops (h.trans hW) l)) ∧
      ((transferBimodule f).overInverseImage hsheaf).rightMul
          ((inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.map
            (homOfLE h).op s)
          (((transferBimodule f).overInverseImage hsheaf).res (homOfLE (h.trans hW))
            (pullbackOperator f c.source)) =
        b • ((transferBimodule f).overInverseImage hsheaf).res (homOfLE (h.trans hW))
          (pullbackOperator f c.source) ∧
      (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.map (homOfLE h).op s •
          (transferBimoduleLeft f).res (homOfLE (h.trans hW)) c.leftGenerator =
        (transferBimoduleLeft f).rightMul b
          ((transferBimoduleLeft f).res (homOfLE (h.trans hW)) c.leftGenerator) := by
  obtain ⟨W₁, V, P, hxW₁, hW₁, hV, hs⟩ := s.2 x hx
  obtain ⟨g, h, hle, hxg, hgW, hhV⟩ := c.exists_basicOpen_mem (hW hx) hxW₁ (hV hxW₁)
  let c' := c.basicOpen g h hle
  obtain ⟨b, hb⟩ := c'.exists_passes (restrictOperators Y hhV P)
  have hsg : (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.map
      (homOfLE (hgW.trans hW₁)).op s = toGerms (P := (differentialOperatorSheaf Y).obj)
        (f := f.left.base) hle (restrictOperators Y hhV P) :=
    Subtype.ext (funext fun y => (hs y.1 (hgW y.2)).trans
      (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf Y).obj (homOfLE hhV)
        (f.left.base y.1) (hle y.2) P).symm)
  refine ⟨X.left.basicOpen g, hgW.trans hW₁, b, hxg, fun l => ?_, ?_, ?_⟩
  · have e := hb.1 l
    rw [c.ops_basicOpen g h hle l] at e
    exact e
  · rw [hsg]
    refine Eq.trans ?_ hb.2.1
    exact (transferBimodule f).overInverseImage_act_toGerms hsheaf (fun _ hy => hy) hle
      (restrictOperators Y hhV P) (pullbackOperator f _)
  · rw [hsg, c.leftGenerator_basicOpen g h hle]
    exact ((formRelativeAction f).smul_toGerms hle (restrictOperators Y hhV P) _).trans
      (c'.act_leftGenerator_eq_rightMul hb)

end FibreChart

end ClassicalLanglands.SixOperations
