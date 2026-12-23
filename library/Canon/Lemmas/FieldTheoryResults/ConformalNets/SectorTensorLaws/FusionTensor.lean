/-
Fusion of defects commutes with tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.FusionTensor.Realised
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorDefectAxioms
import Canon.Lemmas.ConformalNet.Dual.FusionUnique

/-!
# Fusion of defects commutes with tensor products

If `F` is a fusion of `D` and `E` and `F'` one of `D'` and `E'`, the tensor product of `F` and
`F'` is a fusion of the tensor products of `D`, `D'` and of `E`, `E'`, by the tensor products of
the maps of the two fusions. So any other fusion of the tensor products is isomorphic to it by
exactly one isomorphism matching the maps. This is the comparison that makes fusion of defects
monoidal.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fusion_tensor`: the tensor product of fusions is a fusion.
* `FieldTheoryResults.ConformalNets.existsUnique_iso_fusion_tensor`: the comparison isomorphism.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- Two homomorphisms of algebras have a tensor product. -/
theorem exists_isTensorMap_hom {M N R M' N' R' : VonNeumannAlgCat.{0}}
    {e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg)}
    {e' : NormalStarAlgHom R'.alg (spatialTensor M'.alg N'.alg)}
    (he : Function.Bijective e.toStarAlgHom) (he' : Function.Bijective e'.toStarAlgHom)
    (ρ : NormalStarAlgHom M.alg M'.alg) (θ : NormalStarAlgHom N.alg N'.alg) :
    ∃ Φ : NormalStarAlgHom R.alg R'.alg, IsTensorMap e e' ρ θ Φ := by
  obtain ⟨ι, -, hι'⟩ := e'.exists_inverse he'
  have hforth : ∀ w, e' (ι w) = w := fun w => congrArg (fun f => f w) hι'
  obtain ⟨T, hl, hr⟩ := NormalStarAlgHom.exists_tensor ρ θ
  exact ⟨ι.comp (T.comp e), fun z x hz => (hforth _).trans ((congrArg T hz).trans (hl x)),
    fun z y hz => (hforth _).trans ((congrArg T hz).trans (hr y)), he, he'⟩

variable {A A' B B' C C' P Q R : Net} {τ : Net.TensorProduct A A' P}
  {σ : Net.TensorProduct B B' Q} {ρ : Net.TensorProduct C C' R}
  {D : BicolouredNet A B} {D' : BicolouredNet A' B'} {E : BicolouredNet B C}
  {E' : BicolouredNet B' C'} {DD : BicolouredNet P Q} {EE : BicolouredNet Q R}
  {F : BicolouredNet A C} {F' : BicolouredNet A' C'} {FF G : BicolouredNet P R}
  [TopologicalSpace.SeparableSpace (D.alg BiInterval.standard).space]
  [TopologicalSpace.SeparableSpace (D'.alg BiInterval.standard).space]
  [TopologicalSpace.SeparableSpace (E.alg BiInterval.standard).space]
  [TopologicalSpace.SeparableSpace (E'.alg BiInterval.standard).space]

/-- **A tensor product of fusions is a fusion of the tensor products**, by the tensor products of
their maps. -/
theorem exists_fusion_tensor (hB : B.IsConformal) (hB' : B'.IsConformal)
    (χD : BicolouredNet.TensorProduct τ σ D D' DD) (χE : BicolouredNet.TensorProduct σ ρ E E' EE)
    (χ : BicolouredNet.TensorProduct τ ρ F F' FF) (φ : BicolouredNet.Fusion D E F)
    (φ' : BicolouredNet.Fusion D' E' F') :
    ∃ Ψ : BicolouredNet.Fusion DD EE FF, ∀ I,
      IsTensorMap (χD.iso I.leftPart) (χ.iso I) (φ.left I) (φ'.left I) (Ψ.left I) ∧
        IsTensorMap (χE.iso I.rightPart) (χ.iso I) (φ.right I) (φ'.right I) (Ψ.right I) := by
  choose l hl using fun I => exists_isTensorMap_hom (χD.bijective I.leftPart) (χ.bijective I)
    (φ.left I) (φ'.left I)
  choose r hr using fun I => exists_isTensorMap_hom (χE.bijective I.rightPart) (χ.bijective I)
    (φ.right I) (φ'.right I)
  refine ⟨{
    left := l
    right := r
    left_natural := fun {I J} f f' hf z => ?_
    right_natural := fun {I J} f f' hf z => ?_
    left_white := fun {J I} g g' hg z => ?_
    right_black := fun {J I} g g' hg z => ?_
    generate := fun I => ⟨?_, fun S hS w hw => ?_⟩
    realised := exists_realised_tensor hB hB' χD χE χ φ φ' (hl _) (hr _) },
    fun I => ⟨hl I, hr I⟩⟩
  · exact IsTensorMap.natural (χD.bijective I.leftPart) (χ.bijective J)
      (p := f.IsPreserving) (DD.map_oriented f') (FF.map_oriented f)
      ⟨χD.map_left f', χD.map_right f'⟩ ⟨χ.map_left f, χ.map_right f⟩ (hl J) (hl I)
      (φ.left_natural f f' hf) (φ'.left_natural f f' hf) z
  · exact IsTensorMap.natural (χE.bijective I.rightPart) (χ.bijective J)
      (p := f.IsPreserving) (EE.map_oriented f') (FF.map_oriented f)
      ⟨χE.map_left f', χE.map_right f'⟩ ⟨χ.map_left f, χ.map_right f⟩ (hr J) (hr I)
      (φ.right_natural f f' hf) (φ'.right_natural f f' hf) z
  · have hp : g.IsPreserving ↔ g'.IsPreserving := iff_congr
      ⟨fun h a b hab => show (g'.toFun a : ℝ) < g'.toFun b by
          rw [hg, hg]; exact h hab,
        fun h a b hab => show (g.toFun a : ℝ) < g.toFun b by
          rw [← hg, ← hg]; exact h hab⟩ Iff.rfl
    refine LinearMap.congr_fun (τ.hom_ext
      ((IsOrientedHom.of_hom (M := DD.alg I.leftPart) (N := FF.alg I) (l I)).comp
        (DD.white_oriented g')
        (hp.trans ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩))
      (FF.white_oriented g) (fun w x hw => (χ.bijective I).1 ?_)
      fun w y hw => (χ.bijective I).1 ?_) z
    · exact ((hl I).1 _ _ (χD.white_left g' w x hw)).trans
        ((congrArg (leftFactor _) (φ.left_white g g' hg x)).trans (χ.white_left g w x hw).symm)
    · exact ((hl I).2 _ _ (χD.white_right g' w y hw)).trans
        ((congrArg (rightFactor _) (φ'.left_white g g' hg y)).trans (χ.white_right g w y hw).symm)
  · have hp : g.IsPreserving ↔ g'.IsPreserving := iff_congr
      ⟨fun h a b hab => show (g'.toFun a : ℝ) < g'.toFun b by
          rw [hg, hg]; exact h hab,
        fun h a b hab => show (g.toFun a : ℝ) < g.toFun b by
          rw [← hg, ← hg]; exact h hab⟩ Iff.rfl
    refine LinearMap.congr_fun (ρ.hom_ext
      ((IsOrientedHom.of_hom (M := EE.alg I.rightPart) (N := FF.alg I) (r I)).comp
        (EE.black_oriented g')
        (hp.trans ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩))
      (FF.black_oriented g) (fun w x hw => (χ.bijective I).1 ?_)
      fun w y hw => (χ.bijective I).1 ?_) z
    · exact ((hr I).1 _ _ (χE.black_left g' w x hw)).trans
        ((congrArg (leftFactor _) (φ.right_black g g' hg x)).trans (χ.black_left g w x hw).symm)
    · exact ((hr I).2 _ _ (χE.black_right g' w y hw)).trans
        ((congrArg (rightFactor _) (φ'.right_black g g' hg y)).trans (χ.black_right g w y hw).symm)
  · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact (l I x).2
    · exact (r I y).2
  · refine χ.apply_mem (IsOrientedHom.of_hom (M := FF.alg I) (N := FF.alg I) (.id _)) S
      (fun x => ?_) (fun y => ?_) ⟨w, hw⟩
    · refine IsNormalMap.apply_mem_of_generators ((φ.generate I).2 (subset_generated _))
        (χ.embLeft I).rep (χ.embLeft I).isNormal S ?_ x
      rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨φ.left I a, rfl, hS (Or.inl ⟨χD.embLeft I.leftPart a, congrArg Subtype.val
          (χ.eq_embLeft ((hl I).1 _ a (χD.iso_inverse _)))⟩)⟩
      · exact ⟨φ.right I b, rfl, hS (Or.inr ⟨χE.embLeft I.rightPart b, congrArg Subtype.val
          (χ.eq_embLeft ((hr I).1 _ b (χE.iso_inverse _)))⟩)⟩
    · refine IsNormalMap.apply_mem_of_generators ((φ'.generate I).2 (subset_generated _))
        (χ.embRight I).rep (χ.embRight I).isNormal S ?_ y
      rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨φ'.left I a, rfl, hS (Or.inl ⟨χD.embRight I.leftPart a, congrArg Subtype.val
          (χ.eq_embRight ((hl I).2 _ a (χD.iso_inverse _)))⟩)⟩
      · exact ⟨φ'.right I b, rfl, hS (Or.inr ⟨χE.embRight I.rightPart b, congrArg Subtype.val
          (χ.eq_embRight ((hr I).2 _ b (χE.iso_inverse _)))⟩)⟩

/-- **The comparison**: a fusion of tensor products of defects is isomorphic to the tensor product
of the fusions, by exactly one isomorphism matching the maps. -/
theorem existsUnique_iso_fusion_tensor (hB : B.IsConformal) (hB' : B'.IsConformal)
    (hQ : Q.IsConformal) (χD : BicolouredNet.TensorProduct τ σ D D' DD)
    (χE : BicolouredNet.TensorProduct σ ρ E E' EE)
    (χ : BicolouredNet.TensorProduct τ ρ F F' FF) (φ : BicolouredNet.Fusion D E F)
    (φ' : BicolouredNet.Fusion D' E' F') (ψ : BicolouredNet.Fusion DD EE G) :
    ∃! κ : DefectIso G FF, ∀ I,
      IsTensorMap (χD.iso I.leftPart) (χ.iso I) (φ.left I) (φ'.left I)
        ((κ.hom I).comp (ψ.left I)) ∧
      IsTensorMap (χE.iso I.rightPart) (χ.iso I) (φ.right I) (φ'.right I)
        ((κ.hom I).comp (ψ.right I)) := by
  obtain ⟨Ψ, hΨ⟩ := exists_fusion_tensor hB hB' χD χE χ φ φ'
  obtain ⟨κ, hκl, hκr⟩ := ψ.exists_iso hQ Ψ
  have hl : ∀ I, (κ.hom I).comp (ψ.left I) = Ψ.left I := fun I =>
    NormalStarAlgHom.ext (hκl I)
  have hr : ∀ I, (κ.hom I).comp (ψ.right I) = Ψ.right I := fun I =>
    NormalStarAlgHom.ext (hκr I)
  refine ⟨κ, fun I => ⟨(hl I).symm ▸ (hΨ I).1, (hr I).symm ▸ (hΨ I).2⟩, fun κ' hκ' => ?_⟩
  have h : κ'.hom = κ.hom := funext fun I => ψ.hom_ext
    (fun x => congrArg (fun Φ : NormalStarAlgHom (DD.alg I.leftPart).alg (FF.alg I).alg => Φ x)
      (((hκ' I).1.hom_eq (χD.bijective _) (χ.bijective I) (hΨ I).1).trans (hl I).symm))
    fun y => congrArg (fun Φ : NormalStarAlgHom (EE.alg I.rightPart).alg (FF.alg I).alg => Φ y)
      (((hκ' I).2.hom_eq (χE.bijective _) (χ.bijective I) (hΨ I).2).trans (hr I).symm)
  obtain ⟨g, _, _, _, _⟩ := κ
  obtain ⟨g', _, _, _, _⟩ := κ'
  cases h
  rfl

end FieldTheoryResults.ConformalNets
