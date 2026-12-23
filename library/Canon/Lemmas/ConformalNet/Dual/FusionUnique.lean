/-
Uniqueness of the fusion of two defects.
-/
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.Dual.Continuations
import Canon.Lemmas.ConformalNet.Dual.GluingUnique
import Canon.Lemmas.ConformalNet.Dual.VacuumUnique
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.VonNeumann.NormalHom.Factorisation
import Canon.Lemmas.ConformalNet.Dual.DefectIso

/-!
# Uniqueness of the fusion of defects

Two fusions of the same defects over a conformal middle net are isomorphic by an isomorphism that
matches the two maps. On the standard interval both are the algebra generated on the fusion of two
vacuum sectors, and these fusions are the same; any other interval embeds into the standard one,
with one of the two orientations, and the two maps are natural.

## Main results

* `ConformalNet.BicolouredNet.Fusion.exists_iso`: the isomorphism.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.BicolouredNet.Fusion

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval Sector

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F F' : BicolouredNet A C}

/-- `h` matches the maps of two fusions on `I`. -/
private def Matches (φ : Fusion D E F) (φ' : Fusion D E F') (I : BiInterval)
    (h : NormalStarAlgHom (F.alg I).alg (F'.alg I).alg) : Prop :=
  (∀ x, h (φ.left I x) = φ'.left I x) ∧ ∀ y, h (φ.right I y) = φ'.right I y

/-- Two normal homomorphisms that agree on the two maps of a fusion are equal. -/
theorem hom_ext (φ : Fusion D E F) {I : BiInterval} {M : VonNeumannAlgCat.{0}}
    {g g' : NormalStarAlgHom (F.alg I).alg M.alg} (hl : ∀ x, g (φ.left I x) = g' (φ.left I x))
    (hr : ∀ y, g (φ.right I y) = g' (φ.right I y)) : g = g' := by
  refine NormalStarAlgHom.ext fun z => Subtype.ext (DFunLike.congr_fun
    (IsNormalMap.eq_of_eqOn_generators ((φ.generate I).2 (subset_generated _)) g.rep g'.rep
      g.isNormalMap_rep g'.isNormalMap_rep ?_) z)
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · exact ⟨φ.left I x, rfl, congrArg Subtype.val (hl x)⟩
  · exact ⟨φ.right I y, rfl, congrArg Subtype.val (hr y)⟩

/-- The standard interval: both are realised on one space. -/
private theorem exists_matches_standard (hB : B.IsConformal) (φ : Fusion D E F)
    (φ' : Fusion D E F') : ∃ h, Matches φ φ' standard h := by
  obtain ⟨H, K, hH, hK, G, π, -, hn, h₁, h₂⟩ := φ.realised
  obtain ⟨H', K', hH', hK', G', π', hinj, hn', h₁', h₂'⟩ := φ'.realised
  obtain ⟨U, hu, hul⟩ := hH.exists_unitary_halves hH'
  obtain ⟨V, hv, hvl⟩ := hK.exists_unitary_halves hK'
  obtain ⟨e, hef, hes⟩ := G.exists_transport_both G' U
    (map_black_gluing U hu hul hB) V
    (map_white_gluing V hv hvl hB)
  let σ := e.conjStarAlgEquiv.toStarAlgHom.comp π
  have hσ : IsNormalMap fun z => σ z := by
    have h := hn.compress (e.symm.toContinuousLinearEquiv : G'.space →L[ℂ] G.space)
      e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [e.symm.adjoint_eq_symm] at h
  have hleft : ∀ x, σ (φ.left standard x) = π' (φ'.left standard x) := fun x => by
    refine G'.actsOnFirst_unique (upper_comp_mem_boundedVectors G' x) (hef _ _ _ (fun v => ?_)
      (h₁ x)) (h₁' x)
    rw [← H.upper_incl isUpper_leftPart isUpper_standard le_rfl
        (by norm_num [standard, leftPart]),
      ← H'.upper_incl isUpper_leftPart isUpper_standard le_rfl
        (by norm_num [standard, leftPart])]
    exact hu _ v
  have hright : ∀ y, σ (φ.right standard y) = π' (φ'.right standard y) := fun y => by
    refine G'.actsOnSecond_unique (hes _ _ _ (fun v => ?_) (h₂ y)) (h₂' y)
    rw [← K.upper_incl isUpper_rightPart isUpper_standard
        (by norm_num [standard, rightPart]) le_rfl,
      ← K'.upper_incl isUpper_rightPart isUpper_standard
        (by norm_num [standard, rightPart]) le_rfl]
    exact hv _ v
  obtain ⟨κ, hκ⟩ := IsNormalMap.exists_hom_comp_eq ((φ.generate standard).2 (subset_generated _))
    σ hσ π' hn' hinj (by
      rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨φ.left standard x, rfl, _, hleft x⟩
      · exact ⟨φ.right standard y, rfl, _, hright y⟩)
  exact ⟨κ, fun x => hinj ((hκ _).trans (hleft x)), fun y => hinj ((hκ _).trans (hright y))⟩

/-- The standard interval with the other orientation follows by the identity of the coordinate. -/
private theorem exists_matches_reverse (φ : Fusion D E F) (φ' : Fusion D E F')
    {h : NormalStarAlgHom (F.alg standard).alg (F'.alg standard).alg}
    (hh : Matches φ φ' standard h) : ∃ k, Matches φ φ' standard.reverse k := by
  have hp : ¬ (flipBack standard).IsPreserving :=
    show ¬ (false = true) from Bool.false_ne_true
  have ho := (F'.map_oriented standard.flip).comp
    ((IsOrientedHom.of_hom h).comp (F.map_oriented (flipBack standard))
      (r := (flipBack standard).IsPreserving) (Iff.of_eq (true_iff _)).symm) (r := True)
    ⟨fun _ => iff_of_false (not_isPreserving_flip _) hp, fun _ => trivial⟩
  have hb : ∀ z, F.map (flipBack standard) (F.map standard.flip z) = z := fun z =>
    (F.map_comp _ _ z).symm.trans (F.map_id _ z)
  refine ⟨ho.toNormalStarAlgHom trivial, fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := D.map_flip_surjective standard.leftPart x
    show F'.map standard.flip (h (F.map (flipBack standard) (φ.left standard.reverse _))) =
      φ'.left standard.reverse _
    refine Eq.trans ?_ (φ'.left_natural _ _ (isLeftContinuation_flip standard) x).symm
    refine congrArg (F'.map standard.flip) (Eq.trans (congrArg h ?_) (hh.1 x))
    exact (congrArg (F.map (flipBack standard))
      (φ.left_natural _ _ (isLeftContinuation_flip standard) x)).trans (hb _)
  · obtain ⟨y, rfl⟩ := E.map_flip_surjective standard.rightPart y
    show F'.map standard.flip (h (F.map (flipBack standard) (φ.right standard.reverse _))) =
      φ'.right standard.reverse _
    refine Eq.trans ?_ (φ'.right_natural _ _ (isRightContinuation_flip standard) y).symm
    refine congrArg (F'.map standard.flip) (Eq.trans (congrArg h ?_) (hh.2 y))
    exact (congrArg (F.map (flipBack standard))
      (φ.right_natural _ _ (isRightContinuation_flip standard) y)).trans (hb _)

/-- An interval follows every one into which it embeds with its orientation. -/
private theorem exists_matches_of_emb (φ : Fusion D E F) (φ' : Fusion D E F') {I J : BiInterval}
    (f : Emb I J) (hf : f.IsPreserving) {h : NormalStarAlgHom (F.alg J).alg (F'.alg J).alg}
    (hh : Matches φ φ' J h) : ∃ k, Matches φ φ' I k := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  let a := (F.map_oriented f).toNormalStarAlgHom hf
  let b := (F'.map_oriented f).toNormalStarAlgHom hf
  have hl : ∀ x, h (F.map f (φ.left I x)) = F'.map f (φ'.left I x) := fun x =>
    ((congrArg h (φ.left_natural f f₁ hf₁ x).symm).trans (hh.1 _)).trans
      (φ'.left_natural f f₁ hf₁ x)
  have hr : ∀ y, h (F.map f (φ.right I y)) = F'.map f (φ'.right I y) := fun y =>
    ((congrArg h (φ.right_natural f f₂ hf₂ y).symm).trans (hh.2 _)).trans
      (φ'.right_natural f f₂ hf₂ y)
  have hbi : Function.Injective b.rep := Subtype.val_injective.comp (F'.map_injective f)
  obtain ⟨κ, hκ⟩ := IsNormalMap.exists_hom_comp_eq ((φ.generate I).2 (subset_generated _))
    (h.comp a).rep (h.comp a).isNormalMap_rep b.rep b.isNormalMap_rep hbi (by
      rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨φ.left I x, rfl, _, congrArg Subtype.val (hl x)⟩
      · exact ⟨φ.right I y, rfl, _, congrArg Subtype.val (hr y)⟩)
  exact ⟨κ, fun x => hbi ((hκ _).trans (congrArg Subtype.val (hl x))),
    fun y => hbi ((hκ _).trans (congrArg Subtype.val (hr y)))⟩

/-- On every interval a homomorphism matches two fusions. -/
private theorem exists_matches (hB : B.IsConformal) (φ : Fusion D E F) (φ' : Fusion D E F')
    (I : BiInterval) : ∃ h, Matches φ φ' I h := by
  obtain ⟨h, hh⟩ := exists_matches_standard hB φ φ'
  cases hp : I.positive
  · obtain ⟨k, hk⟩ := exists_matches_reverse φ φ' hh
    obtain ⟨f⟩ := I.nonempty_emb (J := standard.reverse) (le_refl (-1 : ℝ)) (le_refl (1 : ℝ))
    exact exists_matches_of_emb φ φ' f hp hk
  · obtain ⟨f⟩ := I.nonempty_emb (J := standard) (le_refl (-1 : ℝ)) (le_refl (1 : ℝ))
    exact exists_matches_of_emb φ φ' f hp hh

/-- Matching homomorphisms are natural in every embedding. -/
private theorem matches_natural (φ : Fusion D E F) (φ' : Fusion D E F')
    {g : ∀ I, NormalStarAlgHom (F.alg I).alg (F'.alg I).alg}
    (hg : ∀ I, Matches φ φ' I (g I)) {I J : BiInterval} (f : Emb I J) (z : (F.alg I).Elements) :
    g J (F.map f z) = F'.map f (g I z) := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  -- follow with an injective map that makes the composite multiplicative
  obtain ⟨L, t, ht⟩ : ∃ (L : BiInterval) (t : Emb J L), (t.IsPreserving ↔ f.IsPreserving) := by
    by_cases hf : f.IsPreserving
    · exact ⟨J, Emb.id J, iff_of_true rfl hf⟩
    · exact ⟨J.reverse, J.flip, iff_of_false (not_isPreserving_flip J) hf⟩
  have h₁ := (F'.map_oriented t).comp ((IsOrientedHom.of_hom (g J)).comp (F.map_oriented f)
    (r := f.IsPreserving) (Iff.of_eq (true_iff _)).symm) (r := True) (iff_of_true trivial ht)
  have h₂ := (F'.map_oriented t).comp ((F'.map_oriented f).comp (IsOrientedHom.of_hom (g I))
    (r := f.IsPreserving) (Iff.of_eq (iff_true _)).symm) (r := True) (iff_of_true trivial ht)
  refine F'.map_injective t (congrArg (fun k => k z) (φ.hom_ext
    (g := h₁.toNormalStarAlgHom trivial) (g' := h₂.toNormalStarAlgHom trivial)
    (fun x => congrArg (F'.map t) ?_) fun y => congrArg (F'.map t) ?_))
  · exact ((congrArg (g J) (φ.left_natural f f₁ hf₁ x).symm).trans ((hg J).1 _)).trans
      ((φ'.left_natural f f₁ hf₁ x).trans (congrArg (F'.map f) ((hg I).1 x).symm))
  · exact ((congrArg (g J) (φ.right_natural f f₂ hf₂ y).symm).trans ((hg J).2 _)).trans
      ((φ'.right_natural f f₂ hf₂ y).trans (congrArg (F'.map f) ((hg I).2 y).symm))

/-- **Fusion of defects is unique**: two fusions of the same defects over a conformal net are
isomorphic by an isomorphism that matches their maps. -/
theorem exists_iso (hB : B.IsConformal) (φ : Fusion D E F) (φ' : Fusion D E F') :
    ∃ κ : DefectIso F F', (∀ I x, κ.hom I (φ.left I x) = φ'.left I x) ∧
      ∀ I y, κ.hom I (φ.right I y) = φ'.right I y := by
  choose g hg using exists_matches hB φ φ'
  choose g' hg' using exists_matches hB φ' φ
  have hbij : ∀ I, Function.Bijective (g I).toStarAlgHom := fun I => by
    have h₁ : (g' I).comp (g I) = NormalStarAlgHom.id _ := φ.hom_ext
      (fun x => (congrArg (g' I) ((hg I).1 x)).trans ((hg' I).1 x))
      fun y => (congrArg (g' I) ((hg I).2 y)).trans ((hg' I).2 y)
    have h₂ : (g I).comp (g' I) = NormalStarAlgHom.id _ := φ'.hom_ext
      (fun x => (congrArg (g I) ((hg' I).1 x)).trans ((hg I).1 x))
      fun y => (congrArg (g I) ((hg' I).2 y)).trans ((hg I).2 y)
    exact Function.bijective_iff_has_inverse.2
      ⟨g' I, fun z => congrArg (fun k => k z) h₁, fun z => congrArg (fun k => k z) h₂⟩
  refine ⟨⟨g, hbij, matches_natural φ φ' hg, fun {K I} w x => ?_, fun {K I} w x => ?_⟩,
    fun I => (hg I).1, fun I => (hg I).2⟩
  · let w' : WhiteEmb K I.leftPart :=
      ⟨⟨fun u => ⟨w.toFun u, (w.toFun u).2.1,
        (w.neg u).le.trans (show (0 : ℝ) ≤ 1 / 3 by norm_num)⟩, w.toEmb.exists_extension⟩, w.neg⟩
    exact ((congrArg (g I) (φ.left_white w w' (fun _ => rfl) x).symm).trans ((hg I).1 _)).trans
      (φ'.left_white w w' (fun _ => rfl) x)
  · let w' : BlackEmb K I.rightPart :=
      ⟨⟨fun u => ⟨w.toFun u, (show (-(1 / 3) : ℝ) ≤ 0 by norm_num).trans (w.pos u).le,
        (w.toFun u).2.2⟩, w.toEmb.exists_extension⟩, w.pos⟩
    exact ((congrArg (g I) (φ.right_black w w' (fun _ => rfl) x).symm).trans ((hg I).2 _)).trans
      (φ'.right_black w w' (fun _ => rfl) x)

end ConformalNet.BicolouredNet.Fusion
