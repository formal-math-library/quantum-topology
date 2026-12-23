import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Invertible
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.PullbackSection
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.TwistScalar

/-!
# Generators of the two sides of the twist formula

Resolutions of the six modules entering the formula for `D(E ⊗ L)` over an affine open give
generators there of both of its sides. We record how these change with the resolutions.

## Main definitions

* `AlgebraicGeometry.DetCohomology.lineGen`: the generator of `D(E)` at a resolution.
* `AlgebraicGeometry.DetCohomology.TwistResolutions.genSource`, `genTarget`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E E' : (Total f S).Modules} {V W : S.left.affineOpens}

/-- The generator of the determinant line at a resolution: the section with value one there. -/
def lineGen (a : Resolution E V) : Γ(detCohomology f S E, V.1) :=
  show sections E V.1 from generator a le_rfl

/-- The section with value one at a resolution is a generator. -/
theorem isGenerator_lineGen (a : Resolution E V) :
    IsGenerator (detCohomology f S E) (lineGen a) :=
  isGenerator_generator a

/-- A section over the open of a resolution with value one there is the generator. -/
theorem eq_lineGen {ω : Γ(detCohomology f S E, V.1)} {a : Resolution E V}
    (h : value ω V le_rfl a = 1) : ω = lineGen a := by
  refine Subtype.ext (funext₂ fun p b => ?_)
  show _ = transition (a.restrict p.2).res b.res
  let η : sections E V.1 := ω
  have hp : η.1 p (a.restrict p.2) = 1 :=
    (η.2.1 V p.1 le_rfl p.2 a).symm.trans
      ((congrArg (resFun p.2) h).trans (map_one _))
  exact (sections_apply η p.2 (a.restrict p.2) b).trans ((congrArg (_ * ·) hp).trans (mul_one _))

/-- The generators restrict to the generators. -/
theorem res_lineGen (a : Resolution E V) (h : W.1 ≤ V.1) :
    (detCohomology f S E).res h (lineGen a) = lineGen (a.restrict h) :=
  eq_lineGen (generator_apply_self a le_rfl h)

/-- The generators at two resolutions differ by the transition between them. -/
theorem lineGen_eq_smul (a b : Resolution E V) :
    lineGen a = transition a.res b.res • lineGen b := by
  obtain ⟨r, hr⟩ := (bijective_smul_generator (V := V.1) b le_rfl).2 (generator a le_rfl)
  have e := congrFun (congrFun (congrArg Subtype.val hr) ⟨V, le_rfl⟩) b
  have h1 := generator_apply_self b le_rfl (le_refl V.1)
  rw [Resolution.restrict_self] at h1
  rw [smul_apply, h1, mul_one] at e
  have e' : resFun (le_refl V.1) r = r :=
    ConcreteCategory.congr_hom (S.left.presheaf.map_id (op V.1)) r
  rw [e'] at e
  have e'' : (generator a (le_refl V.1)).1 ⟨V, le_rfl⟩ b = transition a.res b.res :=
    congrArg (fun c : Resolution E V => transition c.res b.res) a.restrict_self
  rw [e''] at e
  subst e
  exact hr.symm

/-- An isomorphism carries the generator at a resolution to that at its image. -/
theorem detCohomologyMap_app_lineGen (e : E ≅ E') {a : Resolution E V} {b : Resolution E' V}
    (h : b.toFrame = a.toFrame.map e.hom) :
    (detCohomologyMap e).app V.1 (lineGen a) = lineGen b := by
  refine eq_lineGen ?_
  show value (lineGen a) V le_rfl (b.map e.symm) = 1
  have hb : b.map e.symm = a := by
    have hf : (b.map e.symm).toFrame = a.toFrame := by
      show b.toFrame.map e.inv = _
      rw [h]
      exact Frame.ext rfl rfl HEq.rfl (heq_of_eq (funext fun i => mapCochain₀_hom_inv e.symm _))
        (heq_of_eq (funext fun j => mapCochain₁_hom_inv e.symm _))
    cases a
    exact Resolution.ext (congrArg Frame.rank₀ hf) (congrArg Frame.rank₁ hf)
      (by cases hf; rfl) (by cases hf; rfl) (by cases hf; rfl)
  rw [hb]
  show transition (a.restrict le_rfl).res a.res = 1
  rw [a.restrict_self]
  exact transition_self _

/-- A base change map carries the pulled back generator at a resolution to the generator at its
pullback. -/
theorem app_lineGen_of_isDetBaseChange {φ : S' ⟶ S}
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)}
    (hβ : IsDetBaseChange φ E β) {a : Resolution E V} {V' : S'.left.affineOpens}
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1)
    {b : Resolution ((Scheme.Modules.pullback (totalMap f φ)).obj E) V'}
    (hb : b.toFrame = a.toFrame.pullback φ h) :
    β.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left _ h (lineGen a)) = lineGen b := by
  refine eq_lineGen ?_
  rw [app_pullbackSection]
  show value (((pullbackPushforwardAdjunction φ.left).homEquiv _ _ β).app V.1 (lineGen a)) V'
    (h.trans le_rfl) b = 1
  cases subsingleton_or_nontrivial Γ(S'.left, V'.1)
  · exact Subsingleton.elim _ _
  have hd : IsTransition (a.toFrame.pullback φ h) b.toFrame 1 := by
    have := isTransition_transition b.isQuasiIso_self b.isQuasiIso_self
    rw [transition_self] at this
    rwa [← hb]
  have h1 : value (lineGen a) V le_rfl a = 1 := by
    show transition (a.restrict le_rfl).res a.res = 1
    rw [a.restrict_self]
    exact transition_self _
  refine (hβ V.1 (lineGen a) V le_rfl V' h a b 1 hd).trans ?_
  rw [h1, map_one, mul_one]

/-- A base change map followed by an identification carries the pulled back generator at a
resolution to the generator at the identified pullback. -/
theorem app_lineGen_of_isDetBaseChangeTo {φ : S' ⟶ S} {E' : (Total f S').Modules}
    {u : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E'}
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶ detCohomology f S' E'}
    (hβ : IsDetBaseChangeTo φ E u β) {a : Resolution E V} {V' : S'.left.affineOpens}
    (h : V'.1 ≤ φ.left ⁻¹ᵁ V.1) {b : Resolution E' V'}
    (hb : b.toFrame = (a.toFrame.pullback φ h).map u) :
    β.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left _ h (lineGen a)) = lineGen b := by
  obtain ⟨v, β₀, rfl, hβ₀, rfl⟩ := hβ
  have hb' : (b.map v.symm).toFrame = a.toFrame.pullback φ h := by
    show b.toFrame.map v.inv = _
    rw [hb]
    exact Frame.ext rfl rfl HEq.rfl (heq_of_eq (funext fun i => mapCochain₀_hom_inv v.symm _))
      (heq_of_eq (funext fun j => mapCochain₁_hom_inv v.symm _))
  refine (congrArg ((detCohomologyMap v).app V'.1)
    (app_lineGen_of_isDetBaseChange hβ₀ h hb')).trans (detCohomologyMap_app_lineGen v ?_)
  show b.toFrame = (b.toFrame.map v.inv).map v.hom
  exact Frame.ext rfl rfl HEq.rfl
    (heq_of_eq (funext fun i => (mapCochain₀_hom_inv v _).symm))
    (heq_of_eq (funext fun j => (mapCochain₁_hom_inv v _).symm))

/-! ### The generators of the two sides -/

namespace TwistResolutions

variable {E L : (Total f S).Modules} {r : ℕ} (a b : TwistResolutions E L r V)

/-- The generator of `D(E ⊗ L) ⊗ D(O)^r` of six resolutions. -/
def genSource : Γ(Scheme.Modules.tensorObj (detCohomology f S (Scheme.Modules.tensorObj E L))
    (tensorPower (detCohomology f S (structureModule (Total f S))) r), V.1) :=
  tmul (lineGen a.twist) (powSection (lineGen a.unit) r)

/-- The generator of `D(E) ⊗ D(L)^r ⊗ W(det E, L)` of six resolutions. -/
def genTarget : Γ(Scheme.Modules.tensorObj (Scheme.Modules.tensorObj (detCohomology f S E)
    (tensorPower (detCohomology f S L) r)) (weilPairing (Scheme.Modules.det E r) L), V.1) :=
  tmul (tmul (lineGen a.bundle) (powSection (lineGen a.line) r))
    (show Γ(weilPairing (Scheme.Modules.det E r) L, V.1) from
      tmul (tmul (tmul (lineGen a.detTwist) (isGenerator_lineGen a.det).dualSection)
        (isGenerator_lineGen a.line).dualSection) (lineGen a.unit))

theorem isGenerator_genSource : IsGenerator _ a.genSource :=
  (isGenerator_lineGen a.twist).tmul ((isGenerator_lineGen a.unit).powSection r)

theorem isGenerator_genTarget : IsGenerator _ a.genTarget :=
  ((isGenerator_lineGen a.bundle).tmul ((isGenerator_lineGen a.line).powSection r)).tmul
    ((((isGenerator_lineGen a.detTwist).tmul
      (isGenerator_lineGen a.det).isGenerator_dualSection).tmul
        (isGenerator_lineGen a.line).isGenerator_dualSection).tmul (isGenerator_lineGen a.unit))

/-- The generators of the left side restrict. -/
theorem res_genSource (h : W.1 ≤ V.1) :
    Scheme.Modules.res _ h a.genSource = (a.restrict h).genSource :=
  (res_tmul h _ _).trans (congrArg₂ tmul (res_lineGen a.twist h)
    ((res_powSection h r).trans (congrArg (powSection · r) (res_lineGen a.unit h))))

/-- Dual generators of equal generators are equal. -/
theorem dualSection_congr {Y : Scheme.{u}} {M : Y.Modules} {U : Y.Opens} {e e' : Γ(M, U)}
    (he : IsGenerator M e) (he' : IsGenerator M e') (h : e = e') :
    he.dualSection = he'.dualSection := by
  subst h
  rfl

/-- The generators of the right side restrict. -/
theorem res_genTarget (h : W.1 ≤ V.1) :
    Scheme.Modules.res _ h a.genTarget = (a.restrict h).genTarget := by
  refine (res_tmul h _ _).trans (congrArg₂ tmul ((res_tmul h _ _).trans ?_) ?_)
  · exact congrArg₂ tmul (res_lineGen a.bundle h)
      ((res_powSection h r).trans (congrArg (powSection · r) (res_lineGen a.line h)))
  · refine (res_tmul h _ _).trans (congrArg₂ tmul ((res_tmul h _ _).trans ?_) (res_lineGen a.unit h))
    refine congrArg₂ tmul ((res_tmul h _ _).trans ?_) ?_
    · exact congrArg₂ tmul (res_lineGen a.detTwist h)
        (((isGenerator_lineGen a.det).res_dualSection h).trans
          (dualSection_congr _ _ (res_lineGen a.det h)))
    · exact ((isGenerator_lineGen a.line).res_dualSection h).trans
        (dualSection_congr _ _ (res_lineGen a.line h))

/-- The change of the generators of the left side. -/
theorem genSource_eq_smul : a.genSource = (transition a.twist.res b.twist.res *
    transition a.unit.res b.unit.res ^ r) • b.genSource := by
  rw [genSource, lineGen_eq_smul a.twist b.twist, lineGen_eq_smul a.unit b.unit, powSection_smul,
    smul_tmul_left, tmul_smul_right, smul_smul]
  rfl

/-- The change of the generators of the right side, the two inverses given. -/
theorem genTarget_eq_smul {uK uL : Γ(S.left, V.1)}
    (hK : uK * transition a.det.res b.det.res = 1)
    (hL : uL * transition a.line.res b.line.res = 1) :
    a.genTarget = (transition a.bundle.res b.bundle.res * transition a.line.res b.line.res ^ r *
      (transition a.detTwist.res b.detTwist.res * uK * uL *
        transition a.unit.res b.unit.res)) • b.genTarget := by
  have eK : (isGenerator_lineGen a.det).dualSection =
      uK • (isGenerator_lineGen b.det).dualSection :=
    (dualSection_congr _ ((isGenerator_lineGen b.det).smul (IsUnit.of_mul_eq_one_right uK hK))
      (lineGen_eq_smul a.det b.det)).trans
        ((isGenerator_lineGen b.det).dualSection_smul hK _)
  have eL : (isGenerator_lineGen a.line).dualSection =
      uL • (isGenerator_lineGen b.line).dualSection :=
    (dualSection_congr _ ((isGenerator_lineGen b.line).smul (IsUnit.of_mul_eq_one_right uL hL))
      (lineGen_eq_smul a.line b.line)).trans
        ((isGenerator_lineGen b.line).dualSection_smul hL _)
  rw [genTarget, eK, eL, lineGen_eq_smul a.bundle b.bundle, lineGen_eq_smul a.line b.line,
    lineGen_eq_smul a.detTwist b.detTwist, lineGen_eq_smul a.unit b.unit]
  simp only [powSection_smul, smul_tmul_left, tmul_smul_right, smul_smul]
  show _ • _ = _ • genTarget b
  rw [genTarget]
  refine congrArg (· • _) ?_
  ring

end TwistResolutions

end AlgebraicGeometry.DetCohomology
