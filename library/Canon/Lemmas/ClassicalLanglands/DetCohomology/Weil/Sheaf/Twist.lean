import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Assembly.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.TwistGenerators

/-!
# The twist formula from its scalars

A family of scalars with the laws of `IsTwistScalar` gives, for a smooth projective curve, the
natural isomorphisms `D(E ⊗ L) ⊗ D(O)^r ≅ D(E) ⊗ D(L)^r ⊗ W(det E, L)`.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_twistResolutions`.
* `AlgebraicGeometry.DetCohomology.exists_isNaturalTwist_of_scalar`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E L : (Total f S).Modules} {r : ℕ}

/-- Mapping a frame by an isomorphism and back changes nothing. -/
theorem Frame.map_hom_map_inv {E E' : (Total f S).Modules} (e : E ≅ E') {V : S.left.Opens}
    (a : Frame E V) : (a.map e.hom).map e.inv = a :=
  Frame.ext rfl rfl HEq.rfl (heq_of_eq (funext fun _ => mapCochain₀_hom_inv e.symm _))
    (heq_of_eq (funext fun _ => mapCochain₁_hom_inv e.symm _))

/-- The images of six resolutions under isomorphisms of the bundle and of the line bundle. -/
def TwistResolutions.map {E' L' : (Total f S).Modules} {V : S.left.affineOpens}
    (a : TwistResolutions E L r V) (e : E ≅ E') (eL : L ≅ L') : TwistResolutions E' L' r V :=
  ⟨a.twist.map (tensorMapIso e eL), a.unit, a.bundle.map e, a.line.map eL,
    a.detTwist.map (tensorMapIso (detIso e r) eL), a.det.map (detIso e r)⟩

/-- The change of the scalar against the change of the generators. -/
theorem smul_genTarget_change {θ : TwistScalar f} (hθ : IsTwistScalar θ)
    (hE : IsLocallyFreeOfRank r E) (hL : IsInvertible L) {V : S.left.affineOpens}
    (a b : TwistResolutions E L r V) :
    θ S r E L hE hL V a • a.genTarget =
      (transition a.twist.res b.twist.res * transition a.unit.res b.unit.res ^ r) •
        θ S r E L hE hL V b • b.genTarget := by
  obtain ⟨uK, hK⟩ := (isUnit_transition a.det.res b.det.res).exists_left_inv
  obtain ⟨uL, hL'⟩ := (isUnit_transition a.line.res b.line.res).exists_left_inv
  rw [a.genTarget_eq_smul b hK hL', smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  cases subsingleton_or_nontrivial Γ(S.left, V.1)
  · exact Subsingleton.elim _ _
  have h := hθ.transition S r E L hE hL V a b _ _ _ _ _ _
    (isTransition_transition a.twist.isQuasiIso_self b.twist.isQuasiIso_self)
    (isTransition_transition a.unit.isQuasiIso_self b.unit.isQuasiIso_self)
    (isTransition_transition a.bundle.isQuasiIso_self b.bundle.isQuasiIso_self)
    (isTransition_transition a.line.isQuasiIso_self b.line.isQuasiIso_self)
    (isTransition_transition a.detTwist.isQuasiIso_self b.detTwist.isQuasiIso_self)
    (isTransition_transition a.det.isQuasiIso_self b.det.isQuasiIso_self)
  linear_combination (-(uK * uL)) * h +
    θ S r E L hE hL V b * transition a.twist.res b.twist.res *
      transition a.unit.res b.unit.res ^ r *
      (uL * transition a.line.res b.line.res) * hK +
    θ S r E L hE hL V b * transition a.twist.res b.twist.res *
      transition a.unit.res b.unit.res ^ r * hL'

variable [IsSmoothProjectiveCurve f]

/-- Near every point of the base the six modules have resolutions over a common affine open. -/
theorem exists_twistResolutions (hE : IsLocallyFreeOfRank r E) (hL : IsInvertible L)
    (x : S.left) :
    ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (TwistResolutions E L r V) := by
  have vE := hE.isVectorBundle
  have vL := hL.isVectorBundle
  have vK := hE.isInvertible_det.isVectorBundle
  obtain ⟨V₁, x₁, ⟨a₁⟩⟩ := exists_resolution_curve (vE.tensorObj vL) x
  obtain ⟨V₂, x₂, ⟨a₂⟩⟩ :=
    exists_resolution_curve (isVectorBundle_of_frames (M := structureModule (Total f S))
      fun _ => ⟨⊤, trivial, 1, _, isFrame_structureModule ⊤⟩) x
  obtain ⟨V₃, x₃, ⟨a₃⟩⟩ := exists_resolution_curve vE x
  obtain ⟨V₄, x₄, ⟨a₄⟩⟩ := exists_resolution_curve vL x
  obtain ⟨V₅, x₅, ⟨a₅⟩⟩ := exists_resolution_curve (vK.tensorObj vL) x
  obtain ⟨V₆, x₆, ⟨a₆⟩⟩ := exists_resolution_curve vK x
  obtain ⟨V, hV, hx, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
    (show x ∈ V₁.1 ⊓ (V₂.1 ⊓ (V₃.1 ⊓ (V₄.1 ⊓ (V₅.1 ⊓ V₆.1)))) from ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩)
  exact ⟨⟨V, hV⟩, hx, ⟨⟨a₁.restrict fun y hy => (hle hy).1, a₂.restrict fun y hy => (hle hy).2.1,
    a₃.restrict fun y hy => (hle hy).2.2.1, a₄.restrict fun y hy => (hle hy).2.2.2.1,
    a₅.restrict fun y hy => (hle hy).2.2.2.2.1, a₆.restrict fun y hy => (hle hy).2.2.2.2.2⟩⟩⟩

/-- The left side of the twist formula is a line bundle. -/
theorem isInvertible_twistSource (hE : IsLocallyFreeOfRank r E) (hL : IsInvertible L) :
    IsInvertible (Scheme.Modules.tensorObj (detCohomology f S (Scheme.Modules.tensorObj E L))
      (tensorPower (detCohomology f S (structureModule (Total f S))) r)) :=
  isInvertible_of_isGenerator fun x =>
    let ⟨V, hxV, ⟨a⟩⟩ := exists_twistResolutions hE hL x
    ⟨V.1, hxV, _, a.isGenerator_genSource⟩

/-- The isomorphism of the twist formula prescribed by the scalars. -/
theorem exists_twistIso {θ : TwistScalar f} (hθ : IsTwistScalar θ)
    (hE : IsLocallyFreeOfRank r E) (hL : IsInvertible L) :
    ∃ τ : Scheme.Modules.tensorObj (detCohomology f S (Scheme.Modules.tensorObj E L))
        (tensorPower (detCohomology f S (structureModule (Total f S))) r) ≅
      Scheme.Modules.tensorObj (Scheme.Modules.tensorObj (detCohomology f S E)
        (tensorPower (detCohomology f S L) r)) (weilPairing (Scheme.Modules.det E r) L),
      ∀ (V : S.left.affineOpens) (a : TwistResolutions E L r V),
        τ.hom.app V.1 a.genSource = θ S r E L hE hL V a • a.genTarget := by
  obtain ⟨τ, hτ, -⟩ := existsUnique_iso_of_generators
    (V := fun i : Σ V : S.left.affineOpens, TwistResolutions E L r V => i.1.1)
    (e := fun i => i.2.genSource) (e' := fun i => θ S r E L hE hL i.1 i.2 • i.2.genTarget)
    (top_unique fun x _ => by
      obtain ⟨V, hxV, ⟨a⟩⟩ := exists_twistResolutions hE hL x
      exact Opens.mem_iSup.2 ⟨⟨V, a⟩, hxV⟩)
    (fun i => i.2.isGenerator_genSource)
    (fun i => i.2.isGenerator_genTarget.smul (hθ.isUnit S r E L hE hL i.1 i.2))
    (fun ⟨V, a⟩ ⟨V', b⟩ x hx => by
      obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens hx
      let a' := a.restrict (W := ⟨W, hW⟩) (hle.trans inf_le_left)
      let b' := b.restrict (W := ⟨W, hW⟩) (hle.trans inf_le_right)
      refine ⟨W, hle, transition a'.twist.res b'.twist.res *
        transition a'.unit.res b'.unit.res ^ r, hxW, ?_, ?_⟩
      · rw [a.res_genSource (W := ⟨W, hW⟩), b.res_genSource (W := ⟨W, hW⟩)]
        exact a'.genSource_eq_smul b'
      · rw [res_smul, res_smul, a.res_genTarget (W := ⟨W, hW⟩), b.res_genTarget (W := ⟨W, hW⟩)]
        refine Eq.trans ?_ ((smul_genTarget_change hθ hE hL a' b').trans ?_)
        · exact congrArg (· • _) (hθ.restrict S r E L hE hL V ⟨W, hW⟩ a _).symm
        · exact congrArg (fun t => _ • t • _) (hθ.restrict S r E L hE hL V' ⟨W, hW⟩ b _))
  exact ⟨τ, fun V a => hτ ⟨V, a⟩⟩

omit [IsSmoothProjectiveCurve f] in
/-- The transposed map of determinants carries the dual generator to the dual generator. -/
theorem dualMap_app_lineGen {E' : (Total f S).Modules} (e : E ≅ E') {V : S.left.affineOpens}
    {a : Resolution E V} {b : Resolution E' V} (h : b.toFrame = a.toFrame.map e.hom) :
    (dualMap (detCohomologyMap e.symm)).app V.1 (isGenerator_lineGen a).dualSection =
      (isGenerator_lineGen b).dualSection :=
  (isGenerator_lineGen a).dualMap_app_dualSection (isGenerator_lineGen b)
    (detCohomologyMap_app_lineGen e.symm (by
      show a.toFrame = b.toFrame.map e.inv
      rw [h, Frame.map_hom_map_inv]))

omit [IsSmoothProjectiveCurve f] in
/-- Isomorphisms of the bundles carry the generators of the left side to one another. -/
theorem TwistResolutions.map_genSource {E' L' : (Total f S).Modules} (e : E ≅ E') (eL : L ≅ L')
    {V : S.left.affineOpens} (a : TwistResolutions E L r V) :
    (tensorMap (detCohomologyMap (tensorMapIso e eL))
        (𝟙 (tensorPower (detCohomology f S (structureModule (Total f S))) r))).app V.1
        a.genSource = (a.map e eL).genSource :=
  (tensorMap_app_tmul _ _ _ _).trans
    (congrArg (tmul · _) (detCohomologyMap_app_lineGen _ rfl))

omit [IsSmoothProjectiveCurve f] in
/-- Isomorphisms of the bundles carry the generators of the right side to one another. -/
theorem TwistResolutions.map_genTarget {E' L' : (Total f S).Modules} (e : E ≅ E') (eL : L ≅ L')
    {V : S.left.affineOpens} (a : TwistResolutions E L r V) :
    (tensorMap (tensorMap (detCohomologyMap e) (tensorPowerMap (detCohomologyMap eL) r))
        (weilPairingMap (detIso e r) eL)).app V.1 a.genTarget = (a.map e eL).genTarget := by
  refine (tensorMap_app_tmul _ _ _ _).trans (congrArg₂ tmul ((tensorMap_app_tmul _ _ _ _).trans ?_) ?_)
  · exact congrArg₂ tmul (detCohomologyMap_app_lineGen e rfl)
      ((tensorPowerMap_app_powSection _ r).trans
        (congrArg (powSection · r) (detCohomologyMap_app_lineGen eL rfl)))
  · refine (tensorMap_app_tmul _ _ _ _).trans (congrArg (tmul · _) ((tensorMap_app_tmul _ _ _ _).trans ?_))
    refine congrArg₂ tmul ((tensorMap_app_tmul _ _ _ _).trans ?_) (dualMap_app_lineGen eL rfl)
    exact congrArg₂ tmul (detCohomologyMap_app_lineGen _ rfl)
      (dualMap_app_lineGen (detIso e r) rfl)

omit [IsSmoothProjectiveCurve f] in
/-- An isomorphism out of a pullback carries dual generators back. -/
theorem dualMap_inv_app_dualSection {S' : Over (Spec (.of k))} {g : S'.left ⟶ S.left}
    {P : S.left.Modules} [P.IsQuasicoherent] {Q : S'.left.Modules}
    (β : (Scheme.Modules.pullback g).obj P ≅ Q) {U : S.left.Opens} {V' : S'.left.Opens}
    {h : V' ≤ g ⁻¹ᵁ U} {p : Γ(P, U)} (hp : IsGenerator P p) {q : Γ(Q, V')} (hq : IsGenerator Q q)
    (hβ : β.hom.app V' (Scheme.Modules.pullbackSectionHom g P h p) = q) :
    (dualPullback g P ≫ dualMap β.inv).app V'
        (Scheme.Modules.pullbackSectionHom g _ h hp.dualSection) = hq.dualSection := by
  show (dualMap β.inv).app V' ((dualPullback g P).app V' _) = _
  rw [dualPullback_app_dualSection hp h]
  refine (hp.pullbackSection_of_le g inferInstance h).dualMap_app_dualSection hq ?_
  rw [← hβ]
  exact congr(($(β.hom_inv_id)).app V' _)

omit [IsSmoothProjectiveCurve f] in
/-- The comparison of tensor powers followed by a power of a map, on a pulled back power. -/
theorem tensorPowerPullback_comp_app {S' : Over (Spec (.of k))} {g : S'.left ⟶ S.left}
    {P : S.left.Modules} {Q : S'.left.Modules} (β : (Scheme.Modules.pullback g).obj P ⟶ Q)
    {U : S.left.Opens} {V' : S'.left.Opens} (h : V' ≤ g ⁻¹ᵁ U) (p : Γ(P, U)) {q : Γ(Q, V')}
    (hq : β.app V' (Scheme.Modules.pullbackSectionHom g P h p) = q) (r : ℕ) :
    (tensorPowerPullback g P r ≫ tensorPowerMap β r).app V'
        (Scheme.Modules.pullbackSectionHom g _ h (powSection p r)) = powSection q r :=
  (congrArg ((tensorPowerMap β r).app V') (tensorPowerPullback_app_powSection h p r)).trans
    ((tensorPowerMap_app_powSection β r).trans (congrArg (powSection · r) hq))

section Pullback

variable {S' : Over (Spec (.of k))} {g : S'.left ⟶ S.left} {E' L' : (Total f S').Modules}
  {V : S.left.affineOpens} {V' : S'.left.affineOpens} (h : V'.1 ≤ g ⁻¹ᵁ V.1)
  {a : TwistResolutions E L r V} {b : TwistResolutions E' L' r V'}
  (bEL : (Scheme.Modules.pullback g).obj (detCohomology f S (Scheme.Modules.tensorObj E L)) ⟶
    detCohomology f S' (Scheme.Modules.tensorObj E' L'))
  (bE : (Scheme.Modules.pullback g).obj (detCohomology f S E) ⟶ detCohomology f S' E')
  (bL : (Scheme.Modules.pullback g).obj (detCohomology f S L) ≅ detCohomology f S' L')
  (bDL : (Scheme.Modules.pullback g).obj
      (detCohomology f S (Scheme.Modules.tensorObj (Scheme.Modules.det E r) L)) ≅
    detCohomology f S' (Scheme.Modules.tensorObj (Scheme.Modules.det E' r) L'))
  (bD : (Scheme.Modules.pullback g).obj (detCohomology f S (Scheme.Modules.det E r)) ≅
    detCohomology f S' (Scheme.Modules.det E' r))
  (bO : (Scheme.Modules.pullback g).obj (detCohomology f S (structureModule (Total f S))) ≅
    detCohomology f S' (structureModule (Total f S')))

omit [IsSmoothProjectiveCurve f] in
/-- Base change carries the generators of the left side to one another. -/
theorem TwistResolutions.pullback_genSource
    (eEL : bEL.app V'.1 (Scheme.Modules.pullbackSectionHom g _ h (lineGen a.twist)) =
      lineGen b.twist)
    (eO : bO.hom.app V'.1 (Scheme.Modules.pullbackSectionHom g _ h (lineGen a.unit)) =
      lineGen b.unit) :
    (tensorPullback g _ _ ≫
        tensorMap bEL (tensorPowerPullback g _ r ≫ tensorPowerMap bO.hom r)).app V'.1
      (Scheme.Modules.pullbackSectionHom g _ h a.genSource) = b.genSource :=
  (congrArg ((tensorMap bEL _).app V'.1) (tensorPullback_app_pullbackSection h _ _)).trans
    ((tensorMap_app_tmul _ _ _ _).trans
      (congrArg₂ tmul eEL (tensorPowerPullback_comp_app bO.hom h _ eO r)))

omit [IsSmoothProjectiveCurve f] in
/-- Base change carries the generators of the right side to one another. -/
theorem TwistResolutions.pullback_genTarget
    [(detCohomology f S L).IsQuasicoherent]
    [(detCohomology f S (Scheme.Modules.det E r)).IsQuasicoherent]
    (eE : bE.app V'.1 (Scheme.Modules.pullbackSectionHom g _ h (lineGen a.bundle)) = lineGen b.bundle)
    (eL : bL.hom.app V'.1 (Scheme.Modules.pullbackSectionHom g _ h (lineGen a.line)) = lineGen b.line)
    (eDL : bDL.hom.app V'.1 (Scheme.Modules.pullbackSectionHom g _ h (lineGen a.detTwist)) =
      lineGen b.detTwist)
    (eD : bD.hom.app V'.1 (Scheme.Modules.pullbackSectionHom g _ h (lineGen a.det)) = lineGen b.det)
    (eO : bO.hom.app V'.1 (Scheme.Modules.pullbackSectionHom g _ h (lineGen a.unit)) =
      lineGen b.unit) :
    (tensorPullback g _ _ ≫ tensorMap
        (tensorPullback g _ _ ≫ tensorMap bE (tensorPowerPullback g _ r ≫ tensorPowerMap bL.hom r))
        (tensorPullback g _ _ ≫
          tensorMap
            (tensorPullback g _ _ ≫
              tensorMap
                (tensorPullback g _ _ ≫ tensorMap bDL.hom (dualPullback g _ ≫ dualMap bD.inv))
                (dualPullback g _ ≫ dualMap bL.inv))
            bO.hom)).app V'.1
      (Scheme.Modules.pullbackSectionHom g _ h a.genTarget) = b.genTarget := by
  refine (congrArg ((tensorMap _ _).app V'.1) (tensorPullback_app_pullbackSection h _ _)).trans
    ((tensorMap_app_tmul _ _ _ _).trans (congrArg₂ tmul ?_ ?_))
  · exact (congrArg ((tensorMap bE _).app V'.1)
      (tensorPullback_app_pullbackSection h _ _)).trans ((tensorMap_app_tmul _ _ _ _).trans
        (congrArg₂ tmul eE (tensorPowerPullback_comp_app bL.hom h _ eL r)))
  · refine (congrArg ((tensorMap _ bO.hom).app V'.1)
      (tensorPullback_app_pullbackSection h _ _)).trans
      ((tensorMap_app_tmul _ _ _ _).trans (congrArg₂ tmul ?_ eO))
    refine (congrArg ((tensorMap _ _).app V'.1)
      (tensorPullback_app_pullbackSection h _ _)).trans
      ((tensorMap_app_tmul _ _ _ _).trans (congrArg₂ tmul ?_
        (dualMap_inv_app_dualSection bL (isGenerator_lineGen a.line) _ eL)))
    exact (congrArg ((tensorMap _ _).app V'.1)
      (tensorPullback_app_pullbackSection h _ _)).trans
      ((tensorMap_app_tmul _ _ _ _).trans (congrArg₂ tmul eDL
        (dualMap_inv_app_dualSection bD (isGenerator_lineGen a.det) _ eD)))

end Pullback

omit [IsSmoothProjectiveCurve f] in
/-- A pulled back map on a pulled back section, followed by a further map. -/
theorem app_twistTarget {S' : Over (Spec (.of k))} {g : S'.left ⟶ S.left} {P Q : S.left.Modules}
    {R : S'.left.Modules} {t : P ⟶ Q} {m : (Scheme.Modules.pullback g).obj Q ⟶ R}
    {U : S.left.Opens} {V' : S'.left.Opens} (h : V' ≤ g ⁻¹ᵁ U) {p : Γ(P, U)} {c : Γ(S.left, U)}
    {q : Γ(Q, U)} {q' : Γ(R, V')} (ht : t.app U p = c • q)
    (hm : m.app V' (Scheme.Modules.pullbackSectionHom g Q h q) = q') :
    ((Scheme.Modules.pullback g).map t ≫ m).app V' (Scheme.Modules.pullbackSectionHom g P h p) =
      g.appLE U V' h c • q' := by
  refine (congrArg (m.app V') ((pullbackSection_naturality t h p).trans
    ((congrArg (Scheme.Modules.pullbackSectionHom g Q h) ht).trans
      (pullbackSection_smul Q h c q)))).trans ?_
  rw [Hom.app_smul, hm]

/-- **The twist formula from its scalars.** -/
theorem exists_isNaturalTwist_of_scalar {θ : TwistScalar f} (hθ : IsTwistScalar θ) :
    ∃ τ, IsNaturalTwist f τ := by
  choose τ hτ using fun S r (E L : (Total f S).Modules) (hE : IsLocallyFreeOfRank r E)
    (hL : IsInvertible L) => exists_twistIso hθ hE hL
  refine ⟨τ, ?_, ?_⟩
  · intro S r E E' L L' hE hL hE' hL' e eL
    refine hom_ext_of_generators
      (V := fun i : Σ V : S.left.affineOpens, TwistResolutions E L r V => i.1.1)
      (e := fun i => i.2.genSource)
      (top_unique fun x _ => by
        obtain ⟨V, hxV, ⟨a⟩⟩ := exists_twistResolutions hE hL x
        exact Opens.mem_iSup.2 ⟨⟨V, a⟩, hxV⟩)
      (fun i => i.2.isGenerator_genSource) fun ⟨V, a⟩ => ?_
    refine ((congrArg ((τ S r E' L' hE' hL').hom.app V.1) (a.map_genSource e eL)).trans
      (hτ S r E' L' hE' hL' V (a.map e eL))).trans ?_
    rw [hθ.map S r E E' L L' hE hL hE' hL' e eL V a (a.map e eL)
      (congrArg a.twist.toFrame.map (tensorMapIso_hom e eL)) rfl rfl rfl
      (congrArg a.detTwist.toFrame.map (tensorMapIso_hom (detIso e r) eL)) rfl]
    refine ((congrArg ((tensorMap (tensorMap (detCohomologyMap e)
      (tensorPowerMap (detCohomologyMap eL) r)) (weilPairingMap (detIso e r) eL)).app V.1)
        (hτ S r E L hE hL V a)).trans ?_).symm
    exact (Hom.app_smul (tensorMap (tensorMap (detCohomologyMap e)
      (tensorPowerMap (detCohomologyMap eL) r)) (weilPairingMap (detIso e r) eL))
        (θ S r E L hE hL V a) a.genTarget).trans (congrArg (_ • ·) (a.map_genTarget e eL))
  · intro S S' φ r E L hE hL hE' hL'
    have vE := hE.isVectorBundle
    have vL := hL.isVectorBundle
    have hK := hE.isInvertible_det
    have vK := hK.isVectorBundle
    have vO := (isVectorBundle_of_frames (M := structureModule (Total f S))
      fun _ => ⟨⊤, trivial, 1, _, isFrame_structureModule ⊤⟩)
    have : IsIso (tensorPullback (totalMap f φ) E L) := vE.isIso_tensorPullback _ vL
    have : IsIso (detPullback (totalMap f φ) E r) := vE.isIso_detPullback _ r
    have : IsIso (tensorPullback (totalMap f φ) (Scheme.Modules.det E r) L) :=
      vK.isIso_tensorPullback _ vL
    have : IsIso (tensorMap (detPullback (totalMap f φ) E r)
        (𝟙 ((Scheme.Modules.pullback (totalMap f φ)).obj L))) := by
      have := (tensorMapIso (asIso (detPullback (totalMap f φ) E r))
        (Iso.refl ((Scheme.Modules.pullback (totalMap f φ)).obj L))).isIso_hom
      rwa [tensorMapIso_hom] at this
    have : IsIso (unitPullback (totalMap f φ)) := isIso_unitPullback _
    let uEL := tensorPullback (totalMap f φ) E L
    let uKL := tensorPullback (totalMap f φ) (Scheme.Modules.det E r) L ≫
      tensorMap (detPullback (totalMap f φ) E r) (𝟙 _)
    let uK := detPullback (totalMap f φ) E r
    let uO := unitPullback (totalMap f φ)
    obtain ⟨bEL, hEL⟩ := exists_isDetBaseChangeTo φ (vE.tensorObj vL) uEL
    obtain ⟨bE, hbE, -⟩ := existsUnique_isDetBaseChange_curve vE φ
    obtain ⟨bL, hbL, -⟩ := existsUnique_isDetBaseChange_curve vL φ
    obtain ⟨bDL, hDL⟩ := exists_isDetBaseChangeTo φ (vK.tensorObj vL) uKL
    obtain ⟨bD, hD⟩ := exists_isDetBaseChangeTo φ vK uK
    obtain ⟨bO, hO⟩ := exists_isDetBaseChangeTo φ vO uO
    refine ⟨bEL, bE, bL, bDL, bD, bO, hEL, hbE, hbL, hDL, hD, hO, ?_⟩
    have := (isInvertible_twistSource (S := S) hE hL).isQuasicoherent
    have := (isInvertible_detCohomology_curve (S := S) (f := f) vK).isQuasicoherent
    have := (isInvertible_detCohomology_curve (S := S) (f := f) vL).isQuasicoherent
    refine hom_ext_of_generators
      (V := fun i : Σ (V : S.left.affineOpens) (V' : S'.left.affineOpens),
        PLift (V'.1 ≤ φ.left ⁻¹ᵁ V.1) × TwistResolutions E L r V => i.2.1.1)
      (e := fun i => Scheme.Modules.pullbackSectionHom φ.left _ i.2.2.1.down i.2.2.2.genSource)
      (top_unique fun x _ => by
        obtain ⟨V, hxV, ⟨a⟩⟩ := exists_twistResolutions hE hL (φ.left x)
        obtain ⟨V', hV', hxV', hle⟩ := Opens.isBasis_iff_nbhd.1 S'.left.isBasis_affineOpens
          (show x ∈ φ.left ⁻¹ᵁ V.1 from hxV)
        exact Opens.mem_iSup.2 ⟨⟨V, ⟨V', hV'⟩, ⟨hle⟩, a⟩, hxV'⟩)
      (fun i => i.2.2.2.isGenerator_genSource.pullbackSection_of_le φ.left inferInstance i.2.2.1.down)
      fun ⟨V, V', ⟨h⟩, a⟩ => ?_
    let b : TwistResolutions ((Scheme.Modules.pullback (totalMap f φ)).obj E)
        ((Scheme.Modules.pullback (totalMap f φ)).obj L) r V' :=
      ⟨(a.twist.pullback φ (isQuasiIso_pullback_curve (vE.tensorObj vL) φ V a.twist) V' h).map
          (asIso uEL),
        (a.unit.pullback φ (isQuasiIso_pullback_curve vO φ V a.unit) V' h).map (asIso uO),
        a.bundle.pullback φ (isQuasiIso_pullback_curve vE φ V a.bundle) V' h,
        a.line.pullback φ (isQuasiIso_pullback_curve vL φ V a.line) V' h,
        (a.detTwist.pullback φ (isQuasiIso_pullback_curve (vK.tensorObj vL) φ V a.detTwist)
          V' h).map (asIso uKL),
        (a.det.pullback φ (isQuasiIso_pullback_curve vK φ V a.det) V' h).map (asIso uK)⟩
    have eEL := app_lineGen_of_isDetBaseChangeTo hEL h (a := a.twist) (b := b.twist) rfl
    have eE := app_lineGen_of_isDetBaseChange hbE h (a := a.bundle) (b := b.bundle) rfl
    have eL := app_lineGen_of_isDetBaseChange hbL h (a := a.line) (b := b.line) rfl
    have eDL := app_lineGen_of_isDetBaseChangeTo hDL h (a := a.detTwist) (b := b.detTwist) rfl
    have eD := app_lineGen_of_isDetBaseChangeTo hD h (a := a.det) (b := b.det) rfl
    have eO := app_lineGen_of_isDetBaseChangeTo hO h (a := a.unit) (b := b.unit) rfl
    refine (congrArg ((τ S' r _ _ hE' hL').hom.app V'.1)
      (TwistResolutions.pullback_genSource h bEL.hom bO eEL eO)).trans
      ((hτ S' r _ _ hE' hL' V' b).trans ?_)
    rw [hθ.pullback S S' φ r E L hE hL hE' hL' V V' h a b rfl rfl rfl rfl rfl rfl]
    refine Eq.symm ?_
    exact app_twistTarget h (hτ S r E L hE hL V a)
      (TwistResolutions.pullback_genTarget h bE.hom bL bDL bD bO eE eL eDL eD eO)

end AlgebraicGeometry.DetCohomology
