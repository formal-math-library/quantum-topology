import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Box
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Along
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Resolutions from two affine opens

For a quasi-coherent module on `X × S`, an affine `V ⊆ S` and affine opens `U₀`, `U₁` covering
`X` whose overlap carries a projective module of sections over `V`, the resolutions of `Rp_*E`
over `V` are the resolutions of the complex of the two opens; they stay resolutions under every
change of affine bases.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_resolution`: a resolution from one of the pair complex.
* `AlgebraicGeometry.DetCohomology.isQuasiIso_pullback`: pullbacks of resolutions are resolutions.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M M' N N' : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N']

/-- The product of two base change maps is a base change map. -/
theorem prodMap {u : M →+ N} {u' : M' →+ N'} (hu : φ.IsBaseChangeMap u)
    (hu' : φ.IsBaseChangeMap u') : φ.IsBaseChangeMap (u.prodMap u') where
  map_smul r x := Prod.ext (hu.map_smul r x.1) (hu'.map_smul r x.2)
  existsUnique P _ _ v hv := by
    obtain ⟨w, hw, hwu⟩ := hu.existsUnique P (v.comp (AddMonoidHom.inl M M')) fun r x => by
      simpa using hv r (x, 0)
    obtain ⟨w', hw', hwu'⟩ := hu'.existsUnique P (v.comp (AddMonoidHom.inr M M')) fun r x => by
      simpa using hv r (0, x)
    refine ⟨w.coprod w', fun x => ?_, fun g hg => ?_⟩
    · simp [hw, hw', ← map_add]
    · have h₁ := hwu (g.comp (LinearMap.inl S N N')) fun x => by simpa using hg (x, 0)
      have h₂ := hwu' (g.comp (LinearMap.inr S N N')) fun x => by simpa using hg (0, x)
      refine LinearMap.prod_ext ?_ ?_ <;> simp [h₁, h₂]

end RingHom.IsBaseChangeMap

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E : (Total f S).Modules} (φ : S' ⟶ S)
  {V W : S.left.Opens} {V' : S'.left.Opens}

/-- A frame is quasi-isomorphic when its approximation is a resolution. -/
theorem isQuasiIso_of_isQuis {a : Frame E V} {hc : ∀ j, IsCocycle (a.gen₁ j)}
    {hd : ∀ i, differential (a.gen₀ i) = combination₁ a.gen₁ fun j => a.d j i}
    (h : (a.approx hc hd).IsQuis) : a.IsQuasiIso := by
  have e : ofApprox (a.approx hc hd) = a := by
    simp [ofApprox, ofColumns_single]
  exact e ▸ isQuasiIso_ofApprox h

theorem restrict₁_isCocycle (h : W ≤ V) {s : Cochain₁ E V} (hs : IsCocycle s) :
    IsCocycle (restrict₁ h s) := fun A B C => by
  have e := congrArg (resSec E (box_mono le_rfl h)) (hs A B C)
  simp only [map_add, resSec_resSec] at e
  simp only [restrict₁, resSec_resSec]
  exact e

theorem restrict₀_differential (h : W ≤ V) (c : Cochain₀ E V) :
    restrict₁ h (differential c) = differential (restrict₀ h c) := by
  funext A B
  simp only [restrict₁, restrict₀, differential, map_sub, resSec_resSec]

theorem restrict₁_combination₁ (h : W ≤ V) {n : ℕ} (e : Fin n → Cochain₁ E V)
    (x : Fin n → Γ(S.left, V)) :
    restrict₁ h (combination₁ e x) =
      combination₁ (fun i => restrict₁ h (e i)) fun i => resFun h (x i) := by
  funext A B
  simp only [restrict₁, combination₁, map_sum, resSec_act h]

theorem Frame.restrict_comm (h : W ≤ V) {a : Frame E V}
    (hd : ∀ i, differential (a.gen₀ i) = combination₁ a.gen₁ fun j => a.d j i) (i) :
    differential ((a.restrict h).gen₀ i) =
      combination₁ (a.restrict h).gen₁ fun j => (a.restrict h).d j i :=
  (restrict₀_differential h (a.gen₀ i)).symm.trans
    ((congrArg (restrict₁ h) (hd i)).trans (restrict₁_combination₁ h a.gen₁ _))

/-- Restriction of the sections on two opens. -/
def pairRes (U₀ U₁ : X.Opens) (h : W ≤ V) :
    Γ(E, box f S U₀ V) × Γ(E, box f S U₁ V) →+ Γ(E, box f S U₀ W) × Γ(E, box f S U₁ W) :=
  (resSec E (box_mono le_rfl h)).prodMap (resSec E (box_mono le_rfl h))

theorem pairDiff_pairRes (U₀ U₁ : X.Opens) (h : W ≤ V)
    (p : Γ(E, box f S U₀ V) × Γ(E, box f S U₁ V)) :
    pairDiff E W U₀ U₁ (pairRes U₀ U₁ h p) =
      resSec E (box_mono le_rfl h) (pairDiff E V U₀ U₁ p) := by
  simp only [pairDiff, pairRes, resBox, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sub,
    resSec_resSec, AddMonoidHom.coe_prodMap, Prod.map_fst, Prod.map_snd]

variable {U₀ U₁ : X.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤)

include hcov in
/-- A frame over an affine `V` that is quasi-isomorphic there is so over every affine inside. -/
theorem Frame.IsQuasiIso.restrict [IsSeparated f] [E.IsQuasicoherent] (hV : IsAffineOpen V)
    [Module.Projective Γ(S.left, V) Γ(E, box f S (U₀.1 ⊓ U₁.1) V)] {a : Frame E V}
    (ha : a.IsQuasiIso) (hW : IsAffineOpen W) (h : W ≤ V) : (a.restrict h).IsQuasiIso := by
  have hU₀₁ : IsAffineOpen (U₀.1 ⊓ U₁.1) := by
    have : IsSeparated (terminal.from X) := by
      rw [Subsingleton.elim (terminal.from X) (f ≫ terminal.from _)]
      infer_instance
    exact U₀.2.inf U₁.2
  refine isQuasiIso_of_isQuis (hc := fun j => restrict₁_isCocycle h (ha.cocycle j))
    (hd := Frame.restrict_comm h ha.comm) (Approx.IsQuis.of_push (isQuis_toPair hW U₀ U₁ hcov) ?_)
  have h₀ : (resFun h).IsBaseChangeMap (pairRes (E := E) U₀.1 U₁.1 h) :=
    (isBaseChangeMap_resSec E U₀.2 hV hW h).prodMap (isBaseChangeMap_resSec E U₁.2 hV hW h)
  have h₁ := isBaseChangeMap_resSec E hU₀₁ hV hW h
  have := Approx.isQuis_mapAlong h₀ h₁ (fun p => pairDiff_pairRes U₀.1 U₁.1 h p)
    (ha.isQuis_approx.push (isQuis_toPair hV U₀ U₁ hcov))
  convert this using 1
  simp only [Approx.push, Approx.mapAlong]
  congr 1
  all_goals
    refine ext_single fun i => ?_
    simp only [LinearMap.comp_apply]
    erw [ofColumns_single, ofColumns_single, ofColumns_single]
    rfl

include hcov in
/-- A resolution of the complex of two opens over an affine open gives a resolution of `Rp_*E`. -/
theorem exists_resolution [IsSeparated f] [E.IsQuasicoherent] (V : S.left.affineOpens)
    [Module.Projective Γ(S.left, V.1) Γ(E, box f S (U₀.1 ⊓ U₁.1) V.1)]
    (b : Res (pairDiff E V.1 U₀.1 U₁.1)) : Nonempty (Resolution E V) := by
  obtain ⟨a, -, -, -, -⟩ := exists_push_eq (isQuis_toPair V.2 U₀ U₁ hcov) b
  exact ⟨⟨ofApprox a.1, fun W h => (isQuasiIso_ofApprox a.2).restrict hcov V.2 W.2 h⟩⟩

/-- The pullback of a degree `1` cochain of a frame is a cocycle. -/
theorem pullback_isCocycle (h : V' ≤ φ.left ⁻¹ᵁ V) {s : Cochain₁ E V} (hs : IsCocycle s) :
    IsCocycle fun A B => pullbackSection φ h (s A B) := fun A B C => by
  have e := congrArg (pullbackSectionHom φ E h) (hs A B C)
  simp only [map_add] at e
  simp only [← pullbackSectionHom_apply]
  have hAC : A.1 ⊓ B.1 ⊓ C.1 ≤ A.1 ⊓ C.1 :=
    le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hBC : A.1 ⊓ B.1 ⊓ C.1 ≤ B.1 ⊓ C.1 :=
    le_inf (inf_le_left.trans inf_le_right) inf_le_right
  exact (pullbackSectionHom_resSec φ E hAC h _).trans (e.trans (congrArg₂ (· + ·)
    (pullbackSectionHom_resSec φ E inf_le_left h _).symm
    (pullbackSectionHom_resSec φ E hBC h _).symm))

/-- The differentials of the pullback of a frame are those of the frame. -/
theorem pullback_comm (h : V' ≤ φ.left ⁻¹ᵁ V) {a : Frame E V}
    (hd : ∀ i, differential (a.gen₀ i) = combination₁ a.gen₁ fun j => a.d j i) (i) :
    differential ((a.pullback φ h).gen₀ i) =
      combination₁ (a.pullback φ h).gen₁ fun j => (a.pullback φ h).d j i := by
  funext A B
  have e := congrArg (pullbackSectionHom φ E h) (congrFun (congrFun (hd i) A) B)
  simp only [differential, combination₁, map_sub, map_sum, act_eq_smul,
    pullbackSectionHom_smul] at e
  simp only [differential, combination₁, act_eq_smul]
  exact (congrArg₂ (· - ·) (pullbackSectionHom_resSec φ E inf_le_right h _)
    (pullbackSectionHom_resSec φ E inf_le_left h _)).trans e

/-- Pullback of the sections on two opens. -/
def pairPullback (U₀ U₁ : X.Opens) (h : V' ≤ φ.left ⁻¹ᵁ V) :
    Γ(E, box f S U₀ V) × Γ(E, box f S U₁ V) →+
      Γ((Scheme.Modules.pullback (totalMap f φ)).obj E, box f S' U₀ V') ×
        Γ((Scheme.Modules.pullback (totalMap f φ)).obj E, box f S' U₁ V') :=
  (pullbackSectionHom φ E h).prodMap (pullbackSectionHom φ E h)

theorem pairDiff_pairPullback (U₀ U₁ : X.Opens) (h : V' ≤ φ.left ⁻¹ᵁ V)
    (p : Γ(E, box f S U₀ V) × Γ(E, box f S U₁ V)) :
    pairDiff ((Scheme.Modules.pullback (totalMap f φ)).obj E) V' U₀ U₁
        (pairPullback φ U₀ U₁ h p) =
      pullbackSectionHom φ E h (pairDiff E V U₀ U₁ p) := by
  refine Eq.trans ?_ (map_sub (pullbackSectionHom φ E h) _ _).symm
  exact congrArg₂ (· - ·) (pullbackSectionHom_resSec φ E inf_le_right h p.2)
    (pullbackSectionHom_resSec φ E inf_le_left h p.1)

include hcov in
/-- The pullback of a quasi-isomorphic frame along a map of affine bases is quasi-isomorphic. -/
theorem isQuasiIso_pullback [IsSeparated f] [E.IsQuasicoherent] (hV : IsAffineOpen V)
    [Module.Projective Γ(S.left, V) Γ(E, box f S (U₀.1 ⊓ U₁.1) V)] (hV' : IsAffineOpen V')
    (h : V' ≤ φ.left ⁻¹ᵁ V) {a : Frame E V} (ha : a.IsQuasiIso) :
    (a.pullback φ h).IsQuasiIso := by
  have hU₀₁ : IsAffineOpen (U₀.1 ⊓ U₁.1) := by
    have : IsSeparated (terminal.from X) := by
      rw [Subsingleton.elim (terminal.from X) (f ≫ terminal.from _)]
      infer_instance
    exact U₀.2.inf U₁.2
  have := Scheme.Modules.isQuasicoherent_pullback_obj (totalMap f φ) E
  refine isQuasiIso_of_isQuis (hc := fun j => pullback_isCocycle φ h (ha.cocycle j))
    (hd := pullback_comm φ h ha.comm) (Approx.IsQuis.of_push (isQuis_toPair hV' U₀ U₁ hcov) ?_)
  have h₀ : (φ.left.appLE V V' h).hom.IsBaseChangeMap (pairPullback (E := E) φ U₀.1 U₁.1 h) :=
    (isBaseChangeMap_pullbackSection φ E U₀.2 hV hV' h).prodMap
      (isBaseChangeMap_pullbackSection φ E U₁.2 hV hV' h)
  have h₁ := isBaseChangeMap_pullbackSection φ E hU₀₁ hV hV' h
  have := Approx.isQuis_mapAlong h₀ h₁ (fun p => pairDiff_pairPullback φ U₀.1 U₁.1 h p)
    (ha.isQuis_approx.push (isQuis_toPair hV U₀ U₁ hcov))
  convert this using 1
  simp only [Approx.push, Approx.mapAlong]
  congr 1
  all_goals
    refine ext_single fun i => ?_
    simp only [LinearMap.comp_apply]
    erw [ofColumns_single, ofColumns_single, ofColumns_single]
    rfl

end AlgebraicGeometry.DetCohomology
