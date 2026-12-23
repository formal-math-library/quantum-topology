/-
The complex conjugation of the logarithmic forms of log pairs, and their Hodge filtration.
-/
import Canon.Lemmas.DeligneWeight.Forms.Functor
import Canon.Lemmas.DeligneWeight.Pair.Purity

/-!
# The conjugation of logarithmic forms

The complex conjugate of a logarithmic form is not logarithmic.  But the logarithmic forms with
their canonical truncations have the same cohomology as the logarithmic forms, filtered by the
number of poles, and as the smooth forms off the divisor, where complex conjugation acts.  So it
acts on the weight spectral sequence of the logarithmic forms, for log pairs and for the cones of
the maps of hypercoverings.  If the logarithmic forms are pure, these spectral sequences degenerate.

## Main definitions

* `FurtherNotions.DeligneWeight.logConjugation`: the complex conjugation.
* `FurtherNotions.DeligneWeight.logHodge P`: the Hodge filtration of the logarithmic forms of a log
  pair.

## Main results

* `FurtherNotions.DeligneWeight.isDegenerate_cone_log`: the degeneration.
-/

open Topology

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v

attribute [local instance] Module.Grassmannian.classicalTopology

/-- A complex that is bounded below is so without its filtration. -/
theorem LocalComplex.IsBoundedBelow.unfiltered {X : Type u} {G : LocalComplex.{u, v} X}
    (h : G.IsBoundedBelow) : G.unfiltered.IsBoundedBelow := by
  obtain ⟨k, hk⟩ := h 0
  refine fun m => ⟨min k 1, fun V n hn a ha => ?_⟩
  change a ∈ G.P V n (if m < 0 then -1 else max n 0) at ha
  change a ∈ G.P V n (if m - 1 < 0 then -1 else max n 0)
  rcases eq_or_ne m 0 with rfl | hm
  · exact hk V n (by omega) a (by simpa [show n ≤ 0 by omega] using ha)
  · simpa only [show m - 1 < 0 ↔ m < 0 by omega] using ha

/-- A natural transformation that is a local quasi-isomorphism on the components of a log pair is a
quasi-isomorphism of the Čech complexes. -/
theorem ComponentPairFunctor.Hom.isQuasiIso_cechHom {F : ComponentPairFunctor.{u}}
    {G : ComponentPairFunctor.{v}} {φ : F.Hom G} {P : LogPair}
    (h : ∀ c m, (φ.app P c).IsLocalQuasiIso m) (hF : ∀ c, (F.obj P c).IsBoundedBelow)
    (hG : ∀ c, (G.obj P c).IsBoundedBelow) : (φ.product.app P).cechHom.IsQuasiIso :=
  LocalComplex.Hom.isQuasiIso_cechHom (fun m => isLocalQuasiIso_product fun c => h c m)
    (LocalComplex.isBoundedBelow_product _ hF) (LocalComplex.isBoundedBelow_product _ hG)

/-! ### The conjugation -/

/-- The logarithmic forms with their **canonical truncations**, as logarithmic forms. -/
abbrev truncatedToLog : logFunctor.unfiltered.truncate.Hom logFunctor :=
  ComponentPairFunctor.truncateHom fun _ _ => logForms.isPoleFiltration _

variable (P : LogPair)

theorem isBoundedBelow_truncated (c) : (logFunctor.unfiltered.truncate.obj P c).IsBoundedBelow :=
  (logForms.isBoundedBelow _).unfiltered.truncate

theorem isQuasiIso_truncatedToLog : (truncatedToLog.product.app P).cechHom.IsQuasiIso :=
  ComponentPairFunctor.Hom.isQuasiIso_cechHom
    (fun _ => (logForms.isPure _).isLocalQuasiIso (logForms.isPoleFiltration _))
    (isBoundedBelow_truncated P) fun _ => logForms.isBoundedBelow _

theorem isQuasiIso_logToForms : (logToForms.truncate.product.app P).cechHom.IsQuasiIso :=
  ComponentPairFunctor.Hom.isQuasiIso_cechHom
    (fun _ => (logForms.isLocalQuasiIso_toForms _).truncate)
    (isBoundedBelow_truncated P) fun _ => openForms.isBoundedBelow_localComplex.truncate

theorem isQuasiIso_formsConj : (formsConj.truncate.product.app P).cechHom.IsQuasiIso :=
  ComponentPairFunctor.Hom.isQuasiIso_cechHom (isLocalQuasiIso_formsConj P)
    (fun _ => openForms.isBoundedBelow_localComplex.truncate)
    fun _ => openForms.isBoundedBelow_localComplex.truncate

/-- The **complex conjugation** of the weight spectral sequence of the logarithmic forms. -/
def logConjugation : PairFunctor.SpectralEquiv logFunctor.product logFunctor.product :=
  .conjugation isQuasiIso_truncatedToLog isQuasiIso_logToForms isQuasiIso_formsConj

/-! ### The Hodge filtration -/

/-- The **Hodge filtration** of the logarithmic forms of a log pair. -/
def logHodge : (logFunctor.product.obj P).LocalFiltration :=
  .product _ fun c => logForms.hodge (isNormalCrossings_component P.isNormalCrossing c)

variable {P} in
/-- The pull-backs of logarithmic forms respect the Hodge filtrations. -/
theorem cechMap_mem_logHodge {Q : LogPair} (g : P.Hom Q) {a : ℤ}
    {w : (logFunctor.product.obj Q).cechComplex} (hw : w ∈ (logHodge Q).cech a) :
    logFunctor.product.cechMap g w ∈ (logHodge P).cech a := by
  obtain ⟨N, hN, hw⟩ := hw
  refine ⟨fun x => g.toFun ⁻¹' N (g.toFun x), fun x => g.continuous.continuousAt (hN _),
    fun b x c k hk => ?_⟩
  exact openForms.pullback_apply_eq_zero (g.isPairMap c).contMDiff
    (fun x => not_congr ((g.isPairMap c).mem_divisor_iff x)) (hw b (g.toFun ∘ x) _ k hk)

/-- There are no logarithmic forms with a negative number of poles. -/
theorem weight_log_le {m : ℤ} (hm : m < 0) (n : ℤ) :
    (logFunctor.product.obj P).cechComplex.weight n m ≤
      (logFunctor.product.obj P).cechComplex.weight n (m - 1) :=
  fun _ ⟨N, hN, hw⟩ => ⟨N, hN, fun b x c => (logForms.isPoleFiltration _).le_of_neg <|
    (logFunctor.obj P c).mono (by omega) (hw b x c)⟩

/-- **Purity** of the logarithmic forms makes the weight spectral sequences of the cones of maps of
hypercoverings degenerate. -/
theorem isDegenerate_cone_log (h : ∀ P c (m : ℕ), LocalComplex.Purity.{0, 0, 0, 0, 0}
      (logFunctor.unfiltered.truncate.obj P c) (formsConj.app P c)
      (logForms.hodge (isNormalCrossings_component P.isNormalCrossing c)) m)
    (hlog : ∀ P c m, (h P c m).residues.toLog = truncatedToLog.app P c)
    (hsmooth : ∀ P c m, (h P c m).residues.toSmooth = logToForms.truncate.app P c)
    {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
    {E H : CompactifiedHypercovering X r} (f : HypercoveringHom E H) :
    (logFunctor.product.cone f).IsDegenerate := by
  refine PairFunctor.isDegenerate_cone logConjugation
    (fun P => .ofHodgeAt (logHodge P).cech (logHodge P).antitone_cech
      LocalComplex.LocalFiltration.cechD_mem_cech
      (fun _ _ => ⟨0, le_top.trans_eq (logHodge P).cech_zero.symm⟩) fun m => ?_)
    cechMap_mem_logHodge f
  rcases lt_or_ge m 0 with hm | hm
  · exact .of_weight_le (weight_log_le P hm) (logConjugation.app P).mem_rel
  · lift m to ℕ using hm
    exact LocalComplex.hodgeAt_cechComplex_product (isOpenEmbedding_sigma_toPoint P.variety)
      (fun x => ⟨_, ⟨x, rfl⟩, rfl⟩) (fun _ => logForms.isBoundedBelow _)
      (isBoundedBelow_truncated P) (fun _ => openForms.isBoundedBelow_localComplex)
      (fun c => h P c m) (fun c => hlog P c m) (fun c => hsmooth P c m)
      (fun _ => (logForms.isLocalQuasiIso_toForms _).truncate m)
      (h₁ := isQuasiIso_truncatedToLog P) (h₂ := isQuasiIso_logToForms P)
      (h₃ := isQuasiIso_formsConj P)

end FurtherNotions.DeligneWeight
