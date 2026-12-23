import Canon.CobordismLow.Structured.Proofs.Coproduct.ColourLocal
import Canon.CobordismSingularities.Proofs.Assembly.Sums
import Canon.CobordismSingularities.Structured.Proofs.Collar.OrbitSplit

/-!
# Summands of equivalences for a target

Every diagram has a map to the model of a target, through the base point of the target, so the
spaces of maps out of the summands of a disjoint union are retracts of the space of maps out of
the union: a summand of an equivalence for the target is one.

## Main results

* `CobordismSingularities.Collar.exists_point_mapSpace`: the base point.
* `CobordismSingularities.Collar.isEquivFor_of_sigmaMap`: summands of equivalences.
* `CobordismSingularities.Collar.isEquivFor_summandOrbitMap`: so an equivalence out of orbits over a
  split space is one on each summand, when its target splits accordingly.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow
open CobordismLow.Local (Diagram IsTarget model sigmaDiagram sigmaMap levelMap corep
  kanComplex_mapSpace_model isIso_mapSpace_sigma)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

/-- The maps of a diagram into the model of a target have a base point. -/
theorem exists_point_mapSpace (hC : IsTarget C) (Y : Diagram N) :
    Nonempty ((Canon.mapSpace Y (model C)) _⦋0⦌) := by
  let d := Coproduct.initialIndex N
  let P := fun _ : Fin 0 ↦ (C.obj (1 : ℕ)).obj d.2
  let pt : (∏ᶜ P) _⦋0⦌ := (Pi.lift (f := P) (P := 𝟙_ SSet.{0}) fun i ↦ i.elim0).app _ PUnit.unit
  obtain ⟨q, -⟩ := (HigherCat.IsWeakEquivalence.bijective_mapπ₀
    (hC.special 0 d.2)).2 (SSet.π₀.mk pt)
  obtain ⟨v, -⟩ := SSet.π₀.mk_surjective q
  let t : Y ⟶ corep d :=
    { app := fun U ↦ SSet.const (Coproduct.fromInitial U)
      naturality := fun U V f ↦ by
        ext l z
        exact (Coproduct.fromInitial_comp f).symm }
  exact ⟨(Canon.mapSpace.precomp t (model C)).app _ ((levelMap C d).app _ v)⟩

/-- **Summands of equivalences.** If a disjoint union of maps is an equivalence for a target, so
is every summand. -/
theorem isEquivFor_of_sigmaMap (hC : IsTarget C) {J : Type} {X Y : J → Diagram N}
    {f : ∀ j, X j ⟶ Y j} (h : IsEquivFor C (sigmaMap f)) (j : J) : IsEquivFor C (f j) := by
  classical
  let G := model C
  have := fun i ↦ kanComplex_mapSpace_model hC (X i)
  have := fun i ↦ kanComplex_mapSpace_model hC (Y i)
  have : IsIso (mapSpaceSigma Y G) := isIso_mapSpace_sigma Y G
  have : IsIso (mapSpaceSigma X G) := isIso_mapSpace_sigma X G
  have hp : HigherCat.IsWeakEquivalence
      (Limits.Pi.map fun i ↦ Canon.mapSpace.precomp (f i) G) := by
    refine (Bridge.isWeakEquivalence_iff _).1 ?_
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.IsWeakEquivalence.of_isIso (mapSpaceSigma Y G))).1 ?_
    rw [← precomp_sigmaMap_mapSpaceSigma]
    exact (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.IsWeakEquivalence.of_isIso (mapSpaceSigma X G))).2 h
  have b := fun i ↦ (exists_point_mapSpace hC (Y i)).some
  let s : Canon.mapSpace (Y j) G ⟶ ∏ᶜ fun i ↦ Canon.mapSpace (Y i) G := Pi.lift fun i ↦
    if h : i = j then eqToHom (congrArg (fun i ↦ Canon.mapSpace (Y i) G) h.symm)
    else SSet.const (b i)
  let s' : Canon.mapSpace (X j) G ⟶ ∏ᶜ fun i ↦ Canon.mapSpace (X i) G := Pi.lift fun i ↦
    if h : i = j then eqToHom (congrArg (fun i ↦ Canon.mapSpace (X i) G) h.symm)
    else SSet.const ((Canon.mapSpace.precomp (f i) G).app _ (b i))
  have hs : s ≫ Pi.π _ j = 𝟙 _ := by rw [Pi.lift_π, dif_pos rfl, eqToHom_refl]
  have hs' : s' ≫ Pi.π _ j = 𝟙 _ := by rw [Pi.lift_π, dif_pos rfl, eqToHom_refl]
  have hw : Canon.mapSpace.precomp (f j) G ≫ s' =
      s ≫ Limits.Pi.map fun i ↦ Canon.mapSpace.precomp (f i) G := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π, ← Category.assoc, Pi.lift_π]
    by_cases h : i = j
    · subst h
      simp
    · rw [dif_neg h, dif_neg h, SSet.comp_const, SSet.const_comp]
  refine (Bridge.isWeakEquivalence_iff _).2 (HigherCat.IsWeakEquivalence.of_retractArrow ?_ hp)
  exact
    { i := Arrow.homMk s s' hw.symm
      r := Arrow.homMk (Pi.π _ j) (Pi.π _ j)
        (Limits.Pi.map_π (fun i ↦ Canon.mapSpace.precomp (f i) G) j).symm
      retract := Arrow.hom_ext _ _ hs hs' }

variable {G : SSet.{0}} [GrpObj G] {F : Diagram N} [∀ d, ModObj G (F.obj d)]
  [∀ d d' (f : d ⟶ d'), IsModHom G (F.map f)] {J : Type} {S : SSet.{0}} [ModObj G S]
  {T : J → SSet.{0}} [∀ j, ModObj G (T j)]

attribute [local instance] isModHom_id_app

/-- **Parts of equivalences out of orbits.** If the space and the target of an equivalence out of
orbits split compatibly, it is an equivalence on every summand. -/
theorem isEquivFor_summandOrbitMap (hC : IsTarget C) (ι : ∀ j, T j ⟶ S) [∀ j, IsModHom G (ι j)]
    (hι : ∀ c, Function.Bijective fun z : Σ j, (T j).obj c ↦ (ι z.1).app c z.2)
    {Z : Diagram N} {A : J → Diagram N} (α : ∀ j, A j ⟶ Z)
    (hα : IsEquivFor C (Local.sigmaDesc α)) {φ : PairOrbit.diagram G F S ⟶ Z}
    (hφ : IsEquivFor C φ) (ψ : ∀ j, PairOrbit.diagram G F (T j) ⟶ A j)
    (hψ : ∀ j, ψ j ≫ α j = PairOrbit.map (G := G) (𝟙 F) (ι j) ≫ φ) (j : J) :
    IsEquivFor C (ψ j) := by
  have := isIso_orbitSigma (G := G) (F := F) ι hι
  have e : sigmaMap ψ ≫ Local.sigmaDesc α = orbitSigma (G := G) F ι ≫ φ :=
    Local.sigma_hom_ext fun j ↦ hψ j
  refine isEquivFor_of_sigmaMap hC (hα.of_comp_right ?_) j
  rw [e]
  exact (IsEquivFor.of_isLocal (Local.isLocal_of_isIso _) hC).comp hφ

end CobordismSingularities.Collar

end
