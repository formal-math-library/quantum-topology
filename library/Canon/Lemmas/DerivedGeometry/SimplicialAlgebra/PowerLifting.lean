import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Power
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Lifting in powers of simplicial algebras

Restriction of powers to a subcomplex and postcomposition with a map `p` give a map to a fibre
product whose underlying map is a trivial fibration when the products of the subcomplex with the
boundaries lift against `p`.  So mapping objects out of cofibrant algebras lift along `p`, and
restriction along a cofibration lifts in mapping objects.

## Main results

* `DerivedGeometry.SimplicialAlgebra.exists_sHom_lift`.
* `DerivedGeometry.SimplicialAlgebra.exists_sHom_lift_precomp`.
* `DerivedGeometry.SimplicialAlgebra.kanComplex_sHom`,
  `DerivedGeometry.SimplicialAlgebra.fibration_eHomWhiskerRight`.

Original citation: Quillen, Homotopical algebra.
See more: Goerss and Schemmerhorn, Model categories and simplicial methods, arXiv:math/0609537,
Proposition 4.12(2), Theorem 4.17.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SimplicialCategory Limits
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable {k : Type u} [CommRing k] {A A' E B : SimplicialObject (CommAlgCat.{u} k)} {p : E ⟶ B}
  {K Z : SSet.{u}}

variable (k) in
/-- The underlying set of an algebra preserves limits. -/
theorem preservesLimits_forget_commAlgCat : PreservesLimits (forget (CommAlgCat.{u} k)) :=
  preservesLimits_of_natIso
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl :
      (commAlgCatEquivUnder (.of k)).functor ⋙ Under.forget _ ⋙ forget CommRingCat ≅
        forget (CommAlgCat.{u} k))

variable (k) in
/-- The underlying simplicial set of a simplicial algebra preserves limits. -/
theorem preservesLimits_underlying : PreservesLimits (underlying k) :=
  have := preservesLimits_forget_commAlgCat k
  inferInstanceAs (PreservesLimits
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (forget (CommAlgCat.{u} k))))

attribute [local instance] preservesLimits_underlying

/-- Compatible data for the powers assemble when the product of the subcomplexes lifts. -/
theorem exists_powerLift (S : K.Subcomplex) (T : Z.Subcomplex)
    [HasLiftingProperty (S.unionProd T).ι ((underlying k).map p)]
    (a : (T : SSet.{u}) ⟶ (underlying k).obj (power K E))
    (b : Z ⟶ (underlying k).obj (power (S : SSet.{u}) E))
    (c : Z ⟶ (underlying k).obj (power K B))
    (hab : a ≫ (underlying k).map (powerPre S.ι E) = T.ι ≫ b)
    (hac : a ≫ (underlying k).map (powerMap K p) = T.ι ≫ c)
    (hbc : b ≫ (underlying k).map (powerMap _ p) = c ≫ (underlying k).map (powerPre S.ι B)) :
    ∃ l, T.ι ≫ l = a ∧ l ≫ (underlying k).map (powerPre S.ι E) = b ∧
      l ≫ (underlying k).map (powerMap K p) = c := by
  have hab' := congrArg underlyingPowerEquiv hab
  have hac' := congrArg underlyingPowerEquiv hac
  have hbc' := congrArg underlyingPowerEquiv hbc
  rw [underlyingPowerEquiv_comp_powerPre, underlyingPowerEquiv_comp] at hab'
  rw [underlyingPowerEquiv_comp_powerMap, underlyingPowerEquiv_comp] at hac'
  rw [underlyingPowerEquiv_comp_powerPre, underlyingPowerEquiv_comp_powerMap] at hbc'
  let u := (Subcomplex.unionProd.isPushout S T).desc (underlyingPowerEquiv a)
    (underlyingPowerEquiv b) hab'
  have sq : CommSq u (S.unionProd T).ι ((underlying k).map p) (underlyingPowerEquiv c) := by
    refine ⟨(Subcomplex.unionProd.isPushout S T).hom_ext ?_ ?_⟩
    · rw [IsPushout.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, hac']
    · rw [IsPushout.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, hbc']
  refine ⟨underlyingPowerEquiv.symm sq.lift, underlyingPowerEquiv.injective ?_,
    underlyingPowerEquiv.injective ?_, underlyingPowerEquiv.injective ?_⟩
  · rw [underlyingPowerEquiv_comp, Equiv.apply_symm_apply,
      ← Subcomplex.unionProd.ι₁_ι_assoc, sq.fac_left, IsPushout.inl_desc]
  · rw [underlyingPowerEquiv_comp_powerPre, Equiv.apply_symm_apply,
      ← Subcomplex.unionProd.ι₂_ι_assoc, sq.fac_left, IsPushout.inr_desc]
  · rw [underlyingPowerEquiv_comp_powerMap, Equiv.apply_symm_apply, sq.fac_right]

variable (p) in
/-- The fibre product of the powers by a subcomplex and of the target. -/
abbrev powerGapTarget (S : K.Subcomplex) : SimplicialObject (CommAlgCat.{u} k) :=
  pullback (powerMap (S : SSet.{u}) p) (powerPre S.ι B)

variable (p) in
/-- Restriction and postcomposition, into the fibre product. -/
def powerGap (S : K.Subcomplex) : power K E ⟶ powerGapTarget p S :=
  pullback.lift (powerPre S.ι E) (powerMap K p) (powerPre_powerMap S.ι p)

/-- The map to the fibre product is a trivial fibration on underlying simplicial sets. -/
theorem trivialFibrations_powerGap (S : K.Subcomplex)
    (h : ∀ n, HasLiftingProperty (S.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)).ι
      ((underlying k).map p)) :
    SSet.trivialFibrations ((underlying k).map (powerGap p S)) := by
  rw [SSet.trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a v} sq => ?_⟩
  have := h n
  have e₁ : (underlying k).map (powerGap p S) ≫ (underlying k).map (pullback.fst _ _) =
      (underlying k).map (powerPre S.ι E) := by
    rw [← Functor.map_comp, powerGap, pullback.lift_fst]
  have e₂ : (underlying k).map (powerGap p S) ≫ (underlying k).map (pullback.snd _ _) =
      (underlying k).map (powerMap K p) := by
    rw [← Functor.map_comp, powerGap, pullback.lift_snd]
  obtain ⟨l, hl, hl₁, hl₂⟩ := exists_powerLift S _ a
    (v ≫ (underlying k).map (pullback.fst _ _)) (v ≫ (underlying k).map (pullback.snd _ _))
    (by rw [← e₁, reassoc_of% sq.w]) (by rw [← e₂, reassoc_of% sq.w])
    (by rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      pullback.condition])
  refine CommSq.HasLift.mk' ⟨l, hl, ?_⟩
  refine ((IsPullback.of_hasPullback (powerMap (S : SSet.{u}) p) (powerPre S.ι B)).map
    (underlying k)).hom_ext ?_ ?_
  · rw [Category.assoc, e₁, hl₁]
  · rw [Category.assoc, e₂, hl₂]

/-- **Mapping objects out of a cofibrant algebra lift along a map** against the subcomplexes
whose products with the boundaries lift against it. -/
theorem exists_sHom_lift (hA : isCofibrant k A) (S : K.Subcomplex)
    (h : ∀ n, HasLiftingProperty (S.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)).ι
      ((underlying k).map p))
    {u : (S : SSet.{u}) ⟶ sHom A E} {v : K ⟶ sHom A B}
    (w : u ≫ eHomWhiskerLeft SSet A p = S.ι ≫ v) :
    ∃ l : K ⟶ sHom A E, S.ι ≫ l = u ∧ l ≫ eHomWhiskerLeft SSet A p = v := by
  have hw : powerHomEquiv.symm u ≫ powerMap _ p = powerHomEquiv.symm v ≫ powerPre S.ι B :=
    powerHomEquiv.injective (by
      rw [powerHomEquiv_comp_powerMap, powerHomEquiv_comp_powerPre, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, w])
  obtain ⟨g, hg⟩ := hA _ (trivialFibrations_powerGap S h) (pullback.lift _ _ hw)
  have hg₁ := congrArg (· ≫ pullback.fst _ _) hg
  have hg₂ := congrArg (· ≫ pullback.snd _ _) hg
  simp only [Category.assoc, powerGap, pullback.lift_fst, pullback.lift_snd] at hg₁ hg₂
  refine ⟨powerHomEquiv g, ?_, ?_⟩
  · rw [← powerHomEquiv_comp_powerPre, hg₁, Equiv.apply_symm_apply]
  · rw [← powerHomEquiv_comp_powerMap, hg₂, Equiv.apply_symm_apply]

/-- The underlying simplicial set of the terminal algebra is terminal. -/
def isTerminalUnderlyingTerminal :
    IsTerminal ((underlying k).obj (⊤_ SimplicialObject (CommAlgCat.{u} k))) :=
  IsTerminal.isTerminalObj (underlying k) _ terminalIsTerminal

/-- Restriction of powers along an anodyne subcomplex is a trivial fibration. -/
theorem trivialFibrations_powerPre (S : K.Subcomplex) (T : SimplicialObject (CommAlgCat.{u} k))
    (h : ∀ n, anodyneExtensions (S.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)).ι) :
    SSet.trivialFibrations ((underlying k).map (powerPre S.ι T)) := by
  rw [SSet.trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  have : KanComplex ((underlying k).obj T) := kanComplex_underlying T
  have : Fibration ((underlying k).map (terminal.from T)) := by
    rw [show (underlying k).map (terminal.from T) =
      terminal.from _ ≫ (terminalIsTerminal.uniqueUpToIso isTerminalUnderlyingTerminal).hom from
        isTerminalUnderlyingTerminal.hom_ext _ _]
    infer_instance
  have := h n ((underlying k).map (terminal.from T)) (mem_fibrations _)
  have hc : ∀ {X L : SSet.{u}}
      (f g : X ⟶ (underlying k).obj (power L (⊤_ SimplicialObject (CommAlgCat.{u} k)))), f = g :=
    fun f g => underlyingPowerEquiv.injective (isTerminalUnderlyingTerminal.hom_ext _ _)
  obtain ⟨l, hl, hl', -⟩ := exists_powerLift (p := terminal.from T) S _ a b
    (underlyingPowerEquiv.symm (isTerminalUnderlyingTerminal.from _)) sq.w (hc _ _) (hc _ _)
  exact CommSq.HasLift.mk' ⟨l, hl, hl'⟩

/-- Restriction along a cofibration lifts in mapping objects against anodyne subcomplexes. -/
theorem exists_sHom_lift_precomp {i : A ⟶ A'} (hi : cofibrations k i) (S : K.Subcomplex)
    (h : ∀ n, anodyneExtensions (S.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)).ι)
    {u : (S : SSet.{u}) ⟶ sHom A' E} {v : K ⟶ sHom A E}
    (w : u ≫ eHomWhiskerRight SSet i E = S.ι ≫ v) :
    ∃ l : K ⟶ sHom A' E, S.ι ≫ l = u ∧ l ≫ eHomWhiskerRight SSet i E = v := by
  have hpre : ∀ {L : SSet.{u}} (f : A' ⟶ power L E),
      powerHomEquiv (i ≫ f) = powerHomEquiv f ≫ eHomWhiskerRight SSet i E := fun f => by
    ext m a
    exact Functor.functorHom_ext fun _ _ => rfl
  have hw : powerHomEquiv.symm v ≫ powerPre S.ι E = i ≫ powerHomEquiv.symm u :=
    powerHomEquiv.injective (by
      rw [powerHomEquiv_comp_powerPre, hpre, Equiv.apply_symm_apply, Equiv.apply_symm_apply, w])
  have := hi _ (trivialFibrations_powerPre S E h)
  have sq : CommSq (powerHomEquiv.symm v) i (powerPre S.ι E) (powerHomEquiv.symm u) := ⟨hw⟩
  refine ⟨powerHomEquiv sq.lift, ?_, ?_⟩
  · rw [← powerHomEquiv_comp_powerPre, sq.fac_right, Equiv.apply_symm_apply]
  · rw [← hpre, sq.fac_left, Equiv.apply_symm_apply]

/-- Mapping objects out of a cofibrant algebra are Kan complexes. -/
theorem kanComplex_sHom (hA : isCofibrant k A) (E : SimplicialObject (CommAlgCat.{u} k)) :
    KanComplex (sHom A E) := by
  refine SSet.KanComplex.iff.2 fun n i f₀ hf => ?_
  obtain ⟨f, hf'⟩ := hf.exists_desc
  have hq := trivialFibrations_powerPre (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) E
    fun m => prodStdSimplex.anodyneExtensions_unionProd_ι i m
  obtain ⟨g, hg⟩ := hA _ hq (powerHomEquiv.symm f)
  have hl : Λ[n + 1, i].ι ≫ powerHomEquiv g = f := by
    rw [← powerHomEquiv_comp_powerPre, hg, Equiv.apply_symm_apply]
  exact ⟨powerHomEquiv g, fun j hj => by rw [← hf' j hj, ← hl]; simp⟩

/-- **Restriction along a cofibration is a fibration of mapping objects.** -/
theorem fibration_eHomWhiskerRight {i : A ⟶ A'} (hi : cofibrations k i)
    (E : SimplicialObject (CommAlgCat.{u} k)) : Fibration (eHomWhiskerRight SSet i E) := by
  rw [fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨m, ⟨j⟩⟩ := h
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨l, hl, hl'⟩ := exists_sHom_lift_precomp hi _
    (fun n => prodStdSimplex.anodyneExtensions_unionProd_ι j n) sq.w
  exact CommSq.HasLift.mk' ⟨l, hl, hl'⟩

end DerivedGeometry.SimplicialAlgebra
