import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Levels
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Connected
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Map
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Omega
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange
import Canon.Lemmas.CobordismProgram.SpectrumMaps.RealisationUnit
import Canon.CobordismProgram.SphereGamma.Proofs.Special
import Canon.HigherCat.NFold.Witnesses.CompleteObjects

/-!
# The assembly map of a connective spectrum is a level equivalence

For a spectrum without homotopy in negative degrees both sides of the assembly map are
Ω-spectra whose levels after the first are connected, and at the level `0` the map is an
equivalence.

## Main results

* `CobordismProgram.isGrouplikeSpecial_infiniteLoopGamma`: the Γ-space is grouplike special.
* `CobordismProgram.isWeakEquivalence_assembly`: the assembly map is a level equivalence.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open scoped unitInterval

noncomputable section

namespace CobordismProgram

variable (E : SequentialSpectrum.{0})

/-- The Γ-space of an infinite loop space is grouplike special. -/
theorem isGrouplikeSpecial_infiniteLoopGamma :
    Segal.IsGrouplikeSpecial (infiniteLoopGamma E) where
  segal := (isSegalSpecial_infiniteLoopGamma E).segal
  inverse x := by
    have hD := isSegalSpecial_infiniteLoopGamma E
    obtain ⟨y, p, e, h₀, -, h₂⟩ := isInvertibleObj_infiniteLoopGamma E x
    have key : ∀ {a b : ((infiniteLoopGamma E).obj (1 : ℕ)) _⦋0⦌},
        IsEquivalentObj ((constantTarget 1 (infiniteLoopGamma E)).obj (1 : ℕ)) a b →
          SSet.π₀.mk a = SSet.π₀.mk b := fun h =>
      (isEquivalentObj_iff_of_isCompleteNFoldSegal
        ((isSymmetricMonoidalComplete_constantTarget hD 1).2 _) _ _).1 h
    exact ⟨p, e, key h₀, key h₂⟩

namespace assembly

/-- The wedge of one copy of a spectrum, as its smash product with the zero sphere. -/
def oneCopyHom : (smashFiniteSet E).obj ((1 : ℕ) : SegalGamma) ⟶ sphereSmash E 0 where
  app q := ⟨Quot.lift (fun p : E.space q × Fin 2 =>
      if p.2 = 0 then (sphereSmash E 0).base q else sphereMk E 0 q p.1 0)
      (fun p p' h => by
        have key : ∀ r : E.space q × Fin 2, r.1 = E.base q ∨ r.2 = 0 →
            (if r.2 = 0 then (sphereSmash E 0).base q else sphereMk E 0 q r.1 0) =
              (sphereSmash E 0).base q := fun r hr => by
          split_ifs with h0
          · rfl
          · rw [hr.resolve_right h0]
            exact sphereLevels.sphereMk_base E 0 q 0
        exact (key p h.1).trans (key p' h.2).symm),
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun a => by
      by_cases ha : a = 0
      · simp only [ha, if_true]
        exact continuous_const
      · simp only [ha, if_false]
        exact (sphereLevels.continuous_sphereMk E 0 q).comp (Continuous.prodMk_left 0))⟩
  app_base q := by
    change (if (0 : Fin 2) = 0 then (sphereSmash E 0).base q else sphereMk E 0 q (E.base q) 0) = _
    exact if_pos rfl
  app_structMap q t := Quot.ind fun p => by
    change (if p.2 = 0 then (sphereSmash E 0).base (q + 1) else
        sphereMk E 0 (q + 1) (E.structMap q (t, p.1)) 0) =
      (sphereSmash E 0).structMap q (t,
        if p.2 = 0 then (sphereSmash E 0).base q else sphereMk E 0 q p.1 0)
    split_ifs
    · exact ((sphereSmash E 0).structMap_base q t).symm
    · rfl

/-- A class of the smash product with the zero sphere, in the only copy. -/
def oneCopyInv : sphereSmash E 0 ⟶ (smashFiniteSet E).obj ((1 : ℕ) : SegalGamma) where
  app q := ⟨Quot.map (fun p : E.space q × (Fin 0 → I) => (p.1, (1 : Fin 2))) fun p p' h => by
      have key : ∀ r : E.space q × (Fin 0 → I),
          E.IsCollapsed (Fin 0 → I) (Cube.boundary (Fin 0)) q r → r.1 = E.base q :=
        fun r hr => hr.resolve_right fun ⟨i, _⟩ => i.elim0
      exact ⟨Or.inl (key p h.1), Or.inl (key p' h.2)⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_fst.prodMk continuous_const))⟩
  app_base q := Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
  app_structMap q t := Quot.ind fun p => rfl

/-- The two maps are inverse to each other. -/
theorem isIso_oneCopyHom : IsIso (oneCopyHom E) := by
  refine ⟨oneCopyInv E, SequentialSpectrum.hom_ext fun q => Quot.ind fun p => ?_,
    SequentialSpectrum.hom_ext fun q => Quot.ind fun p => ?_⟩
  · obtain ⟨x, a⟩ := p
    change (oneCopyInv E).app q (if a = 0 then (sphereSmash E 0).base q else
      sphereMk E 0 q x 0) = Quot.mk _ (x, a)
    fin_cases a
    · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
    · rfl
  · exact congrArg (Quot.mk _) (Prod.ext rfl (Subsingleton.elim _ _))

/-- The level `0` of the assembly, on the value at `⟨1⟩`. -/
theorem toLevelZero_level {k : SimplexCategoryᵒᵖ}
    (y : ((infiniteLoopGamma E).obj ((1 : ℕ) : SegalGamma)).obj k) :
    (level E 0).app k (Quot.mk _ (some y)) = (infiniteLoop.map (oneCopyHom E)).app k y := by
  obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
  refine (levelFun_ι E 0 q k x).trans (Eq.trans ?_ (infiniteLoop_map_ι _ x).symm)
  refine congrArg ((colimit.ι (loopSystem (sphereSmash E 0)) q).app k) ?_
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  refine GenLoop.ext _ _ fun v => ?_
  obtain ⟨⟨p, a⟩, hp⟩ := Quot.exists_rep ((TopCat.toSSetObjEquiv _ k x z).1 v)
  change point E 0 q k (z, (TopCat.toSSetObjEquiv _ k x z).1 v) =
    SequentialSpectrum.Hom.app (oneCopyHom E) q ((TopCat.toSSetObjEquiv _ k x z).1 v)
  rw [← hp]
  change pointFun E 0 q k z (p, a) =
    if (a : Fin 2) = 0 then (sphereSmash E 0).base q else sphereMk E 0 q p 0
  by_cases ha : a = 0
  · exact (pointFun_collapsed E 0 q k z (Or.inr ha)).trans (if_pos ha).symm
  · exact ((if_neg ha).trans (congrArg (sphereMk E 0 q p) (Subsingleton.elim _ _))).trans
      (if_neg ha).symm

end assembly

/-- The levels of the spectrum of the infinite loop spaces of smash products with spheres are
Kan complexes. -/
theorem kanComplex_sphereLevels (n : ℕ) : SSet.KanComplex ((sphereLevels.obj E).X n) :=
  SphereGamma.kanComplex_infiniteLoop_obj _

/-- The spectrum of the infinite loop spaces of smash products with spheres is an Ω-spectrum. -/
theorem isWeakEquivalence_adjointStructureMap_sphereLevels (n : ℕ) :
    IsWeakEquivalence ((sphereLevels.obj E).adjointStructureMap n) :=
  isWeakEquivalence_adjointStructureMap_of_coherent (stabilisation.kanComplex E)
    (kanComplex_sphereLevels E) (interchange E)
    (fun m => (show lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (interchange E).app m =
      interchange.level E m from (lift_fst_assoc _ _ _).trans (Category.id_comp _)) ▸
        interchange.isWeakEquivalence_level E m)
    (fun m => @isWeakEquivalence_of_isIso _ _ _ (isIso_adjointStructureMap_stabilisation E m)) n

/-- The levels after the first are connected for a spectrum without negative homotopy. -/
theorem subsingleton_π₀_sphereLevels (hE : ∀ k : ℤ, k < 0 → Subsingleton (E.homotopyGroup k))
    (n : ℕ) : Subsingleton (SSet.π₀ ((sphereLevels.obj E).X (n + 1))) := by
  have := hE (-((n + 1 : ℕ) : ℤ)) (by omega)
  have := subsingleton_π₀_infiniteLoop_shift E (n + 1)
  exact (interchange.isWeakEquivalence_level E (n + 1)).bijective_mapπ₀.2.subsingleton

/-- The level `0` of the assembly is an isomorphism. -/
theorem isIso_assembly_zero : IsIso ((assembly E).app 0) := by
  have := assembly.isIso_oneCopyHom E
  suffices h : ∀ k : SimplexCategoryᵒᵖ, Function.Bijective ((assembly.level E 0).app k) by
    have : ∀ k, IsIso ((assembly.level E 0).app k) := fun k => (isIso_iff_bijective _).2 (h k)
    exact NatIso.isIso_of_isIso_app (assembly.level E 0)
  intro k
  have hb : Function.Bijective ((infiniteLoop.map (assembly.oneCopyHom E)).app k) :=
    (isIso_iff_bijective _).1 inferInstance
  let y₀ := (infiniteLoopBase ((smashFiniteSet E).obj ((0 : ℕ) : SegalGamma))).app k PUnit.unit
  have hs : ∀ a : (deloopingLevel (infiniteLoopGamma E) 0).obj k,
      ∃ y : ((infiniteLoopGamma E).obj ((1 : ℕ) : SegalGamma)).obj k, Quot.mk _ (some y) = a := by
    rintro ⟨_ | y⟩
    · exact ⟨((infiniteLoopGamma E).map (fromZero _)).app k y₀, Quot.sound ⟨rfl, y₀, rfl⟩⟩
    · exact ⟨y, rfl⟩
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · obtain ⟨y, rfl⟩ := hs a
    obtain ⟨y', rfl⟩ := hs b
    exact congrArg (fun w => Quot.mk _ (some w))
      (hb.1 ((assembly.toLevelZero_level E y).symm.trans
        (hab.trans (assembly.toLevelZero_level E y'))))
  · obtain ⟨y, hy⟩ := hb.2 z
    exact ⟨Quot.mk _ (some y), (assembly.toLevelZero_level E y).trans hy⟩

/-- The levels of the spectrum of a Γ-space after the first are connected. -/
theorem subsingleton_π₀_deloopingLevel_succ (A : SegalGamma ⥤ SSet.{0}) (n : ℕ) :
    Subsingleton (SSet.π₀ (deloopingLevel A (n + 1))) := by
  have h : ∀ m : SegalGamma, (show ℕ from m) = 0 →
      ∀ x : (reducedSimplices A).obj (m, op ⦋0⦌), x = Quot.mk _ none := by
    rintro m rfl x
    exact reducedGamma.eq_base_zero A _ x
  have hv : Subsingleton ((deloopingLevel A (n + 1)) _⦋0⦌) :=
    subsingleton_of_forall_eq _ (h _ (Nat.mul_zero _))
  exact SSet.π₀.mk_surjective.subsingleton

/-- **The assembly map of a spectrum without negative homotopy is a level equivalence**, by
Segal's theorem on the spectra of grouplike special Γ-spaces. -/
theorem isWeakEquivalence_assembly
    (hE : ∀ k : ℤ, k < 0 → Subsingleton (E.homotopyGroup k)) (n : ℕ) :
    IsWeakEquivalence ((assembly E).app n) := by
  let B := deloopingSpectrumSSet (infiniteLoopGamma E)
  let f' := singularSpectrum.map (spectrumRealisation.map (assembly E))
  let uB : B ⟶ singularSpectrum.obj (spectrumRealisation.obj B) := realisationUnit.app B
  let uL : sphereLevels.obj E ⟶
      singularSpectrum.obj (spectrumRealisation.obj (sphereLevels.obj E)) := realisationUnit.app _
  have nat : ∀ m, (assembly E).app m ≫ uL.app m = uB.app m ≫ f'.app m := fun m =>
    congrArg (fun g => SSet.Spectrum.Hom.app g m) (realisationUnit.naturality (assembly E))
  have hB : ∀ m, IsWeakEquivalence (uB.app m) := isWeakEquivalence_realisationUnit B
  have hL : ∀ m, IsWeakEquivalence (uL.app m) := isWeakEquivalence_realisationUnit _
  refine (hL n).of_comp_right ((nat n).symm ▸ (hB n).comp
    (isWeakEquivalence_app_of_connected (kanComplex_singularSpectrum _)
      (kanComplex_singularSpectrum _)
      (Segal.isWeakEquivalence_adjointStructureMap (isGrouplikeSpecial_infiniteLoopGamma E)
        (kanComplex_singularSpectrum _) uB hB)
      (isWeakEquivalence_adjointStructureMap_of_hom (kanComplex_sphereLevels E)
        (kanComplex_singularSpectrum _) uL hL
        (isWeakEquivalence_adjointStructureMap_sphereLevels E))
      (fun m => ?_) (fun m => ?_) f' ((hB 0).of_comp_left ?_) n))
  · have : Subsingleton (SSet.π₀ (B.X (m + 1))) :=
      subsingleton_π₀_deloopingLevel_succ (infiniteLoopGamma E) m
    exact (hB (m + 1)).bijective_mapπ₀.2.subsingleton
  · have := subsingleton_π₀_sphereLevels E hE m
    exact (hL (m + 1)).bijective_mapπ₀.2.subsingleton
  · have := isIso_assembly_zero E
    rw [← nat]
    exact (isWeakEquivalence_of_isIso _).comp (hL 0)

end CobordismProgram
