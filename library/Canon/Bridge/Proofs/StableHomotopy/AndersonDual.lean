import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.Bridge.Proofs.StableHomotopy.HomotopyCategory
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDualExists
import Canon.Other.Proofs.Lemmas.StableHomotopy.ComplexCharacters
import Canon.Other.Proofs.Lemmas.StableHomotopy.StemExponent

/-!
# The Anderson dual in the two parts of the library

The homotopy fibres of the two parts of the library differ by the direction of the paths, and representing
the homomorphisms of `π_0` is the same property in both homotopy categories. The other part of the library
constructs `Iℤ(1)`; as the positive stems are torsion, its Eilenberg–MacLane spectrum of `ℂ`
represents the complex homomorphisms of `π_0`, so `Iℤ(1)` exists in the sense of
`SequentialSpectrum.IsAndersonDual 0`.

## Main results

* `SequentialSpectrum.fiberToOtherIso`: the homotopy fibres agree.
* `SequentialSpectrum.exists_isAndersonDual_zero`: `Iℤ(1)` exists.
* `SequentialSpectrum.exists_isBrownComenetzDual`: `I_{ℂˣ}` exists.
* `SequentialSpectrum.IsAndersonDual.toOther`: an `Iℤ(1)` of this library is one of the other.
-/

noncomputable section

open CategoryTheory
open scoped unitInterval

namespace SequentialSpectrum

open Canon.StableHomotopy (stableEquivalences)
open Canon.StableHomotopy.Spectrum (inducedMap stableHomotopyMap IsAdditive homotopyFibre)

variable {X Y : SequentialSpectrum.{0}}

/-- The two homotopy fibres of a map of spectra are isomorphic, the paths being reversed. -/
def fiberToOtherIso (f : X ⟶ Y) : toOther.obj (fiber f) ≅ homotopyFibre (toOther.map f) where
  hom :=
    { app := fun n => ⟨fun q : (Hom.app f n).MappingFiber (Y.base n) =>
          (⟨(q.1.1, q.1.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩),
            (congrArg q.1.2 unitInterval.symm_zero).trans q.2.2,
            (congrArg q.1.2 unitInterval.symm_one).trans q.2.1⟩ :
            Canon.StableHomotopy.Spectrum.FibreSpace (toOther.map f) n),
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((ContinuousMap.continuous_precomp _).comp
            (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
      map_base := fun _ => rfl
      comm := fun _ _ _ => rfl }
  inv :=
    { app := fun n => ⟨fun q : Canon.StableHomotopy.Spectrum.FibreSpace (toOther.map f) n =>
          (⟨(q.1.1, q.1.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩),
            (congrArg q.1.2 unitInterval.symm_zero).trans q.2.2,
            (congrArg q.1.2 unitInterval.symm_one).trans q.2.1⟩ :
            (Hom.app f n).MappingFiber (Y.base n)),
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((ContinuousMap.continuous_precomp _).comp
            (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
      map_base := fun _ => rfl
      comm := fun _ _ _ => rfl }
  hom_inv_id := Canon.StableHomotopy.Spectrum.Hom.ext (funext fun _ =>
    ContinuousMap.ext fun q => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
      congrArg q.1.2 (unitInterval.symm_symm t))))
  inv_hom_id := Canon.StableHomotopy.Spectrum.Hom.ext (funext fun _ =>
    ContinuousMap.ext fun q => Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
      congrArg q.1.2 (unitInterval.symm_symm t))))

/-- The homomorphism of `π_0` read from an additive function on the other part of the library's group. -/
def characterOfOther {E : Canon.StableHomotopy.Spectrum} {M : Type} [CommGroup M]
    {θ : E.StableHomotopyGroup 0 → Additive M} (h : E.IsAdditive 0 θ) :
    (ofOther.obj E).homotopyGroup 0 →* M :=
  MonoidHom.mk' (fun x => (θ ((ofOther.obj E).homotopyGroupToOther 0 x)).toMul) fun x y =>
    congrArg Additive.toMul
      ((congrArg θ ((ofOther.obj E).homotopyGroupToOther_mul 0 x y)).trans (h.map_add _ _))

/-- A homomorphism of `π_0` read as an additive function on the other part of the library's group. -/
def characterToOther {M : Type} [CommGroup M] (χ : X.homotopyGroup 0 →* M) :
    (toOther.obj X).StableHomotopyGroup 0 → Additive M :=
  fun c => Additive.ofMul (χ ((X.homotopyGroupEquivOther 0).symm (Multiplicative.ofAdd c)))

/-- The value of `SequentialSpectrum.characterToOther`. -/
theorem characterToOther_apply {M : Type} [CommGroup M] (χ : X.homotopyGroup 0 →* M)
    (x : X.homotopyGroup 0) :
    characterToOther χ (X.homotopyGroupToOther 0 x) = Additive.ofMul (χ x) :=
  congrArg (fun y => Additive.ofMul (χ y)) ((X.homotopyGroupEquivOther 0).symm_apply_apply x)

/-- An additive function read as a homomorphism and back is the same function. -/
theorem characterToOther_characterOfOther {E : Canon.StableHomotopy.Spectrum} {M : Type}
    [CommGroup M] {θ : E.StableHomotopyGroup 0 → Additive M} (h : E.IsAdditive 0 θ) :
    characterToOther (characterOfOther h) = θ := funext fun c => by
  obtain ⟨x, rfl⟩ := (ofOther.obj E).homotopyGroupToOther_surjective 0 c
  exact characterToOther_apply (characterOfOther h) x

/-- A homomorphism read in the other part of the library is additive. -/
theorem isAdditive_characterToOther {M : Type} [CommGroup M] (χ : X.homotopyGroup 0 →* M) :
    IsAdditive (toOther.obj X) 0 (characterToOther χ) := fun n m h f g => by
  rw [← Canon.StableHomotopy.Spectrum.mk_add_mk h f g]
  simp only [characterToOther, ofAdd_add, map_mul, ofMul_mul]

/-- Representing the homomorphisms of `π_0` is the same property in the two homotopy
categories. -/
theorem representsCharacters_iff_bijOn {M : Type} [CommGroup M] (θ : X.homotopyGroup 0 →* M) :
    X.RepresentsCharacters θ ↔ ∀ B : Canon.StableHomotopy.Spectrum,
      Set.BijOn (fun u : Canon.StableHomotopy.HomotopyClasses B (toOther.obj X) =>
        characterToOther θ ∘ inducedMap u 0) Set.univ {χ | B.IsAdditive 0 χ} := by
  have key (B : SequentialSpectrum.{0}) (g : HomotopyClasses B X) :
      characterToOther θ ∘ inducedMap (classesEquivOther B X g) 0 =
        characterToOther (θ.comp ((hoHomotopyGroupCommGrp 0).map g).hom) := by
    funext c
    obtain ⟨x, rfl⟩ := B.homotopyGroupToOther_surjective 0 c
    exact (congrArg (characterToOther θ) (inducedMap_classesEquivOther g 0 x)).trans
      ((characterToOther_apply θ _).trans
        (characterToOther_apply (θ.comp ((hoHomotopyGroupCommGrp 0).map g).hom) x).symm)
  have inj (B : SequentialSpectrum.{0}) :
      Function.Injective (characterToOther (X := B) (M := M)) := fun χ χ' e =>
    MonoidHom.ext fun x => Additive.ofMul.injective ((characterToOther_apply χ x).symm.trans
      ((congrFun e _).trans (characterToOther_apply χ' x)))
  refine ⟨fun h B => ⟨fun u _ => ?_, fun u _ v _ e => ?_, fun χ hχ => ?_⟩,
    fun h B => ⟨fun g g' e => ?_, fun χ => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := (classesEquivOther (ofOther.obj B) X).surjective u
    show IsAdditive _ 0 (characterToOther θ ∘ inducedMap (classesEquivOther (ofOther.obj B) X g) 0)
    rw [key]
    exact isAdditive_characterToOther _
  · obtain ⟨g, rfl⟩ := (classesEquivOther (ofOther.obj B) X).surjective u
    obtain ⟨g', rfl⟩ := (classesEquivOther (ofOther.obj B) X).surjective v
    exact congrArg _ ((h _).1 (inj _ ((key _ g).symm.trans (e.trans (key _ g')))))
  · obtain ⟨g, hg⟩ := (h (ofOther.obj B)).2 (characterOfOther hχ)
    exact ⟨classesEquivOther _ X g, Set.mem_univ _, ((key _ g).trans
      (congrArg characterToOther hg)).trans (characterToOther_characterOfOther hχ)⟩
  · refine (classesEquivOther B X).injective ((h _).injOn (Set.mem_univ _) (Set.mem_univ _) ?_)
    exact (key B g).trans ((congrArg characterToOther e).trans (key B g').symm)
  · obtain ⟨u, -, hu⟩ := (h _).surjOn (isAdditive_characterToOther χ)
    obtain ⟨g, rfl⟩ := (classesEquivOther B X).surjective u
    exact ⟨g, inj B ((key B g).symm.trans hu)⟩

/-- A character that the other part of the library classifies defines a Brown–Comenetz dual. -/
theorem isBrownComenetzDual_iff_bijOn (ε : X.homotopyGroup 0 →* ℂˣ) :
    X.IsBrownComenetzDual ε ↔ ∀ B : Canon.StableHomotopy.Spectrum,
      Set.BijOn (fun u : Canon.StableHomotopy.HomotopyClasses B (toOther.obj X) =>
        characterToOther ε ∘ inducedMap u 0) Set.univ {χ | B.IsAdditive 0 χ} := by
  refine Iff.trans ?_ (representsCharacters_iff_bijOn ε)
  exact ⟨fun h B => (h B).1, fun h B => ⟨h B, fun f g => MonoidHom.ext fun z =>
    (congrArg ε (hoHomotopyGroupCommGrp_map_add 0 f g z)).trans (map_mul ε _ _)⟩⟩

/-- The spectrum `Iℤ(1)` exists. -/
theorem exists_isAndersonDual_zero : ∃ J : SequentialSpectrum.{0}, J.IsAndersonDual 0 := by
  obtain ⟨-, H, K, e, ι, θ, hH, hK, he, -⟩ := Canon.StableHomotopy.exists_isAndersonDual
  let ι' : H.StableHomotopyGroup 0 → Additive (Multiplicative ℂ) :=
    fun c => Additive.ofMul (Multiplicative.ofAdd (ι c))
  have hι' : H.IsAdditive 0 ι' := fun n m h a b =>
    congrArg (fun z => Additive.ofMul (Multiplicative.ofAdd z)) (hH.1 n m h a b)
  have hrep := hH.representsHoms fun k hk c =>
    (Canon.StableHomotopy.exists_nsmul_stem_eq_zero hk).imp fun _ h => ⟨h.1, h.2 c⟩
  refine ⟨fiber (ofOther.map e), ofOther.obj H, ofOther.obj K, characterOfOther hι',
    characterOfOther hK.1, ofOther.map e, ⟨?_, fun k hk => ?_⟩, ?_, ?_, fun x => ?_, ⟨Iso.refl _⟩⟩
  · exact Additive.toMul.bijective.comp ((Multiplicative.ofAdd.bijective.comp hH.2.1).comp
      ⟨homotopyGroupToOther_injective _ 0, homotopyGroupToOther_surjective _ 0⟩)
  · exact (subsingleton_toOther_iff k).1 (hH.2.2 k hk)
  · refine (representsCharacters_iff_bijOn _).2 fun B => ⟨fun u _ => ?_, fun u _ v _ h => ?_,
      fun χ hχ => ?_⟩
    · rw [characterToOther_characterOfOther hι']
      exact fun n m h a b => (congrArg (ι' ∘ inducedMap u 0)
        (Canon.StableHomotopy.Spectrum.mk_add_mk h a b).symm).trans ((congrArg ι'
          (Canon.StableHomotopy.Spectrum.inducedMap_add u _ _)).trans (hι'.map_add _ _))
    · rw [characterToOther_characterOfOther hι'] at h
      exact (hrep B).1 (AddMonoidHom.ext fun c =>
        hH.2.1.1 (Multiplicative.ofAdd.injective (congrFun h c)))
    · let eι := AddEquiv.ofBijective hH.1.toAddMonoidHom hH.2.1
      let f : B.StableHomotopyGroup 0 →+ ℂ := AddMonoidHom.mk'
        (fun c => Multiplicative.toAdd (χ c).toMul) fun a b =>
          congrArg (fun z : Additive (Multiplicative ℂ) => Multiplicative.toAdd z.toMul)
            (hχ.map_add a b)
      obtain ⟨u, hu⟩ := (hrep B).2 (eι.symm.toAddMonoidHom.comp f)
      refine ⟨u, Set.mem_univ _, funext fun c => ?_⟩
      show characterToOther (characterOfOther hι') (inducedMap u 0 c) = χ c
      rw [characterToOther_characterOfOther hι',
        show inducedMap u 0 c = eι.symm (f c) from DFunLike.congr_fun hu c]
      exact congrArg (fun z => Additive.ofMul (Multiplicative.ofAdd z)) (eι.apply_symm_apply (f c))
  · rw [isBrownComenetzDual_iff_bijOn, characterToOther_characterOfOther hK.1]
    exact hK.2
  · refine Eq.trans ?_ (he ((ofOther.obj H).homotopyGroupToOther 0 x))
    exact congrArg (fun c => ((θ c).toMul : ℂ)) (homotopyGroupEquivOther_map 0 (ofOther.map e) x)

/-- The spectrum `I_{ℂˣ}` exists: the characters of `π_0` are representable. -/
theorem exists_isBrownComenetzDual :
    ∃ (K : SequentialSpectrum.{0}) (ε : K.homotopyGroup 0 →* ℂˣ), K.IsBrownComenetzDual ε := by
  obtain ⟨-, -, K, -, ε, -, -, -, hK, -⟩ := exists_isAndersonDual_zero
  exact ⟨K, ε, hK⟩

/-- An `Iℤ(1)` of this library is an Anderson dual in the sense of the other part of the library. -/
theorem IsAndersonDual.toOther {J : SequentialSpectrum.{0}} (h : J.IsAndersonDual 0) :
    Canon.StableHomotopy.IsAndersonDual (toOther.obj J) := by
  obtain ⟨H, K, θ, ε, f, ⟨hb, hH⟩, -, hI, hf, ⟨i⟩⟩ := h
  refine ⟨_, _, SequentialSpectrum.toOther.map f,
    fun c => Multiplicative.toAdd (characterToOther θ c).toMul, characterToOther ε,
    ⟨fun n m hm a b => ?_, ?_, fun k hk => (subsingleton_toOther_iff k).2 (hH k hk)⟩,
    ⟨isAdditive_characterToOther ε, (isBrownComenetzDual_iff_bijOn ε).1 hI⟩, fun c => ?_, ?_⟩
  · exact congrArg (fun z : Additive (Multiplicative ℂ) => Multiplicative.toAdd z.toMul)
      (isAdditive_characterToOther θ n m hm a b)
  · exact Multiplicative.toAdd.bijective.comp
      (hb.comp ((homotopyGroupEquivOther H 0).symm.bijective.comp Multiplicative.ofAdd.bijective))
  · obtain ⟨x, rfl⟩ := H.homotopyGroupToOther_surjective 0 c
    have e := homotopyGroupEquivOther_map 0 f x
    refine (congrArg (fun z => ((characterToOther ε z).toMul : ℂ)) e.symm).trans ?_
    refine (congrArg (fun z : Additive ℂˣ => (z.toMul : ℂ)) (characterToOther_apply ε _)).trans ?_
    refine (hf x).trans (congrArg (fun z : Additive (Multiplicative ℂ) =>
      Complex.exp (Multiplicative.toAdd z.toMul)) (characterToOther_apply θ x).symm)
  · exact ⟨hoToOther.mapIso i ≪≫ stableEquivalences.Q.mapIso (fiberToOtherIso f)⟩

end SequentialSpectrum
