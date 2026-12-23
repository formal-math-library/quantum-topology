import Canon.Lemmas.CobordismProgram.SpectrumMaps.Cotensor
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Components
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Invariance
import Canon.Lemmas.HigherCat.IntervalVertices

/-!
# Restriction along maps that a stabilisation inverts

Let `T` be an endofunctor of spectra that keeps level equivalences, with a natural map `η` from
the identity that is a level equivalence at the functions from every simplicial set to the
target `K`.  Then restriction along every map that `T` carries to a level equivalence is a weak
equivalence of the spaces of maps into `K`.  The argument: every class of coherent maps into `K`
is pulled back from the evaluation of the strict spectrum, and `η` moves it to the image of `T`.

## Main statements

* `CobordismProgram.coherentMapsSpace.isWeakEquivalence_restriction_of_map`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram

open CoherentSpectrumMap

namespace coherentMapsSpace

/-- The simplicial point. -/
abbrev point : SSet.{u} := SSet.stdSimplex.obj ⦋0⦌

/-- Homotopy classes of coherent maps. -/
abbrev Classes (E F : SSet.Spectrum.{u}) : Type u :=
  HomotopyClass point (coherentMapsSpace E F)

/-- The class of a coherent map. -/
noncomputable def classOf {E F : SSet.Spectrum.{u}} (c : CoherentSpectrumMap E F point) :
    Classes E F :=
  HomotopyClass.mk (homEquiv.symm c)

/-- Restriction on classes. -/
noncomputable def classMap {E E' : SSet.Spectrum.{u}} (g : E ⟶ E') (F : SSet.Spectrum.{u}) :
    Classes E' F → Classes E F :=
  HomotopyClass.postcomp point (restriction g F)

/-- Restriction of the class of a coherent map. -/
theorem classMap_classOf {E E' F : SSet.Spectrum.{u}} (g : E ⟶ E')
    (c : CoherentSpectrumMap E' F point) : classMap g F (classOf c) = classOf (source g c) := by
  refine congrArg HomotopyClass.mk (homEquiv.injective ?_)
  rw [homEquiv_restriction, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Restriction on classes along a composite. -/
theorem classMap_comp {E E' E'' : SSet.Spectrum.{u}} (g : E ⟶ E') (g' : E' ⟶ E'')
    (F : SSet.Spectrum.{u}) (c : Classes E'' F) :
    classMap (g ≫ g') F c = classMap g F (classMap g' F c) := by
  obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
  exact congrArg HomotopyClass.mk
    ((congrArg (φ ≫ ·) (restriction_comp g g' F)).trans (Category.assoc _ _ _).symm)

/-- Restriction along a level equivalence is bijective on classes. -/
theorem bijective_classMap {E E' : SSet.Spectrum.{u}} (g : E ⟶ E') {F : SSet.Spectrum.{u}}
    (hF : ∀ n, SSet.KanComplex (F.X n)) (hg : ∀ n, IsWeakEquivalence (g.app n)) :
    Function.Bijective (classMap g F) := by
  have := kanComplex hF E
  have := kanComplex hF E'
  obtain ⟨h, h₁, h₂⟩ := (isWeakEquivalence_restriction g hg hF).exists_homotopyInverse
  refine Function.bijective_iff_has_inverse.2 ⟨HomotopyClass.postcomp point h, fun c => ?_,
    fun c => ?_⟩ <;> obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
  · exact ((congrArg HomotopyClass.mk (Category.assoc _ _ _)).trans
      (HomotopyClass.mk_comp_congr_right φ h₁)).trans
        (congrArg HomotopyClass.mk (Category.comp_id φ))
  · exact ((congrArg HomotopyClass.mk (Category.assoc _ _ _)).trans
      (HomotopyClass.mk_comp_congr_right φ h₂)).trans
        (congrArg HomotopyClass.mk (Category.comp_id φ))

section

variable (T : SSet.Spectrum.{u} ⥤ SSet.Spectrum.{u}) (η : 𝟭 SSet.Spectrum.{u} ⟶ T)
  (hT : ∀ {X Y : SSet.Spectrum.{u}} (f : X ⟶ Y), (∀ n, IsWeakEquivalence (f.app n)) →
    ∀ n, IsWeakEquivalence ((T.map f).app n))
  {K : SSet.Spectrum.{u}} (hK : ∀ n, SSet.KanComplex (K.X n))
  (hη : ∀ n, IsWeakEquivalence ((η.app K).app n))

include hT hK hη in
/-- The unit is a level equivalence at the strict spectrum. -/
theorem isWeakEquivalence_unit_strictSpectrum (n : ℕ) :
    IsWeakEquivalence ((η.app (strictSpectrum K)).app n) := by
  have h : (strictUnit K).app n ≫ (η.app (strictSpectrum K)).app n =
      (η.app K).app n ≫ (T.map (strictUnit K)).app n :=
    congrArg (fun t => SSet.Spectrum.Hom.app t n) (η.naturality (strictUnit K))
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_strictUnit hK n) ?_
  rw [h]
  exact (hη n).comp (hT _ (fun m => isWeakEquivalence_strictUnit hK m) n)

variable {e : Classes (T.obj (strictSpectrum K)) K}
  (he : classMap (η.app (strictSpectrum K)) K e = classOf (evalFamily K))

include he in
/-- Every class is pulled back from the stabilised strict spectrum. -/
theorem classOf_eq {E : SSet.Spectrum.{u}} (c : CoherentSpectrumMap E K point) :
    classOf c = classMap (η.app E) K (classMap (T.map (strictify c)) K e) := by
  have hn : η.app E ≫ T.map (strictify c) = strictify c ≫ η.app (strictSpectrum K) :=
    (η.naturality (strictify c)).symm
  rw [← classMap_comp, hn, classMap_comp, he, classMap_classOf, source_strictify]

include hT hK hη in
/-- Restriction along a map inverted by the stabilisation is bijective on classes. -/
theorem bijective_classMap_of_map {E E' : SSet.Spectrum.{u}} (g : E ⟶ E')
    (hg : ∀ n, IsWeakEquivalence ((T.map g).app n)) :
    Function.Bijective (classMap g K) := by
  obtain ⟨e, he⟩ := (bijective_classMap (η.app (strictSpectrum K)) hK
    (isWeakEquivalence_unit_strictSpectrum T η hT hK hη)).2 (classOf (evalFamily K))
  constructor
  · intro a b hab
    obtain ⟨φa, rfl⟩ := HomotopyClass.mk_surjective a
    obtain ⟨φb, rfl⟩ := HomotopyClass.mk_surjective b
    obtain ⟨ca, rfl⟩ := homEquiv.symm.surjective φa
    obtain ⟨cb, rfl⟩ := homEquiv.symm.surjective φb
    change classMap g K (classOf ca) = classMap g K (classOf cb) at hab
    change classOf ca = classOf cb
    rw [classOf_eq T η he ca, classOf_eq T η he cb]
    refine congrArg (classMap (η.app E') K) ((bijective_classMap _ hK hg).1 ?_)
    rw [← classMap_comp, ← classMap_comp, ← T.map_comp, ← T.map_comp]
    have := kanComplex hK E
    rw [classMap_classOf, classMap_classOf] at hab
    obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq (W := coherentMapsSpace E K) hab
    let v : Fin 2 → (𝟙_ SSet.{u} ⟶ Δ[1]) := fun i =>
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)
    let P := Cotensor.obj Δ[1] K
    have hP : ∀ n, SSet.KanComplex (P.X n) := fun n =>
      have := hK n
      Cotensor.kanComplex_funSpace Δ[1] (K.X n)
    have hv : ∀ i, IsWeakEquivalence (v i) := fun i => by
      refine IsWeakEquivalence.of_comp_right isWeakEquivalence_stdSimplex_one_from ?_
      exact isWeakEquivalence_of_homotopyInverse _ (toUnit _)
        (congrArg HomotopyClass.mk (toUnit_unique _ _))
        (congrArg HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    have hev : ∀ i n, IsWeakEquivalence ((Cotensor.eval K (v i)).app n) := fun i =>
      Cotensor.isWeakEquivalence_eval (v i) hK (hv i)
    have hconst : ∀ n, IsWeakEquivalence ((Cotensor.const Δ[1] K).app n) := fun n => by
      refine IsWeakEquivalence.of_comp_right (hev 0 n) ?_
      have h : (Cotensor.const Δ[1] K).app n ≫ (Cotensor.eval K (v 0)).app n = 𝟙 (K.X n) :=
        congrArg (fun t => SSet.Spectrum.Hom.app t n) (Cotensor.const_eval K (v 0))
      rw [h]
      exact isWeakEquivalence_id _
    let h : E ⟶ strictSpectrum P := strictify (Cotensor.familyEquiv.symm (homEquiv H.h))
    have hend : ∀ i (c : CoherentSpectrumMap E' K point),
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H.h =
          homEquiv.symm (source g c) →
        h ≫ strictMap P (Cotensor.eval K (v i)) = g ≫ strictify c := fun i c hc => by
      refine strictifyEquiv.injective ?_
      change source (h ≫ strictMap P (Cotensor.eval K (v i))) (evalFamily K) =
        source (g ≫ strictify c) (evalFamily K)
      rw [source_comp, source_strictMap, source_comp, source_strictify]
      change (source h (evalFamily P)).postcomp (Cotensor.eval K (v i)) = _
      rw [source_strictify, Cotensor.postcomp_eval, Equiv.apply_symm_apply, ← homEquiv_comp]
      refine homEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans ?_)
      rw [← hc]
      rfl
    have h₀ := hend 0 ca H.h₀
    have h₁ := hend 1 cb H.h₁
    rw [← h₀, ← h₁, T.map_comp, T.map_comp, classMap_comp, classMap_comp]
    refine congrArg (classMap (T.map h) K) ((bijective_classMap
      (T.map (strictMap K (Cotensor.const Δ[1] K))) hK
      (hT _ (isWeakEquivalence_strictMap _ hK hP hconst))).1 ?_)
    have hid : ∀ i, strictMap K (Cotensor.const Δ[1] K) ≫ strictMap P (Cotensor.eval K (v i)) =
        𝟙 (strictSpectrum K) := fun i => by
      refine strictifyEquiv.injective ?_
      change source (strictMap K (Cotensor.const Δ[1] K) ≫ strictMap P (Cotensor.eval K (v i)))
        (evalFamily K) = source (𝟙 _) (evalFamily K)
      rw [source_comp, source_strictMap, source_id]
      change (source (strictMap K (Cotensor.const Δ[1] K)) (evalFamily P)).postcomp
        (Cotensor.eval K (v i)) = _
      rw [source_strictMap]
      exact ext_apply
        (fun n k x κ => congrArg (fun t => (SSet.Spectrum.Hom.app t n).app k _)
          (Cotensor.const_eval K (v i)))
        fun n k x κ e t => congrArg (fun s => (SSet.Spectrum.Hom.app s (n + 1)).app k _)
          (Cotensor.const_eval K (v i))
    rw [← classMap_comp, ← classMap_comp, ← T.map_comp, ← T.map_comp, hid, hid]
  · intro x
    obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective x
    obtain ⟨c, rfl⟩ := homEquiv.symm.surjective φ
    obtain ⟨z, hz⟩ := (bijective_classMap (T.map g) hK hg).2
      (classMap (T.map (strictify c)) K e)
    refine ⟨classMap (η.app E') K z, ?_⟩
    have hn : g ≫ η.app E' = η.app E ≫ T.map g := η.naturality g
    rw [← classMap_comp, hn, classMap_comp, hz]
    exact (classOf_eq T η he c).symm

end

section

variable {E E' : SSet.Spectrum.{u}} (L : SSet.{u}) (K : SSet.Spectrum.{u})

/-- The interchange of the parameters of a homotopy of families. -/
noncomputable def interchange : (point ⊗ Δ[1]) ⊗ L ⟶ (point ⊗ L) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The inverse interchange. -/
noncomputable def interchangeInv : (point ⊗ L) ⊗ Δ[1] ⟶ (point ⊗ Δ[1]) ⊗ L :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- Classes of maps into the functions from `L` are the classes of maps with parameters in
`L`. -/
noncomputable def classEquiv (E : SSet.Spectrum.{u}) :
    Classes E (Cotensor.obj L K) ≃
      HomotopyClass (point ⊗ L) (coherentMapsSpace E K) where
  toFun := Quot.map (fun φ => homEquiv.symm (Cotensor.familyEquiv (homEquiv φ))) fun φ ψ ⟨H⟩ =>
    ⟨homotopyOfEnds
      (homEquiv.symm ((Cotensor.familyEquiv (homEquiv H.h)).precomp (interchangeInv L)))
      (homEquiv.injective (by
        rw [homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, precomp_precomp]
        refine Eq.trans ?_ (congrArg (fun t => Cotensor.familyEquiv (homEquiv t)) H.h₀)
        rw [homEquiv_comp, Cotensor.familyEquiv_precomp]
        rfl))
      (homEquiv.injective (by
        rw [homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, precomp_precomp]
        refine Eq.trans ?_ (congrArg (fun t => Cotensor.familyEquiv (homEquiv t)) H.h₁)
        rw [homEquiv_comp, Cotensor.familyEquiv_precomp]
        rfl))⟩
  invFun := Quot.map (fun φ => homEquiv.symm (Cotensor.familyEquiv.symm (homEquiv φ)))
    fun φ ψ ⟨H⟩ =>
    ⟨homotopyOfEnds
      (homEquiv.symm (Cotensor.familyEquiv.symm ((homEquiv H.h).precomp (interchange L))))
      (homEquiv.injective (Cotensor.familyEquiv.injective (by
        rw [homEquiv_comp, Equiv.apply_symm_apply, Cotensor.familyEquiv_precomp,
          Equiv.apply_symm_apply, precomp_precomp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        refine Eq.trans ?_ (congrArg (fun t => homEquiv t) H.h₀)
        rw [homEquiv_comp]
        rfl)))
      (homEquiv.injective (Cotensor.familyEquiv.injective (by
        rw [homEquiv_comp, Equiv.apply_symm_apply, Cotensor.familyEquiv_precomp,
          Equiv.apply_symm_apply, precomp_precomp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        refine Eq.trans ?_ (congrArg (fun t => homEquiv t) H.h₁)
        rw [homEquiv_comp]
        rfl)))⟩
  left_inv c := by
    obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg (Quot.mk _) (by simp)
  right_inv c := by
    obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg (Quot.mk _) (by simp)

/-- The equivalence of classes commutes with restriction. -/
theorem classEquiv_classMap (g : E ⟶ E') (c : Classes E' (Cotensor.obj L K)) :
    classEquiv L K E (classMap g _ c) =
      HomotopyClass.postcomp _ (restriction g K) (classEquiv L K E' c) := by
  obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
  refine congrArg (Quot.mk _) (homEquiv.injective ?_)
  rw [Equiv.apply_symm_apply, homEquiv_restriction, homEquiv_restriction,
    Equiv.apply_symm_apply, Cotensor.familyEquiv_source]

end

/-- **Restriction along a map inverted by a stabilisation is a weak equivalence** of the spaces
of maps into a target at whose function spectra the unit is a level equivalence. -/
theorem isWeakEquivalence_restriction_of_map (T : SSet.Spectrum.{u} ⥤ SSet.Spectrum.{u})
    (η : 𝟭 SSet.Spectrum.{u} ⟶ T)
    (hT : ∀ {X Y : SSet.Spectrum.{u}} (f : X ⟶ Y), (∀ n, IsWeakEquivalence (f.app n)) →
      ∀ n, IsWeakEquivalence ((T.map f).app n))
    {K : SSet.Spectrum.{u}} (hK : ∀ n, SSet.KanComplex (K.X n))
    (hη : ∀ (L : SSet.{u}) n, IsWeakEquivalence ((η.app (Cotensor.obj L K)).app n))
    {E E' : SSet.Spectrum.{u}} (g : E ⟶ E') (hg : ∀ n, IsWeakEquivalence ((T.map g).app n)) :
    IsWeakEquivalence (restriction g K) := by
  have key : ∀ L : SSet.{u}, Function.Bijective
      (HomotopyClass.postcomp (point ⊗ L) (restriction g K)) := fun L => by
    have hKL : ∀ n, SSet.KanComplex ((Cotensor.obj L K).X n) := fun n =>
      have := hK n
      Cotensor.kanComplex_funSpace L (K.X n)
    have h := bijective_classMap_of_map T η hT hKL (hη L) g hg
    have he : HomotopyClass.postcomp (point ⊗ L) (restriction g K) =
        classEquiv L K E ∘ classMap g _ ∘ (classEquiv L K E').symm := funext fun c => by
      simp [classEquiv_classMap]
    rw [he]
    exact (classEquiv L K E).bijective.comp (h.comp (classEquiv L K E').symm.bijective)
  obtain ⟨c, hc⟩ := (key (coherentMapsSpace E K)).2 (HomotopyClass.mk (snd _ _))
  obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
  let s : coherentMapsSpace E K ⟶ point ⊗ coherentMapsSpace E K :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have hs : HomotopyClass.mk ((s ≫ φ) ≫ restriction g K) = HomotopyClass.mk (𝟙 _) :=
    ((congrArg HomotopyClass.mk (Category.assoc _ _ _)).trans
      (HomotopyClass.mk_comp_congr_right s hc)).trans (congrArg HomotopyClass.mk (lift_snd _ _))
  refine isWeakEquivalence_of_homotopyInverse _ (s ≫ φ) ?_ hs
  let s' : coherentMapsSpace E' K ⟶ point ⊗ coherentMapsSpace E' K :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have h2 := (key (coherentMapsSpace E' K)).1
    (a₁ := HomotopyClass.mk (snd _ _ ≫ restriction g K ≫ s ≫ φ))
    (a₂ := HomotopyClass.mk (snd _ _)) ?_
  · have h3 := HomotopyClass.mk_comp_congr_right s' h2
    simpa [s'] using h3
  · simp only [HomotopyClass.postcomp_mk, Category.assoc]
    have h4 := HomotopyClass.mk_comp_congr_right
      (snd point (coherentMapsSpace E' K) ≫ restriction g K) hs
    simpa using h4

end coherentMapsSpace

end CobordismProgram
