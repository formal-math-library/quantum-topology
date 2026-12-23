import Canon.Lemmas.CobordismProgram.SpectrumMaps.Cotensor
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Evaluation
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Invariance
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.IntervalVertices

/-!
# Components of spaces of maps of spectra

A coherent map is a strict map into the strict spectrum, and an edge of coherent maps is a strict
map into the strict spectrum of the paths of the target, whose two evaluations have a common
section.  So a functor that inverts this section sees only the component of a coherent map.  It
follows that composition with a level equivalence of targets with Kan levels is bijective on
components.

## Main statements

* `CobordismProgram.isWeakEquivalence_strictMap`: the strict spectrum keeps level equivalences.
* `CobordismProgram.map_strictify_eq_of_π₀_mk_eq`: such a functor sees only components.
* `CobordismProgram.coherentMapsSpace.bijective_mapπ₀_map`: invariance in the target.
-/

universe v w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram

open CoherentSpectrumMap

variable {E E' F F' : SSet.Spectrum.{u}}

/-- The strict map of a restricted coherent map. -/
theorem strictify_source_comp (h : E ⟶ E')
    (a : CoherentSpectrumMap E' F (SSet.stdSimplex.obj ⦋0⦌)) :
    strictify (source h a) = h ≫ strictify a :=
  strictifyEquiv.injective (by
    change source (strictify (source h a)) (evalFamily F) =
      source (h ≫ strictify a) (evalFamily F)
    rw [source_strictify, source_comp, source_strictify])

/-- The strict map of a composed coherent map. -/
theorem strictify_postcomp (g : F ⟶ F')
    (a : CoherentSpectrumMap E F (SSet.stdSimplex.obj ⦋0⦌)) :
    strictify (a.postcomp g) = strictify a ≫ strictMap F g :=
  strictifyEquiv.injective (by
    change source (strictify (a.postcomp g)) (evalFamily F') =
      source (strictify a ≫ strictMap F g) (evalFamily F')
    rw [source_strictify, source_comp, source_strictMap]
    change _ = (source (strictify a) (evalFamily F)).postcomp g
    rw [source_strictify])

/-- The strict map of a map of spectra. -/
theorem strictify_ofHom (m : E ⟶ F) :
    strictify (coherentMapsSpace.ofHom m) = m ≫ strictUnit F :=
  strictifyEquiv.injective (by
    change source (strictify _) (evalFamily F) = source (m ≫ strictUnit F) (evalFamily F)
    refine (source_strictify _).trans (Eq.trans ?_ (source_comp _ _ _).symm)
    refine Eq.trans ?_ (congrArg (source m) (source_strictUnit F)).symm
    exact ext_apply (fun _ _ _ _ => rfl) fun n k x _ e h => (hom_σ_apply m n k x e))

/-- The unit of the strict spectrum is natural. -/
theorem strictUnit_strictMap (g : F ⟶ F') :
    strictUnit F ≫ strictMap F g = g ≫ strictUnit F' := by
  refine (strictify_postcomp g (coherentMapsSpace.ofHom (𝟙 F))).symm.trans
    (Eq.trans (congrArg strictify ?_) (strictify_ofHom g))
  exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The strict spectrum turns level equivalences between spectra with Kan levels into level
equivalences. -/
theorem isWeakEquivalence_strictMap (g : F ⟶ F')
    (hF : ∀ n, SSet.KanComplex (F.X n)) (hF' : ∀ n, SSet.KanComplex (F'.X n))
    (hg : ∀ n, IsWeakEquivalence (g.app n)) (n : ℕ) :
    IsWeakEquivalence ((strictMap F g).app n) := by
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_strictUnit hF n) ?_
  have h : (strictUnit F).app n ≫ (strictMap F g).app n = g.app n ≫ (strictUnit F').app n :=
    congrArg (fun t => SSet.Spectrum.Hom.app t n) (strictUnit_strictMap g)
  rw [h]
  exact (hg n).comp (isWeakEquivalence_strictUnit hF' n)

/-- The constant paths are a level equivalence, the target having Kan levels. -/
theorem isWeakEquivalence_cotensorConst (hF : ∀ n, SSet.KanComplex (F.X n)) (n : ℕ) :
    IsWeakEquivalence ((Cotensor.const Δ[1] F).app n) := by
  let v : 𝟙_ SSet.{u} ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hv : IsWeakEquivalence v := by
    refine IsWeakEquivalence.of_comp_right isWeakEquivalence_stdSimplex_one_from ?_
    exact isWeakEquivalence_of_homotopyInverse _ (toUnit _)
      (congrArg HomotopyClass.mk (toUnit_unique _ _))
      (congrArg HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine IsWeakEquivalence.of_comp_right (Cotensor.isWeakEquivalence_eval v hF hv n) ?_
  have h : (Cotensor.const Δ[1] F).app n ≫ (Cotensor.eval F v).app n = 𝟙 (F.X n) :=
    congrArg (fun t => SSet.Spectrum.Hom.app t n) (Cotensor.const_eval F v)
  rw [h]
  exact isWeakEquivalence_id _

variable {D : Type w} [Category.{v} D] (G : SSet.Spectrum.{u} ⥤ D)

/-- A functor that inverts the constant paths takes the strict maps of the two ends of an edge of
coherent maps to the same map. -/
theorem map_strictify_eq_of_edge (hG : IsIso (G.map (strictMap F (Cotensor.const Δ[1] F))))
    {a b : (coherentMapsSpace E F) _⦋0⦌} (e : (coherentMapsSpace E F).Edge a b) :
    G.map (strictify a) = G.map (strictify b) := by
  let P := Cotensor.obj Δ[1] F
  let c : CoherentSpectrumMap E F Δ[1] := e.edge
  let h : E ⟶ strictSpectrum P :=
    strictify (Cotensor.familyEquiv.symm (c.precomp (snd (SSet.stdSimplex.obj ⦋0⦌) Δ[1])))
  let v : Fin 2 → (𝟙_ SSet.{u} ⟶ Δ[1]) := fun i =>
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)
  have hend : ∀ (i : Fin 2) (x : (coherentMapsSpace E F) _⦋0⦌),
      c.precomp (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) = x →
        h ≫ strictMap P (Cotensor.eval F (v i)) = strictify x := fun i x hx => by
    rw [← strictify_postcomp, Cotensor.postcomp_eval, Equiv.apply_symm_apply, precomp_precomp]
    refine congrArg strictify (Eq.trans (congrArg c.precomp ?_) hx)
    rw [lift_snd]
    rfl
  have hid : ∀ i, strictMap F (Cotensor.const Δ[1] F) ≫ strictMap P (Cotensor.eval F (v i)) =
      𝟙 (strictSpectrum F) := fun i => by
    refine strictifyEquiv.injective ?_
    change source (strictMap F (Cotensor.const Δ[1] F) ≫ strictMap P (Cotensor.eval F (v i)))
      (evalFamily F) = source (𝟙 _) (evalFamily F)
    rw [source_comp, source_strictMap, source_id]
    change (source (strictMap F (Cotensor.const Δ[1] F)) (evalFamily P)).postcomp
      (Cotensor.eval F (v i)) = _
    rw [source_strictMap]
    exact ext_apply
      (fun n k x κ => congrArg (fun t => (SSet.Spectrum.Hom.app t n).app k _)
        (Cotensor.const_eval F (v i)))
      fun n k x κ e t => congrArg (fun s => (SSet.Spectrum.Hom.app s (n + 1)).app k _)
        (Cotensor.const_eval F (v i))
  have hsame : G.map (strictMap P (Cotensor.eval F (v 0))) =
      G.map (strictMap P (Cotensor.eval F (v 1))) := by
    rw [← cancel_epi (G.map (strictMap F (Cotensor.const Δ[1] F))), ← G.map_comp, ← G.map_comp,
      hid, hid]
  have hface : ∀ i : Fin 2, (SSet.stdSimplex.map (SimplexCategory.δ i) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) = SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 - i)) :=
    fun i => SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
        fin_cases i <;> fin_cases j <;> rfl))))
  have h₀ := hend 0 a (by rw [← e.src_eq, show (0 : Fin 2) = 1 - 1 from rfl, ← hface]; rfl)
  have h₁ := hend 1 b (by rw [← e.tgt_eq, show (1 : Fin 2) = 1 - 0 from rfl, ← hface]; rfl)
  rw [← h₀, ← h₁, G.map_comp, G.map_comp, hsame]

/-- **A functor that inverts the constant paths sees only the component of a coherent map.** -/
theorem map_strictify_eq_of_π₀_mk_eq (hG : IsIso (G.map (strictMap F (Cotensor.const Δ[1] F))))
    {a b : (coherentMapsSpace E F) _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    G.map (strictify a) = G.map (strictify b) := by
  induction (SSet.π₀.mk_eq_mk_iff a b).1 h with
  | rel x y r =>
    obtain ⟨e⟩ := r
    exact map_strictify_eq_of_edge G hG e
  | refl _ => rfl
  | symm x y r ih => exact (ih ((SSet.π₀.mk_eq_mk_iff x y).2 r)).symm
  | trans x y z r r' ih ih' =>
    exact (ih ((SSet.π₀.mk_eq_mk_iff x y).2 r)).trans (ih' ((SSet.π₀.mk_eq_mk_iff y z).2 r'))

namespace coherentMapsSpace

/-- The components of the spaces of maps into a fixed target, contravariant in the source. -/
noncomputable def componentsTo (F : SSet.Spectrum.{u}) : SSet.Spectrum.{u} ⥤ (Type u)ᵒᵖ where
  obj E := op (SSet.π₀ (coherentMapsSpace E F))
  map g := (↾(SSet.mapπ₀ (restriction g F))).op
  map_id E := Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun c =>
    (congrArg (fun t => SSet.mapπ₀ t c) (restriction_id E F)).trans (SSet.mapπ₀_id_apply c))
  map_comp g h := Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun c =>
    (congrArg (fun t => SSet.mapπ₀ t c) (restriction_comp g h F)).trans
      (SSet.mapπ₀_comp_apply _ _ c))

/-- Restriction along a level equivalence is bijective on components. -/
theorem bijective_mapπ₀_restriction (g : E ⟶ E') (hg : ∀ n, IsWeakEquivalence (g.app n))
    (hF : ∀ n, SSet.KanComplex (F.X n)) :
    Function.Bijective (SSet.mapπ₀ (restriction g F)) :=
  (isWeakEquivalence_restriction g hg hF).bijective_mapπ₀

/-- **Composition with a level equivalence of targets with Kan levels is bijective on
components.** -/
theorem bijective_mapπ₀_map (E : SSet.Spectrum.{u}) (g : F ⟶ F')
    (hF : ∀ n, SSet.KanComplex (F.X n)) (hF' : ∀ n, SSet.KanComplex (F'.X n))
    (hg : ∀ n, IsWeakEquivalence (g.app n)) :
    Function.Bijective (SSet.mapπ₀ (coherentMapsSpace.map E g)) := by
  have hs := isWeakEquivalence_strictMap g hF hF' hg
  obtain ⟨z, hz⟩ := (bijective_mapπ₀_restriction (strictMap F g) hs hF).2
    (SSet.π₀.mk (evalFamily F : (coherentMapsSpace (strictSpectrum F) F) _⦋0⦌))
  induction z with | mk z =>
  rw [SSet.mapπ₀_mk] at hz
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · induction x with | mk a =>
    induction y with | mk b =>
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hxy
    have hiso : IsIso ((componentsTo F).map (strictMap F' (Cotensor.const Δ[1] F'))) := by
      refine @isIso_op _ _ _ _ _ ((isIso_iff_bijective _).2 ?_)
      exact bijective_mapπ₀_restriction _ (isWeakEquivalence_strictMap _ hF'
        (fun n => have := hF' n; Cotensor.kanComplex_funSpace Δ[1] (F'.X n))
        (isWeakEquivalence_cotensorConst hF')) hF
    have h := congrArg (fun t => t.unop (SSet.π₀.mk z))
      (map_strictify_eq_of_π₀_mk_eq (componentsTo F) hiso hxy)
    have key : ∀ c : (coherentMapsSpace E F) _⦋0⦌,
        SSet.mapπ₀ (restriction (strictify (c.postcomp g)) F) (SSet.π₀.mk z) = SSet.π₀.mk c := by
      intro c
      refine (congrArg (fun t => SSet.mapπ₀ (restriction t F) (SSet.π₀.mk z))
        (strictify_postcomp g c)).trans ?_
      rw [restriction_comp, SSet.mapπ₀_comp_apply]
      exact (congrArg (SSet.mapπ₀ (restriction (strictify c) F)) hz).trans
        (congrArg SSet.π₀.mk (source_strictify c))
    exact (key a).symm.trans (h.trans (key b))
  · induction x with | mk c' =>
    refine ⟨SSet.π₀.mk (source (strictify c') z), ?_⟩
    have hkey : SSet.π₀.mk (X := coherentMapsSpace _ F') (z.postcomp g) =
        SSet.π₀.mk (evalFamily F') := (bijective_mapπ₀_restriction (strictMap F g) hs hF').1
      ((congrArg (SSet.mapπ₀ (coherentMapsSpace.map (strictSpectrum F) g)) hz).trans
        (congrArg SSet.π₀.mk (source_strictMap F g).symm))
    exact (congrArg (SSet.mapπ₀ (restriction (strictify c') F')) hkey).trans
      (congrArg SSet.π₀.mk (source_strictify c'))

end coherentMapsSpace

end CobordismProgram
