import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.GlobalRatio
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Change

/-!
# The ratio of a map of twists over an algebra

A scalar in an algebra over the base is the ratio of a map over that algebra when its images are
the values of the ratio over all changes of base to algebras over it. This is the ratio of the
change of base of the map, and it is carried by maps of algebras and by changes of base.

## Main statements

* `DetCohomology.Weil.Map.isRatio_baseChange_iff`, `DetCohomology.Weil.Map.IsRatioOn.map`,
  `DetCohomology.Weil.Map.IsRatioOn.comm`, `DetCohomology.Weil.Map.IsRatioOn.eq`.
-/

universe u

namespace DetCohomology.Weil

variable {R : Type u} [CommRing R] {P : Type u} [CommRing P] [Algebra R P] {r : ℕ}
  {Q : Charts R P} {E : Bundle Q r} {L L₂ : Twisted E}

namespace Map

variable (f : Map L L₂) (A : MapResolutions L L₂)

/-- Over every algebra over `W` the image of the scalar is the ratio in every frame. -/
def IsRatioOn (W : Type u) [CommRing W] [Algebra R W] (w : W) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra W S] [IsScalarTower R W S] (P' : Type u)
    [CommRing P'] [Algebra S P'] [Algebra R P'] [IsScalarTower R S P'] (Q' : Charts S P')
    (h : Q.Hom S Q') (E' : Bundle Q' r) (g : Bundle.Hom h E E') (L' L₂' : Twisted E')
    (m : Twisted.Hom g L L') (m₂ : Twisted.Hom g L₂ L₂') (f' : Map L' L₂'), Map.Comm m m₂ f f' →
    ∀ v, f'.IsFrameRatio (A.baseChange m m₂) v → algebraMap W S w = v

variable {f A} {W : Type u} [CommRing W] [Algebra R W] {w : W}

/-- The ratio over an algebra is the ratio of the change of base to it. -/
theorem isRatio_baseChange_iff :
    (f.baseChange W).IsRatio (A.baseChange (L.baseChangeHom W) (L₂.baseChangeHom W)) w ↔
      f.IsRatioOn A W w := by
  constructor
  · intro hw S _ _ _ _ P' _ _ _ _ Q' h E' g L' L₂' m m₂ f' hc v hv
    let := ((algebraMap S P').comp (algebraMap W S)).toAlgebra
    have : IsScalarTower W S P' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower R W P' := IsScalarTower.of_algebraMap_eq fun x ↦ by
      show _ = algebraMap S P' (algebraMap W S (algebraMap R W x))
      rw [← IsScalarTower.algebraMap_apply R W S, ← IsScalarTower.algebraMap_apply R S P']
    exact hw S P' Q' ((Q.baseChangeHom W).factor h) E' ((E.baseChangeHom W).factor g) L' L₂'
      ((L.baseChangeHom W).factor m) ((L₂.baseChangeHom W).factor m₂) f'
      ((f.comm_baseChange W).factor hc) v
      (hv.congr (transition_symm_eq_one (Twisted.Hom.IsComp.resX (isComp_factor _ _) A.aE))
        (Twisted.Hom.IsComp.resX (isComp_factor _ _) A.bE)
        (transition_symm_eq_one (Twisted.Hom.IsComp.resY (isComp_factor _ _) A.aL))
        (Twisted.Hom.IsComp.resY (isComp_factor _ _) A.bL)
        (transition_symm_eq_one (Twisted.Hom.IsComp.resZ (isComp_factor _ _) A.aK))
        (Twisted.Hom.IsComp.resZ (isComp_factor _ _) A.bK))
  · intro hw S _ _ P' _ _ _ _ Q' h E' g L' L₂' m m₂ f' hc v hv
    let := ((algebraMap W S).comp (algebraMap R W)).toAlgebra
    have : IsScalarTower R W S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let := ((algebraMap S P').comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S P' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower R W P' := IsScalarTower.of_algebraMap_eq fun x ↦ by
      show algebraMap S P' (algebraMap W S (algebraMap R W x)) = _
      rw [← IsScalarTower.algebraMap_apply]
    exact hw S P' Q' ((Q.baseChangeHom W).comp h) E' ((E.baseChangeHom W).comp g) L' L₂'
      ((L.baseChangeHom W).comp m) ((L₂.baseChangeHom W).comp m₂) f'
      ((f.comm_baseChange W).comp hc) v
      (hv.congr ((Twisted.Hom.isComp_comp _ m).resX A.aE)
        (transition_symm_eq_one ((Twisted.Hom.isComp_comp _ m₂).resX A.bE))
        ((Twisted.Hom.isComp_comp _ m).resY A.aL)
        (transition_symm_eq_one ((Twisted.Hom.isComp_comp _ m₂).resY A.bL))
        ((Twisted.Hom.isComp_comp _ m).resZ A.aK)
        (transition_symm_eq_one ((Twisted.Hom.isComp_comp _ m₂).resZ A.bK)))

namespace IsRatioOn

/-- The ratio is carried by maps of algebras. -/
theorem map (hw : f.IsRatioOn A W w) (W' : Type u) [CommRing W'] [Algebra R W'] [Algebra W W']
    [IsScalarTower R W W'] : f.IsRatioOn A W' (algebraMap W W' w) := by
  intro S _ _ _ _ P' _ _ _ _ Q' h E' g L' L₂' m m₂ f' hc v hv
  let := ((algebraMap W' S).comp (algebraMap W W')).toAlgebra
  have : IsScalarTower R W S := IsScalarTower.of_algebraMap_eq fun x ↦ by
    show _ = algebraMap W' S (algebraMap W W' (algebraMap R W x))
    rw [← IsScalarTower.algebraMap_apply R W W', ← IsScalarTower.algebraMap_apply R W' S]
  exact hw S P' Q' h E' g L' L₂' m m₂ f' hc v hv

/-- A scalar with these values is unique when the map is, locally on the algebra, bijective along
one of the fibres. -/
theorem eq (hw : f.IsRatioOn A W w) (hf : (f.baseChange W).LocallyGood) {w' : W}
    (hw' : f.IsRatioOn A W w') : w = w' :=
  (isRatio_baseChange_iff.2 hw).eq hf (isRatio_baseChange_iff.2 hw')

/-- The ratio does not change with resolutions of transition one. -/
theorem congr (hw : f.IsRatioOn A W w) {A' : MapResolutions L L₂}
    (h₁ : transition A.aE A'.aE = 1) (h₂ : transition A.bE A'.bE = 1)
    (h₃ : transition A.aL A'.aL = 1) (h₄ : transition A.bL A'.bL = 1)
    (h₅ : transition A.aK A'.aK = 1) (h₆ : transition A.bK A'.bK = 1) :
    f.IsRatioOn A' W w := by
  intro S _ _ _ _ P' _ _ _ _ Q' h E' g L' L₂' m m₂ f' hc v hv
  refine hw S P' Q' h E' g L' L₂' m m₂ f' hc v (hv.congr (transition_symm_eq_one ?_) ?_
    (transition_symm_eq_one ?_) ?_ (transition_symm_eq_one ?_) ?_)
  · rw [IsRatio.transition_resX, h₁, map_one]
  · rw [IsRatio.transition_resX, h₂, map_one]
  · rw [IsRatio.transition_resY, h₃, map_one]
  · rw [IsRatio.transition_resY, h₄, map_one]
  · rw [IsRatio.transition_resZ, h₅, map_one]
  · rw [IsRatio.transition_resZ, h₆, map_one]

/-- Where scalars over the base are the ratios at two resolutions, over an algebra into which the
base injects, they differ as ratios do. -/
theorem isChange {A' : MapResolutions L L₂} {w₀ w₀' : R}
    (hw : f.IsRatioOn A W (algebraMap R W w₀)) (hw' : f.IsRatioOn A' W (algebraMap R W w₀'))
    (hf : (f.baseChange W).LocallyGood) (hinj : Function.Injective (algebraMap R W)) :
    A.IsChange A' w₀ w₀' :=
  hinj (isChange_of_baseChange (L.baseChangeHom W) (L₂.baseChangeHom W)
    ((isRatio_baseChange_iff.2 hw).change hf (isRatio_baseChange_iff.2 hw')))

section Comm

variable {R' : Type u} [CommRing R'] [Algebra R R'] {P₁ : Type u} [CommRing P₁] [Algebra R' P₁]
  [Algebra R P₁] [IsScalarTower R R' P₁] {Q₁ : Charts R' P₁} {h₁ : Q.Hom R' Q₁} {E₁ : Bundle Q₁ r}
  {g₁ : Bundle.Hom h₁ E E₁} {M M₂ : Twisted E₁} {n : Twisted.Hom g₁ L M}
  {n₂ : Twisted.Hom g₁ L₂ M₂} {f₁ : Map M M₂}

/-- The ratio is carried by changes of base of the map. -/
theorem comm (hw : f.IsRatioOn A W w) (hn : Map.Comm n n₂ f f₁) (W' : Type u) [CommRing W']
    [Algebra R' W'] [Algebra R W'] [IsScalarTower R R' W'] [Algebra W W'] [IsScalarTower R W W'] :
    f₁.IsRatioOn (A.baseChange n n₂) W' (algebraMap W W' w) := by
  intro S _ _ _ _ P' _ _ _ _ Q' h E' g L' L₂' m m₂ f' hc v hv
  let := ((algebraMap W' S).comp (algebraMap R W')).toAlgebra
  have : IsScalarTower R W' S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' S := IsScalarTower.of_algebraMap_eq fun x ↦ by
    show algebraMap W' S (algebraMap R W' x) = _
    rw [IsScalarTower.algebraMap_apply R R' W', ← IsScalarTower.algebraMap_apply R' W' S]
  let := ((algebraMap S P').comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S P' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' P' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    show algebraMap S P' (algebraMap R S x) = _
    rw [IsScalarTower.algebraMap_apply R R' S, ← IsScalarTower.algebraMap_apply R' S P']
  let := ((algebraMap W' S).comp (algebraMap W W')).toAlgebra
  have : IsScalarTower R W S := IsScalarTower.of_algebraMap_eq fun x ↦ by
    show algebraMap W' S (algebraMap R W' x) = algebraMap W' S (algebraMap W W' (algebraMap R W x))
    rw [← IsScalarTower.algebraMap_apply R W W']
  exact hw S P' Q' (h₁.comp h) E' (g₁.comp g) L' L₂' (n.comp m) (n₂.comp m₂) f' (hn.comp hc) v
    (hv.congr ((Twisted.Hom.isComp_comp n m).resX A.aE)
      (transition_symm_eq_one ((Twisted.Hom.isComp_comp n₂ m₂).resX A.bE))
      ((Twisted.Hom.isComp_comp n m).resY A.aL)
      (transition_symm_eq_one ((Twisted.Hom.isComp_comp n₂ m₂).resY A.bL))
      ((Twisted.Hom.isComp_comp n m).resZ A.aK)
      (transition_symm_eq_one ((Twisted.Hom.isComp_comp n₂ m₂).resZ A.bK)))

end Comm

section Triangle

variable {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] {P' P'' : Type u} [CommRing P'] [Algebra S P'] [Algebra R P']
  [IsScalarTower R S P'] [CommRing P''] [Algebra T P''] [Algebra S P''] [Algebra R P'']
  [IsScalarTower R T P''] [IsScalarTower S T P''] [IsScalarTower R S P'']
  {Q' : Charts S P'} {Q'' : Charts T P''} {h : Q.Hom S Q'} {h' : Q'.Hom T Q''} {h'' : Q.Hom T Q''}
  {E' : Bundle Q' r} {E'' : Bundle Q'' r} {g : Bundle.Hom h E E'} {g' : Bundle.Hom h' E' E''}
  {g'' : Bundle.Hom h'' E E''} {L' L₂' : Twisted E'} {L'' L₂'' : Twisted E''}
  {m : Twisted.Hom g L L'} {m' : Twisted.Hom g' L' L''} {m'' : Twisted.Hom g'' L L''}
  {m₂ : Twisted.Hom g L₂ L₂'} {m₂' : Twisted.Hom g' L₂' L₂''} {m₂'' : Twisted.Hom g'' L₂ L₂''}
  {f'' : Map L'' L₂''} {W' : Type u} [CommRing W'] [Algebra T W'] {w' : W'}

omit [IsScalarTower R S P''] in
/-- The resolutions changed twice and those changed at once have the same ratios. -/
theorem iff_of_isComp (hm : Twisted.Hom.IsComp m m' m'') (hm₂ : Twisted.Hom.IsComp m₂ m₂' m₂'') :
    f''.IsRatioOn ((A.baseChange m m₂).baseChange m' m₂') W' w' ↔
      f''.IsRatioOn (A.baseChange m'' m₂'') W' w' :=
  ⟨fun hw ↦ hw.congr (hm.resX A.aE) (hm₂.resX A.bE) (hm.resY A.aL) (hm₂.resY A.bL) (hm.resZ A.aK)
      (hm₂.resZ A.bK),
    fun hw ↦ hw.congr (transition_symm_eq_one (hm.resX A.aE))
      (transition_symm_eq_one (hm₂.resX A.bE)) (transition_symm_eq_one (hm.resY A.aL))
      (transition_symm_eq_one (hm₂.resY A.bL)) (transition_symm_eq_one (hm.resZ A.aK))
      (transition_symm_eq_one (hm₂.resZ A.bK))⟩

end Triangle

end IsRatioOn

end Map

/-- Scalars that differ as ratios over an algebra do so after retracting to the base. -/
theorem Resolutions.IsChange.retract {S : Type u} [CommRing S] [Algebra R S] {P' : Type u}
    [CommRing P'] [Algebra S P'] [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'}
    {h : Q.Hom S Q'} {E' : Bundle Q' r} {g : Bundle.Hom h E E'} {L' L₂' : Twisted E'}
    {A A' : MapResolutions L L₂} {m : Twisted.Hom g L L'} {m₂ : Twisted.Hom g L₂ L₂'} {w w' : S}
    (hc : (A.baseChange m m₂).IsChange (A'.baseChange m m₂) w w') (φ : S →+* R)
    (hφ : ∀ x, φ (algebraMap R S x) = x) : A.IsChange A' (φ w) (φ w') := by
  simp only [Resolutions.IsChange, Map.IsRatio.transition_resX, Map.IsRatio.transition_resY,
    Map.IsRatio.transition_resZ] at hc
  simpa only [Resolutions.IsChange, map_mul, map_pow, hφ] using congrArg φ hc

end DetCohomology.Weil
