import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.FrameValue
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Realisation
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The ratio of a map of twists over the base

A map that is locally on the base bijective along one of the two fibres of the coordinate has, in
given resolutions, one scalar over the base whose images are all values of the ratio over algebras.
It commutes with changes of base and transforms by the transition scalars of the resolutions.

## Main statements

* `DetCohomology.Weil.Map.existsUnique_isRatio`, `DetCohomology.Weil.Map.IsRatio.map`,
  `DetCohomology.Weil.Map.IsRatio.change`.
-/

open TensorProduct

universe u

namespace DetCohomology.Weil

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R : Type u} [CommRing R] {P : Type u} [CommRing P] [Algebra R P] {r : ℕ}
  {Q : Charts R P} {E : Bundle Q r} {L L₂ : Twisted E}

section Factor

variable {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] {P' P'' : Type u} [CommRing P'] [Algebra S P'] [Algebra R P']
  [IsScalarTower R S P'] [CommRing P''] [Algebra T P''] [Algebra S P''] [Algebra R P'']
  [IsScalarTower R T P''] [IsScalarTower S T P''] [IsScalarTower R S P'']
  {Q' : Charts S P'} {Q'' : Charts T P''} {h : Q.Hom S Q'} {h'' : Q.Hom T Q''} {E' : Bundle Q' r}
  {E'' : Bundle Q'' r} {g : Bundle.Hom h E E'} {g'' : Bundle.Hom h'' E E''} {L' : Twisted E'}
  {L'' : Twisted E''}

/-- A change of base is the composite of one and what it factors through. -/
theorem isComp_factor (m : Twisted.Hom g L L') (m'' : Twisted.Hom g'' L L'') :
    Twisted.Hom.IsComp m (m.factor m'') m'' :=
  ⟨BaseMap.factor_apply h.isBaseChange m.mapY m''.mapY,
    BaseMap.factor_apply h.isBaseChange m.mapX m''.mapX,
    BaseMap.factor_apply h.isBaseChange m.mapZ m''.mapZ⟩

end Factor

namespace Map

variable (f : Map L L₂)

/-- The map is, locally on the base, bijective along the zeros or along the poles of the
coordinate. -/
def LocallyGood : Prop :=
  ∀ 𝔭 : Ideal R, 𝔭.IsPrime →
    ∃ g ∉ 𝔭, (f.baseChange (Localization.Away g)).Good₀ ∨ (f.baseChange (Localization.Away g)).Good₁

/-- Over every algebra the image of the scalar is the ratio in every frame. -/
def IsRatio (A : MapResolutions L L₂) (w : R) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] (P' : Type u) [CommRing P'] [Algebra S P']
    [Algebra R P'] [IsScalarTower R S P'] (Q' : Charts S P') (h : Q.Hom S Q') (E' : Bundle Q' r)
    (g : Bundle.Hom h E E') (L' L₂' : Twisted E') (m : Twisted.Hom g L L')
    (m₂ : Twisted.Hom g L₂ L₂') (f' : Map L' L₂'), Map.Comm m m₂ f f' →
    ∀ v, f'.IsFrameRatio (A.baseChange m m₂) v → algebraMap R S w = v

variable {f}

theorem LocallyGood.of_good (h : f.Good₀ ∨ f.Good₁) : f.LocallyGood := fun 𝔭 _ ↦
  ⟨1, (Ideal.ne_top_iff_one 𝔭).1 ‹𝔭.IsPrime›.ne_top,
    h.imp (f.comm_baseChange _).good₀ (f.comm_baseChange _).good₁⟩

/-- Near each prime the ratio has a value in the change of base to a localisation and to every
algebra over it. -/
theorem LocallyGood.exists_value (hf : f.LocallyGood) (A : MapResolutions L L₂) (𝔭 : Ideal R)
    [𝔭.IsPrime] :
    ∃ a ∉ 𝔭, ∀ (S : Type u) [CommRing S] [Algebra R S], IsUnit (algebraMap R S a) →
      ∃ v, (f.baseChange S).IsFrameRatio
        (A.baseChange (L.baseChangeHom S) (L₂.baseChangeHom S)) v := by
  obtain ⟨a, ha, hgood⟩ := hf 𝔭 ‹_›
  let S₀ := Localization.Away a
  let 𝔮 : Ideal S₀ := 𝔭.map (algebraMap R S₀)
  have hdisj : Disjoint (Submonoid.powers a : Set R) (𝔭 : Set R) :=
    Set.disjoint_left.2 fun x hx hx' ↦ by
      obtain ⟨n, rfl⟩ := hx
      exact ha (‹𝔭.IsPrime›.mem_of_pow_mem n hx')
  have : 𝔮.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) S₀ 𝔭 ‹_› hdisj
  obtain ⟨c, hc, hval⟩ := (f.baseChange S₀).exists_isFrameRatio_near
    (A.baseChange (L.baseChangeHom S₀) (L₂.baseChangeHom S₀)) hgood 𝔮
  obtain ⟨n, c', hc'⟩ := IsLocalization.Away.surj a c
  have hcp : c' ∉ 𝔭 := fun h ↦ hc <| by
    have h' : algebraMap R S₀ a ^ n * c ∈ 𝔮 := by
      rw [mul_comm, hc']
      exact Ideal.mem_map_of_mem _ h
    exact (Ideal.unit_mul_mem_iff_mem 𝔮
      ((IsLocalization.Away.algebraMap_isUnit (S := S₀) a).pow n)).1 h'
  refine ⟨a * c', ‹𝔭.IsPrime›.mul_notMem ha hcp, fun S _ _ hu ↦ ?_⟩
  rw [map_mul] at hu
  let := (IsLocalization.Away.lift a (g := algebraMap R S) (isUnit_of_mul_isUnit_left hu) :
    S₀ →+* S).toAlgebra
  have : IsScalarTower R S₀ S := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq a (isUnit_of_mul_isUnit_left hu) x).symm
  have hcS : IsUnit (algebraMap S₀ S c) := by
    have h' := congrArg (algebraMap S₀ S) hc'
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h'
    exact isUnit_of_mul_isUnit_left (h' ▸ isUnit_of_mul_isUnit_right hu)
  obtain ⟨v, hv⟩ := hval S (S ⊗[R] P) (Q.baseChange S)
    ((Q.baseChangeHom S₀).factor (Q.baseChangeHom S)) (E.baseChange S)
    ((E.baseChangeHom S₀).factor (E.baseChangeHom S)) (L.baseChange S) (L₂.baseChange S)
    ((L.baseChangeHom S₀).factor (L.baseChangeHom S))
    ((L₂.baseChangeHom S₀).factor (L₂.baseChangeHom S)) (f.baseChange S)
    ((f.comm_baseChange S₀).factor (f.comm_baseChange S)) hcS
  exact ⟨v, hv.congr
    (Twisted.Hom.IsComp.resX (isComp_factor _ _) A.aE)
    (transition_symm_eq_one (Twisted.Hom.IsComp.resX (isComp_factor _ _) A.bE))
    (Twisted.Hom.IsComp.resY (isComp_factor _ _) A.aL)
    (transition_symm_eq_one (Twisted.Hom.IsComp.resY (isComp_factor _ _) A.bL))
    (Twisted.Hom.IsComp.resZ (isComp_factor _ _) A.aK)
    (transition_symm_eq_one (Twisted.Hom.IsComp.resZ (isComp_factor _ _) A.bK))⟩

theorem span_range_eq_top_of_notMem {ι : Type*} (a : ι → R)
    (h : ∀ 𝔭 : Ideal R, 𝔭.IsPrime → ∃ i, a i ∉ 𝔭) : Ideal.span (Set.range a) = ⊤ := by
  by_contra hne
  obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨i, hi⟩ := h 𝔭 h𝔭.isPrime
  exact hi (hle (Ideal.subset_span ⟨i, rfl⟩))

/-- A scalar with these values is unique. -/
theorem IsRatio.eq {A : MapResolutions L L₂} {w w' : R} (h : f.IsRatio A w) (hf : f.LocallyGood)
    (h' : f.IsRatio A w') : w = w' := by
  choose a ha hval using fun 𝔭 : {I : Ideal R // I.IsPrime} ↦
    haveI := 𝔭.2; hf.exists_value A 𝔭.1
  refine Localization.algebraMap_injective_of_span_eq_top (Set.range a)
    (span_range_eq_top_of_notMem a fun 𝔭 h𝔭 ↦ ⟨⟨𝔭, h𝔭⟩, ha ⟨𝔭, h𝔭⟩⟩) (funext fun ⟨b, 𝔭, hb⟩ ↦ ?_)
  subst hb
  obtain ⟨v, hv⟩ := hval 𝔭 (Localization.Away (a 𝔭)) (IsLocalization.Away.algebraMap_isUnit _)
  exact (h _ _ _ _ _ _ _ _ _ _ _ (f.comm_baseChange _) v hv).trans
    (h' _ _ _ _ _ _ _ _ _ _ _ (f.comm_baseChange _) v hv).symm

section Realised

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {L' L₂' : Twisted E'} {m : Twisted.Hom g L L'}
  {m₂ : Twisted.Hom g L₂ L₂'} {f' : Map L' L₂'} {A : MapResolutions L L₂}

/-- A value over an algebra gives one in the change of base to every algebra over it. -/
theorem IsFrameRatio.toBaseChange (hc : Map.Comm m m₂ f f') {v : S}
    (hv : f'.IsFrameRatio (A.baseChange m m₂) v) (T : Type u) [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] :
    (f.baseChange T).IsFrameRatio (A.baseChange (L.baseChangeHom T) (L₂.baseChangeHom T))
      (algebraMap S T v) :=
  hv.map_trans (isComp_factor _ _) (isComp_factor _ _) (hc.factor (f.comm_baseChange T))

end Realised

/-- A map locally bijective along one of the fibres has a unique ratio over the base. -/
theorem existsUnique_isRatio (hf : f.LocallyGood) (A : MapResolutions L L₂) :
    ∃! w, f.IsRatio A w := by
  choose a ha hval using fun 𝔭 : {I : Ideal R // I.IsPrime} ↦
    haveI := 𝔭.2; hf.exists_value A 𝔭.1
  have hspan := span_range_eq_top_of_notMem a fun 𝔭 h𝔭 ↦ ⟨⟨𝔭, h𝔭⟩, ha ⟨𝔭, h𝔭⟩⟩
  have hval' : ∀ b : Set.range a, ∃ v, (f.baseChange (Localization.Away b.1)).IsFrameRatio
      (A.baseChange (L.baseChangeHom _) (L₂.baseChangeHom _)) v := by
    rintro ⟨_, 𝔭, rfl⟩
    exact hval 𝔭 _ (IsLocalization.Away.algebraMap_isUnit _)
  choose v hv using hval'
  obtain ⟨w, hw, -⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top (Set.range a) hspan v
    fun b c ↦ by
      let T := Localization.Away (b.1 * c.1)
      let φb : Localization.Away b.1 →+* T := IsLocalization.Away.awayToAwayRight b.1 c.1
      let φc : Localization.Away c.1 →+* T := IsLocalization.Away.awayToAwayLeft c.1 b.1
      let := φb.toAlgebra
      let := φc.toAlgebra
      have : IsScalarTower R (Localization.Away b.1) T := IsScalarTower.of_algebraMap_eq fun x ↦
        (IsLocalization.Away.awayToAwayRight_eq b.1 c.1 x).symm
      have : IsScalarTower R (Localization.Away c.1) T := IsScalarTower.of_algebraMap_eq fun x ↦
        (IsLocalization.Away.awayToAwayLeft_eq c.1 b.1 x).symm
      exact ((hv b).toBaseChange (f.comm_baseChange _) T).eq
        ((hv c).toBaseChange (f.comm_baseChange _) T)
  suffices h : f.IsRatio A w from ⟨w, h, fun w' hw' ↦ hw'.eq hf h⟩
  intro S _ _ P' _ _ _ _ Q' h E' g L' L₂' m m₂ f' hc v' hv'
  refine Localization.algebraMap_injective_of_span_eq_top (Set.range fun 𝔭 ↦ algebraMap R S (a 𝔭))
    ?_ (funext fun ⟨b, 𝔭, hb⟩ ↦ ?_)
  · rw [show (fun 𝔭 ↦ algebraMap R S (a 𝔭)) = algebraMap R S ∘ a from rfl, Set.range_comp,
      ← Ideal.map_span, hspan, Ideal.map_top]
  subst hb
  let T := Localization.Away (algebraMap R S (a 𝔭))
  have hu : IsUnit (algebraMap R T (a 𝔭)) := by
    rw [IsScalarTower.algebraMap_apply R S T]
    exact IsLocalization.Away.algebraMap_isUnit _
  let := (IsLocalization.Away.lift (a 𝔭) (g := algebraMap R T) hu :
    Localization.Away (a 𝔭) →+* T).toAlgebra
  have : IsScalarTower R (Localization.Away (a 𝔭)) T := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsLocalization.Away.lift_eq (a 𝔭) hu x).symm
  show algebraMap S T (algebraMap R S w) = algebraMap S T v'
  rw [← IsScalarTower.algebraMap_apply R S T,
    IsScalarTower.algebraMap_apply R (Localization.Away (a 𝔭)) T, hw ⟨a 𝔭, 𝔭, rfl⟩]
  exact ((hv ⟨a 𝔭, 𝔭, rfl⟩).toBaseChange (f.comm_baseChange _) T).eq (hv'.toBaseChange hc T)

namespace IsRatio

variable {A : MapResolutions L L₂} {w : R}

/-- The ratio is a unit. -/
theorem isUnit (hf : f.LocallyGood) (hw : f.IsRatio A w) : IsUnit w := by
  by_contra hu
  obtain ⟨𝔭, h𝔭, hle⟩ := exists_max_ideal_of_mem_nonunits hu
  have := h𝔭.isPrime
  obtain ⟨a, ha, hval⟩ := hf.exists_value A 𝔭
  obtain ⟨v, hv⟩ := hval (Localization.Away a) (IsLocalization.Away.algebraMap_isUnit a)
  have he := hw _ _ _ _ _ _ _ _ _ _ _ (f.comm_baseChange _) v hv
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := Localization.Away a) a).1
    (he ▸ hv.isUnit : IsUnit (algebraMap R (Localization.Away a) w))
  exact ha (this.mem_of_pow_mem n (𝔭.mem_of_dvd hn hle))

section Change

theorem transition_resX {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P']
    [Algebra S P'] [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'}
    {E' : Bundle Q' r} {g : Bundle.Hom h E E'} {L' : Twisted E'} (m : Twisted.Hom g L L')
    (a b : Res L.dX) : transition (m.resX a) (m.resX b) = algebraMap R S (transition a b) :=
  haveI := Q.free
  haveI := L.cover₀.coverX.projective
  transition_baseChange (cech_cechMap _ _) m.isBaseChange_cochainX m.mapX.isBaseChange a b

theorem transition_resY {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P']
    [Algebra S P'] [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'}
    {E' : Bundle Q' r} {g : Bundle.Hom h E E'} {L' : Twisted E'} (m : Twisted.Hom g L L')
    (a b : Res L.dY) : transition (m.resY a) (m.resY b) = algebraMap R S (transition a b) :=
  haveI := Q.free
  haveI := L.cover₀.coverY.projective
  transition_baseChange (cech_cechMap _ _) m.isBaseChange_cochainY m.mapY.isBaseChange a b

theorem transition_resZ {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P']
    [Algebra S P'] [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'}
    {E' : Bundle Q' r} {g : Bundle.Hom h E E'} {L' : Twisted E'} (m : Twisted.Hom g L L')
    (a b : Res L.dZ) : transition (m.resZ a) (m.resZ b) = algebraMap R S (transition a b) :=
  haveI := Q.free
  haveI := L.cover₀.coverZ.projective
  transition_baseChange (cech_cechMap _ _) m.isBaseChange_cochainZ m.mapZ.isBaseChange a b

/-- The ratio changes with the resolutions by their transition scalars. -/
theorem change (hf : f.LocallyGood) (hw : f.IsRatio A w) {A' : MapResolutions L L₂} {w' : R}
    (hw' : f.IsRatio A' w') :
    w * ((transition A.aL A'.aL * transition A'.bL A.bL) ^ r *
        (transition A.aK A'.aK * transition A'.bK A.bK)) =
      w' * ((transition A.aE A'.aE * transition A'.bE A.bE) *
        (transition A.aL A'.aL * transition A'.bL A.bL)) := by
  choose a ha hval using fun 𝔭 : {I : Ideal R // I.IsPrime} ↦
    haveI := 𝔭.2; hf.exists_value A 𝔭.1
  choose a' ha' hval' using fun 𝔭 : {I : Ideal R // I.IsPrime} ↦
    haveI := 𝔭.2; hf.exists_value A' 𝔭.1
  refine Localization.algebraMap_injective_of_span_eq_top (Set.range fun 𝔭 ↦ a 𝔭 * a' 𝔭)
    (span_range_eq_top_of_notMem _ fun 𝔭 h𝔭 ↦
      ⟨⟨𝔭, h𝔭⟩, h𝔭.mul_notMem (ha ⟨𝔭, h𝔭⟩) (ha' ⟨𝔭, h𝔭⟩)⟩) (funext fun ⟨b, 𝔭, hb⟩ ↦ ?_)
  subst hb
  let S := Localization.Away (a 𝔭 * a' 𝔭)
  have hu : IsUnit (algebraMap R S (a 𝔭) * algebraMap R S (a' 𝔭)) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨v, hv⟩ := hval 𝔭 S (isUnit_of_mul_isUnit_left hu)
  obtain ⟨v', hv'⟩ := hval' 𝔭 S (isUnit_of_mul_isUnit_right hu)
  have e := hv.change hv'
  simp only [transition_resX, transition_resY, transition_resZ] at e
  rw [← hw _ _ _ _ _ _ _ _ _ _ _ (f.comm_baseChange S) v hv,
    ← hw' _ _ _ _ _ _ _ _ _ _ _ (f.comm_baseChange S) v' hv'] at e
  simpa only [Pi.algebraMap_apply, map_mul, map_pow] using e

end Change

section BaseChange

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {L' L₂' : Twisted E'} {m : Twisted.Hom g L L'}
  {m₂ : Twisted.Hom g L₂ L₂'} {f' : Map L' L₂'}

/-- The ratio commutes with changes of base. -/
theorem map (hc : Map.Comm m m₂ f f') (hw : f.IsRatio A w) :
    f'.IsRatio (A.baseChange m m₂) (algebraMap R S w) := by
  intro T _ _ P'' _ _ _ _ Q'' h' E'' g' L'' L₂'' m' m₂' f'' hc' v hv
  let := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let := ((algebraMap T P'').comp (algebraMap R T)).toAlgebra
  have : IsScalarTower R T P'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S P'' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    show algebraMap T P'' (algebraMap S T (algebraMap R S x)) = _
    rw [← IsScalarTower.algebraMap_apply]
  rw [← IsScalarTower.algebraMap_apply]
  exact hw T P'' Q'' (h.comp h') E'' (g.comp g') L'' L₂'' (m.comp m') (m₂.comp m₂') f''
    (hc.comp hc') v (hv.congr ((Twisted.Hom.isComp_comp m m').resX A.aE)
      (transition_symm_eq_one ((Twisted.Hom.isComp_comp m₂ m₂').resX A.bE))
      ((Twisted.Hom.isComp_comp m m').resY A.aL)
      (transition_symm_eq_one ((Twisted.Hom.isComp_comp m₂ m₂').resY A.bL))
      ((Twisted.Hom.isComp_comp m m').resZ A.aK)
      (transition_symm_eq_one ((Twisted.Hom.isComp_comp m₂ m₂').resZ A.bK)))

end BaseChange

end IsRatio

end Map

end DetCohomology.Weil
