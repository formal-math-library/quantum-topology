import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.SectionPolynomial
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Change
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Lists
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Resolution

/-!
# The scalar of the Weil formula on charts

In resolutions of the six complexes of a line bundle and of the trivial one, the scalar of the
Weil formula is the constant term of the sections of a twist divided by the ratio of the inclusion
in the twist, computed in resolutions of the twist near each prime of the base.

## Main definitions

* `DetCohomology.Weil.IsTwistValue`: the condition that determines the scalar.
* `DetCohomology.Weil.twistValue`.

## Main statements

* `DetCohomology.Weil.isUnit_twistValue`, `DetCohomology.Weil.twistValue_change`,
  `DetCohomology.Weil.twistValue_map`.
-/

universe u

namespace DetCohomology.Weil

variable {R : Type u} [CommRing R] {P : Type u} [CommRing P] [Algebra R P] {r : ℕ}
  {Q : Charts R P} {E : Bundle Q r} {L : Twisted E}

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {L' : Twisted E'}

/-- The change of base of resolutions of a line bundle and of the trivial one. -/
@[reducible] noncomputable def Twisted.Hom.resTrivial (m : Twisted.Hom g L L')
    (A : MapResolutions L.trivial L) : MapResolutions L'.trivial L' :=
  A.baseChange (Twisted.Hom.trivial (g := g) (L := L) (L' := L')) m

/-- The scalar is, over every change of base with resolutions of the twist, the quotient of the
section scalar by the ratio of the inclusion. -/
def IsTwistValue (n : ℕ) (L : Twisted E) (A : MapResolutions L.trivial L) (θ : R) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S] (P' : Type u) [CommRing P'] [Algebra S P']
    [Algebra R P'] [IsScalarTower R S P'] (Q' : Charts S P') (h : Q.Hom S Q') (E' : Bundle Q' r)
    (g : Bundle.Hom h E E') (L' : Twisted E') (m : Twisted.Hom g L L')
    (B : TwistedResolutions (L'.shift n)) (c w : S),
    L'.IsSectionScalar (L'.shift n) ((m.resTrivial A).withTarget B) c →
      (L'.toShift n).IsRatio ((m.resTrivial A).targetTo B) w →
        algebraMap R S θ * w = c

section Comp

variable {T : Type u} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  {P'' : Type u} [CommRing P''] [Algebra T P''] [Algebra S P''] [Algebra R P'']
  [IsScalarTower R T P''] [IsScalarTower S T P''] [IsScalarTower R S P'']
  {Q'' : Charts T P''} {h' : Q'.Hom T Q''} {h'' : Q.Hom T Q''} {E'' : Bundle Q'' r}
  {g' : Bundle.Hom h' E' E''} {g'' : Bundle.Hom h'' E E''} {L'' : Twisted E''}

theorem isComp_trivial_comp (L' : Twisted E') (L'' : Twisted E'') :
    Twisted.Hom.IsComp (Twisted.Hom.trivial (g := g) (L := L) (L' := L'))
      (Twisted.Hom.trivial (g := g') (L := L') (L' := L''))
      (Twisted.Hom.trivial (g := g.comp g') (L := L) (L' := L'')) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem isComp_trivial_factor (L' : Twisted E') (L'' : Twisted E'') :
    Twisted.Hom.IsComp (Twisted.Hom.trivial (g := g) (L := L) (L' := L'))
      (Twisted.Hom.trivial (g := g.factor g'') (L := L') (L' := L''))
      (Twisted.Hom.trivial (g := g'') (L := L) (L' := L'')) :=
  ⟨factorRing_apply h.isBaseChange h''.φ, BaseMap.factor_apply h.isBaseChange g.mapE g''.mapE,
    BaseMap.factor_apply h.isBaseChange g.mapK g''.mapK⟩

omit [IsScalarTower R S P''] in
/-- A pair over an algebra, carried further, has the quotient of any pair there. -/
theorem cross_map {n : ℕ}
    (A : MapResolutions L.trivial L) {m : Twisted.Hom g L L'} {m' : Twisted.Hom g' L' L''}
    {m'' : Twisted.Hom g'' L L''} (hm : Twisted.Hom.IsComp m m' m'')
    (htriv : Twisted.Hom.IsComp (Twisted.Hom.trivial (g := g) (L := L) (L' := L'))
      (Twisted.Hom.trivial (g := g') (L := L') (L' := L''))
      (Twisted.Hom.trivial (g := g'') (L := L) (L' := L'')))
    {B : TwistedResolutions (L'.shift n)} {c w : S}
    (hc : L'.IsSectionScalar (L'.shift n) ((m.resTrivial A).withTarget B) c)
    (hw : (L'.toShift n).IsRatio ((m.resTrivial A).targetTo B) w)
    {B' : TwistedResolutions (L''.shift n)} {c' w' : T}
    (hc' : L''.IsSectionScalar (L''.shift n) ((m''.resTrivial A).withTarget B') c')
    (hw' : (L''.toShift n).IsRatio ((m''.resTrivial A).targetTo B') w') :
    algebraMap S T c * w' = c' * algebraMap S T w :=
  cross_eq ((hc.map L'' (m'.shift n)).change hc')
    ((hw.map (m'.comm_toShift n)).change
      (Map.LocallyGood.of_good (Or.inl (L''.good₀_toShift n))) hw')
    (htriv.resX A.source.X) (htriv.resY A.source.Y) (htriv.resZ A.source.Z)
    (hm.resX A.target.X) (hm.resY A.target.Y) (hm.resZ A.target.Z) rfl rfl rfl rfl rfl rfl

end Comp

variable {n : ℕ} {A : MapResolutions L.trivial L}

/-- Near every prime the twist has resolutions over every change of base inverting one function. -/
theorem exists_twistedResolutions (n : ℕ) (L : Twisted E) :
    ∃ a : {I : Ideal R // I.IsPrime} → R, (∀ 𝔭, a 𝔭 ∉ 𝔭.1) ∧
      ∀ 𝔭 (S : Type u) [CommRing S] [Algebra R S], IsUnit (algebraMap R S (a 𝔭)) →
        ∀ (P' : Type u) [CommRing P'] [Algebra S P'] [Algebra R P'] [IsScalarTower R S P']
          {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r} {g : Bundle.Hom h E E'}
          {L' : Twisted E'}, Twisted.Hom g L L' → Nonempty (TwistedResolutions (L'.shift n)) := by
  choose a ha hres using fun 𝔭 : {I : Ideal R // I.IsPrime} ↦
    haveI := 𝔭.2; (L.shift n).exists_nhds_res 𝔭.1
  refine ⟨a, ha, fun 𝔭 S _ _ hu P' _ _ _ _ Q' h E' g L' m ↦ ?_⟩
  obtain ⟨⟨X⟩, ⟨Y⟩, ⟨Z⟩⟩ := hres 𝔭 S hu P' (m.shift n)
  exact ⟨⟨X, Y, Z⟩⟩

/-- Where the twist has resolutions, there is a pair of scalars. -/
theorem exists_pair (hm : L.SplitsAt n) (A : MapResolutions L.trivial L)
    (B : TwistedResolutions (L.shift (n + 2))) :
    ∃ c w, L.IsSectionScalar (L.shift (n + 2)) (A.withTarget B) c ∧
      (L.toShift (n + 2)).IsRatio (A.targetTo B) w ∧ IsUnit w := by
  obtain ⟨c, hc, -⟩ :=
    L.existsUnique_isSectionScalar _ (L.nonempty_generators_shift hm) (A.withTarget B)
  have hgood := Map.LocallyGood.of_good (Or.inl (L.good₀_toShift (n + 2)))
  obtain ⟨w, hw, -⟩ := Map.existsUnique_isRatio hgood (A.targetTo B)
  exact ⟨c, w, hc, hw, hw.isUnit hgood⟩

/-- **The scalar exists and is unique.** -/
theorem existsUnique_isTwistValue (hm : L.SplitsAt n) (A : MapResolutions L.trivial L) :
    ∃! θ, IsTwistValue (n + 2) L A θ := by
  obtain ⟨a, ha, hres⟩ := exists_twistedResolutions (n + 2) L
  have hspan : Ideal.span (Set.range a) = ⊤ :=
    Map.span_range_eq_top_of_notMem a fun 𝔭 h𝔭 ↦ ⟨⟨𝔭, h𝔭⟩, ha ⟨𝔭, h𝔭⟩⟩
  have hpair : ∀ b : Set.range a,
      ∃ (B : TwistedResolutions ((L.baseChange (Localization.Away b.1)).shift (n + 2)))
        (c w : Localization.Away b.1),
        (L.baseChange (Localization.Away b.1)).IsSectionScalar _
          (((L.baseChangeHom _).resTrivial A).withTarget B) c ∧
        ((L.baseChange (Localization.Away b.1)).toShift (n + 2)).IsRatio
          (((L.baseChangeHom _).resTrivial A).targetTo B) w ∧ IsUnit w := by
    rintro ⟨_, 𝔭, rfl⟩
    obtain ⟨B⟩ := hres 𝔭 (Localization.Away (a 𝔭)) (IsLocalization.Away.algebraMap_isUnit _) _
      (L.baseChangeHom (Localization.Away (a 𝔭)))
    obtain ⟨c, w, hcw⟩ := exists_pair (hm.map (L.baseChangeHom _))
      ((L.baseChangeHom _).resTrivial A) B
    exact ⟨B, c, w, hcw⟩
  choose B c w hc hw hwu using hpair
  let v : ∀ b : Set.range a, Localization.Away b.1 := fun b ↦ c b * Ring.inverse (w b)
  have hv : ∀ b, v b * w b = c b := fun b ↦ by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (hwu b), mul_one]
  have hon : ∀ (b : Set.range a) (T : Type u) [CommRing T] [Algebra R T]
      [Algebra (Localization.Away b.1) T] [IsScalarTower R (Localization.Away b.1) T]
      (P' : Type u) [CommRing P'] [Algebra T P'] [Algebra R P'] [IsScalarTower R T P']
      (Q' : Charts T P') (h : Q.Hom T Q') (E' : Bundle Q' r) (g : Bundle.Hom h E E')
      (L' : Twisted E') (m : Twisted.Hom g L L') (B' : TwistedResolutions (L'.shift (n + 2)))
      (c' w' : T),
      L'.IsSectionScalar _ ((m.resTrivial A).withTarget B') c' →
      (L'.toShift (n + 2)).IsRatio
        ((m.resTrivial A).targetTo B') w' →
      algebraMap (Localization.Away b.1) T (v b) * w' = c' := by
    intro b T _ _ _ _ P' _ _ _ _ Q' h E' g L' m B' c' w' hc' hw'
    let := ((algebraMap T P').comp (algebraMap (Localization.Away b.1) T)).toAlgebra
    have : IsScalarTower (Localization.Away b.1) T P' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower R (Localization.Away b.1) P' := IsScalarTower.of_algebraMap_eq fun x ↦ by
      show _ = algebraMap T P' (algebraMap (Localization.Away b.1) T
        (algebraMap R (Localization.Away b.1) x))
      rw [← IsScalarTower.algebraMap_apply R (Localization.Away b.1) T,
        ← IsScalarTower.algebraMap_apply R T P']
    have e := cross_map A (isComp_factor _ m) (isComp_trivial_factor _ _) (hc b) (hw b) hc' hw'
    rw [← hv b, map_mul] at e
    exact ((hwu b).map (algebraMap _ T)).mul_right_cancel (by linear_combination e)
  obtain ⟨θ, hθ, -⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top _ hspan v fun b d ↦ by
    let T := Localization.Away (b.1 * d.1)
    let φb : Localization.Away b.1 →+* T := IsLocalization.Away.awayToAwayRight b.1 d.1
    let φd : Localization.Away d.1 →+* T := IsLocalization.Away.awayToAwayLeft d.1 b.1
    let := φb.toAlgebra
    let := φd.toAlgebra
    have : IsScalarTower R (Localization.Away b.1) T := IsScalarTower.of_algebraMap_eq fun x ↦
      (IsLocalization.Away.awayToAwayRight_eq b.1 d.1 x).symm
    have : IsScalarTower R (Localization.Away d.1) T := IsScalarTower.of_algebraMap_eq fun x ↦
      (IsLocalization.Away.awayToAwayLeft_eq d.1 b.1 x).symm
    obtain ⟨𝔭, h𝔭⟩ := b.2
    have hu : IsUnit (algebraMap R T (a 𝔭)) := by
      rw [h𝔭, IsScalarTower.algebraMap_apply R (Localization.Away b.1) T]
      exact (IsLocalization.Away.algebraMap_isUnit _).map _
    obtain ⟨B'⟩ := hres 𝔭 T hu _ (L.baseChangeHom T)
    obtain ⟨c', w', hc', hw', hwu'⟩ := exists_pair (hm.map (L.baseChangeHom T))
      ((L.baseChangeHom T).resTrivial A) B'
    exact hwu'.mul_right_cancel
      ((hon b T _ _ _ _ _ _ (L.baseChangeHom T) B' c' w' hc' hw').trans
        (hon d T _ _ _ _ _ _ (L.baseChangeHom T) B' c' w' hc' hw').symm)
  have hval : IsTwistValue (n + 2) L A θ := by
    intro S _ _ P' _ _ _ _ Q' h E' g L' m B' c' w' hc' hw'
    refine Localization.algebraMap_injective_of_span_eq_top
      (Set.range fun 𝔭 ↦ algebraMap R S (a 𝔭)) ?_ (funext fun ⟨b, 𝔭, hb⟩ ↦ ?_)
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
    obtain ⟨B''⟩ := hres 𝔭 T hu _ (m.comp (L'.baseChangeHom T))
    have hm' : (L'.baseChange T).SplitsAt n := hm.map (m.comp (L'.baseChangeHom T))
    obtain ⟨c'', w'', hc'', hw'', hwu''⟩ := exists_pair hm'
      ((m.comp (L'.baseChangeHom T)).resTrivial A) B''
    have e₁ := cross_map A
      (Twisted.Hom.isComp_comp m (L'.baseChangeHom T))
      (isComp_trivial_comp L' (L'.baseChange T)) hc' hw' hc'' hw''
    have e₂ := hon ⟨a 𝔭, 𝔭, rfl⟩ T _ _ _ _ _ _ _ B'' c'' w'' hc'' hw''
    have e₃ : algebraMap S T (algebraMap R S θ) =
        algebraMap (Localization.Away (a 𝔭)) T (v ⟨a 𝔭, 𝔭, rfl⟩) := by
      rw [← IsScalarTower.algebraMap_apply R S T,
        IsScalarTower.algebraMap_apply R (Localization.Away (a 𝔭)) T]
      exact congrArg _ (hθ ⟨a 𝔭, 𝔭, rfl⟩)
    refine hwu''.mul_right_cancel ?_
    show algebraMap S T (algebraMap R S θ * w') * w'' = algebraMap S T c' * w''
    rw [map_mul, e₃, e₁, ← e₂]
    ring
  refine ⟨θ, hval, fun θ' hθ' ↦ Localization.algebraMap_injective_of_span_eq_top _ hspan
    (funext fun b ↦ (hwu b).mul_right_cancel ?_)⟩
  exact (hθ' _ _ _ _ _ _ _ (L.baseChangeHom _) (B b) _ _ (hc b) (hw b)).trans
    (hval _ _ _ _ _ _ _ (L.baseChangeHom _) (B b) _ _ (hc b) (hw b)).symm

/-- The scalar is a unit. -/
theorem IsTwistValue.isUnit (hm : L.SplitsAt n) {θ : R} (hθ : IsTwistValue (n + 2) L A θ) :
    IsUnit θ := by
  by_contra hu
  obtain ⟨𝔭, h𝔭, hle⟩ := exists_max_ideal_of_mem_nonunits hu
  have := h𝔭.isPrime
  obtain ⟨a, ha, hres⟩ := exists_twistedResolutions (n + 2) L
  let S := Localization.Away (a ⟨𝔭, this⟩)
  obtain ⟨B⟩ := hres ⟨𝔭, this⟩ S (IsLocalization.Away.algebraMap_isUnit _) _ (L.baseChangeHom S)
  obtain ⟨c, w, hc, hw, hwu⟩ := exists_pair (hm.map (L.baseChangeHom S))
    ((L.baseChangeHom S).resTrivial A) B
  have e := hθ S _ _ _ _ _ _ (L.baseChangeHom S) B c w hc hw
  have hcu := hc.isUnit
  rw [← e] at hcu
  obtain ⟨N, hN⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := S) (a ⟨𝔭, this⟩)).1
    (isUnit_of_mul_isUnit_left hcu)
  exact ha ⟨𝔭, this⟩ (this.mem_of_pow_mem N (𝔭.mem_of_dvd hN hle))

/-- The scalar changes with the resolutions as the ratio of a map from the trivial line bundle. -/
theorem IsTwistValue.change (hm : L.SplitsAt n) {A' : MapResolutions L.trivial L} {θ θ' : R}
    (hθ : IsTwistValue (n + 2) L A θ) (hθ' : IsTwistValue (n + 2) L A' θ') :
    A.IsChange A' θ θ' := by
  obtain ⟨a, ha, hres⟩ := exists_twistedResolutions (n + 2) L
  refine Localization.algebraMap_injective_of_span_eq_top (Set.range a)
    (Map.span_range_eq_top_of_notMem a fun 𝔭 h𝔭 ↦ ⟨⟨𝔭, h𝔭⟩, ha ⟨𝔭, h𝔭⟩⟩)
    (funext fun ⟨b, 𝔭, hb⟩ ↦ ?_)
  subst hb
  let S := Localization.Away (a 𝔭)
  obtain ⟨B⟩ := hres 𝔭 S (IsLocalization.Away.algebraMap_isUnit _) _ (L.baseChangeHom S)
  have hm' := hm.map (L.baseChangeHom S)
  obtain ⟨c, w, hc, hw, hwu⟩ := exists_pair hm' ((L.baseChangeHom S).resTrivial A) B
  obtain ⟨c', w', hc', hw', -⟩ := exists_pair hm'
    ((L.baseChangeHom S).resTrivial A') B
  exact isChange_of_baseChange _ _ (isChange_div
    (hc.change hc')
    (hw.change (Map.LocallyGood.of_good (Or.inl (Twisted.good₀_toShift _ _))) hw') hwu
    (hθ S _ _ _ _ _ _ (L.baseChangeHom S) B c w hc hw)
    (hθ' S _ _ _ _ _ _ (L.baseChangeHom S) B c' w' hc' hw'))

/-- The scalar commutes with changes of base. -/
theorem IsTwistValue.map (m : Twisted.Hom g L L') {θ : R} (hm : L.SplitsAt n)
    (hθ : IsTwistValue (n + 2) L A θ) :
    IsTwistValue (n + 2) L'
      (m.resTrivial A) (algebraMap R S θ) := by
  intro T _ _ P'' _ _ _ _ Q'' h' E'' g' L'' m' B c w hc hw
  let := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let := ((algebraMap T P'').comp (algebraMap R T)).toAlgebra
  have : IsScalarTower R T P'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S P'' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    show algebraMap T P'' (algebraMap S T (algebraMap R S x)) = _
    rw [← IsScalarTower.algebraMap_apply]
  have hm'' := hm.map (m.comp m')
  obtain ⟨c', w', hc', hw', hwu'⟩ :=
    exists_pair hm'' ((m.comp m').resTrivial A) B
  have e := hθ T P'' Q'' (h.comp h') E'' (g.comp g') L'' (m.comp m') B c' w' hc' hw'
  have e' := cross_eq (hc.change hc')
    (hw.change (Map.LocallyGood.of_good (Or.inl (L''.good₀_toShift (n + 2)))) hw')
    ((isComp_trivial_comp L' L'').resX A.source.X) ((isComp_trivial_comp L' L'').resY A.source.Y)
    ((isComp_trivial_comp L' L'').resZ A.source.Z) ((Twisted.Hom.isComp_comp m m').resX A.target.X)
    ((Twisted.Hom.isComp_comp m m').resY A.target.Y)
    ((Twisted.Hom.isComp_comp m m').resZ A.target.Z)
    rfl rfl rfl rfl rfl rfl
  refine hwu'.mul_right_cancel ?_
  rw [← IsScalarTower.algebraMap_apply]
  linear_combination w * e - e'

open Classical in
/-- **The scalar of the Weil formula on charts**, in resolutions of the six complexes of a line
bundle and of the trivial one; `1` where the line bundle does not split at the bound. -/
noncomputable def twistValue (m₀ : ℕ) (L : Twisted E) (A : MapResolutions L.trivial L) : R :=
  if h : L.SplitsAt (twistBound m₀ A.target.Y) then (existsUnique_isTwistValue h A).choose else 1

theorem isTwistValue_twistValue {m₀ : ℕ} (hQ : Q.HasTwistBound m₀)
    (A : MapResolutions L.trivial L) :
    IsTwistValue (twistBound m₀ A.target.Y + 2) L A (twistValue m₀ L A) := by
  rw [twistValue, dif_pos (hQ L A.target.Y)]
  exact (existsUnique_isTwistValue (hQ L A.target.Y) A).choose_spec.1

theorem isUnit_twistValue {m₀ : ℕ} (hQ : Q.HasTwistBound m₀) (A : MapResolutions L.trivial L) :
    IsUnit (twistValue m₀ L A) :=
  (isTwistValue_twistValue hQ A).isUnit (hQ L A.target.Y)

/-- The scalar changes with the resolutions as the ratio of a map from the trivial line bundle. -/
theorem twistValue_change {m₀ : ℕ} (hQ : Q.HasTwistBound m₀) (A A' : MapResolutions L.trivial L) :
    A.IsChange A' (twistValue m₀ L A) (twistValue m₀ L A') := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have h' := isTwistValue_twistValue hQ A'
  rw [twistBound_eq m₀ A'.target.Y A.target.Y] at h'
  exact (isTwistValue_twistValue hQ A).change (hQ L A.target.Y) h'

/-- The scalar commutes with changes of base. -/
theorem twistValue_map {m₀ : ℕ} (hQ : Q.HasTwistBound m₀) (hQ' : Q'.HasTwistBound m₀)
    (m : Twisted.Hom g L L') (A : MapResolutions L.trivial L) :
    twistValue m₀ L' (m.resTrivial A) =
      algebraMap R S (twistValue m₀ L A) := by
  have h' := isTwistValue_twistValue hQ'
    (m.resTrivial A)
  exact (existsUnique_isTwistValue ((hQ L A.target.Y).map m) _).unique h'
    ((isTwistValue_twistValue hQ A).map m (hQ L A.target.Y))

end DetCohomology.Weil
