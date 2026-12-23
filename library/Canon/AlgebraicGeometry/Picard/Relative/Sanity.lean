import Canon.AlgebraicGeometry.Picard.Relative
import Canon.ClassicalLanglands.Picard.Degree.Sanity
import Canon.ClassicalLanglands.Picard.Rigidified.Sanity
import Canon.Lemmas.ComplementaryLemmas.Picard.GeometricPoint
import Canon.Lemmas.ComplementaryLemmas.Picard.Members
import Canon.Lemmas.MainEquivalence.CurveClasses.ConstantDegree
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- Every `𝒪_X`-module on an empty scheme has zero sections (`⊥` covers every open). -/
private theorem subsingleton_modules_obj_of_isEmpty (X : Scheme.{u}) [IsEmpty X] (M : X.Modules)
    (U : X.Opensᵒᵖ) : Subsingleton (M.val.obj U) := by
  have hU : ⊥ ∈ Opens.grothendieckTopology X U.unop := fun x _ ↦ isEmptyElim x
  exact AddCommGrpCat.subsingleton_of_isZero ((AddCommGrpCat.isZero_of_subsingleton
    (.of PUnit)).of_iso ((Sheaf.isTerminalOfBotCover ⟨M.val.presheaf, M.isSheaf⟩ U.unop
      hU).uniqueUpToIso (AddCommGrpCat.isZero_of_subsingleton (.of PUnit)).isTerminal))

/-- Every `𝒪_X`-module on an empty scheme is zero. -/
private theorem isZero_modules_of_isEmpty (X : Scheme.{u}) [IsEmpty X] (M : X.Modules) :
    IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_)
  ext a
  exact (subsingleton_modules_obj_of_isEmpty X M U).elim _ _

/-- `Pic` of an empty scheme is a point. -/
private theorem subsingleton_pic_of_isEmpty (X : Scheme.{u}) [IsEmpty X] : Subsingleton X.Pic :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun L M ↦ Quotient.sound
    ⟨ObjectProperty.isoMk _
      ((isZero_modules_of_isEmpty X L.obj).iso (isZero_modules_of_isEmpty X M.obj))⟩⟩

/-- Characterisation: `Pic_{Y/X}` receives `X' ↦ Pic(X' ×_X Y)` through the unit of étale
sheafification, and that map is an isomorphism étale-locally (locally surjective and locally
injective for the big étale topology on `X`-schemes).
Catalogue: nt-def-relative-picard-functor. -/
theorem toSheafify_relativePicPresheaf_isLocallyBijective (π : Y ⟶ X) :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over X)
      (toSheafify (Scheme.etaleTopology.over X) π.relativePicPresheaf :
        π.relativePicPresheaf ⟶ π.relativePicard.obj) ∧
    Presheaf.IsLocallyInjective (Scheme.etaleTopology.over X)
      (toSheafify (Scheme.etaleTopology.over X) π.relativePicPresheaf :
        π.relativePicPresheaf ⟶ π.relativePicard.obj) :=
  ⟨inferInstance, inferInstance⟩

/-- Degenerate case: over an empty `X`-scheme `X'` the Picard presheaf is a point, since
`X' ×_X Y` is empty and every `𝒪`-module on the empty scheme is zero.
Catalogue: nt-def-relative-picard-functor. -/
theorem subsingleton_relativePicPresheaf_obj_of_isEmpty (π : Y ⟶ X) {X' : Over X}
    (hX' : IsEmpty X'.left) : Subsingleton (π.relativePicPresheaf.obj (op X')) :=
  @subsingleton_pic_of_isEmpty _ ⟨fun p ↦ hX'.false ((pullback.fst X'.hom π).base p)⟩

/-- Characterisation: the transition maps of the Picard presheaf are pullback of invertible
sheaves, so they send the trivial class `[𝒪]` to the trivial class.
Catalogue: nt-def-relative-picard-functor. -/
theorem relativePicPresheaf_map_trivial (π : Y ⟶ X) {X' X'' : Over X} (g : X'' ⟶ X') :
    π.relativePicPresheaf.map g.op (Scheme.Pic.trivial (pullback X'.hom π)) =
      Scheme.Pic.trivial (pullback X''.hom π) :=
  Quotient.sound ⟨ObjectProperty.isoMk _ (Scheme.Modules.pullbackUnitIso _)⟩

private theorem sSup_common_dvd {ι : Sort*} {β : ι → Sort*} (m : ∀ i, β i → ℕ) (i : ι)
    (h : β i) : sSup {d : ℕ | ∀ i (h : β i), d ∣ m i h} ∣ m i h := by
  by_cases hb : BddAbove {d : ℕ | ∀ i (h : β i), d ∣ m i h}
  · exact Nat.sSup_mem (s := {d : ℕ | ∀ i (h : β i), d ∣ m i h}) ⟨1, fun _ _ ↦ one_dvd _⟩ hb i h
  · obtain ⟨d, hd, hlt⟩ := not_bddAbove_iff.1 hb (m i h)
    rw [Nat.sSup_of_not_bddAbove hb, zero_dvd_iff]
    exact Nat.eq_zero_of_dvd_of_lt (hd i h) hlt

private theorem dvd_sSup_common {ι : Sort*} {β : ι → Sort*} (m : ∀ i, β i → ℕ) {n : ℕ}
    (hn : ∀ i (h : β i), n ∣ m i h) : n ∣ sSup {d : ℕ | ∀ i (h : β i), d ∣ m i h} := by
  by_cases hb : BddAbove {d : ℕ | ∀ i (h : β i), d ∣ m i h}
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exfalso
      obtain ⟨b, hb'⟩ := hb
      have : b + 1 ≤ b := hb' (show b + 1 ∈ {d : ℕ | ∀ i (h : β i), d ∣ m i h} from
        fun i h ↦ by simp only [zero_dvd_iff.1 (hn i h), dvd_zero])
      omega
    · have hmem :=
        Nat.sSup_mem (s := {d : ℕ | ∀ i (h : β i), d ∣ m i h}) ⟨1, fun _ _ ↦ one_dvd _⟩ hb
      have hl : Nat.lcm n (sSup {d : ℕ | ∀ i (h : β i), d ∣ m i h}) ∈
          {d : ℕ | ∀ i (h : β i), d ∣ m i h} := fun i h ↦ Nat.lcm_dvd (hn i h) (hmem i h)
      have hpos : 0 < sSup {d : ℕ | ∀ i (h : β i), d ∣ m i h} :=
        lt_of_lt_of_le Nat.one_pos (le_csSup hb fun _ _ ↦ one_dvd _)
      have heq := le_antisymm (le_csSup hb hl)
        (Nat.le_of_dvd (Nat.lcm_pos hn0 hpos) (Nat.dvd_lcm_right _ _))
      rw [← heq]
      exact Nat.dvd_lcm_left _ _
  · rw [Nat.sSup_of_not_bddAbove hb]
    exact dvd_zero n

/-- Characterisation: `d_x` divides the multiplicity of every irreducible component of `Y_x`.
Catalogue: nt-def-d-x-the-gcd-of-multiplicities-of-the-fibre-components. -/
theorem fiberMultiplicityGcd_dvd (π : Y ⟶ X) (x : X) {Z : Set (π.fiber x)}
    (hZ : Z ∈ irreducibleComponents (π.fiber x)) :
    π.fiberMultiplicityGcd x ∣ π.fiberComponentMultiplicity x hZ :=
  sSup_common_dvd (β := fun Z ↦ Z ∈ irreducibleComponents (π.fiber x))
    (fun _ hZ ↦ π.fiberComponentMultiplicity x hZ) Z hZ

/-- Characterisation: every common divisor of the multiplicities divides `d_x` (it is the
greatest one, not merely some common divisor).
Catalogue: nt-def-d-x-the-gcd-of-multiplicities-of-the-fibre-components. -/
theorem dvd_fiberMultiplicityGcd (π : Y ⟶ X) (x : X) {n : ℕ}
    (hn : ∀ (Z : Set (π.fiber x)) (hZ : Z ∈ irreducibleComponents (π.fiber x)),
      n ∣ π.fiberComponentMultiplicity x hZ) :
    n ∣ π.fiberMultiplicityGcd x :=
  dvd_sSup_common (β := fun Z ↦ Z ∈ irreducibleComponents (π.fiber x))
    (fun _ hZ ↦ π.fiberComponentMultiplicity x hZ) hn

/-- Degenerate case: over a point with empty fibre, `d_x = 0` (the gcd of no numbers).
Catalogue: nt-def-d-x-the-gcd-of-multiplicities-of-the-fibre-components. -/
theorem fiberMultiplicityGcd_of_isEmpty (π : Y ⟶ X) (x : X) (h : IsEmpty (π.fiber x)) :
    π.fiberMultiplicityGcd x = 0 := by
  refine Nat.sSup_of_not_bddAbove fun ⟨b, hb⟩ ↦ ?_
  have : b + 1 ≤ b := hb fun _ hZ ↦ (h.false hZ.1.nonempty.some).elim
  omega

/-- Characterisation: a reduced component (the local ring of the fibre at its generic point is
a field) has multiplicity one.
Catalogue: nt-def-d-x-the-gcd-of-multiplicities-of-the-fibre-components. -/
theorem fiberComponentMultiplicity_of_isField (π : Y ⟶ X) (x : X) {Z : Set (π.fiber x)}
    (hZ : Z ∈ irreducibleComponents (π.fiber x))
    (hF : IsField ((π.fiber x).presheaf.stalk hZ.1.genericPoint)) :
    π.fiberComponentMultiplicity x hZ = 1 := by
  have hs : IsSimpleModule ((π.fiber x).presheaf.stalk hZ.1.genericPoint)
      ((π.fiber x).presheaf.stalk hZ.1.genericPoint) :=
    isSimpleModule_self_iff_isUnit.2 ⟨⟨hF.exists_pair_ne⟩, fun a ha ↦
      have ⟨b, hb⟩ := hF.mul_inv_cancel ha
      IsUnit.of_mul_eq_one b hb⟩
  unfold Scheme.Hom.fiberComponentMultiplicity
  rw [Module.length_eq_one_iff.2 hs, ENat.toNat_one]

end AlgebraicGeometry

namespace ComplementaryLemmas.RelativePicard

open AlgebraicGeometry CategoryTheory Limits Opposite Scheme.Modules

section Order

variable {X Y : Scheme.{u}} (π : Y ⟶ X)

/-- The class in `P(X')` of a line bundle on `X' ×_X Y`. -/
noncomputable abbrev cls {X' : Over X} (L : (Limits.pullback X'.hom π).Modules)
    (hL : L.IsInvertible) : π.relativePicard.obj.obj (op X') :=
  (toSheafify (Scheme.etaleTopology.over X) π.relativePicPresheaf).app (op X')
    (Scheme.Pic.mk L hL : (Limits.pullback X'.hom π).Pic)

/-- **Line bundles of finite order lie in `P†`.** -/
theorem mem_relativePicardTorsion {X' : Over X} {L : (Limits.pullback X'.hom π).Modules}
    (hL : L.IsInvertible) {n : ℕ} (hn : 0 < n)
    (e : L.tensorPower n ≅ SheafOfModules.unit _) :
    cls π L hL ∈ π.relativePicardTorsion.obj (op X') := by
  intro Ω _ _ x y
  let g : Limits.pullback x π ⟶ Limits.pullback X'.hom π :=
    pullback.map _ _ _ _ y.left (𝟙 Y) (𝟙 X)
      (by simp) (by simp)
  let L' := (Scheme.Modules.pullback g).obj L
  have hL' : L'.IsInvertible := hL.pullback g
  obtain ⟨h₁, e₁⟩ := StatementNotions.exists_mk_tensorPower_eq hL' n
  obtain ⟨h₂, e₂⟩ := StatementNotions.exists_mk_tensorPower_eq hL n
  have e₃ : Scheme.LineClass.mk _ h₁ = 1 := by
    rw [e₁, ← Scheme.LineClass.pullback_mk g hL, ← map_pow, ← e₂,
      show Scheme.LineClass.mk _ h₂ = 1 from Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩, map_one]
  refine ⟨L', hL', n, h₁, hn, ?_, ?_⟩
  · exact (NatTrans.naturality_apply (toSheafify (Scheme.etaleTopology.over X)
      π.relativePicPresheaf) y.op (Scheme.Pic.mk L hL : (Limits.pullback X'.hom π).Pic)).symm
  · obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1 e₃
    have : Scheme.Pic.mk _ h₁ = Scheme.Pic.trivial _ := Quotient.sound ⟨ObjectProperty.isoMk _ i⟩
    rw [this]
    exact Relation.EqvGen.refl _

end Order

section Curve

open ComplementaryLemmas.Picard ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
  [IsSmoothProjectiveCurve π]

/-- Isomorphic line bundles are those with one class. -/
theorem mk_eq_mk_iff {Z : Scheme.{u}} {L M : Z.Modules} {hL : L.IsInvertible}
    {hM : M.IsInvertible} : Scheme.Pic.mk L hL = Scheme.Pic.mk M hM ↔ Nonempty (L ≅ M) :=
  ⟨fun h ↦ (Quotient.exact h).map (ObjectProperty.ι (IsInvertible (X := Z))).mapIso,
    fun ⟨e⟩ ↦ Quotient.sound ⟨ObjectProperty.isoMk _ e⟩⟩

/-- **Algebraically equivalent line bundles on a curve have the same degree.** -/
theorem hasFibreDegree_of_algebraicallyEquivalent
    {L M : (Limits.pullback (𝟙 (Spec (CommRingCat.of k))) π).Modules} {hL : L.IsInvertible}
    {hM : M.IsInvertible}
    (h : AlgebraicallyEquivalent π (𝟙 _) (Scheme.Pic.mk L hL) (Scheme.Pic.mk M hM)) {d : ℤ}
    (hd : HasFibreDegree (exchanged π (Over.mk (𝟙 _)) L) d) :
    HasFibreDegree (exchanged π (Over.mk (𝟙 _)) M) d := by
  let Deg (a : (Limits.pullback (𝟙 (Spec (CommRingCat.of k))) π).Pic) (d : ℤ) : Prop :=
    ∃ N hN, a = Scheme.Pic.mk N hN ∧ HasFibreDegree (exchanged π (Over.mk (𝟙 _)) N) d
  have key : ∀ a b, AlgebraicallyEquivalent π (𝟙 _) a b → ∀ d, Deg a d ↔ Deg b d := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨T, p, s, t, N, hT, -, -, -, -, rfl, rfl⟩ := h
      obtain ⟨⟨N, hN⟩, rfl⟩ := Quotient.exists_rep N
      have : ConnectedSpace (Over.mk (p ≫ 𝟙 (Spec (CommRingCat.of k)))).left := hT
      obtain ⟨e, he⟩ := exists_hasFibreDegree_members π (T := Over.mk (p ≫ 𝟙 _)) hN
      have aux (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk (p ≫ 𝟙 _)) (d : ℤ) :
          Deg (π.relativePicPresheaf.map s.op (Scheme.Pic.mk N hN)) d ↔ d = e := by
        refine ⟨?_, ?_⟩
        · rintro ⟨M, hM, hNM, hd⟩
          obtain ⟨i⟩ := mk_eq_mk_iff.1 hNM
          exact (hd.of_iso ((Scheme.Modules.pullback _).mapIso i.symm)).eq
            ((hN.pullback _).pullback _) (IsLocalRing.closedPoint k) (he s)
        · rintro rfl
          exact ⟨_, _, rfl, he s⟩
      exact fun d ↦ (aux s d).trans (aux t d).symm
    | refl => exact fun _ ↦ Iff.rfl
    | symm _ _ _ h => exact fun d ↦ (h d).symm
    | trans _ _ _ _ _ h h' => exact fun d ↦ (h d).trans (h' d)
  obtain ⟨N, hN, hMN, hNd⟩ := (key _ _ h d).1 ⟨L, hL, rfl, hd⟩
  obtain ⟨e⟩ := mk_eq_mk_iff.1 hMN
  exact hNd.of_iso ((Scheme.Modules.pullback _).mapIso e.symm)

/-- The line bundle on `Spec k ×_k Y` given by one on `Y`. -/
noncomputable abbrev onFibre (L : Y.Modules) :
    (Limits.pullback (𝟙 (Spec (CommRingCat.of k))) π).Modules :=
  (Scheme.Modules.pullback (pullback.snd (𝟙 _) π)).obj L

theorem hasFibreDegree_onFibre {L : Y.Modules} {d : ℤ} (hL : L.HasLineDegree π d) :
    HasFibreDegree (exchanged π (Over.mk (𝟙 _)) (onFibre π L)) d := by
  have : IsSmoothProjectiveCurve (Over.mk π).hom := ‹_›
  refine (Scheme.Modules.HasLineDegree.hasFibreDegree (X := Over.mk π) hL
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))).of_iso ?_
  exact (pullbackCongr (pullback.lift_snd _ _ _).symm).app L ≪≫ ((pullbackComp _ _).app L).symm

/-- **On a curve `P†` has only classes of degree zero.** -/
theorem degree_eq_zero_of_mem_relativePicardTorsion {L : Y.Modules} (hL : L.IsInvertible) {d : ℤ}
    (hd : L.HasLineDegree π d) (h : cls π (X' := Over.mk (𝟙 _)) (onFibre π L) (hL.pullback _) ∈
      π.relativePicardTorsion.obj (op (Over.mk (𝟙 _)))) : d = 0 := by
  obtain ⟨M, hM, n, hn, h0, hLM, he⟩ := h k (𝟙 _) (𝟙 _)
  have hMd : HasFibreDegree (exchanged π (Over.mk (𝟙 _)) M) d := by
    have h₁ : π.relativePicard.obj.map (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of k))))).op = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have h₂ := (ConcreteCategory.congr_hom h₁ _).symm.trans hLM
    obtain ⟨i⟩ := mk_eq_mk_iff.1 ((bijective_toSheafify_app (𝟙 _) π.relativePicPresheaf).1 h₂)
    exact (hasFibreDegree_onFibre π hd).of_iso ((Scheme.Modules.pullback _).mapIso i)
  have h₃ := hasFibreDegree_exchanged_tensorPower π (S := Over.mk (𝟙 _)) hM hMd n
  have h₄ := hasFibreDegree_of_algebraicallyEquivalent π (L := M.tensorPower n) (hL := hn)
    (hM := isInvertible_unit _) he h₃
  have h₅ := h₄.eq ((isInvertible_unit _).pullback _) (IsLocalRing.closedPoint k)
    (hasFibreDegree_exchanged_unit π _)
  exact (mul_eq_zero.1 h₅).resolve_left (Nat.cast_ne_zero.2 h0.ne')

/-- **On a curve `P†` is not all of `P`**: the ideal of a point is not in it. -/
theorem relativePicardTorsion_ne_top : π.relativePicardTorsion ≠ ⊤ := by
  have : ConnectedSpace Y := IsSmoothProjectiveCurve.connectedSpace π
  have := CurveBridge.isIntegral_of_connected π
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨y, -, hy⟩ := (isClosed_univ (X := Y)).exists_closed_singleton Set.univ_nonempty
  have hd := CurveBridge.hasDegree_idealModule_closedPoint π ⟨y, hy⟩
  intro h
  have := degree_eq_zero_of_mem_relativePicardTorsion π hd.choose_spec.choose_spec.1 hd
    (h ▸ Set.mem_univ _)
  omega

end Curve

section ProjectiveLine

open ComplementaryLemmas.Picard ClassicalLanglands MonoidalCategory

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **On the projective line `P†` is the set of classes of degree zero.** -/
theorem mem_relativePicardTorsion_projectiveLine_iff {L : (projectiveLine k).left.Modules}
    (hL : L.IsInvertible) {d : ℤ} (hd : L.HasLineDegree (projectiveLine k).hom d) :
    cls (projectiveLine k).hom (X' := Over.mk (𝟙 _)) (onFibre _ L) (hL.pullback _) ∈
      (projectiveLine k).hom.relativePicardTorsion.obj (op (Over.mk (𝟙 _))) ↔ d = 0 := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  refine ⟨degree_eq_zero_of_mem_relativePicardTorsion _ hL hd, ?_⟩
  rintro rfl
  obtain ⟨e⟩ := CurveBridge.hasDegree_zero_iff_projectiveLine.1 hd
  have i : onFibre (projectiveLine k).hom L ≅ SheafOfModules.unit _ :=
    (Scheme.Modules.pullback _).mapIso e ≪≫ pullbackUnitIso _
  obtain ⟨h, h'⟩ := StatementNotions.exists_mk_tensorPower_eq (hL.pullback (pullback.snd (𝟙 _) _)) 1
  obtain ⟨j⟩ := Scheme.LineClass.mk_eq_mk_iff.1 (h'.trans (pow_one _))
  exact mem_relativePicardTorsion _ (hL.pullback _) one_pos (j ≪≫ i)

/-- **The projective line has one line bundle of degree zero**: `P⁰` has one point over the ground
field. -/
theorem subsingleton_relativePicardDegreeZero_projectiveLine
    {s : Spec (CommRingCat.of k) ⟶ (projectiveLine k).left}
    (hs : s ≫ (projectiveLine k).hom = 𝟙 _) :
    Subsingleton (((projectiveLine k).hom.relativePicardDegreeZero hs).obj (op (𝟙_ _))) := by
  obtain ⟨e, he⟩ := RigidifiedSanity.exists_equiv_int_projectiveLine
    (Over.homMk s hs : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ projectiveLine k)
  have key (q : ((projectiveLine k).hom.relativePicardDegreeZero hs).obj (op (𝟙_ _))) :
      e q.1 = 0 := by
    obtain ⟨L, hL, hd⟩ := q.2
    rw [hL]
    exact (he L).eq L.bundle.2 (IsLocalRing.closedPoint k) hd
  exact ⟨fun q q' ↦ Subtype.ext (e.injective ((key q).trans (key q').symm))⟩

end ProjectiveLine

end ComplementaryLemmas.RelativePicard
