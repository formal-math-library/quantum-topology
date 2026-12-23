import Canon.InfinityCat.Localization.Sanity
import Canon.Lemmas.ComplementaryLemmas.Spectral.DeformationLocalization
import Canon.Lemmas.ComplementaryLemmas.Spectral.OrdinaryTagging
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZeroPDivisible

namespace ComplementaryLemmas.DeformationSanity

universe u

open CategoryTheory EInfinityRingSpace InfinityCat Opposite Simplicial SSet

variable {P : Operad.EInfinityPair.{u}} {p : ℕ} [Fact p.Prime]

section AlongMap

variable {A : EInfinityRingSpace P} {A₀ : A.Pi0Ring} {R₀ : Type u} [CommRing R₀]
  {G₀ : PDivisibleGroupCat (discretePi0 P R₀) p} {ρ : A₀.ring →+* R₀}

variable (A₀ G₀ ρ) in
/-- The category of p-divisible groups over `A` with an identification of the restriction to `R₀`
with `G₀`. -/
abbrev Pair := DeformationPair ((ObjectProperty.ι (IsPDivisibleGroup A₀ p)).op ⋙ familyPoints A₀ p)
  (torsionPresheaf p G₀.obj) ρ

/-- A p-divisible group over `A` and an isomorphism of its restriction with `G₀`. -/
noncomputable abbrev pair {F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under A}
    (hF : IsPDivisibleGroup A₀ p F)
    (α : torsionPresheaf p G₀.obj ≅
      CommAlgCat.restrictScalars ρ ⋙ (familyPoints A₀ p).obj (op F)) :
    Pair A₀ G₀ ρ where
  obj := { left := ⟨⟨⟩⟩, right := op ⟨F, hF⟩, hom := α.hom }
  property := α.isIso_hom

/-- The deformation that such a pair gives. -/
noncomputable abbrev point (X : Pair A₀ G₀ ρ) : (PDivisibleGroupDeformation p A₀ G₀ ρ) _⦋0⦌ :=
  (toLocalizedNerve _).app _ (nerveEquiv.symm X)

/-- Up to equivalence, every deformation comes from such a pair. -/
theorem exists_isInvertibleEdge_point (x : (PDivisibleGroupDeformation p A₀ G₀ ρ) _⦋0⦌) :
    ∃ (X : Pair A₀ G₀ ρ) (e : Edge (point X) x), IsInvertibleEdge e :=
  exists_isInvertibleEdge_localizedNerve x

/-- An equivalence of p-divisible groups over `A` that respects the identifications with `G₀` is an
equivalence of deformations. -/
theorem exists_isInvertibleEdge {X Y : Pair A₀ G₀ ρ} (f : X ⟶ Y)
    (hf : ∀ M, Hom.IsEquivalence (f.hom.right.unop.hom.app M).right) :
    ∃ e : Edge (point X) (point Y), IsInvertibleEdge e :=
  ⟨_, isInvertibleEdge_toLocalizedNerve f hf⟩

/-- Equivalent deformations have isomorphic ordinary p-divisible groups over `π₀A`, by an
isomorphism that respects the identifications with `G₀`. -/
theorem exists_iso {X Y : Pair A₀ G₀ ρ} {e : Edge (point X) (point Y)} (he : IsInvertibleEdge e) :
    ∃ i : (familyPoints A₀ p).obj (op X.obj.right.unop.obj) ≅
        (familyPoints A₀ p).obj (op Y.obj.right.unop.obj),
      X.obj.hom ≫ Functor.whiskerLeft (CommAlgCat.restrictScalars ρ) i.hom = Y.obj.hom := by
  let H : Pair A₀ G₀ ρ ⥤ StructuredArrow (torsionPresheaf p G₀.obj)
      ((Functor.whiskeringLeft _ _ _).obj (CommAlgCat.restrictScalars ρ)) :=
    ObjectProperty.ι _ ⋙ StructuredArrow.pre _ _ _
  obtain ⟨i⟩ := nonempty_iso_of_localizedNerve H (fun X Y f hf => by
    have : IsIso ((StructuredArrow.proj _ _).map (H.map f)) := isInvertedBy_familyPoints A₀ p _ hf
    exact isIso_of_reflects_iso (H.map f) (StructuredArrow.proj _ _)) he
  exact ⟨(StructuredArrow.proj _ _).mapIso i, StructuredArrow.w i.hom⟩

/-- Example: the constant group `ℚ_p/ℤ_p` over `A` is a deformation of the one over `R₀`. -/
theorem exists_pair_constant (ρ : A₀.ring →+* R₀) :
    ∃ X : Pair A₀ ⟨_, isClassicalPDivisibleGroup_constantQpZp (discretePi0 P R₀) p⟩ ρ,
      X.obj.right.unop.obj = constantTorsion A p :=
  ⟨pair (isPDivisibleGroup_constantTorsion A₀ p) (Functor.isoWhiskerRight
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl :
      constantQpZp (discretePi0 P R₀) p ≅ CommAlgCat.restrictScalars ρ ⋙ constantQpZp A₀ p) _ ≪≫
    Functor.isoWhiskerLeft (CommAlgCat.restrictScalars ρ) (constantTorsionIso A₀ p)), rfl⟩

/-- Example: over the zero ring all groups are zero. So every p-divisible group over `A` is a
deformation of the zero group along the map from `A` to the zero ring. -/
theorem exists_pair_zeroRing {F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under A}
    (hF : IsPDivisibleGroup A₀ p F) (ρ : A₀.ring →+* PUnit.{u + 1}) :
    ∃ X : Pair A₀ ⟨_, isClassicalPDivisibleGroup_zero (discretePi0 P PUnit.{u + 1}) p⟩ ρ,
      X.obj.right.unop.obj = F :=
  ⟨pair hF (zeroRingIso A₀ F ρ), rfl⟩

/-- Non-example: over a nonzero ring `R₀`, the zero group is no deformation of `ℚ_p/ℤ_p`. -/
theorem ne_zeroTorsion [Nontrivial R₀] (ρ : A₀.ring →+* R₀)
    (X : Pair A₀ ⟨_, isClassicalPDivisibleGroup_constantQpZp (discretePi0 P R₀) p⟩ ρ) :
    X.obj.right.unop.obj ≠ zeroTorsion A p := by
  obtain ⟨⟨_, ⟨⟨F, hF⟩⟩, α⟩, hα⟩ := X
  rintro rfl
  exact (isEmpty_iso_zeroTorsion (discretePi0 P R₀) p).false ((constantTorsionIso _ p).symm ≪≫
    @asIso _ _ _ _ α hα ≪≫
      Functor.isoWhiskerLeft (CommAlgCat.restrictScalars ρ) (zeroTorsionIso A₀ p).symm ≪≫
      zeroTorsionIso (discretePi0 P R₀) p)

/-- The constant group and the zero group over a nonzero ring `A` are not equivalent
deformations. -/
theorem not_isInvertibleEdge [Nontrivial A₀.ring] {X Y : Pair A₀ G₀ ρ}
    (hX : X.obj.right.unop.obj = constantTorsion A p)
    (hY : Y.obj.right.unop.obj = zeroTorsion A p) (e : Edge (point X) (point Y)) :
    ¬ IsInvertibleEdge e := by
  intro he
  obtain ⟨i, -⟩ := exists_iso he
  rw [hX, hY] at i
  exact (isEmpty_iso_zeroTorsion A₀ p).false i

end AlongMap

section Ordinary

variable {R₀ : Type u} [CommRing R₀] (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p)

/-- **Over an ordinary ring `S` the infinity-category of deformations is the category of ordinary
p-divisible groups over `S` with an identification of the restriction to `R₀` with `G₀`.** -/
theorem exists_isEquivalence_nerve {S : Type u} [CommRing S] (ρ : S →+* R₀) :
    ∃ Φ : EInfinityRingSpace.PDivisibleGroupDeformation p (discretePi0 P S) G₀ ρ ⟶
        nerve (DeformationPair (ObjectProperty.ι (IsClassicalPDivisibleGroup (discretePi0 P S) p))
          G₀.obj ρ),
      IsEquivalence Φ ∧ AreNaturallyEquivalent (toLocalizedNerve _ ≫ Φ)
        (nerveMap (ordinaryDeformation (discretePi0 P S) G₀ ρ)) :=
  LocalizationSanity.exists_isEquivalence_of_isLocalization (isLocalization_toLocalizedNerve _)
    (isLocalization_ordinaryDeformation G₀ ρ)

/-- The first order deformations are the deformations over the dual numbers. -/
theorem exists_isEquivalence_firstOrderDeformation {κ : Type u} [Field κ]
    (G₀ : PDivisibleGroupCat (discretePi0 P κ) p) :
    ∃ Φ : EInfinityRingSpace.PDivisibleGroupDeformation p (discretePi0 P (DualNumber κ)) G₀
        (TrivSqZeroExt.fstHom κ κ κ).toRingHom ⟶ nerve (FirstOrderDeformation p G₀),
      IsEquivalence Φ :=
  (exists_isEquivalence_nerve G₀ _).imp fun _ h => h.1

/-- **Over an ordinary adic ring `S` the infinity-category of deformations is the category of
ordinary p-divisible groups over `S` with a class of `G₀`-taggings.** -/
theorem exists_isEquivalence_nerve_classicalDeformation {S : Type u} [CommRing S]
    [τ : TopologicalSpace S] (hS : IsAdicTopology S) :
    let A : AdicEInfinityRing P :=
      { ring := ofCommRing P S, pi0 := discretePi0 P S, top := τ, isAdicTopology := hS }
    ∃ Φ : AdicEInfinityRing.PDivisibleGroupDeformation p A G₀ ⟶
        nerve (ClassicalDeformation p A G₀),
      IsEquivalence Φ ∧
        AreNaturallyEquivalent (toLocalizedNerve _ ≫ Φ) (nerveMap (ordinaryTagged A G₀)) :=
  LocalizationSanity.exists_isEquivalence_of_isLocalization (isLocalization_toLocalizedNerve _)
    (isLocalization_ordinaryTagged _ G₀ (hasZigzagSection_ordinaryPart P p S))

end Ordinary

section Adic

open AdicEInfinityRing

variable {A : AdicEInfinityRing P} {R₀ : Type u} [CommRing R₀]
  {G₀ : PDivisibleGroupCat (discretePi0 P R₀) p}

variable (A G₀) in
/-- The category of p-divisible groups over `A` with a class of `G₀`-taggings. -/
abbrev Tagged := TaggedObject A ((ObjectProperty.ι (IsPDivisibleGroup A.pi0 p)).op ⋙
  familyPoints A.pi0 p) (torsionPresheaf p G₀.obj)

/-- The deformation that a tagged p-divisible group gives. -/
noncomputable abbrev taggedPoint (X : Tagged A G₀) :
    (AdicEInfinityRing.PDivisibleGroupDeformation p A G₀) _⦋0⦌ :=
  (toLocalizedNerve _).app _ (nerveEquiv.symm X)

/-- Up to equivalence, every deformation comes from a tagged p-divisible group. -/
theorem exists_isInvertibleEdge_taggedPoint
    (x : (AdicEInfinityRing.PDivisibleGroupDeformation p A G₀) _⦋0⦌) :
    ∃ (X : Tagged A G₀) (e : Edge (taggedPoint X) x), IsInvertibleEdge e :=
  exists_isInvertibleEdge_localizedNerve x

/-- An equivalence of p-divisible groups over `A` that respects the taggings is an equivalence of
deformations. -/
theorem exists_isInvertibleEdge_tagged {X Y : Tagged A G₀} (f : X ⟶ Y)
    (hf : ∀ M, Hom.IsEquivalence (f.1.unop.hom.app M).right) :
    ∃ e : Edge (taggedPoint X) (taggedPoint Y), IsInvertibleEdge e :=
  ⟨_, isInvertibleEdge_toLocalizedNerve f hf⟩

/-- Equivalent deformations have isomorphic ordinary p-divisible groups over `π₀A`, by an
isomorphism that respects the taggings. -/
theorem exists_isCompatible {X Y : Tagged A G₀} {e : Edge (taggedPoint X) (taggedPoint Y)}
    (he : IsInvertibleEdge e) :
    ∃ (i : (familyPoints A.pi0 p).obj (op X.1.unop.obj) ≅
        (familyPoints A.pi0 p).obj (op Y.1.unop.obj)) (t t' : Tagging A _ _),
      Quot.mk _ t = X.2 ∧ Quot.mk _ t' = Y.2 ∧ t.IsCompatible i.hom t' := by
  let Φ := (ObjectProperty.ι (IsPDivisibleGroup A.pi0 p)).op ⋙ familyPoints A.pi0 p
  let H : Tagged A G₀ ⥤ TaggedObject A (𝟭 _) (torsionPresheaf p G₀.obj) :=
    { obj := fun X => ⟨Φ.obj X.1, X.2⟩
      map := fun f => ⟨Φ.map f.1, f.2⟩
      map_id := fun X => Subtype.ext (Φ.map_id X.1)
      map_comp := fun f g => Subtype.ext (Φ.map_comp f.1 g.1) }
  obtain ⟨i⟩ := nonempty_iso_of_localizedNerve H (fun X Y f hf => by
    have : IsIso ((TaggedObject.forget _ _ _).map (H.map f)) :=
      isInvertedBy_familyPoints A.pi0 p _ hf
    exact isIso_of_reflects_iso (H.map f) (TaggedObject.forget _ _ _)) he
  exact ⟨(TaggedObject.forget _ _ _).mapIso i, i.hom.2⟩

/-- Example: the constant group `ℚ_p/ℤ_p` over `A`, tagged by a map `μ : R₀ → π₀A/I`. -/
noncomputable def constantTagging {I : Ideal A.pi0.ring} (hI : IsIdealOfDefinition I)
    (μ : R₀ →+* A.pi0.ring ⧸ I) :
    Tagged A ⟨_, isClassicalPDivisibleGroup_constantQpZp (discretePi0 P R₀) p⟩ :=
  ⟨op ⟨_, isPDivisibleGroup_constantTorsion A.pi0 p⟩, Quot.mk _
    { I := I
      isIdealOfDefinition := hI
      μ := μ
      α := Functor.isoWhiskerRight (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl :
          CommAlgCat.restrictScalars μ ⋙ constantQpZp (discretePi0 P R₀) p ≅
            CommAlgCat.restrictScalars (Ideal.Quotient.mk I) ⋙ constantQpZp A.pi0 p)
          (finiteHoms p) ≪≫
        Functor.isoWhiskerLeft _ (constantTorsionIso A.pi0 p) }⟩

/-- Example: every p-divisible group over an ordinary ring is a deformation of itself. -/
theorem nonempty_deformation (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) :
    Nonempty ((AdicEInfinityRing.PDivisibleGroupDeformation p
      (AdicEInfinityRing.ofCommRing (P := P) R₀) G₀) _⦋0⦌) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := exists_isPDivisibleGroup R₀ G₀
  let t := Tagging.tautological (P := P) R₀ (torsionPresheaf p G₀.obj)
  exact ⟨taggedPoint ⟨op ⟨F, hF⟩, Quot.mk _
    { I := t.I, isIdealOfDefinition := t.isIdealOfDefinition, μ := t.μ
      α := t.α ≪≫ Functor.isoWhiskerLeft _ e }⟩⟩

/-- Non-example: there is no deformation over `A` if there is no map from `R₀` to a quotient of
`π₀A` by an ideal of definition. -/
theorem isEmpty_deformation (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p)
    (h : ∀ I : Ideal A.pi0.ring, IsIdealOfDefinition I → IsEmpty (R₀ →+* A.pi0.ring ⧸ I)) :
    IsEmpty ((AdicEInfinityRing.PDivisibleGroupDeformation p A G₀) _⦋0⦌) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨X, -⟩ := exists_isInvertibleEdge_taggedPoint x
  obtain ⟨t, -⟩ := Quot.exists_rep X.2
  exact (h t.I t.isIdealOfDefinition).false t.μ

variable {k : Type u} [CommRing k]

/-- An ideal of definition of a discrete ring consists of nilpotent elements. -/
theorem le_nilradical {I : Ideal k} (hI : @IsIdealOfDefinition k _ ⊥ I) : I ≤ nilradical k := by
  intro x hx
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  obtain ⟨n, hn⟩ := (isAdic_iff.1 hI.2).2 {0} ((isOpen_discrete _).mem_nhds rfl)
  exact ⟨n, hn (Ideal.pow_mem_pow hx n)⟩

/-- The map from `R₀` to the reduced ring of a discrete ring `k` that a class of taggings gives. -/
noncomputable def reducedMap {V : Type*} [Category* V] {G₀ : CommAlgCat.{u} R₀ ⥤ V}
    {G : CommAlgCat.{u} (AdicEInfinityRing.ofCommRing (P := P) k).pi0.ring ⥤ V} :
    Quot (Tagging.Rel (G₀ := G₀) (G := G)) → (R₀ →+* k ⧸ nilradical k) :=
  Quot.lift (fun t => (Ideal.Quotient.factor (le_nilradical t.isIdealOfDefinition)).comp t.μ)
    fun t t' ⟨J, hJ, h, h', hμ, _⟩ => RingHom.ext fun r => by
      have e := congrArg (Ideal.Quotient.factor (le_nilradical hJ)) (hμ r)
      rw [RingHom.comp_apply, Ideal.Quotient.factor_comp_apply,
        Ideal.Quotient.factor_comp_apply] at e
      exact e.symm

/-- Example: different maps from `R₀` to a reduced ring `k` tag the constant group over `k` in
different ways. The deformations are not equivalent. -/
theorem not_isInvertibleEdge_constantTagging [IsReduced k] {I I' : Ideal k}
    {hI : @IsIdealOfDefinition k _ ⊥ I} {hI' : @IsIdealOfDefinition k _ ⊥ I'} {μ μ' : R₀ →+* k}
    (hμ : μ ≠ μ') (e : Edge
      (taggedPoint (constantTagging (A := AdicEInfinityRing.ofCommRing (P := P) k) (p := p) hI
        ((Ideal.Quotient.mk I).comp μ)))
      (taggedPoint (constantTagging (A := AdicEInfinityRing.ofCommRing (P := P) k) (p := p) hI'
        ((Ideal.Quotient.mk I').comp μ')))) : ¬ IsInvertibleEdge e := by
  intro he
  obtain ⟨i, t, t', ht, ht', J, hJ, h, h', χ, hχ, hχ', -⟩ := exists_isCompatible he
  refine hμ (RingHom.ext fun r => ?_)
  have h₁ := RingHom.congr_fun (congrArg reducedMap ht) r
  have h₂ := RingHom.congr_fun (congrArg reducedMap ht') r
  have h₃ := congrArg (Ideal.Quotient.factor (le_nilradical hJ)) ((hχ r).trans (hχ' r).symm)
  rw [Ideal.Quotient.factor_comp_apply, Ideal.Quotient.factor_comp_apply] at h₃
  have h₄ : Ideal.Quotient.mk (nilradical k) (μ r) = Ideal.Quotient.mk _ (μ' r) :=
    h₁.symm.trans (h₃.trans h₂)
  rw [Ideal.Quotient.eq, nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at h₄
  exact h₄

end Adic

end ComplementaryLemmas.DeformationSanity
