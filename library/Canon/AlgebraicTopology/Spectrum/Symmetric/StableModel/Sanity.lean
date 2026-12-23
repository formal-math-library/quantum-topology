import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModel
import Canon.Models.SymmetricSpectrumPushoutProduct

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.SymmetricSpectrum

section

variable [toSymmetricSequence.{u}.IsRightAdjoint]

/-- Characterisation: precomposition with `λₙ` is the adjoint structure map. For
`g : FₙS⁰ → Y` with adjunct vertex `y = g(η(1)) ∈ Yₙ`, the adjunct of `g ∘ λₙ` is
`t ↦ σₙ(y, t)` on `Δ[1] → S¹`.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
theorem lambdaMap_comp_adjunct (n : ℕ) {Y : SymmetricSpectrum.{u}}
    (g : (free n).obj ((ev 0).obj sphereSpectrum.{u}) ⟶ Y) :
    pushout.inl (SSet.boundary.{u} 1).ι (toUnit (SSet.boundary.{u} 1 : SSet.{u})) ≫
      ((freeAdjunction (n + 1)).homEquiv _ _ (lambdaMap n ≫ g)).right =
    lift (toUnit _ ≫ SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫
      ((freeAdjunction n).homEquiv _ _ g).right) (𝟙 _) ≫ Y.σ n := by
  have h1 : (freeAdjunction (n + 1)).homEquiv _ _ (lambdaMap n ≫ g) =
      suspensionLoop _ n (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫
        ((freeAdjunction n).unit.app ((ev 0).obj sphereSpectrum.{u})).right) ≫
        (toSymmetricSequence ⋙ SymmetricSequence.eval PointedSSet.{u} (n + 1)).map g :=
    ((freeAdjunction (n + 1)).homEquiv_naturality_right _ _).trans
      (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _))
  have h2 : (freeAdjunction n).homEquiv _ _ g = (freeAdjunction n).unit.app _ ≫
      (toSymmetricSequence ⋙ SymmetricSequence.eval PointedSSet.{u} n).map g :=
    (freeAdjunction n).homEquiv_unit _ _ _
  have hB : pushout.inl (SSet.boundary.{u} 1).ι (toUnit (SSet.boundary.{u} 1 : SSet.{u})) ≫
      (suspensionLoop _ n (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫
        ((freeAdjunction n).unit.app ((ev 0).obj sphereSpectrum.{u})).right) ≫
        (toSymmetricSequence ⋙ SymmetricSequence.eval PointedSSet.{u} (n + 1)).map g).right =
      lift (toUnit _ ≫ SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫
        ((freeAdjunction n).unit.app ((ev 0).obj sphereSpectrum.{u})).right) (𝟙 _) ≫
        ((free n).obj ((ev 0).obj sphereSpectrum.{u})).σ n ≫ Hom.app g (n + 1) :=
    (pushout.inl_desc_assoc _ _ _ _).trans (Category.assoc _ _ _)
  have e : (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫
      ((freeAdjunction n).unit.app ((ev 0).obj sphereSpectrum.{u})).right) ≫ Hom.app g n =
      SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫
        ((freeAdjunction n).homEquiv _ _ g).right :=
    (Category.assoc _ _ _).trans
      (congrArg (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫ ·)
        (congrArg Under.Hom.right h2).symm)
  exact (congrArg (fun φ => pushout.inl (SSet.boundary.{u} 1).ι
      (toUnit (SSet.boundary.{u} 1 : SSet.{u})) ≫ Under.Hom.right φ) h1).trans <|
    hB.trans <| (lift _ _ ≫= Hom.σ g n).trans <| (lift_whiskerRight_assoc _ _ _ _).trans <|
      congrArg (fun t => lift t (𝟙 _) ≫ Y.σ n)
        ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·) e))

/-- Characterisation: the representing property of `λₙ`. For `ŷ : FₙS⁰ → Y` with adjunct vertex
`y = ŷ(η(1)) ∈ Yₙ`, `λₙ ≫ ŷ` is the adjunct of `suspensionLoop Y n y`, `t ↦ σₙ(y, t)`.
Conditional on the instance that `toSymmetricSequence` is a right adjoint, which the library
does not construct: the statement has no content until it is built.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
theorem lambdaMap_comp_eq_homEquiv_symm_suspensionLoop (n : ℕ) {Y : SymmetricSpectrum.{u}}
    (g : (free n).obj ((ev 0).obj sphereSpectrum.{u}) ⟶ Y) :
    lambdaMap n ≫ g = ((freeAdjunction (n + 1)).homEquiv _ _).symm (suspensionLoop Y n
      (SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫
        ((freeAdjunction n).homEquiv _ _ g).right)) := by
  apply ((freeAdjunction (n + 1)).homEquiv _ _).injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  apply Under.UnderMorphism.ext
  apply pushout.hom_ext
  · exact (lambdaMap_comp_adjunct n g).trans (pushout.inl_desc _ _ _).symm
  · exact (Under.w ((freeAdjunction (n + 1)).homEquiv _ _ (lambdaMap n ≫ g))).trans
      (Under.w (suspensionLoop Y n _)).symm

/-- Agreement, at the edge `n = 0` (`λ₀ = λ`): followed by `F₀S⁰ → S`, the adjunct of the
identity of `S⁰`, the map `λ₀` has as adjunct on `Δ[1] → S¹` the unit `ι₁ : t ↦ [t]` of the
sphere spectrum. This is the print's adjoint of the identity `S¹ → Ev₁F₀S⁰ = S¹` read through
`F₀S⁰ → S`; not proved here: that map is an isomorphism, and `ι₁` induces `S¹ ≅ S₁`.
Conditional on the instance that `toSymmetricSequence` is a right adjoint, which the library
does not construct: the statement has no content until it is built.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
theorem lambdaMap_zero_comp_adjunct_sphereSpectrum :
    pushout.inl (SSet.boundary.{u} 1).ι (toUnit (SSet.boundary.{u} 1 : SSet.{u})) ≫
      ((freeAdjunction 1).homEquiv _ _
        (lambdaMap 0 ≫ ((freeAdjunction 0).homEquiv _ _).symm (𝟙 _))).right =
    SSet.sphereLevelι₁.{u} := by
  refine (lambdaMap_comp_adjunct 0 _).trans <| (congrArg (fun φ => lift (toUnit Δ[1] ≫
    SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.ι₀ ≫ φ) (𝟙 _) ≫ sphereSpectrum.{u}.σ 0)
      (congrArg Under.Hom.right (Equiv.apply_symm_apply _ _))).trans ?_
  ext k t
  change SSet.OpenCube.normalize (Fin.snoc (α := fun _ => _) Fin.elim0 t) =
    SSet.OpenCube.normalize fun _ => t
  exact congrArg _ (funext fun i =>
    (congrArg _ (Subsingleton.elim (α := Fin 1) i (Fin.last 0))).trans (Fin.snoc_last _ _))

omit [toSymmetricSequence.{u}.IsRightAdjoint] in
/-- Characterisation: the pushout-product `c □ 𝟙_L` with an identity is an isomorphism.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
theorem HalfSmashPushoutProduct.isIso_of_id {X Y P Q : SymmetricSpectrum.{u}} {c : X ⟶ Y}
    {L : SSet.{u}} {g : P ⟶ Q} (H : HalfSmashPushoutProduct c (𝟙 L) g) : IsIso g := by
  obtain ⟨h, hh, -⟩ := H.t_univ P H.b
  have hb (n : ℕ) : H.t.app n ≫ Hom.app h n = H.b.app n :=
    congrArg (fun K => HalfSmashHom.app K n) hh
  have hw (n : ℕ) : (Hom.app c n ▷ L) ≫ H.b.app n = H.a.app n := by
    simpa using (H.w n).symm
  refine ⟨⟨h, ?_, ?_⟩⟩
  · obtain ⟨m, -, hm⟩ := H.univ P H.a H.b H.w
    have e : H.a.comp (g ≫ h) = H.a ∧ H.b.comp (g ≫ h) = H.b := by
      constructor <;> refine HalfSmashHom.ext (funext fun n => ?_)
      · change H.a.app n ≫ Hom.app g n ≫ Hom.app h n = H.a.app n
        rw [← Category.assoc, H.fac_a, Category.assoc, hb, hw]
      · change H.b.app n ≫ Hom.app g n ≫ Hom.app h n = H.b.app n
        rw [← Category.assoc, H.fac_b, whiskerLeft_id, Category.id_comp, hb]
    have e' : H.a.comp (𝟙 P) = H.a ∧ H.b.comp (𝟙 P) = H.b :=
      ⟨HalfSmashHom.ext (funext fun _ => Category.comp_id _),
        HalfSmashHom.ext (funext fun _ => Category.comp_id _)⟩
    exact (hm _ e).trans (hm _ e').symm
  · obtain ⟨k, -, hk⟩ := H.t_univ Q H.t
    have f : H.t.comp (h ≫ g) = H.t := HalfSmashHom.ext (funext fun n => by
      change H.t.app n ≫ Hom.app h n ≫ Hom.app g n = H.t.app n
      rw [← Category.assoc, hb, H.fac_b, whiskerLeft_id, Category.id_comp])
    have f' : H.t.comp (𝟙 Q) = H.t := HalfSmashHom.ext (funext fun _ => Category.comp_id _)
    exact (hk _ f).trans (hk _ f').symm

/-- Agreement: every `Fₘ` of a horn inclusion (`FIΛ`) lies in `J`.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
theorem freeProlongation_le_generatingAcyclicCofibrations :
    freeProlongation PointedSSet.hornInclusions ≤ generatingAcyclicCofibrations.{u} :=
  le_sup_left

/-- Characterisation: every pushout-product `cₙ □ (∂Δ[r] → Δ[r])` lies in `J`.
Catalogue: ht-con-the-maps-n-their-mapping-cylinder-factorizations-cn-and-the. -/
theorem mem_generatingAcyclicCofibrations_of_pushoutProduct (n r : ℕ)
    (M : MappingCylinder (lambdaMap.{u} n)) {P Q : SymmetricSpectrum.{u}} (g : P ⟶ Q)
    (H : HalfSmashPushoutProduct M.incl ∂Δ[r].ι g) : generatingAcyclicCofibrations g :=
  Or.inr ⟨n, r, M, ⟨H⟩⟩

/-- Characterisation: the generators `S ⊗ f`, `f` a monomorphism of symmetric sequences, are
`S`-cofibrations.
Catalogue: ht-def-s-cofibration-s-cofibrant-spectrum-and-s-fibration. -/
theorem freeSModule_map_mem_sCofibrations {A B : SymmetricSequence PointedSSet.{u}}
    (f : A ⟶ B) (hf : ∀ a, Mono (f.app a).right) : sCofibrations (freeSModule.map f) :=
  (sequenceMonomorphisms.map freeSModule).le_llp_rlp _ (MorphismProperty.map_mem_map _ _ _ hf)

/-- Degenerate case: the trivial spectrum `∗` is `S`-cofibrant (`∗ → ∗` is the identity).
Catalogue: ht-def-s-cofibration-s-cofibrant-spectrum-and-s-fibration. -/
theorem isSCofibrant_trivial : IsSCofibrant trivial.{u} := by
  have e : fromTrivial trivial.{u} = 𝟙 _ := rfl
  rw [IsSCofibrant, e]
  exact MorphismProperty.llp_of_isIso _ _

/-- Characterisation: a map with the right lifting property with respect to all
`S`-cofibrations is an `S`-fibration.
Catalogue: ht-def-s-cofibration-s-cofibrant-spectrum-and-s-fibration. -/
theorem rlp_sCofibrations_le_sFibrations : sCofibrations.{u}.rlp ≤ sFibrations.{u} :=
  MorphismProperty.antitone_rlp inf_le_left

omit [toSymmetricSequence.{u}.IsRightAdjoint] in
/-- Agreement: the levelwise monomorphisms `M` of symmetric sequences of pointed simplicial sets
are Mathlib's `MorphismProperty.monomorphisms` of the category of symmetric sequences.
Catalogue: ht-def-s-cofibration-s-cofibrant-spectrum-and-s-fibration. -/
theorem sequenceMonomorphisms_eq_monomorphisms :
    sequenceMonomorphisms.{u} = MorphismProperty.monomorphisms _ := by
  ext X Y f
  simp only [sequenceMonomorphisms, MorphismProperty.monomorphisms.iff,
    NatTrans.mono_iff_mono_app, Under.mono_iff_mono_right]

end

/-- Characterisation: `γA` lies in `SHC^♭` iff `A` is flat.
Catalogue: ht-con-full-subcategory-of-flat-objects-in-the-stable-homotopy-cate. -/
theorem flatObjects_Q_obj_iff (A : SymmetricSpectrum.{u}) :
    flatObjects ((MorphismProperty.Q _).obj A) ↔ IsFlat A :=
  ⟨fun ⟨_, hB, e⟩ => (CategoryTheory.Localization.Construction.objEquiv _).injective e ▸ hB,
    fun h => ⟨A, h, rfl⟩⟩

/-- Agreement: an object `Y` of `SHC` lies in `SHC^♭` iff its underlying spectrum is flat.
Catalogue: ht-con-full-subcategory-of-flat-objects-in-the-stable-homotopy-cate. -/
theorem flatObjects_iff (Y : StableHomotopyCategory.{u}) :
    flatObjects Y ↔ IsFlat ((CategoryTheory.Localization.Construction.objEquiv _).symm Y) :=
  ⟨fun ⟨_, hB, e⟩ => by subst e; exact hB,
    fun h => ⟨_, h, (CategoryTheory.Localization.Construction.objEquiv _).apply_symm_apply Y⟩⟩

/-- Degenerate case: the trivial spectrum `∗` is flat, so it is an object of `Sp^♭`. `∗ ∧ X`
has a single endomorphism (every bimorphism out of `(∗, X)` is constant at the basepoint), so it
is a retract of `∗` and every level of `∗ ∧ f` has a subterminal source.
Catalogue: ht-con-symmetric-monoidal-subcategory-of-flat-symmetric-spectra-and. -/
theorem isFlat_trivial : IsFlat trivial.{u} := by
  intro X Y f _ _ _ n
  set S := smash trivial.{u} X
  have hb (b : trivial.{u}.Bimorphism X S) (p q k : ℕ) (hk : p + q = k) :
      b.b p q k hk = toUnit _ ≫ S.base k := by
    have h := b.base_left p q k hk
    rw [show trivial.{u}.base p ▷ X.X q = 𝟙 _ from id_whiskerRight _ _] at h
    exact (Category.id_comp _).symm.trans h
  have hsub : Subsingleton (S ⟶ S) := ⟨fun g g' => by
    apply (bimorphisms trivial.{u} X).corepresentableBy.homEquiv.injective
    generalize (bimorphisms trivial.{u} X).corepresentableBy.homEquiv g = b
    generalize (bimorphisms trivial.{u} X).corepresentableBy.homEquiv g' = b'
    have e : b.b = b'.b := funext fun p => funext fun q => funext fun k => funext fun hk =>
      (hb b p q k hk).trans (hb b' p q k hk).symm
    cases b; cases b'; cases e; rfl⟩
  let t : S ⟶ trivial.{u} :=
    { app _ := toUnit _, base _ := toUnit_unique _ _, act _ _ := toUnit_unique _ _,
      σ _ := toUnit_unique _ _ }
  have e : Hom.app t n ≫ Hom.app (fromTrivial S) n = 𝟙 _ :=
    congrArg (fun g : S ⟶ S => Hom.app g n) (Subsingleton.elim (t ≫ fromTrivial S) (𝟙 S))
  refine ⟨fun {W} a b _ => ?_⟩
  have hu : a ≫ Hom.app t n = b ≫ Hom.app t n := toUnit_unique _ _
  calc a = (a ≫ Hom.app t n) ≫ Hom.app (fromTrivial S) n := by
        rw [Category.assoc, e, Category.comp_id]
    _ = (b ≫ Hom.app t n) ≫ Hom.app (fromTrivial S) n := by rw [hu]
    _ = b := by rw [Category.assoc, e, Category.comp_id]

/-- Degenerate case: the image `γ∗` of the trivial spectrum lies in `SHC^♭`.
Catalogue: ht-con-full-subcategory-of-flat-objects-in-the-stable-homotopy-cate. -/
theorem flatObjects_Q_obj_trivial : flatObjects ((MorphismProperty.Q _).obj trivial.{u}) :=
  (flatObjects_Q_obj_iff _).2 isFlat_trivial

/-- Characterisation: `γ^♭` inverts the stable equivalences between flat spectra.
Catalogue: ht-con-symmetric-monoidal-subcategory-of-flat-symmetric-spectra-and. -/
theorem flatLocalization_map_isIso {A B : FlatSymmetricSpectrum.{u}} (f : A ⟶ B)
    (hf : IsStableEquivalence f.hom) : IsIso (flatLocalization.map f) := by
  have : IsIso (flatObjects.ι.map (flatLocalization.map f)) :=
    MorphismProperty.Q_inverts _ _ hf
  exact isIso_of_reflects_iso _ flatObjects.ι

/-- Agreement: `γ^♭` followed by `SHC^♭ ⊆ SHC` is `Sp^♭ ⊆ Sp` followed by `γ`.
Catalogue: ht-con-symmetric-monoidal-subcategory-of-flat-symmetric-spectra-and. -/
theorem flatLocalization_comp_ι :
    flatLocalization.{u} ⋙ flatObjects.ι = IsFlat.ι ⋙ MorphismProperty.Q _ :=
  rfl

end SSet.SymmetricSpectrum

namespace SSet.SymmetricSpectrum

section HalfSmashPushoutProductModel

open CategoryTheory
open Canon.Models.SymmetricSpectrumPushoutProduct (pushoutProductMap pushoutProductA
  pushoutProductB pushoutProduct_w pushoutProduct_univ pushoutProduct_fac_a pushoutProduct_fac_b
  halfSmashι halfSmash_univ sphereCylinderIncl sphereCylinder_pushoutProductMap_injective
  sphereCylinder_pushoutProductMap_not_isIso)

/-- The pushout-product `c □ i` of a map `c : X → Y` of symmetric spectra with a monomorphism
`i : K → L` of simplicial sets: `Q = Y ∧ L₊`, whose `k`-simplices in level `n` are the basepoint
and the pairs `(y, l)` with `y ≠ ∗`; `P = Y ∧ K₊ ∪_{X ∧ K₊} X ∧ L₊`, whose simplices are those of
`Y ∧ K₊` and the pairs `(x, l)` with `x ≠ ∗`, `l ∉ i(K)`; `g` is `[y, κ] ↦ [y, i κ]`,
`(x, l) ↦ [c x, l]`. Both universal properties hold. See more: Hovey–Shipley–Smith, Symmetric
spectra, Definition 1.3.3, read at `g = i₊` (printed and pdf p. 9), which defines the
pushout-product of maps; here it is built concretely for a monomorphism `i`. -/
noncomputable def HalfSmashPushoutProduct.ofMono {X Y : SymmetricSpectrum} (c : X ⟶ Y)
    {K L : SSet} (i : K ⟶ L) [Mono i] : HalfSmashPushoutProduct c i (pushoutProductMap c i) where
  t := halfSmashι Y L
  t_univ := halfSmash_univ Y L
  a := pushoutProductA c i
  b := pushoutProductB c i
  w := pushoutProduct_w c i
  univ := pushoutProduct_univ c i
  fac_a := pushoutProduct_fac_a c i
  fac_b := pushoutProduct_fac_b c i

/-- The degenerate term: the pushout-product `(S ∧ i₁) □ 𝟙_{Δ[1]}` of the cylinder inclusion
of the sphere spectrum with an identity, which is an isomorphism (`isIso_of_id`). -/
noncomputable def sphereCylinderIdPushoutProduct :
    HalfSmashPushoutProduct sphereCylinderIncl (𝟙 Δ[1])
      (pushoutProductMap sphereCylinderIncl (𝟙 Δ[1])) :=
  HalfSmashPushoutProduct.ofMono _ _

/-- The pushout-product `(S ∧ i₁) □ (∂Δ[1] → Δ[1])` of the cylinder inclusion
`S → S ∧ Δ[1]₊`, `x ↦ [x, 1]`, of the simplicial sphere spectrum at the end `1` of `Δ[1]` with the
boundary inclusion of `Δ[1]`; not a member of `Kₙ` or of `J`: it has the shape of `cₙ □ j`,
`j = ∂Δ[1] → Δ[1]`, with `S → S ∧ Δ[1]₊` in place of `cₙ : Fₙ₊₁S¹ → Cλₙ` (the cylinder is on
`id_S`, not on `λₙ`). It is the map `i □ j` of HSS p. 23 read at `f = id_S`, `Mf = S ∧ Δ[1]₊`:
`sphereIdMappingCylinder` is a mapping cylinder of `id_S` on `S ∧ Δ[1]₊` whose inclusion is
`S → S ∧ Δ[1]₊` (`sphereIdMappingCylinder_incl`). Its target is `(S ∧ Δ[1]₊) ∧ Δ[1]₊`; its
identification with `S ∧ (Δ[1] × Δ[1])₊` and the image `S ∧ (Δ[1] × ∂Δ[1] ∪ {1} × Δ[1])₊` are
not proved here. It is proved to be injective in every level and to miss
`[[1, edge], edge]` in level 0.
See more: Hovey–Shipley–Smith, Symmetric spectra, proof of Lemma 3.1.6 (printed and pdf p. 23),
where the map `i □ j` appears; compare Definition 3.4.9 (printed and pdf p. 36), whose maps
`cₙ □ j` have the same shape. -/
noncomputable def sphereCylinderPushoutProduct :
    HalfSmashPushoutProduct sphereCylinderIncl (∂Δ[1]).ι
      (pushoutProductMap sphereCylinderIncl (∂Δ[1]).ι) :=
  HalfSmashPushoutProduct.ofMono _ _

/-- HSS Corollary 1.3.6, monomorphism half (its first assertion), at the term's map (the
level-equivalence half is not proved): the pushout-product of the monomorphism
`S → S ∧ Δ[1]₊` with the monomorphism `∂Δ[1] → Δ[1]` is a monomorphism in every level.
See more: Hovey–Shipley–Smith, Symmetric spectra, Corollary 1.3.6 (printed and pdf p. 10), whose
first assertion is the monomorphism statement specialised here; the corollary is applied in the
proof on printed and pdf p. 23. -/
theorem sphereCylinderPushoutProduct_mono (n : ℕ) :
    Mono (Hom.app (pushoutProductMap sphereCylinderIncl (∂Δ[1]).ι) n) :=
  (NatTrans.mono_iff_mono_app _).2 fun k =>
    (mono_iff_injective _).2 (sphereCylinder_pushoutProductMap_injective n k)

/-- Separation from the degenerate term: unlike a pushout-product with an identity, which is
always an isomorphism (`HalfSmashPushoutProduct.isIso_of_id`), the map of
`sphereCylinderPushoutProduct` is not one: in level 0 it misses the 1-simplex `[[1, edge], edge]`
of `(S ∧ Δ[1]₊) ∧ Δ[1]₊`. `∗ → S = (∗ → S) □ (∅ → Δ[0])` is also mono and not iso; the three
leg theorems screen it. -/
theorem sphereCylinderPushoutProduct_not_isIso :
    ¬ IsIso (pushoutProductMap sphereCylinderIncl (∂Δ[1]).ι) :=
  sphereCylinder_pushoutProductMap_not_isIso

section Legs

open Canon.Models.SymmetricSpectrumPushoutProduct (pt hs_pt mk_i mk_inr halfSmashι_of_ne
  ne_pt_of_injective sphereCylinderIncl_injective sphereCylinderIncl_ne_cylinderEdge cylinderEdge
  cylinderEdge_ne_pt sphereOne sphereOne_ne_pt edge)

/-- The degenerate `1`-simplex of `∂Δ[1]` at the vertex `0`. -/
def boundaryZero : (∂Δ[1] : SSet.{0}).obj (Opposite.op ⦋1⦌) :=
  ⟨SSet.stdSimplex.const 1 0 _, (SSet.mem_boundary_iff_notMem_range _).2
    ⟨1, fun ⟨j, hj⟩ => absurd
      ((show SSet.stdSimplex.const.{0} 1 0 (Opposite.op ⦋1⦌) j = 0 from rfl).symm.trans hj)
      (by decide)⟩⟩

/-- Leg theorem: in level `0`, the `1`-simplex `b [[1, 1], κ₀]` (`[1, 1] = c 1`) of the source of
`sphereCylinderPushoutProduct`, `κ₀` the degenerate edge of `∂Δ[1]` at `0`, is also
`a (1, ι κ₀)`, and it is not the basepoint: both legs hit it. -/
theorem sphereCylinderPushoutProduct_a_eq_b :
    (sphereCylinderPushoutProduct.a.app 0).app (Opposite.op ⦋1⦌)
        (sphereOne, (∂Δ[1]).ι.app _ boundaryZero) =
      (sphereCylinderPushoutProduct.b.app 0).app (Opposite.op ⦋1⦌)
        ((Hom.app sphereCylinderIncl 0).app _ sphereOne, boundaryZero) ∧
    (sphereCylinderPushoutProduct.b.app 0).app (Opposite.op ⦋1⦌)
        ((Hom.app sphereCylinderIncl 0).app _ sphereOne, boundaryZero) ≠
      pt _ 0 (Opposite.op ⦋1⦌) := by
  refine ⟨mk_i _ _ sphereOne boundaryZero, ?_⟩
  have hy := ne_pt_of_injective _ (sphereCylinderIncl_injective 0 _) sphereOne_ne_pt
  have e : (sphereCylinderPushoutProduct.b.app 0).app (Opposite.op ⦋1⦌)
      ((Hom.app sphereCylinderIncl 0).app _ sphereOne, boundaryZero) =
      Sum.inl (Sum.inr ⟨((Hom.app sphereCylinderIncl 0).app _ sphereOne, boundaryZero), hy,
        fun ⟨e, _⟩ => PEmpty.elim e⟩) :=
    congrArg Sum.inl (halfSmashι_of_ne 0 _ _ _ hy)
  rw [e]
  intro h
  cases h

/-- Leg theorem: in level `0`, the `1`-simplex `b [[1, edge], κ₀]` of the source of
`sphereCylinderPushoutProduct` is hit by no `a (x, l)`. -/
theorem sphereCylinderPushoutProduct_a_ne
    (x : (sphereSpectrum.{0}.X 0).obj (Opposite.op ⦋1⦌))
    (l : (Δ[1] : SSet.{0}).obj (Opposite.op ⦋1⦌)) :
    (sphereCylinderPushoutProduct.a.app 0).app (Opposite.op ⦋1⦌) (x, l) ≠
      (sphereCylinderPushoutProduct.b.app 0).app (Opposite.op ⦋1⦌)
        (cylinderEdge, boundaryZero) := by
  have eb : (sphereCylinderPushoutProduct.b.app 0).app (Opposite.op ⦋1⦌)
      (cylinderEdge, boundaryZero) =
      Sum.inl (Sum.inr ⟨(cylinderEdge, boundaryZero), cylinderEdge_ne_pt,
        fun ⟨e, _⟩ => PEmpty.elim e⟩) :=
    congrArg Sum.inl (halfSmashι_of_ne 0 _ _ _ cylinderEdge_ne_pt)
  rw [eb]
  by_cases hx : x = pt _ 0 (Opposite.op ⦋1⦌)
  · rw [hx, hs_pt]
    intro h
    cases h
  by_cases hl : ∃ κ, (∂Δ[1]).ι.app (Opposite.op ⦋1⦌) κ = l
  · obtain ⟨κ, rfl⟩ := hl
    have hy := ne_pt_of_injective _ (sphereCylinderIncl_injective 0 _) hx
    have ea : (sphereCylinderPushoutProduct.a.app 0).app (Opposite.op ⦋1⦌)
        (x, (∂Δ[1]).ι.app _ κ) =
        Sum.inl (Sum.inr ⟨((Hom.app sphereCylinderIncl 0).app _ x, κ), hy,
          fun ⟨e, _⟩ => PEmpty.elim e⟩) :=
      (mk_i _ _ x κ).trans (congrArg Sum.inl (halfSmashι_of_ne 0 _ _ _ hy))
    rw [ea]
    intro h
    exact sphereCylinderIncl_ne_cylinderEdge x
      (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj (Sum.inl.inj h)))).1
  · have ea : (sphereCylinderPushoutProduct.a.app 0).app (Opposite.op ⦋1⦌) (x, l) =
        Sum.inr ⟨(x, l), hx, hl⟩ :=
      mk_inr _ _ ⟨(x, l), hx, hl⟩
    rw [ea]
    intro h
    cases h

/-- Leg theorem: in level `0`, the `1`-simplex `a (1, edge)` of the source of
`sphereCylinderPushoutProduct` is hit by no `b (y, κ)`. -/
theorem sphereCylinderPushoutProduct_b_ne
    (y : ((Canon.Models.SymmetricSpectrumPushoutProduct.halfSmash sphereSpectrum.{0}
      Δ[1]).X 0).obj (Opposite.op ⦋1⦌))
    (κ : (∂Δ[1] : SSet.{0}).obj (Opposite.op ⦋1⦌)) :
    (sphereCylinderPushoutProduct.b.app 0).app (Opposite.op ⦋1⦌) (y, κ) ≠
      (sphereCylinderPushoutProduct.a.app 0).app (Opposite.op ⦋1⦌) (sphereOne, edge) := by
  have ea : (sphereCylinderPushoutProduct.a.app 0).app (Opposite.op ⦋1⦌) (sphereOne, edge) =
      Sum.inr ⟨(sphereOne, edge), sphereOne_ne_pt,
        Canon.Models.SymmetricSpectrumPushoutProduct.edge_not_mem_boundary⟩ :=
    mk_inr _ _ ⟨(sphereOne, edge), sphereOne_ne_pt,
      Canon.Models.SymmetricSpectrumPushoutProduct.edge_not_mem_boundary⟩
  rw [ea]
  intro h
  cases h

end Legs

section Cylinder

open Canon.Models.SymmetricSpectrumPushoutProduct (halfSmash halfSmashDesc halfSmashι_desc
  halfSmash_hom_ext atVertex)

/-- The vertex `0` of `Δ[1]`. -/
noncomputable def vertexZero : 𝟙_ SSet.{0} ⟶ Δ[1] :=
  SSet.const (X := 𝟙_ SSet.{0}) (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- The mapping cylinder of the identity of the sphere spectrum: the spectrum `S ∧ Δ[1]₊`, with
`S` included at the end `0` and the quotient map `S × Δ[1] → S ∧ Δ[1]₊` as cylinder map.
Not an example: at `f = id_S` the pushout clause collapses (`inr` is `cyl` at `0`). -/
noncomputable def sphereIdMappingCylinder : MappingCylinder (𝟙 sphereSpectrum.{0}) where
  spectrum := halfSmash sphereSpectrum.{0} Δ[1]
  inr := atVertex (halfSmashι _ _) vertexZero
  cyl := halfSmashι _ _
  w _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  isPushout _ _ s h := ⟨halfSmashDesc s,
    ⟨Hom.ext (funext fun n => NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun x =>
        (types_congr_hom (NatTrans.congr_app (congrArg (fun H : HalfSmashHom _ _ _ => H.app n)
          (halfSmashι_desc s)) k) (x, _)).trans
          (types_congr_hom (NatTrans.congr_app (h n) k) x))),
      halfSmashι_desc s⟩,
    fun _ hm => halfSmash_hom_ext (hm.2.trans (halfSmashι_desc s).symm)⟩

/-- The inclusion at the end `1` of the mapping cylinder of `id_S` is the cylinder inclusion
`S → S ∧ Δ[1]₊` of `sphereCylinderPushoutProduct`. -/
theorem sphereIdMappingCylinder_incl : sphereIdMappingCylinder.incl = sphereCylinderIncl :=
  Hom.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl))

end Cylinder

/-- Non-example: the map of `sphereCylinderPushoutProduct` is not the pushout-product of the
cylinder inclusion `S → S ∧ Δ[1]₊` with the identity of `Δ[1]`, since such a pushout-product is
always an isomorphism (`HalfSmashPushoutProduct.isIso_of_id`). -/
theorem sphereCylinderPushoutProduct_not_id :
    ¬ Nonempty (HalfSmashPushoutProduct sphereCylinderIncl (𝟙 Δ[1])
      (pushoutProductMap sphereCylinderIncl (∂Δ[1]).ι)) :=
  fun ⟨H⟩ => sphereCylinderPushoutProduct_not_isIso (HalfSmashPushoutProduct.isIso_of_id H)

section

variable [toSymmetricSequence.{u}.IsRightAdjoint]

/-- Every pushout-product `M.incl □ (∂Δ[r] → Δ[r])` of a mapping cylinder `M` of `λₙ`, as built
by `HalfSmashPushoutProduct.ofMono`, lies in `J`. Conditional: it holds under the instance that
`toSymmetricSequence` is a right adjoint and for a given mapping cylinder `M` of `λₙ`, neither of
which is constructed here; it is not an inhabitant. -/
theorem pushoutProductMap_mem_generatingAcyclicCofibrations (n r : ℕ)
    (M : MappingCylinder (lambdaMap.{u} n)) :
    generatingAcyclicCofibrations (pushoutProductMap M.incl ∂Δ[r].ι) :=
  mem_generatingAcyclicCofibrations_of_pushoutProduct n r M _ (.ofMono _ _)

end

end HalfSmashPushoutProductModel

end SSet.SymmetricSpectrum

