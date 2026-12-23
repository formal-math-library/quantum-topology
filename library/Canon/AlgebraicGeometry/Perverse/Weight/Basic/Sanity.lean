import Canon.AlgebraicGeometry.Perverse.Weight.Basic
import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.ScalarAutomorphism
import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Sections
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace WeightBasicSanity

universe u

open CategoryTheory Limits Opposite Polynomial AlgebraicGeometry AlgebraicGeometry.Scheme

/-- `|ι(2)| = 2` for every field isomorphism `ι : E ≃ ℂ` (not `|ι(2)|² = 4`). -/
theorem place_two {E : Type*} [Field E] (ι : E ≃+* ℂ) :
    NumberField.place (ι : E →+* ℂ) 2 = 2 := by
  simp [NumberField.place_apply, map_ofNat]

/-- A root of unity has `|ι(ζ)| = 1`. -/
theorem place_eq_one_of_pow_eq_one {E : Type*} [Field E] (ι : E ≃+* ℂ) {ζ : E} {m : ℕ}
    (hm : m ≠ 0) (h : ζ ^ m = 1) : NumberField.place (ι : E →+* ℂ) ζ = 1 := by
  rw [NumberField.place_apply]
  have : ‖(ι : E →+* ℂ) ζ‖ ^ m = 1 := by rw [← norm_pow, ← map_pow, h, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 this

/-- `2` is pure of weight `2` relative to `q = 2` (its only conjugate has `|2| = 2^{2/2}`). -/
theorem isWeilNumber_two (K : Type*) [Field K] [CharZero K] : IsWeilNumber 2 2 (2 : K) := by
  have h2 : (2 : K) = algebraMap ℚ K 2 := (map_ofNat (algebraMap ℚ K) 2).symm
  rw [h2]
  refine ⟨isAlgebraic_algebraMap 2, fun z hz => ?_⟩
  rw [minpoly.eq_X_sub_C K (2 : ℚ)] at hz
  have hz2 : z = 2 := by simpa [sub_eq_zero] using hz
  subst hz2
  rw [Complex.norm_two]
  norm_num

/-- A root of unity is pure of weight `0` relative to any `q`. -/
theorem isWeilNumber_zero_of_pow_eq_one {K : Type*} [Field K] [CharZero K] (q : ℕ) {ζ : K}
    {m : ℕ} (hm : 0 < m) (h : ζ ^ m = 1) : IsWeilNumber q 0 ζ := by
  have hp : aeval ζ (X ^ m - C (1 : ℚ)) = 0 := by simp [h]
  refine ⟨⟨_, X_pow_sub_C_ne_zero hm 1, hp⟩, fun z hz => ?_⟩
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ ζ hp
  have hz' : z ^ m = 1 := by simpa [hz, sub_eq_zero] using congrArg (aeval z) hr
  have : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz', norm_one]
  rw [(pow_eq_one_iff_of_nonneg (norm_nonneg z) hm.ne').1 this]
  simp

/-- `0` is pure of no weight relative to `q ≥ 1`. -/
theorem not_isWeilNumber_zero {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 0 < q)
    (n : ℤ) : ¬ IsWeilNumber q n (0 : K) := by
  rintro ⟨-, h⟩
  have h0 := h 0 (by simp [minpoly.zero])
  rw [norm_zero] at h0
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.2 hq) _).ne' h0.symm

/-- For `α ≠ 0` the two entries of the weight pair sum to `v(q^n)` (`= n` when `v(q) = 1`). -/
theorem weightPair_fst_add_snd {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ)) (q : ℕ)
    (n : ℤ) {α : K} (hα : α ≠ 0) :
    (v.weightPair q n α).1 + (v.weightPair q n α).2 = v ((q : K) ^ n) := by
  simp only [AddValuation.weightPair]
  rw [← AddValuation.map_mul]
  congr 1
  field_simp

/-- The weight pair of `1` (weight `0`) is `(0, 0)`. -/
theorem weightPair_one {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ)) (q : ℕ) :
    v.weightPair q 0 1 = (0, 0) := by
  simp [AddValuation.weightPair]

/-- Degenerate case: the weight pair of `0` is `(⊤, ⊤)`. -/
theorem weightPair_zero {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ)) (q : ℕ) (n : ℤ) :
    v.weightPair q n 0 = (⊤, ⊤) := by
  simp [AddValuation.weightPair]

/-- The `3`-adic valuation of `ℚ₃` with values in `ℚ ∪ {⊤}`, normalised by `v(3) = 1` (the
`p`-adic valuation, `p = char F_3`, of Deligne's (3.3.7)). -/
noncomputable def threeAdicValuation : AddValuation ℚ_[3] (WithTop ℚ) :=
  Padic.addValuation.map (AddMonoidHom.withTopMap (Int.castAddHom ℚ)) rfl
    (WithTop.monotone_map_iff.2 Int.cast_mono)

/-- The normalisation `v(q) = 1` holds for the `3`-adic valuation at `q = 3`. -/
theorem threeAdicValuation_three : threeAdicValuation 3 = 1 := by
  have h3 : (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) := by norm_num
  show AddMonoidHom.withTopMap (Int.castAddHom ℚ) (Padic.addValuation (3 : ℚ_[3])) = 1
  rw [h3, Padic.addValuation.apply (by norm_num), Padic.valuation_p]
  rfl

/-- `3` is pure of weight `2` relative to `q = 3`; at the `3`-adic valuation with
`v(3) = 1` its weight pair is `(1, 1)` (not `(1, 0)` as for `q/α`, not `(⊤, ⊤)`). -/
theorem weightPair_threeAdic_three :
    threeAdicValuation.weightPair 3 2 (3 : ℚ_[3]) = (1, 1) := by
  have h : ((3 : ℕ) : ℚ_[3]) ^ (2 : ℤ) / 3 = 3 := by norm_num
  simp only [AddValuation.weightPair, h, threeAdicValuation_three]

/-- The scalar Frobenius `2 • id` is pure of weight `2` relative to `q = 2`: `V₂ = V`. -/
theorem frobeniusWeightSpace_two_smul (K V : Type*) [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] :
    Module.End.frobeniusWeightSpace ((2 : K) • LinearMap.id : Module.End K V) 2 2 = ⊤ := by
  rw [eq_top_iff]
  refine le_iSup₂_of_le (X - C 2) ⟨monic_X_sub_C 2, irreducible_X_sub_C 2, ?_⟩
    (le_iSup_of_le 1 ?_)
  · intro a ha
    rw [aroots_X_sub_C, Multiset.mem_singleton] at ha
    subst ha
    rw [map_ofNat]
    exact isWeilNumber_two _
  · intro v _
    simp only [pow_one, LinearMap.mem_ker, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_self]

/-- The zero endomorphism has no weights (`0` is pure of no weight): every `Vₙ` is `0`. -/
theorem frobeniusWeightSpace_zero (K V : Type*) [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] {q : ℕ} (hq : 0 < q) (n : ℤ) :
    Module.End.frobeniusWeightSpace (0 : Module.End K V) q n = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun p hp => iSup_le fun k => ?_)
  obtain ⟨hmon, -, hpure⟩ := hp
  have h0 : p.coeff 0 ≠ 0 := by
    intro h0
    refine not_isWeilNumber_zero (K := AlgebraicClosure K) hq n (hpure 0 ?_)
    rw [mem_aroots']
    exact ⟨(hmon.map _).ne_zero, by rw [aeval_def, eval₂_at_zero, h0, map_zero]⟩
  intro v hv
  rw [LinearMap.mem_ker, aeval_def, eval₂_at_zero, ← map_pow, Module.algebraMap_end_apply] at hv
  exact (Submodule.mem_bot K).2 ((smul_eq_zero.1 hv).resolve_left (pow_ne_zero _ h0))

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

set_option backward.isDefEq.respectTransparency.types false in
/-- Base change along `𝟙 X` is isomorphic to the identity of `X_ét`. -/
noncomputable def pullbackIdIso (X : Scheme.{u}) :
    (MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) ⊤
      (𝟙 X) : X.Etale ⥤ X.Etale) ≅ 𝟭 _ :=
  (MorphismProperty.Over.mapPullbackAdj (P := @AlgebraicGeometry.Etale) (Q := ⊤) (𝟙 X)
    (MorphismProperty.id_mem _ X) trivial).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft
      (MorphismProperty.Over.mapId (P := @AlgebraicGeometry.Etale) ⊤ X).symm)

section Adic

open ComplementaryLemmas ComplementaryLemmas.AdicSheaves

/-- The functor up to isogeny on maps before isogeny. -/
theorem mapIsogenies_map {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {ℓ : ℕ} {A B : C} (f : A ⟶ B) :
    (mapIsogenies F ℓ).map ((MorphismProperty.isogenies C ℓ).Q.map f) =
      (MorphismProperty.isogenies D ℓ).Q.map (F.map f) := by
  have h := Functor.congr_hom (Localization.Construction.fac (W := MorphismProperty.isogenies C ℓ)
    (F ⋙ (MorphismProperty.isogenies D ℓ).Q) fun _ _ _ ⟨g, k, h₁, h₂⟩ =>
      Localization.inverts (MorphismProperty.Q _) (MorphismProperty.isogenies _ ℓ) _
        ⟨F.map g, k, by rw [← F.map_comp, h₁, F.map_nsmul, F.map_id],
          by rw [← F.map_comp, h₂, F.map_nsmul, F.map_id]⟩) f
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- An additive functor isomorphic to the identity is so up to isogeny. -/
noncomputable def mapIsogeniesIdIso {C : Type*} [Category* C] [Preadditive C] (F : C ⥤ C)
    [F.Additive] (e : F ≅ 𝟭 C) (ℓ : ℕ) : mapIsogenies F ℓ ≅ 𝟭 _ :=
  have : Localization.Lifting (MorphismProperty.isogenies C ℓ).Q (MorphismProperty.isogenies C ℓ)
      (F ⋙ (MorphismProperty.isogenies C ℓ).Q) (mapIsogenies F ℓ) :=
    ⟨eqToIso (Localization.Construction.fac _ _)⟩
  Localization.liftNatIso (MorphismProperty.isogenies C ℓ).Q (MorphismProperty.isogenies C ℓ)
    (F ⋙ (MorphismProperty.isogenies C ℓ).Q) (MorphismProperty.isogenies C ℓ).Q _ _
    (Functor.isoWhiskerRight e _ ≪≫ Functor.leftUnitor _)

/-- The direct image of presheaves along the identity is the identity. -/
noncomputable def directImageIdIso (X : Scheme.{u}) (A : Type*) [Category* A] :
    (𝟙 X : X ⟶ X).etaleDirectImage A ≅ 𝟭 _ :=
  let e : (𝟙 X : X ⟶ X).etaleBaseChange ≅ 𝟭 X.Etale := pullbackIdIso X
  (Functor.whiskeringLeft _ _ A).mapIso (NatIso.op e).symm

/-- The direct image of projective systems along the identity is the identity. -/
noncomputable def systemDirectImageIdIso (X : Scheme.{u}) (R : Type u) [CommRing R] (ℓ : ℕ) :
    systemDirectImage (𝟙 X) R ℓ ≅ 𝟭 (EtaleSystem X R ℓ) :=
  have : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
    ((𝟙 X : X ⟶ X).etaleDirectImage (ModuleCat.{u} R))).Additive := ⟨rfl⟩
  mapIsogeniesIdIso _ ((Functor.whiskeringRight _ _ _).mapIso (directImageIdIso X _)) ℓ

/-- For `φ = 𝟙` an automorphism of an `ℓ`-adic sheaf is a Frobenius structure. -/
noncomputable def weilSheafOfAut {I : Ideal R} {ℓ : ℕ} (F : EConstructibleSheaf X I ℓ)
    (a : F ≅ F) : StrictWeilSheaf (𝟙 X) I ℓ where
  sheaf := F
  frob := (toEtaleSystem I ℓ).mapIso a ≪≫ ((systemDirectImageIdIso X R ℓ).app _).symm

/-- Test (point case, `φ = 𝟙`): every `ℓ`-adic sheaf with an automorphism is a Weil sheaf. -/
theorem exists_weilSheaf_of_automorphism {I : Ideal R} {ℓ : ℕ} (F : EConstructibleSheaf X I ℓ)
    (a : F ≅ F) : ∃ W : StrictWeilSheaf (𝟙 X) I ℓ, W.sheaf = F :=
  ⟨weilSheafOfAut F a, rfl⟩

/-- What a square says for a functor `P` isomorphic to the identity. -/
theorem map_comp_eq_of_comm {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D) {P : D ⥤ D}
    (e : P ≅ 𝟭 D) {F G : C} {a : F ⟶ F} {b : G ⟶ G} {f : F ⟶ G}
    (h : (T.map a ≫ e.inv.app (T.obj F)) ≫ P.map (T.map f) =
      T.map f ≫ T.map b ≫ e.inv.app (T.obj G)) : T.map a ≫ T.map f = T.map f ≫ T.map b := by
  have h' : T.map f ≫ e.inv.app (T.obj G) = e.inv.app (T.obj F) ≫ P.map (T.map f) :=
    e.inv.naturality (T.map f)
  rw [Category.assoc, ← h', ← Category.assoc, ← Category.assoc, cancel_mono] at h
  exact h

/-- A morphism of Weil sheaves for `φ = 𝟙` intertwines the automorphisms. -/
theorem weilSheafOfAut_comm {I : Ideal R} {ℓ : ℕ} {F G : EConstructibleSheaf X I ℓ} {a : F ≅ F}
    {b : G ≅ G} (f : weilSheafOfAut F a ⟶ weilSheafOfAut G b) :
    (toEtaleSystem I ℓ).map a.hom ≫ (toEtaleSystem I ℓ).map f.hom =
      (toEtaleSystem I ℓ).map f.hom ≫ (toEtaleSystem I ℓ).map b.hom :=
  map_comp_eq_of_comm (toEtaleSystem I ℓ) (systemDirectImageIdIso X R ℓ) f.comm

/-- On a constant sheaf a scalar acts as it does on the values. -/
theorem constantSheaf_map_smul {M : ModuleCat.{u} R} (r : R) {f : M ⟶ M} (hf : f = r • 𝟙 M) :
    ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map f).hom = r • 𝟙 _ := by
  subst hf
  let e {H : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} :=
    (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) terminalIsTerminal).homEquiv M H
  have he {H : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
      (g : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M ⟶ H) :
      e (r • g) = r • e g := by
    simp only [e, Adjunction.homEquiv_unit]
    exact Linear.comp_smul _ _ _ _ r (g.hom.app _)
  have h : (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map (r • 𝟙 M) = r • 𝟙 _ := by
    apply e.injective
    rw [he, ← Category.comp_id ((constantSheaf _ _).map _)]
    refine ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R)
      terminalIsTerminal).homEquiv_naturality_left (r • 𝟙 M) (𝟙 _)).trans ?_
    rw [Linear.smul_comp, Category.id_comp]
  rw [h]
  rfl

/-- Scalars act on all projective systems up to isogeny, compatibly with all maps. -/
noncomputable def systemScalar (X : Scheme.{u}) {R : Type u} [CommRing R] (ℓ : ℕ) (r : R) :
    𝟭 (EtaleSystem X R ℓ) ⟶ 𝟭 (EtaleSystem X R ℓ) :=
  Localization.Construction.natTransExtension
    { app S := (MorphismProperty.isogenies _ ℓ).Q.map (r • 𝟙 S)
      naturality S S' f := by
        change (MorphismProperty.isogenies _ ℓ).Q.map f ≫ _ =
          _ ≫ (MorphismProperty.isogenies _ ℓ).Q.map f
        rw [← Functor.map_comp, ← Functor.map_comp, Linear.comp_smul, Linear.smul_comp,
          Category.comp_id, Category.id_comp] }

/-- The action of scalars on a projective system. -/
theorem systemScalar_app (ℓ : ℕ) (r : R) (S : ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) :
    (systemScalar X ℓ r).app ((MorphismProperty.isogenies _ ℓ).Q.obj S) =
      (MorphismProperty.isogenies _ ℓ).Q.map (r • 𝟙 S) :=
  Localization.Construction.NatTransExtension.app_eq _ _

section Unit

variable (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The constant `ℓ`-adic sheaf `ℤ_ℓ` with Frobenius acting by the unit `u`. Over the field with `q`
elements, `q` prime to `ℓ`, the unit `u = q` gives the Tate twist `ℤ_ℓ(-1)`. -/
noncomputable def unitWeilSheaf (u : ℤ_[ℓ]ˣ) :
    StrictWeilSheaf (𝟙 X) (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ :=
  weilSheafOfAut _ ((MorphismProperty.isogenies _ ℓ).Q.mapIso (unitAut X ℓ u))

/-- The unit `u` acts on the projective system of `ℤ_ℓ` as a scalar. -/
theorem toEtaleSystem_map_unitAut (u : ℤ_[ℓ]ˣ) :
    (toEtaleSystem (X := X) (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ).map
      ((MorphismProperty.isogenies _ ℓ).Q.map (unitAut X ℓ u).hom) =
    (systemScalar X ℓ (u : ℤ_[ℓ])).app _ := by
  refine (mapIsogenies_map _ _).trans (Eq.trans ?_ (systemScalar_app ℓ (u : ℤ_[ℓ])
    ((constantPadicSheaf X ℓ).obj ⋙ sheafToPresheaf _ _)).symm)
  refine congrArg (MorphismProperty.isogenies _ ℓ).Q.map (NatTrans.ext (funext fun n => ?_))
  refine constantSheaf_map_smul (u : ℤ_[ℓ]) (ModuleCat.hom_ext (Submodule.linearMap_qext _ ?_))
  rfl

/-- The units of the `ℓ`-adic integers act differently on the projective system. -/
theorem toEtaleSystem_map_unitAut_injective [Nonempty X] : Function.Injective fun u : ℤ_[ℓ]ˣ =>
    (toEtaleSystem (X := X) (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ).map
      ((MorphismProperty.isogenies _ ℓ).Q.map (unitAut X ℓ u).hom) := by
  intro u v h
  replace h := ((mapIsogenies_map _ _).symm.trans h).trans (mapIsogenies_map _ _)
  obtain ⟨k, hk⟩ := (isogenies_map_eq_iff _ _).1 h
  refine injective_mapAut_unitAut X ℓ (Iso.ext ((isogenies_map_eq_iff _ _).2 ⟨k, ?_⟩))
  ext n : 4
  exact congrArg (fun s => s.app n) hk

/-- Test (the Frobenius structure is part of the datum): with different units as Frobenius the
constant `ℓ`-adic sheaf gives different Weil sheaves. -/
theorem nonempty_unitWeilSheaf_iso_iff [Nonempty X] (u v : ℤ_[ℓ]ˣ) :
    Nonempty (unitWeilSheaf X ℓ u ≅ unitWeilSheaf X ℓ v) ↔ u = v := by
  refine ⟨fun ⟨f⟩ => toEtaleSystem_map_unitAut_injective X ℓ ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  have hf : (toEtaleSystem (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ).map f.hom.hom ≫
      (toEtaleSystem (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ).map f.inv.hom = 𝟙 _ :=
    (Functor.map_comp _ _ _).symm.trans
      ((congrArg (toEtaleSystem _ ℓ).map (congrArg StrictWeilSheaf.Hom.hom f.hom_inv_id)).trans
        (CategoryTheory.Functor.map_id _ _))
  have : Mono ((toEtaleSystem (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ).map f.hom.hom) :=
    (SplitMono.mk _ hf).mono
  refine (cancel_mono ((toEtaleSystem (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ).map f.hom.hom)).1 ?_
  refine (weilSheafOfAut_comm f.hom).trans ?_
  exact (congrArg (_ ≫ ·) (toEtaleSystem_map_unitAut X ℓ v)).trans
    (((systemScalar X ℓ (v : ℤ_[ℓ])).naturality _).trans
      (congrArg (· ≫ _) (toEtaleSystem_map_unitAut X ℓ v).symm))

end Unit

/-- Test (the Frobenius structure is over `φ`): the constant `ℓ`-adic sheaf has one only if the
image of `φ` is dense. -/
theorem denseRange_of_weilSheaf {X : Scheme.{0}} {φ : X ⟶ X} {ℓ : ℕ} [Fact ℓ.Prime]
    (W : StrictWeilSheaf φ (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ)
    (h : W.sheaf = (MorphismProperty.isogenies _ ℓ).Q.obj (constantPadicSheaf X ℓ)) :
    DenseRange φ := by
  obtain ⟨F, e⟩ := W
  subst h
  rw [DenseRange, dense_iff_inter_open]
  intro V hV hne
  by_contra hφ
  let V' : X.Opens := ⟨V, hV⟩
  let U : X.Etale := Scheme.Etale.mk V'.ι
  let G := ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
    ((evaluation X.Etaleᵒᵖ (ModuleCat.{0} ℤ_[ℓ])).obj (op U)))
  have : G.Additive := ⟨rfl⟩
  let S := (constantPadicSheaf X ℓ).obj ⋙ sheafToPresheaf _ _
  have : IsEmpty (φ.etaleBaseChange.obj U).left := by
    refine ⟨fun (z : ↥(pullback V'.ι φ)) => hφ ⟨φ (pullback.snd V'.ι φ z), ?_, _, rfl⟩⟩
    have hz : V'.ι (pullback.fst V'.ι φ z) = φ (pullback.snd V'.ι φ z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    rw [← hz]
    exact (pullback.fst V'.ι φ z).2
  obtain ⟨n, hn⟩ := exists_pow_nsmul_id_eq_zero (k := 0) (X := G.obj S)
    (Y := G.obj (S ⋙ φ.etaleDirectImage _)) ((mapIsogenies G ℓ).mapIso e) (by
      ext n : 2
      exact (isZero_sections_of_isEmpty ((constantPadicSheaf X ℓ).obj.obj n)
        (φ.etaleBaseChange.obj U)).eq_of_src _ _)
  have : Nonempty U.left := hne.to_subtype
  obtain ⟨i, r, hir⟩ := exists_retract_constantSheaf_of_nonempty U
    (((quotientSystem (IsLocalRing.maximalIdeal ℤ_[ℓ])).obj (.of ℤ_[ℓ] ℤ_[ℓ])).obj (op n))
  have h1 {A B : ModuleCat.{0} ℤ_[ℓ]} (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A)
      (h0 : ℓ ^ n • 𝟙 B = 0) : ℓ ^ n • 𝟙 A = 0 := by
    rw [← h, ← Category.id_comp r, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, h0,
      Limits.zero_comp, Limits.comp_zero]
  have h2 := h1 i r hir (congrArg (fun t => t.app (op n)) hn)
  have h3 : (Submodule.Quotient.mk (ℓ ^ n • 1) : ℤ_[ℓ] ⧸
      (IsLocalRing.maximalIdeal ℤ_[ℓ] ^ (n + 1) • ⊤ : Submodule ℤ_[ℓ] ℤ_[ℓ])) = 0 :=
    congrArg (fun t => t.hom (Submodule.Quotient.mk 1)) h2
  rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, nsmul_one, Nat.cast_pow] at h3
  exact absurd ((pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).1 h3) (by simp)

end Adic

variable {φ : X ⟶ X} (Ω : Type u) [Field Ω] [IsSepClosed Ω]

/-- A lax Weil sheaf with zero Frobenius has trace function `0`. -/
theorem traceFunction_zero_frob (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (x : {x : Spec (.of Ω) ⟶ X // x ≫ φ = x}) :
    (⟨F, 0⟩ : LaxWeilSheaf φ R).traceFunction Ω x = 0 := by
  have h : ∀ {P Q : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R},
      (pointSmallEtale x.1).presheafFiber.map (0 : P ⟶ Q) = 0 := by
    intro P Q
    apply GrothendieckTopology.Point.presheafFiber_hom_ext
    intro U y
    simp
  simp [LaxWeilSheaf.traceFunction, LaxWeilSheaf.stalkFrobenius, h]

/-- The trace function is homogeneous in the Frobenius: `funct(F, c α) = c · funct(F, α)`. -/
theorem traceFunction_smul (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R))
    (α : F.obj ⟶ etalePushforward φ F.obj) (c : R) (x : {x : Spec (.of Ω) ⟶ X // x ≫ φ = x}) :
    (⟨F, c • α⟩ : LaxWeilSheaf φ R).traceFunction Ω x =
      c * (⟨F, α⟩ : LaxWeilSheaf φ R).traceFunction Ω x := by
  have h : ∀ {P Q : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R} (g : P ⟶ Q),
      (pointSmallEtale x.1).presheafFiber.map (c • g) =
        c • (pointSmallEtale x.1).presheafFiber.map g := by
    intro P Q g
    apply GrothendieckTopology.Point.presheafFiber_hom_ext
    intro U y
    simp [NatTrans.app_smul]
  simp [LaxWeilSheaf.traceFunction, LaxWeilSheaf.stalkFrobenius, h]

/-- `Spec F̄₃ = Spec 𝔽₃ ⊗ F̄₃`. -/
noncomputable abbrev specFbarThree : Scheme.{0} := Spec (.of (AlgebraicClosure (ZMod 3)))

/-- The constant sheaf `R` on `(Spec F̄₃)_ét`. -/
noncomputable abbrev constSheafFbarThree (R : Type) [CommRing R] :
    Sheaf specFbarThree.smallEtaleTopology (ModuleCat.{0} R) :=
  (constantSheaf _ _).obj (ModuleCat.of R R)

/-- The identification `F ≅ (𝟙 X)_* F` of a sheaf with its pushforward along the identity. -/
noncomputable def pushforwardIdIso {R : Type} [CommRing R]
    (F : Sheaf specFbarThree.smallEtaleTopology (ModuleCat.{0} R)) :
    F.obj ≅ etalePushforward (𝟙 specFbarThree) F.obj :=
  Functor.isoWhiskerRight (C := specFbarThree.Etaleᵒᵖ) (D := specFbarThree.Etaleᵒᵖ)
    (NatIso.op (C := specFbarThree.Etale) (D := specFbarThree.Etale)
      (pullbackIdIso specFbarThree)) F.obj

/-- The constant sheaf `R` on `Spec F̄₃` with Frobenius `c · id`. -/
noncomputable def constTwist (R : Type) [CommRing R] (c : R) :
    LaxWeilSheaf (𝟙 specFbarThree) R where
  sheaf := constSheafFbarThree R
  frob := c • (pushforwardIdIso (constSheafFbarThree R)).hom

/-- A lax Weil sheaf on `Spec 𝔽₃`: the constant sheaf `ℤ` on `Spec F̄₃`, Frobenius `3 · id` (not
invertible). -/
noncomputable def laxWeilSheafThree : LaxWeilSheaf (𝟙 specFbarThree) ℤ :=
  constTwist ℤ 3

/-- The constant sheaf `ℚ` on `Spec F̄₃` with Frobenius acting by `q = 3`, a lax Weil sheaf. -/
noncomputable def tateTwistWeilSheaf : LaxWeilSheaf (𝟙 specFbarThree) ℚ :=
  constTwist ℚ 3

/-- `Spec F̄₃` as an object of its own small étale site. -/
noncomputable abbrev fbarThreeTop : specFbarThree.Etale := Scheme.Etale.mk (𝟙 specFbarThree)

/-- The geometric point `id : Spec F̄₃ ⟶ Spec F̄₃` of the small étale site. -/
noncomputable abbrev fbarThreePoint : specFbarThree.smallEtaleTopology.Point :=
  Scheme.pointSmallEtale (𝟙 specFbarThree)

/-- The fiber functor of the point `id` is corepresented by `Spec F̄₃`. -/
noncomputable def fbarThreeCorep : fbarThreePoint.fiber.CorepresentableBy fbarThreeTop where
  homEquiv := (Scheme.Etale.forgetFullyFaithful _).homEquiv
  homEquiv_comp _ _ := (Scheme.Etale.forget _).map_comp _ _

/-- `(Spec F̄₃, id)` is initial among the pointed étale neighbourhoods. -/
noncomputable def fbarThreeIsInitial :
    IsInitial (Functor.Elements.initialOfCorepresentableBy fbarThreeCorep) :=
  Functor.Elements.isInitialOfCorepresentableBy _

/-- The tautological element of the fiber at `Spec F̄₃`. -/
noncomputable abbrev fbarThreeBase : fbarThreePoint.fiber.obj fbarThreeTop :=
  fbarThreeCorep.homEquiv (𝟙 _)

/-- The stalk of a presheaf at the point `id` is its value on `Spec F̄₃`. -/
instance isIso_toPresheafFiber_fbarThree {A : Type*} [Category A] [HasColimitsOfSize.{0, 0} A]
    (P : specFbarThree.Etaleᵒᵖ ⥤ A) :
    IsIso (fbarThreePoint.toPresheafFiber fbarThreeTop fbarThreeBase P) :=
  IsColimit.isIso_ι_app_of_isTerminal (colimit.isColimit _) _ fbarThreeIsInitial.op

/-- `Γ(Spec F̄₃, R) ≅ R` for the constant sheaf `R`. -/
noncomputable def constSheafSectionsIso (R : Type) [CommRing R] :
    (constSheafFbarThree R).obj.obj (op fbarThreeTop) ≅ ModuleCat.of R R :=
  asIso (fbarThreePoint.toPresheafFiber fbarThreeTop fbarThreeBase _) ≪≫
    (fbarThreePoint.presheafToSheafCompSheafFiberIso (ModuleCat.{0} R)).app
      ((Functor.const _).obj (ModuleCat.of R R)) ≪≫
    (asIso (fbarThreePoint.toPresheafFiber fbarThreeTop fbarThreeBase
      ((Functor.const _).obj (ModuleCat.of R R)))).symm

/-- On `Γ(Spec F̄₃, R_X) ≅ R`, the endomorphism `c · id` of `R_X` is `c · id`. -/
theorem constSheafSectionsIso_conj_smul (R : Type) [CommRing R] (c : R) :
    (constSheafSectionsIso R).inv ≫ (c • 𝟙 (constSheafFbarThree R).obj).app (op fbarThreeTop) ≫
      (constSheafSectionsIso R).hom = c • 𝟙 (ModuleCat.of R R) := by
  simp only [NatTrans.app_smul, NatTrans.id_app, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]

/-- `c · id = d · id` on the constant sheaf `R_X` forces `c = d`. -/
theorem eq_of_smul_id_eq (R : Type) [CommRing R] {c d : R}
    (h : c • 𝟙 (constSheafFbarThree R).obj = d • 𝟙 (constSheafFbarThree R).obj) : c = d := by
  have h1 := constSheafSectionsIso_conj_smul R c
  rw [h, constSheafSectionsIso_conj_smul] at h1
  exact (by simpa using congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R R => g.hom 1) h1 :
    d = c).symm

/-- If `c · id` is invertible on the constant sheaf `R_X`, then `c` is a unit. -/
theorem isUnit_of_isIso_smul_id (R : Type) [CommRing R] {c : R}
    (h : IsIso (c • 𝟙 (constSheafFbarThree R).obj)) : IsUnit c := by
  have h1 : IsIso ((constSheafSectionsIso R).inv ≫
      (c • 𝟙 (constSheafFbarThree R).obj).app (op fbarThreeTop) ≫
        (constSheafSectionsIso R).hom) := inferInstance
  rw [constSheafSectionsIso_conj_smul] at h1
  have h2 := congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R R => g.hom 1)
    (IsIso.inv_hom_id (c • 𝟙 (ModuleCat.of R R)))
  simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h2
  exact IsUnit.of_mul_eq_one _ h2

/-- At object level, the Frobenius `c · id` on the constant sheaf `R` over
`Spec F̄₃` is invertible exactly when `c` is. -/
theorem isIso_constTwist_frob_iff (R : Type) [CommRing R] (c : R) :
    IsIso (constTwist R c).frob ↔ IsUnit c := by
  constructor
  · intro h
    apply isUnit_of_isIso_smul_id
    have e : c • 𝟙 (constSheafFbarThree R).obj =
        (constTwist R c).frob ≫ (pushforwardIdIso (constSheafFbarThree R)).inv := by
      simp [constTwist, Linear.smul_comp]
    rw [e]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (Iso.isIso_inv _)
  · rintro ⟨u, rfl⟩
    refine ⟨(↑u⁻¹ : R) • (pushforwardIdIso (constSheafFbarThree R)).inv, ?_, ?_⟩ <;>
      simp [constTwist, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- Lax is not strict: the Frobenius `3 · id` of the lax Weil sheaf `ℤ_X` is not invertible. -/
theorem not_isIso_laxWeilSheafThree_frob : ¬ IsIso laxWeilSheafThree.frob := by
  rw [laxWeilSheafThree, isIso_constTwist_frob_iff, Int.isUnit_iff]
  norm_num

set_option backward.isDefEq.respectTransparency.types false in
/-- Morphisms respect the Frobenius structures: the identity of `R_X` underlies a morphism
`(R_X, c · id) ⟶ (R_X, d · id)` of lax Weil sheaves exactly when `c = d`. -/
theorem exists_hom_constTwist_iff (R : Type) [CommRing R] (c d : R) :
    (∃ f : constTwist R c ⟶ constTwist R d, f.hom = 𝟙 _) ↔ c = d := by
  constructor
  · rintro ⟨f, hf⟩
    have h := f.comm
    rw [hf] at h
    apply eq_of_smul_id_eq R
    have h' := congrArg (· ≫ (pushforwardIdIso (constSheafFbarThree R)).inv) h
    have hw := Functor.whiskerLeft_id' (MorphismProperty.Over.pullback
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{0}) ⊤ (𝟙 specFbarThree) :
        specFbarThree.Etale ⥤ specFbarThree.Etale).op (G := (constSheafFbarThree R).obj)
    simp only [ObjectProperty.FullSubcategory.id_hom] at h'
    erw [hw, Category.comp_id] at h'
    simpa [constTwist, Linear.smul_comp] using h'
  · rintro rfl
    exact ⟨𝟙 _, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The stalk Frobenius of `(R_X, c · id)` at the geometric point `id` is `c · id`. -/
theorem stalkFrobenius_constTwist (R : Type) [CommRing R] (c : R) :
    (constTwist R c).stalkFrobenius (𝟙 specFbarThree) (Category.id_comp _) = c • 𝟙 _ := by
  rw [← cancel_epi (fbarThreePoint.toPresheafFiber fbarThreeTop fbarThreeBase
    (constSheafFbarThree R).obj)]
  simp only [LaxWeilSheaf.stalkFrobenius,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  have hsub : ∀ a b : fbarThreePoint.fiber.obj fbarThreeTop, a = b := by
    intro a b
    apply Over.OverMorphism.ext
    have ha := Over.w a
    have hb := Over.w b
    rw [show ((Etale.forget specFbarThree).obj fbarThreeTop).hom = 𝟙 _ from rfl,
      Category.comp_id] at ha hb
    rw [ha, hb]
  simp only [constTwist, NatTrans.app_smul, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
    pushforwardIdIso, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, NatIso.op_hom,
    NatTrans.op_app, GrothendieckTopology.Point.toPresheafFiber_w]
  exact congrArg (c • ·) (congrArg (fbarThreePoint.toPresheafFiber fbarThreeTop · _) (hsub _ _))

/-- Value: the trace function of `(R_X, c · id)` on `Spec 𝔽₃` at its `𝔽₃`-point is `c` (for
`R = ℚ`, `c = 3`: `tr(Fr | ℚ(-1)) = 3`; not `-c`, not `c²`). -/
theorem traceFunction_constTwist (R : Type) [CommRing R] (c : R) :
    (constTwist R c).traceFunction (AlgebraicClosure (ZMod 3))
      ⟨𝟙 specFbarThree, Category.id_comp _⟩ = c := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let e : ((pointSmallEtale (𝟙 specFbarThree)).presheafFiber (A := ModuleCat.{0} R)).obj
      (constTwist R c).sheaf.obj ≅ ModuleCat.of R R :=
    (asIso (fbarThreePoint.toPresheafFiber fbarThreeTop fbarThreeBase
      (constSheafFbarThree R).obj)).symm ≪≫ constSheafSectionsIso R
  have : Module.Free R
      (((pointSmallEtale (𝟙 specFbarThree)).presheafFiber (A := ModuleCat.{0} R)).obj
        (constTwist R c).sheaf.obj) := Module.Free.of_equiv e.toLinearEquiv.symm
  have : Module.Finite R
      (((pointSmallEtale (𝟙 specFbarThree)).presheafFiber (A := ModuleCat.{0} R)).obj
        (constTwist R c).sheaf.obj) := Module.Finite.equiv e.toLinearEquiv.symm
  show LinearMap.trace R _
    ((constTwist R c).stalkFrobenius (𝟙 specFbarThree) (Category.id_comp _)).hom = c
  rw [stalkFrobenius_constTwist, ModuleCat.hom_smul, ModuleCat.hom_id, map_smul,
    LinearMap.trace_id, e.toLinearEquiv.finrank_eq, Module.finrank_self]
  simp

/-- Agreement with Mathlib's `LinearMap.trace`: the trace function of `(R_X, c · id)` at the
`𝔽₃`-point of `Spec 𝔽₃` is `LinearMap.trace` of `c · id` on the stalk `R` (not `-tr`, not the
trace of the square). -/
theorem traceFunction_constTwist_eq_trace (R : Type) [CommRing R] (c : R) :
    (constTwist R c).traceFunction (AlgebraicClosure (ZMod 3))
      ⟨𝟙 specFbarThree, Category.id_comp _⟩ = LinearMap.trace R R (c • LinearMap.id) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  rw [traceFunction_constTwist, map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

set_option backward.isDefEq.respectTransparency.types false in
/-- The scalar endomorphism `d · id` of the lax Weil sheaf `(R_X, c · id)` on `Spec 𝔽₃`: it
commutes with the Frobenius `c · id`, so it is a morphism of lax Weil sheaves. -/
noncomputable def constTwistSmulHom (R : Type) [CommRing R] (c d : R) :
    LaxWeilSheaf.Hom (constTwist R c) (constTwist R c) where
  hom := ObjectProperty.homMk (d • 𝟙 (constSheafFbarThree R).obj)
  comm := by
    ext U : 2
    simp only [constTwist, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.app_smul,
      ObjectProperty.homMk_hom, NatTrans.id_app, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul, mul_comm c d]
    erw [Linear.comp_smul, Category.comp_id, smul_smul, mul_comm]
    rfl

/-- A morphism of lax Weil sheaves on `Spec 𝔽₃`: the endomorphism `2 · id` of the constant sheaf `ℚ`
on `Spec F̄₃` with Frobenius `3 · id`. Neither zero nor the identity. -/
noncomputable def tateTwistTwoEndo : LaxWeilSheaf.Hom tateTwistWeilSheaf tateTwistWeilSheaf :=
  constTwistSmulHom ℚ 3 2

/-- Nondegeneracy: the underlying map of `tateTwistTwoEndo` is neither `0` nor `𝟙`. -/
theorem tateTwistTwoEndo_hom_ne :
    tateTwistTwoEndo.hom.hom ≠ 0 ∧ tateTwistTwoEndo.hom.hom ≠ 𝟙 _ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (2 : ℚ) • 𝟙 (constSheafFbarThree ℚ).obj = (0 : ℚ) • 𝟙 _ := by
      rw [zero_smul]; exact h
    exact two_ne_zero (eq_of_smul_id_eq ℚ h')
  · have h' : (2 : ℚ) • 𝟙 (constSheafFbarThree ℚ).obj = (1 : ℚ) • 𝟙 _ := by
      rw [one_smul]; exact h
    exact absurd (eq_of_smul_id_eq ℚ h') (by norm_num)

end WeightBasicSanity

