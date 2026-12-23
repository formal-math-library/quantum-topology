import Canon.AlgebraicTopology.Spectrum.SModule.Bousfield
import Canon.Lemmas.ComplementaryLemmas.FlatModules
import Canon.Lemmas.ComplementaryLemmas.LocalObjects
import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Idempotent
import Canon.Lemmas.FoundationalLemmas.RelativeSmash.UnitLaws

/-!
# Tests for the Bousfield localisation of modules over an S-algebra

* Weak equivalences are E-equivalences; E-equivalences satisfy two out of three and are closed
  under retracts; E-acyclicity depends on the weak homotopy type alone.
* The map from `R` to a trivial module is an E-equivalence exactly when `E` is weakly
  contractible.
* An E-acyclic E-local module is trivial, and localisations have their universal property.
* The function modules `F(E, Z)` are E-local.
* For `E = R` the E-equivalences are the weak equivalences and every module is local.
* E-fibrant modules are those into which maps extend along the E-acyclic cell inclusions.
-/

namespace CoordinateFree

universe u v

open CategoryTheory Limits ComplementaryLemmas.SpectrumEquivalence

noncomputable section

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

namespace LSmashStructure.SAlgebra

/-- If `a ≫ b = 1`, every homotopy group of every level of `X` is trivial as soon as those
of `Y` are (`X` is a retract of `Y`). -/
private theorem subsingleton_homotopyGroup_of_retract {X Y : 𝕃.Algebra} (a : X ⟶ Y) (b : Y ⟶ X)
    (hab : a ≫ b = 𝟙 X)
    (hY : ∀ (V : 𝕌) (k : ℕ) (y : Y.A.obj.space V),
      Subsingleton (HomotopyGroup (Fin k) (Y.A.obj.space V) y)) (V : 𝕌) (k : ℕ)
    (x : X.A.obj.space V) : Subsingleton (HomotopyGroup (Fin k) (X.A.obj.space V) x) := by
  have hba : ∀ z, b.f.hom.map V (a.f.hom.map V z) = z := fun z =>
    congrArg (fun g : X ⟶ X => g.f.hom.map V z) hab
  have := hY V k (a.f.hom.map V x)
  have key : ∀ p : HomotopyGroup (Fin k) (X.A.obj.space V) x,
      Prespectrum.Hom.mapHomotopyGroup b.f.hom V (Fin k) _ x (hba x)
        (Prespectrum.Hom.mapHomotopyGroup a.f.hom V (Fin k) x _ rfl p) = p := by
    intro p
    induction p using Quotient.inductionOn' with
    | h p => exact congrArg Quotient.mk'' (Subtype.ext (ContinuousMap.ext fun t => hba (p.1 t)))
  exact ⟨fun p q => (key p).symm.trans ((congrArg _ (Subsingleton.elim _ _)).trans (key q))⟩

variable {R : L.SAlgebra} [HasCoequalizers 𝕃.Algebra]

section RightMod

variable (E : R.RightMod)

/-- `1 ∧_R 1_M` is the identity of `E ∧_R M`. -/
theorem relSmashMap_id (M : R.Mod) : relSmashMap E (𝟙 M) = 𝟙 _ := by
  apply relSmash_hom_ext
  rw [relSmashπ_relSmashMap, Category.comp_id]
  change (L.smash.obj E.carrier).map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- `1 ∧_R (g ∘ f)` is the composite of `1 ∧_R f` and `1 ∧_R g`. -/
theorem relSmashMap_comp {M N P : R.Mod} (f : M ⟶ N) (g : N ⟶ P) :
    relSmashMap E (f ≫ g) = relSmashMap E f ≫ relSmashMap E g := by
  apply relSmash_hom_ext
  rw [relSmashπ_relSmashMap, relSmashπ_relSmashMap_assoc, relSmashπ_relSmashMap, ← Category.assoc,
    ← Functor.map_comp]
  rfl

/-- The functor `E ∧_R −`. -/
def relSmashLeft : R.Mod ⥤ 𝕃.Algebra where
  obj := relSmash E
  map := relSmashMap E
  map_id := relSmashMap_id E
  map_comp := relSmashMap_comp E

/-- `E ∧_R R ≅ E` for `R` a left module over itself, by `ρ : E ∧ R → E` and
`E ≅ E ∧ S → E ∧ R`. -/
def relSmashSelfRightIso :
    relSmash E (L.selfRModule R) ≅ E.carrier :=
  have : IsIso (L.unitMap.app E.carrier) := E.isSModule
  have : IsIso (L.unitMap.app ((L.smash.obj E.carrier).obj R.carrier.obj)) := by
    have : IsIso (L.unitMap.app R.carrier.obj) := R.carrier.property
    rw [(Iso.eq_inv_comp _).2 (L.unitMap_assoc E.carrier R.carrier.obj)]; infer_instance
  let s : E.carrier ⟶ (L.smash.obj E.carrier).obj R.carrier.obj :=
    inv (L.unitMap.app E.carrier) ≫ (L.braid E.carrier L.sphere).inv ≫
      (L.smash.obj E.carrier).map R.unit
  let t : (L.smash.obj E.carrier).obj R.carrier.obj ⟶
      (L.smash.obj ((L.smash.obj E.carrier).obj R.carrier.obj)).obj R.carrier.obj :=
    inv (L.unitMap.app _) ≫ (L.braid _ L.sphere).inv ≫ (L.smash.obj _).map R.unit
  have hs : s ≫ E.ract = 𝟙 _ := by
    simp only [s, Category.assoc, E.ract_unit, Iso.inv_hom_id_assoc, IsIso.inv_hom_id]
  have ht1 : t ≫ (L.smash.map E.ract).app R.carrier.obj = E.ract ≫ s := by
    have n := L.unitMap.naturality E.ract
    dsimp only [Functor.id_obj, Functor.id_map] at n
    have hl : inv (L.unitMap.app _) ≫ (L.smash.obj L.sphere).map E.ract =
        E.ract ≫ inv (L.unitMap.app E.carrier) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, n]
    have hb : (L.braid _ L.sphere).inv ≫ (L.smash.map E.ract).app L.sphere =
        (L.smash.obj L.sphere).map E.ract ≫ (L.braid E.carrier L.sphere).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, L.braid_naturality_left]
    simp only [t, s, Category.assoc]
    erw [(L.smash.map E.ract).naturality, reassoc_of% hb, reassoc_of% hl]
  have ht2 : t ≫ (L.assoc E.carrier R.carrier.obj R.carrier.obj).hom ≫
      (L.smash.obj E.carrier).map R.mul = 𝟙 _ := by
    simp only [t, Category.assoc]
    rw [reassoc_of% (L.assoc_naturality_right E.carrier R.carrier.obj R.unit),
      ← Functor.map_comp, R.mul_unit,
      FoundationalLemmas.RelativeSmash.assoc_comp_map_rightUnit E.isSModule R.carrier.obj,
      Iso.inv_hom_id_assoc,
      IsIso.inv_hom_id]
  let f₁ := (L.smash.map E.ract).app R.carrier.obj
  let f₂ := (L.assoc E.carrier R.carrier.obj R.carrier.obj).hom ≫
    (L.smash.obj E.carrier).map R.mul
  have ht2' : t ≫ f₂ = 𝟙 _ := ht2
  have hd : f₁ ≫ E.ract = f₂ ≫ E.ract := E.ract_assoc.trans (Category.assoc _ _ _).symm
  show coequalizer f₁ f₂ ≅ E.carrier from
    { hom := coequalizer.desc E.ract hd
      inv := s ≫ coequalizer.π f₁ f₂
      hom_inv_id := coequalizer.hom_ext (by
        rw [coequalizer.π_desc_assoc, Category.comp_id, ← reassoc_of% ht1, coequalizer.condition,
          ← Category.assoc, ht2', Category.id_comp])
      inv_hom_id := by rw [Category.assoc, coequalizer.π_desc, hs] }

end RightMod

variable (E : ComplementaryLemmas.FlatRightMod R)

/-- Every weak equivalence is an E-equivalence. -/
theorem weakEquivalences_le_eEquivalences : Mod.weakEquivalences R ≤ eEquivalences E :=
  fun _ _ f hf => E.isWeakEquivalence_relSmashMap f hf

/-- The identity map of any `R`-module is an E-equivalence. -/
theorem eEquivalences_id (M : R.Mod) : eEquivalences E (𝟙 M) :=
  weakEquivalences_le_eEquivalences E _ (isWeakEquivalence_id _)

/-- The E-equivalences satisfy two out of three. -/
instance eEquivalences_hasTwoOutOfThreeProperty : (eEquivalences E).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    show Spectrum.IsWeakEquivalence (relSmashMap E.toRightMod (f ≫ g)).f
    rw [relSmashMap_comp]
    exact IsWeakEquivalence.comp hf hg
  of_postcomp f g hg h := by
    refine IsWeakEquivalence.of_postcomp (g := (relSmashMap E.toRightMod g).f) hg ?_
    change Spectrum.IsWeakEquivalence (relSmashMap E.toRightMod (f ≫ g)).f at h
    rwa [relSmashMap_comp] at h
  of_precomp f g hf h := by
    refine IsWeakEquivalence.of_precomp (f := (relSmashMap E.toRightMod f).f) hf ?_
    change Spectrum.IsWeakEquivalence (relSmashMap E.toRightMod (f ≫ g)).f at h
    rwa [relSmashMap_comp] at h

/-- Every map between E-acyclic `R`-modules is an E-equivalence (`E ∧_R M ≃ * ≃ E ∧_R N`). -/
theorem eEquivalences_of_isEAcyclic {M N : R.Mod} (f : M ⟶ N) (hM : IsEAcyclic E M)
    (hN : IsEAcyclic E N) : eEquivalences E f := by
  show Spectrum.IsWeakEquivalence (relSmashMap E.toRightMod f).f
  intro V k x
  have := hM V k x
  have := hN V k ((relSmashMap E.toRightMod f).f.hom.map V x)
  exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨default, Subsingleton.elim _ _⟩⟩

/-- E-acyclicity is reflected by E-equivalences: if `f : M → N` is an E-equivalence and `N` is
E-acyclic, so is `M`. -/
theorem isEAcyclic_of_eEquivalences {M N : R.Mod} {f : M ⟶ N} (hf : eEquivalences E f)
    (hN : IsEAcyclic E N) : IsEAcyclic E M := by
  intro V k x
  have := hN V k ((relSmashMap E.toRightMod f).f.hom.map V x)
  exact ⟨fun a b => (hf V k x).1 (Subsingleton.elim _ _)⟩

/-- E-equivalent modules are E-acyclic together. -/
theorem isEAcyclic_iff_of_eEquivalences {M N : R.Mod} {f : M ⟶ N} (hf : eEquivalences E f) :
    IsEAcyclic E M ↔ IsEAcyclic E N :=
  ⟨fun hM => subsingleton_homotopyGroup_of_isWeakEquivalence hf hM,
    isEAcyclic_of_eEquivalences E hf⟩

/-- E-acyclicity depends on the weak homotopy type of a module alone. -/
theorem isEAcyclic_iff_of_weakEquivalences {M N : R.Mod} {f : M ⟶ N}
    (hf : Mod.weakEquivalences R f) : IsEAcyclic E M ↔ IsEAcyclic E N :=
  isEAcyclic_iff_of_eEquivalences E (weakEquivalences_le_eEquivalences E f hf)

/-- If `W` is E-acyclic, every stable homotopy group `πₙ(E ∧_R W)` (computed at any level `V`)
is trivial. -/
theorem subsingleton_homotopyGroup_of_isEAcyclic {W : R.Mod} (hW : IsEAcyclic E W) (n : ℤ)
    (V : 𝕌) (h : 0 ≤ n + Module.finrank ℝ V.1) :
    Subsingleton ((relSmash E.toRightMod W).A.homotopyGroup n V h) :=
  hW V _ _

/-- With `R` a left module over itself and `Z` a terminal, E-acyclic `R`-module, the map
`R → Z` is an E-equivalence iff `E` is weakly contractible (every `π_k` of every level at every
point is trivial), since `E ∧_R R ≅ E`. -/
theorem eEquivalences_from_selfRModule_iff
    {Z : R.Mod} (hZt : IsTerminal Z) (hZ : IsEAcyclic E Z) :
    eEquivalences E (hZt.from (L.selfRModule R)) ↔
      ∀ (V : 𝕌) (k : ℕ) (x : E.carrier.A.obj.space V),
        Subsingleton (HomotopyGroup (Fin k) (E.carrier.A.obj.space V) x) := by
  let e := relSmashSelfRightIso E.toRightMod
  refine ⟨fun h => subsingleton_homotopyGroup_of_retract e.inv e.hom e.inv_hom_id
    (isEAcyclic_of_eEquivalences E h hZ), fun h => eEquivalences_of_isEAcyclic E _
      (subsingleton_homotopyGroup_of_retract e.hom e.inv e.hom_inv_id h) hZ⟩

/-- An `R`-module `L'` that is E-acyclic and E-local is trivial in `𝒟_R`: its identity
factors through the trivial module `Z` (initial and terminal), since `Z → L'` is an E-equivalence. -/
theorem id_eq_of_isEAcyclic_of_isELocal {Z L' : R.Mod} (hZi : IsInitial Z) (hZt : IsTerminal Z)
    (hZ : IsEAcyclic E Z) (hLa : IsEAcyclic E L') (hL : IsELocal E L') :
    𝟙 ((Mod.weakEquivalences R).Q.obj L') =
      (Mod.weakEquivalences R).Q.map (hZt.from L') ≫
        (Mod.weakEquivalences R).Q.map (hZi.to L') := by
  have hf := eEquivalences_of_isEAcyclic E (hZi.to L') hZ hLa
  apply (hL _ (MorphismProperty.map_mem_map _ _ _ hf)).1
  change (Mod.weakEquivalences R).Q.map (hZi.to L') ≫ 𝟙 _ =
    (Mod.weakEquivalences R).Q.map (hZi.to L') ≫ (Mod.weakEquivalences R).Q.map (hZt.from L') ≫
      (Mod.weakEquivalences R).Q.map (hZi.to L')
  rw [Category.comp_id, ← CategoryTheory.Functor.map_comp_assoc,
    hZi.hom_ext (hZi.to L' ≫ hZt.from L') (𝟙 Z), CategoryTheory.Functor.map_id, Category.id_comp]

/-- An E-equivalence `f : L' → M` out of an E-local module is a split monomorphism in `𝒟_R`. -/
theorem exists_retraction_of_isELocal {L' M : R.Mod} (hL : IsELocal E L') (f : L' ⟶ M)
    (hf : eEquivalences E f) :
    ∃ r : (Mod.weakEquivalences R).Q.obj M ⟶ (Mod.weakEquivalences R).Q.obj L',
      (Mod.weakEquivalences R).Q.map f ≫ r = 𝟙 _ :=
  (hL _ (MorphismProperty.map_mem_map _ _ _ hf)).2 (𝟙 _)

/-- The identity `M → M` is a localization of `M` at `E` exactly when `M` is E-local. -/
theorem isELocalization_id_iff (M : R.Mod) : IsELocalization E (𝟙 M) ↔ IsELocal E M :=
  ⟨And.right, fun h => ⟨eEquivalences_id E M, h⟩⟩

/-- A localization `λ : M → M_E` of an E-local module is an isomorphism in `𝒟_R`. -/
theorem isIso_of_isELocalization {M ME : R.Mod} {l : M ⟶ ME} (hl : IsELocalization E l)
    (hM : IsELocal E M) : IsIso ((Mod.weakEquivalences R).Q.map l) := by
  have hW := MorphismProperty.map_mem_map _ (Mod.weakEquivalences R).Q _ hl.1
  obtain ⟨r, hr⟩ := (hM _ hW).2 (𝟙 _)
  replace hr : (Mod.weakEquivalences R).Q.map l ≫ r = 𝟙 _ := hr
  refine ⟨r, hr, (hl.2 _ hW).1 ?_⟩
  change (Mod.weakEquivalences R).Q.map l ≫ r ≫ (Mod.weakEquivalences R).Q.map l =
    (Mod.weakEquivalences R).Q.map l ≫ 𝟙 _
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

/-- Maps out of a localization: if `λ : M → M_E` is a localization and `N` is E-local, every map
`M → N` in `𝒟_R` factors uniquely through `λ`. -/
theorem existsUnique_factor_of_isELocalization {M ME N : R.Mod} {l : M ⟶ ME}
    (hl : IsELocalization E l) (hN : IsELocal E N)
    (g : (Mod.weakEquivalences R).Q.obj M ⟶ (Mod.weakEquivalences R).Q.obj N) :
    ∃! h : (Mod.weakEquivalences R).Q.obj ME ⟶ (Mod.weakEquivalences R).Q.obj N,
      (Mod.weakEquivalences R).Q.map l ≫ h = g := by
  obtain ⟨h, hh⟩ := (hN _ (MorphismProperty.map_mem_map _ _ _ hl.1)).2 g
  exact ⟨h, hh, fun h' hh' => (hN _ (MorphismProperty.map_mem_map _ _ _ hl.1)).1
    (hh'.trans hh.symm)⟩

/-- A localization followed by a weak equivalence is a localization. -/
theorem IsELocalization.comp_weakEquivalence {M ME N : R.Mod} {l : M ⟶ ME}
    (hl : IsELocalization E l) (g : ME ⟶ N) (hg : Mod.weakEquivalences R g) :
    IsELocalization E (l ≫ g) := by
  refine ⟨(eEquivalences E).comp_mem _ _ hl.1 (weakEquivalences_le_eEquivalences E g hg), ?_⟩
  have : IsIso ((Mod.weakEquivalences R).Q.map g) := (Mod.weakEquivalences R).Q_inverts g hg
  exact ((eEquivalences E).map (Mod.weakEquivalences R).Q).isLocal.prop_of_iso
    (asIso ((Mod.weakEquivalences R).Q.map g)) hl.2

/-- A weak equivalence followed by a localization is a localization. -/
theorem IsELocalization.weakEquivalence_comp {M ME N : R.Mod} {l : M ⟶ ME}
    (hl : IsELocalization E l) (g : N ⟶ M) (hg : Mod.weakEquivalences R g) :
    IsELocalization E (g ≫ l) :=
  ⟨(eEquivalences E).comp_mem _ _ (weakEquivalences_le_eEquivalences E g hg) hl.1, hl.2⟩

/-- Function modules are E-local: if `E ∧_R −` has a right adjoint `F(E, −)` that keeps weak
equivalences, then `F(E, Z)` is E-local for every `Z`. -/
theorem isELocal_of_adjunction {F : 𝕃.Algebra ⥤ R.Mod} (adj : relSmashLeft E.toRightMod ⊣ F)
    (hF : ∀ {Z Z' : 𝕃.Algebra} (f : Z ⟶ Z'), Spectrum.IsWeakEquivalence f.f →
      Mod.weakEquivalences R (F.map f)) (Z : 𝕃.Algebra) : IsELocal E (F.obj Z) :=
  ComplementaryLemmas.isLocal_of_adjunction adj (Mod.weakEquivalences R)
    (fun _ _ f => Spectrum.IsWeakEquivalence f.f) (weakEquivalences_le_eEquivalences E)
    (fun _ _ f hf => hF f hf) Z

/-- A terminal module is E-local. -/
theorem isELocal_of_isTerminal {Z : R.Mod} (hZ : IsTerminal Z) : IsELocal E Z := by
  have adj : Functor.star.{0} R.Mod ⊣ Functor.fromPUnit Z := Adjunction.mkOfHomEquiv
    { homEquiv := fun M _ =>
        { toFun := fun _ => hZ.from M
          invFun := fun _ => ⟨⟨Subsingleton.elim _ _⟩⟩
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => hZ.hom_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => hZ.hom_ext _ _ }
  have h := ComplementaryLemmas.isLocal_of_adjunction adj (Mod.weakEquivalences R) ⊤
    (fun _ _ _ _ => trivial) (fun X Y f _ => isWeakEquivalence_id _) ⟨⟨⟩⟩
  exact fun X Y f hf => h f (MorphismProperty.monotone_map _ le_top _ hf)

/-- The map to a terminal, E-acyclic module `Z` is a localization exactly for the E-acyclic
modules. -/
theorem isELocalization_from_iff {Z : R.Mod} (hZt : IsTerminal Z) (hZ : IsEAcyclic E Z)
    (M : R.Mod) : IsELocalization E (hZt.from M) ↔ IsEAcyclic E M :=
  ⟨fun h => isEAcyclic_of_eEquivalences E h.1 hZ,
    fun h => ⟨eEquivalences_of_isEAcyclic E _ h hZ, isELocal_of_isTerminal E hZt⟩⟩

/-- For `E = R` the E-equivalences are the weak equivalences. -/
theorem eEquivalences_self : eEquivalences (.self R) = Mod.weakEquivalences R :=
  MorphismProperty.ext _ _ fun _ _ f =>
    ComplementaryLemmas.FlatRightMod.isWeakEquivalence_relSmashMap_rightSelf_iff f

/-- For `E = R` every module is E-local. -/
theorem isELocal_self (M : R.Mod) : IsELocal (.self R) M := by
  rintro X Y f ⟨X', Y', g, hg, ⟨e⟩⟩
  rw [eEquivalences_self] at hg
  have : IsIso f := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).1
    ((Mod.weakEquivalences R).Q_inverts g hg)
  exact ((asIso f).homFromEquiv.symm).bijective

/-- For `E = R` the localizations are the weak equivalences. -/
theorem isELocalization_self_iff {M N : R.Mod} (l : M ⟶ N) :
    IsELocalization (.self R) l ↔ Mod.weakEquivalences R l := by
  rw [← eEquivalences_self]
  exact and_iff_left (isELocal_self N)

variable (cellIncl : MorphismProperty R.Mod)

/-- An E-fibration has the right lifting property against each cell inclusion that is an
E-equivalence. -/
theorem hasLiftingProperty_of_eFibrations {A B X Y : R.Mod} {i : A ⟶ B} {p : X ⟶ Y}
    (hp : eFibrations E cellIncl p) (hi : cellIncl i) (he : eEquivalences E i) :
    HasLiftingProperty i p :=
  hp i ⟨hi, he⟩

/-- Degenerate case: if no cell inclusion is an E-equivalence, every map is an E-fibration. -/
theorem eFibrations_of_forall_not (h : ∀ ⦃A B : R.Mod⦄ (i : A ⟶ B), cellIncl i →
    ¬ eEquivalences E i) {X Y : R.Mod} (p : X ⟶ Y) : eFibrations E cellIncl p :=
  fun _ _ i hi => absurd hi.2 (h i hi.1)

/-- Every E-acyclic cell inclusion is an E-cofibration. -/
theorem eCofibrations_of_cellIncl {A B : R.Mod} {i : A ⟶ B} (hi : cellIncl i)
    (he : eEquivalences E i) : eCofibrations E cellIncl i :=
  fun _ _ _ hp => hp.1 i ⟨hi, he⟩

/-- Degenerate case: if every E-equivalence is an isomorphism, every map is an E-cofibration. -/
theorem eCofibrations_of_forall_isIso (h : ∀ ⦃X Y : R.Mod⦄ (p : X ⟶ Y), eEquivalences E p →
    IsIso p) {A B : R.Mod} (f : A ⟶ B) : eCofibrations E cellIncl f :=
  fun _ _ p hp => have := h p hp.2; inferInstance

variable [HasTerminal R.Mod]

/-- `L'` is E-fibrant iff every map into `L'` extends along every E-acyclic cell inclusion. -/
theorem isEFibrant_iff (L' : R.Mod) : IsEFibrant E cellIncl L' ↔
    ∀ ⦃A B : R.Mod⦄ (i : A ⟶ B), cellIncl i → eEquivalences E i →
      ∀ g : A ⟶ L', ∃ h : B ⟶ L', i ≫ h = g := by
  constructor
  · intro hL A B i hi he g
    have := hL i ⟨hi, he⟩
    have sq : CommSq g i (terminal.from L') (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · rintro h A B i ⟨hi, he⟩
    refine ⟨fun {u _} _ => ?_⟩
    obtain ⟨l, hl⟩ := h i hi he u
    exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- Degenerate case: if no cell inclusion is an E-equivalence, every `R`-module is E-fibrant. -/
theorem isEFibrant_of_forall_not (h : ∀ ⦃A B : R.Mod⦄ (i : A ⟶ B), cellIncl i →
    ¬ eEquivalences E i) (L' : R.Mod) : IsEFibrant E cellIncl L' :=
  eFibrations_of_forall_not E cellIncl h _

section Idempotent

open ComplementaryLemmas.SeparateSmash

variable {A : Type} [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A] {e : A}
  (he : e * e = e) (hc : ∀ a, a * e = e * a)

/-- The right module `Ae`, for a central idempotent `e` of a discrete monoid with zero `A`, is
flat. -/
def idemFlat : ComplementaryLemmas.FlatRightMod (alg A) where
  toRightMod := idemRight hc
  isWeakEquivalence_relSmashMap f hf := (isWeakEquivalence_relSmashMap_idem_iff he hc f).2
    (weakEquivalences_fixedFunctor_map he hc hf)

/-- The localization at `Ae` is `M → eM`, for every module `M` over `A`. -/
theorem isELocalization_toFixed (M : (alg A).Mod) :
    IsELocalization (idemFlat he hc) ((toFixed he hc).app M) := by
  have hη : ∀ M : (alg A).Mod, Mod.weakEquivalences (alg A) ((toFixed he hc).app (fixedMod hc M)) :=
    fun M =>
      have := isIso_toFixed_fixedMod he hc M
      have : IsIso ((toFixed he hc).app (fixedMod hc M)).hom.hom.f := inferInstanceAs
        (IsIso ((Monad.forget idMonad).map (((LSmashStructure.ModuleSpectrum.forget _).map
          ((ObjectProperty.ι _).map ((toFixed he hc).app (fixedMod hc M)))))))
      isWeakEquivalence_of_isIso _
  refine ⟨(isWeakEquivalence_relSmashMap_idem_iff he hc _).2 ?_, ?_⟩
  · rw [fixedFunctor_map_toFixed]
    exact hη M
  · have h := ComplementaryLemmas.isLocal_of_idempotent (toFixed he hc) (Mod.weakEquivalences (alg A))
      (fun _ _ _ hf => weakEquivalences_fixedFunctor_map he hc hf) hη M
    exact fun X Y f hf => h f (MorphismProperty.monotone_map _
      (fun _ _ g hg => (isWeakEquivalence_relSmashMap_idem_iff he hc g).1 hg) _ hf)

/-- If `e ≠ 1`, the localization `A → eA` is not invertible in the derived category. -/
theorem not_isIso_toFixed (h1 : e ≠ 1) : ¬ IsIso ((Mod.weakEquivalences (alg A)).Q.map
    ((toFixed he hc).app (separateSmash.selfRModule (alg A)))) := by
  intro h
  have h₂ : (ZerothHomotopy.mk e : ZerothHomotopy A) = ZerothHomotopy.mk 1 :=
    (bijective_pi0_of_isIso ((toFixed he hc).app (separateSmash.selfRModule (alg A)))).1
      (congrArg ZerothHomotopy.mk (Subtype.ext (he.trans (mul_one e).symm)))
  obtain ⟨γ⟩ : Joined e 1 := Quotient.exact (s := pathSetoid A) h₂
  exact h1 ((isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩)

/-- If `e ≠ 1`, the module `A` is not local for `Ae`. -/
theorem not_isELocal_selfRModule (h1 : e ≠ 1) :
    ¬ IsELocal (idemFlat he hc) (separateSmash.selfRModule (alg A)) := fun h =>
  not_isIso_toFixed he hc h1 (isIso_of_isELocalization _ (isELocalization_toFixed he hc _) h)

end Idempotent

end LSmashStructure.SAlgebra

end

end CoordinateFree
