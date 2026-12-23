import Canon.AlgebraicGeometry.HilbertScheme.Nested
import Mathlib.Algebra.Exact.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X B : Scheme.{u}} {p : X ⟶ B}

/-- A family of length-`0` subschemes is empty: rank `0` leaves room for no point. -/
theorem IsLengthSubschemeFamily.isEmpty_of_zero {S : Scheme.{u}} {s : S ⟶ B}
    {Z : Subobject (pullback s p)} (h : IsLengthSubschemeFamily p s 0 Z) :
    IsEmpty (Z : Scheme.{u}) := by
  obtain ⟨⟨-, hfin, hflat, -⟩, hrank⟩ := h
  refine ⟨fun z => ?_⟩
  have := Scheme.Hom.one_le_finrank_map (Z.arrow ≫ pullback.fst s p) z
  rw [hrank] at this
  omega

namespace NestedHilbertScheme

variable {n : ℕ} (N : NestedHilbertScheme p n)

/-- The nested Hilbert scheme of the empty scheme is empty, for every `n`: the universal
length-`(n + 1)` family has positive rank, so it surjects onto `X^{[n,n+1]}`, but it lies in
`X^{[n,n+1]} ×_B ∅ = ∅`. -/
theorem isEmpty_carrier [IsEmpty X] : IsEmpty N.carrier := by
  obtain ⟨⟨-, hfin, hflat, -⟩, hrank⟩ := N.isLengthSubschemeFamily_large
  have hsurj : Surjective (N.large.arrow ≫ pullback.fst N.toBase p) :=
    (Scheme.Hom.one_le_finrank_iff_surjective _).mp (by
      intro x
      simp only [Pi.one_apply, hrank]
      omega)
  refine ⟨fun x => ?_⟩
  obtain ⟨z, -⟩ := hsurj.surj x
  exact isEmptyElim ((N.large.arrow ≫ pullback.snd N.toBase p) z)

/-- Over a nonempty nested Hilbert scheme the universal pair is strictly nested, `𝒵 ⊊ 𝒵'`:
the two families have ranks `n` and `n + 1`. -/
theorem small_lt_large [Nonempty N.carrier] : N.small < N.large := by
  refine lt_of_le_of_ne N.small_le_large fun h => ?_
  obtain ⟨x⟩ := ‹Nonempty N.carrier›
  have h1 := N.isLengthSubschemeFamily_small.2 x
  rw [h] at h1
  have h2 := N.isLengthSubschemeFamily_large.2 x
  rw [h1] at h2
  omega

/-- An endomorphism of `X^{[n,n+1]}` over `B` that pulls the universal pair back to itself is
the identity. -/
theorem eq_id_of_classifying (f : N.carrier ⟶ N.carrier) (hf : f ≫ N.toBase = N.toBase)
    (hs : (Subobject.pullback (pullback.map N.toBase p N.toBase p f (𝟙 X) (𝟙 B)
      (by simp only [Category.comp_id, hf])
      (by simp only [Category.comp_id, Category.id_comp]))).obj N.small = N.small)
    (hl : (Subobject.pullback (pullback.map N.toBase p N.toBase p f (𝟙 X) (𝟙 B)
      (by simp only [Category.comp_id, hf])
      (by simp only [Category.comp_id, Category.id_comp]))).obj N.large = N.large) :
    f = 𝟙 N.carrier := by
  obtain ⟨g, -, huniq⟩ := N.existsUnique_classifying N.carrier N.toBase N.small N.large
    N.small_le_large N.isLengthSubschemeFamily_small N.isLengthSubschemeFamily_large
  have h1 := huniq ⟨f, hf⟩ ⟨hs, hl⟩
  have h2 := huniq ⟨𝟙 N.carrier, Category.id_comp _⟩ ⟨by simp [Subobject.pullback_id],
    by simp [Subobject.pullback_id]⟩
  exact congrArg Subtype.val (h1.trans h2.symm)

/-- The map `S ×_B X ⟶ H ×_B X` induced by a map `f : S ⟶ H` over `B`. -/
noncomputable abbrev fibreMap {S : Scheme.{u}} {s : S ⟶ B} (f : S ⟶ N.carrier)
    (hf : f ≫ N.toBase = s) : pullback s p ⟶ pullback N.toBase p :=
  pullback.map s p N.toBase p f (𝟙 X) (𝟙 B) (by simp only [Category.comp_id, hf])
    (by simp only [Category.comp_id, Category.id_comp])

lemma fibreMap_comp (N' : NestedHilbertScheme p n) {S : Scheme.{u}} {s : S ⟶ B}
    (f : S ⟶ N.carrier) (hf : f ≫ N.toBase = s) (g : N.carrier ⟶ N'.carrier)
    (hg : g ≫ N'.toBase = N.toBase) :
    N'.fibreMap (f ≫ g) (by rw [Category.assoc, hg, hf]) = N.fibreMap f hf ≫ N'.fibreMap g hg := by
  rw [fibreMap, fibreMap, fibreMap, pullback.map_comp]
  congr 1

lemma classifies_comp (N' N'' : NestedHilbertScheme p n)
    (f : N.carrier ⟶ N'.carrier) (hf : f ≫ N'.toBase = N.toBase)
    (g : N'.carrier ⟶ N''.carrier) (hg : g ≫ N''.toBase = N'.toBase)
    (hf₁ : (Subobject.pullback (N'.fibreMap f hf)).obj N'.small = N.small)
    (hf₂ : (Subobject.pullback (N'.fibreMap f hf)).obj N'.large = N.large)
    (hg₁ : (Subobject.pullback (N''.fibreMap g hg)).obj N''.small = N'.small)
    (hg₂ : (Subobject.pullback (N''.fibreMap g hg)).obj N''.large = N'.large) :
    (Subobject.pullback (N''.fibreMap (f ≫ g) (by rw [Category.assoc, hg, hf]))).obj N''.small
        = N.small ∧
      (Subobject.pullback (N''.fibreMap (f ≫ g) (by rw [Category.assoc, hg, hf]))).obj
        N''.large = N.large := by
  rw [fibreMap_comp N' N'' f hf g hg, Subobject.pullback_comp, Subobject.pullback_comp, hg₁, hg₂]
  exact ⟨hf₁, hf₂⟩

/-- Two nested Hilbert schemes of `p` have isomorphic carriers over `B`. -/
theorem exists_iso_carrier (N' : NestedHilbertScheme p n) :
    ∃ e : N.carrier ≅ N'.carrier, e.hom ≫ N'.toBase = N.toBase := by
  obtain ⟨⟨f, hf⟩, ⟨hf₁, hf₂⟩, -⟩ := N'.existsUnique_classifying N.carrier N.toBase N.small
    N.large N.small_le_large N.isLengthSubschemeFamily_small N.isLengthSubschemeFamily_large
  obtain ⟨⟨g, hg⟩, ⟨hg₁, hg₂⟩, -⟩ := N.existsUnique_classifying N'.carrier N'.toBase N'.small
    N'.large N'.small_le_large N'.isLengthSubschemeFamily_small N'.isLengthSubschemeFamily_large
  have hfg := classifies_comp N N' N f hf g hg hf₁ hf₂ hg₁ hg₂
  have hgf := classifies_comp N' N N' g hg f hf hg₁ hg₂ hf₁ hf₂
  exact ⟨⟨f, g, N.eq_id_of_classifying _ (by rw [Category.assoc, hg, hf]) hfg.1 hfg.2,
    N'.eq_id_of_classifying _ (by rw [Category.assoc, hf, hg]) hgf.1 hgf.2⟩, hf⟩

open Module in
/-- A surjection between finite flat modules, the target finitely presented, of the same rank
at every prime is injective: it splits, and its kernel has rank `0`. -/
theorem injective_of_surjective_of_rankAtStalk_eq {R M M' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [Module.Finite R M] [Module.Flat R M] [Module.FinitePresentation R M'] [Module.Flat R M']
    (φ : M →ₗ[R] M') (hφ : Function.Surjective φ)
    (h : rankAtStalk (R := R) M = rankAtStalk (R := R) M') : Function.Injective φ := by
  have : Module.Projective R M' := Module.Flat.projective_of_finitePresentation
  obtain ⟨l, hl⟩ := Module.projective_lifting_property φ LinearMap.id hφ
  have hex : Function.Exact (LinearMap.ker φ).subtype φ := LinearMap.exact_subtype_ker_map φ
  let e := ((hex.splitSurjectiveEquiv (LinearMap.ker φ).injective_subtype) ⟨l, hl⟩).1
  have : Module.Finite R (LinearMap.ker φ) :=
    Module.Finite.of_surjective (LinearMap.fst R _ M' ∘ₗ e.toLinearMap)
      ((LinearMap.fst_surjective (R := R) (M := LinearMap.ker φ) (M₂ := M')).comp e.surjective)
  have : Module.Flat R (LinearMap.ker φ × M') := Module.Flat.of_linearEquiv e.symm
  have : Module.Flat R (LinearMap.ker φ) := Module.Flat.of_retract (LinearMap.inl R _ M')
    (LinearMap.fst R _ M') (by ext; simp)
  have hsum := rankAtStalk_prod (R := R) (LinearMap.ker φ) M'
  rw [← rankAtStalk_eq_of_equiv e, h] at hsum
  have h0 : rankAtStalk (R := R) (LinearMap.ker φ) = 0 := by
    ext x
    have := congrFun hsum x
    simp only [Pi.add_apply] at this
    simp only [Pi.zero_apply]
    omega
  have : Subsingleton (LinearMap.ker φ) := rankAtStalk_eq_zero_iff_subsingleton.mp h0
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.eq_bot_of_subsingleton

/-- A closed immersion `f : Y ⟶ Y'` over `S` between finite flat finitely presented `S`-schemes
of the same rank is an isomorphism. -/
theorem isIso_of_isClosedImmersion_of_finrank_eq {Y Y' S : Scheme.{u}} (f : Y ⟶ Y')
    (g : Y' ⟶ S) (q : Y ⟶ S) (hq : f ≫ g = q) [IsClosedImmersion f] [IsFinite g] [Flat g]
    [LocallyOfFinitePresentation g] [IsFinite q] [Flat q] [LocallyOfFinitePresentation q]
    (h : Scheme.Hom.finrank q = Scheme.Hom.finrank g) : IsIso f := by
  wlog hS : ∃ R, S = Spec R generalizing Y Y' S
  · subst hq
    rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms Scheme)
        (S.affineCover.pullback₁ g)]
    intro i
    let u := S.affineCover.f i
    let e := pullbackRightPullbackFstIso g u f
    refine this (pullback.snd f (pullback.fst g u)) (pullback.snd g u)
      (e.hom ≫ pullback.snd (f ≫ g) u) (pullbackRightPullbackFstIso_hom_snd g u f).symm ?_
      ⟨_, rfl⟩
    ext y
    rw [Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_pullback_snd,
      Scheme.Hom.finrank_pullback_snd, h]
  obtain ⟨R, rfl⟩ := hS
  wlog hY' : ∃ A, Y' = Spec A generalizing Y'
  · have _hY' : IsAffine Y' := isAffine_of_isAffineHom g
    rw [← isIso_comp_right_iff f Y'.isoSpec.hom]
    refine this (f ≫ Y'.isoSpec.hom) (Y'.isoSpec.inv ≫ g) (by simpa using hq) ?_ ⟨_, rfl⟩
    rw [Scheme.Hom.finrank_comp_left_of_isIso, h]
  obtain ⟨A, rfl⟩ := hY'
  wlog hY : ∃ A', Y = Spec A' generalizing Y
  · have _hY : IsAffine Y := isAffine_of_isAffineHom q
    rw [← isIso_comp_left_iff Y.isoSpec.inv]
    refine this (Y.isoSpec.inv ≫ q) (Y.isoSpec.inv ≫ f) (by simp [hq]) ?_ ⟨_, rfl⟩
    rw [Scheme.Hom.finrank_comp_left_of_isIso, h]
  obtain ⟨A', rfl⟩ := hY
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  obtain rfl : q = Spec.map (ψ ≫ φ) := by rw [← hq, Spec.map_comp]
  have hφ : Function.Surjective φ := by
    have h₁ := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map φ)).2
    have e : φ = (Scheme.ΓSpecIso A).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso A').hom := by
      simp
    rw [e]
    change Function.Surjective (⇑(Scheme.ΓSpecIso A').hom.hom ∘ ⇑(Spec.map φ).appTop.hom ∘
      ⇑(Scheme.ΓSpecIso A).inv.hom)
    exact (ConcreteCategory.bijective_of_isIso _).2.comp
      (h₁.comp (ConcreteCategory.bijective_of_isIso _).2)
  simp only [IsFinite.SpecMap_iff, Flat.SpecMap_iff, LocallyOfFinitePresentation.SpecMap_iff]
    at *
  rw [Scheme.Hom.finrank_SpecMap_eq_finrank ‹_› ‹_›,
    Scheme.Hom.finrank_SpecMap_eq_finrank ‹_› ‹_›] at h
  let := ψ.hom.toAlgebra
  let := (ψ ≫ φ).hom.toAlgebra
  let φl : A →ₗ[R] A' :=
    { toFun := φ.hom
      map_add' := map_add φ.hom
      map_smul' := fun r a => by
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
  have : Module.Finite R A := ‹ψ.hom.Finite›
  have : Module.Flat R A := ‹ψ.hom.Flat›
  have : Module.Finite R A' := ‹(ψ ≫ φ).hom.Finite›
  have : Module.Flat R A' := ‹(ψ ≫ φ).hom.Flat›
  have : Algebra.FinitePresentation R A' := ‹(ψ ≫ φ).hom.FinitePresentation›
  have : Module.FinitePresentation R A' :=
    Module.FinitePresentation.of_finite_of_finitePresentation R A'
  have hinj := injective_of_surjective_of_rankAtStalk_eq φl hφ (by
    rw [← RingHom.algebraMap_toAlgebra ψ.hom, ← RingHom.algebraMap_toAlgebra (ψ ≫ φ).hom,
      RingHom.finrank_algebraMap, RingHom.finrank_algebraMap] at h
    exact h.symm)
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨hinj, hφ⟩
  infer_instance

section Model

variable (p)

/-- For `p` finite, flat and finitely presented of constant rank `n`, all of `S ×_B X` is a
length-`n` family. -/
lemma isLengthSubschemeFamily_top [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (hp : ∀ b, Scheme.Hom.finrank p b = n) {S : Scheme.{u}} (s : S ⟶ B) :
    IsLengthSubschemeFamily p s n ⊤ :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, fun t => by
    rw [Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_pullback_fst, hp]⟩

/-- For `p` finite, flat and finitely presented of constant rank `n`, the only length-`n` family
in `S ×_B X` is `S ×_B X` itself. -/
lemma eq_top_of_isLengthSubschemeFamily [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (hp : ∀ b, Scheme.Hom.finrank p b = n) {S : Scheme.{u}} (s : S ⟶ B)
    {Z : Subobject (pullback s p)} (hZ : IsLengthSubschemeFamily p s n Z) : Z = ⊤ := by
  obtain ⟨⟨_, _, _, _⟩, hrank⟩ := hZ
  have := isIso_of_isClosedImmersion_of_finrank_eq Z.arrow (pullback.fst s p) _ rfl (by
    ext t
    rw [hrank, Scheme.Hom.finrank_pullback_fst, hp])
  exact Subobject.eq_top_of_isIso_arrow Z

variable {S : Scheme.{u}} (s : S ⟶ B) (f : S ⟶ X) (hf : f ≫ p = s)

/-- The graph `S ⟶ S ×_B X` of `f : S ⟶ X` over `B`. -/
noncomputable def graph : S ⟶ pullback s p :=
  pullback.lift (𝟙 S) f (by simp [hf])

@[reassoc (attr := simp)]
lemma graph_fst : graph p s f hf ≫ pullback.fst s p = 𝟙 S := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma graph_snd : graph p s f hf ≫ pullback.snd s p = f := pullback.lift_snd _ _ _

instance : Mono (graph p s f hf) := mono_of_mono_fac (graph_fst p s f hf)

/-- `f × id_X : S ×_B X ⟶ X ×_B X`. -/
noncomputable def prodMap : pullback s p ⟶ pullback p p :=
  pullback.map s p p p f (𝟙 X) (𝟙 B) (by simp [hf]) (by simp)

/-- The graph of `f` is the pullback of the diagonal along `f × id_X`. -/
lemma graph_isPullback :
    IsPullback f (graph p s f hf) (pullback.diagonal p) (prodMap p s f hf) := by
  have w : f ≫ pullback.diagonal p = graph p s f hf ≫ prodMap p s f hf := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id, prodMap,
        pullback.lift_fst, graph_fst_assoc]
    · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, prodMap,
        pullback.lift_snd, Category.comp_id, graph_snd]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ w) (PullbackCone.IsLimit.mk w
    (fun c => c.snd ≫ pullback.fst s p) (fun c => ?_) (fun c => ?_) (fun c m _ hm => ?_))
  all_goals
    have h₁ := congrArg (· ≫ pullback.fst p p) c.condition
    have h₂ := congrArg (· ≫ pullback.snd p p) c.condition
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, prodMap,
      pullback.lift_fst, pullback.lift_snd, Category.comp_id] at h₁ h₂
  · simp [h₁]
  · ext
    · simp
    · simp [← h₁, h₂]
  · rw [← hm]
    simp

/-- A map `S ⟶ X` over `B` is determined by the subobject its graph spans. -/
lemma eq_of_mk_graph_eq (f' : S ⟶ X) (hf' : f' ≫ p = s)
    (h : Subobject.mk (graph p s f hf) = Subobject.mk (graph p s f' hf')) : f = f' := by
  have e := Subobject.ofMkLEMk_comp h.le
  have he : Subobject.ofMkLEMk _ _ h.le = 𝟙 S := by
    have := congrArg (· ≫ pullback.fst s p) e
    simp only [Category.assoc, graph_fst, Category.comp_id] at this
    exact this
  rw [he, Category.id_comp] at e
  exact (by simpa using congrArg (· ≫ pullback.snd s p) e : f' = f).symm

variable [IsSeparated p]

/-- The diagonal `X ↪ X ×_B X`, a length-`1` family over `X`. -/
noncomputable def diagonalFamily : Subobject (pullback p p) :=
  Subobject.mk (pullback.diagonal p)

lemma isLengthSubschemeFamily_diagonal : IsLengthSubschemeFamily p p 1 (diagonalFamily p) := by
  have ha : (diagonalFamily p).arrow ≫ pullback.fst p p =
      (Subobject.underlyingIso (pullback.diagonal p)).hom := by
    simp only [diagonalFamily, ← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc,
      pullback.diagonal_fst, Category.comp_id]
  have : IsIso ((diagonalFamily p).arrow ≫ pullback.fst p p) := by
    rw [ha]
    exact (Subobject.underlyingIso (pullback.diagonal p)).isIso_hom
  refine ⟨⟨?_, inferInstance, inferInstance, inferInstance⟩,
    fun t => congrFun (Scheme.Hom.finrank_eq_one_of_isIso _) t⟩
  simp only [diagonalFamily, ← Subobject.underlyingIso_hom_comp_eq_mk]
  infer_instance

variable [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]

/-- The universal property of `(X, Δ, ⊤)` for `p` of constant rank `2`: a nested pair of
families of lengths `1` and `2` over `s : S ⟶ B` is classified by a unique `S ⟶ X` over `B`. -/
theorem existsUnique_classifying_one (hp : ∀ b, Scheme.Hom.finrank p b = 2) (S : Scheme.{u})
    (s : S ⟶ B) (Z Z' : Subobject (pullback s p)) (_ : Z ≤ Z')
    (hZ : IsLengthSubschemeFamily p s 1 Z) (hZ' : IsLengthSubschemeFamily p s (1 + 1) Z') :
    ∃! f : {f : S ⟶ X // f ≫ p = s},
      (Subobject.pullback (prodMap p s f.1 f.2)).obj (diagonalFamily p) = Z ∧
      (Subobject.pullback (prodMap p s f.1 f.2)).obj ⊤ = Z' := by
  have hZ'top := eq_top_of_isLengthSubschemeFamily p hp s hZ'
  obtain ⟨⟨-, hfin, hflat, -⟩, hrank⟩ := hZ
  have : IsIso (Z.arrow ≫ pullback.fst s p) :=
    (Scheme.Hom.isIso_iff_finrank_eq _).mpr (funext hrank)
  let g := Z.arrow ≫ pullback.fst s p
  have hσ : (inv g ≫ Z.arrow) ≫ pullback.fst s p = 𝟙 S := by simp [g]
  let f : S ⟶ X := inv g ≫ Z.arrow ≫ pullback.snd s p
  have hf : f ≫ p = s := calc
    f ≫ p = ((inv g ≫ Z.arrow) ≫ pullback.fst s p) ≫ s := by
      simp only [f, Category.assoc, pullback.condition]
    _ = s := by rw [hσ, Category.id_comp]
  have hgraph : graph p s f hf = inv g ≫ Z.arrow := by
    ext
    · simp [hσ]
    · simp [f]
  have hZeq : Z = Subobject.mk (graph p s f hf) :=
    Subobject.eq_mk_of_comm _ (asIso g) (by rw [hgraph]; simp [g])
  refine ⟨⟨f, hf⟩, ⟨?_, ?_⟩, fun ⟨f', hf'⟩ ⟨h', _⟩ => ?_⟩
  · rw [diagonalFamily, Subobject.pullback_obj_mk (graph_isPullback p s f hf), hZeq]
  · rw [Subobject.pullback_top, hZ'top]
  · rw [diagonalFamily, Subobject.pullback_obj_mk (graph_isPullback p s f' hf'), hZeq] at h'
    exact Subtype.ext (eq_of_mk_graph_eq p s f' hf' f hf h')

/-- The nested Hilbert scheme `X^{[1,2]} = X` of a separated, finite, flat and finitely
presented `p` of constant rank `2`, with universal pair `Δ ⊆ ⊤ ↪ X ×_B X`. -/
noncomputable def ofFinrankEqTwo (hp : ∀ b, Scheme.Hom.finrank p b = 2) :
    NestedHilbertScheme p 1 where
  carrier := X
  toBase := p
  small := diagonalFamily p
  large := ⊤
  small_le_large := le_top
  isLengthSubschemeFamily_small := isLengthSubschemeFamily_diagonal p
  isLengthSubschemeFamily_large := isLengthSubschemeFamily_top p hp p
  existsUnique_classifying := existsUnique_classifying_one p hp

end Model

section TwoPoints

variable (k : Type u) [Field k]

/-- The structure morphism `Spec (k × k) ⟶ Spec k` of two reduced `k`-points. -/
noncomputable def twoPointsToPoint : Spec (CommRingCat.of (k × k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))

instance : IsFinite (twoPointsToPoint k) := by
  rw [twoPointsToPoint, IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  infer_instance

instance : Flat (twoPointsToPoint k) := by
  rw [twoPointsToPoint, Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  infer_instance

instance : LocallyOfFinitePresentation (twoPointsToPoint k) := by
  rw [twoPointsToPoint, LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom,
    RingHom.finitePresentation_algebraMap]
  infer_instance

instance : IsSeparated (twoPointsToPoint k) :=
  inferInstanceAs (IsSeparated (Spec.map _))

lemma finrank_twoPointsToPoint (b : Spec (CommRingCat.of k)) :
    Scheme.Hom.finrank (twoPointsToPoint k) b = 2 := by
  refine (Scheme.Hom.finrank_SpecMap_algebraMap k (k × k) b).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank k (k × k) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- The nested Hilbert scheme `X^{[1,2]} = X` of the two-point scheme `X = Spec (k × k)` over
`Spec k`: carrier `X`, universal pair `Δ ⊆ X ×_k X`. The small family `Δ ≅ X` is nonempty and
`Z'` is forced to be all of `S ×_k X`, so the containment is a real constraint. -/
noncomputable def twoPoints : NestedHilbertScheme (twoPointsToPoint k) 1 :=
  ofFinrankEqTwo (twoPointsToPoint k) (finrank_twoPointsToPoint k)

/-- Non-degeneracy of the model: the universal length-`1` family of `(Spec (k × k))^{[1,2]}`
is nonempty. -/
theorem nonempty_small_twoPoints : Nonempty ((twoPoints k).small : Scheme.{u}) := by
  let x : Spec (CommRingCat.of (k × k)) := Classical.arbitrary _
  exact ⟨(Subobject.underlyingIso (pullback.diagonal (twoPointsToPoint k))).inv x⟩

/-- For `X = Spec (k × k)` over `Spec k`, every nested Hilbert scheme `X^{[1,2]}` has
carrier isomorphic to `X` over `Spec k`. -/
theorem exists_iso_twoPoints (N : NestedHilbertScheme (twoPointsToPoint k) 1) :
    ∃ e : N.carrier ≅ Spec (CommRingCat.of (k × k)), e.hom ≫ twoPointsToPoint k = N.toBase :=
  N.exists_iso_carrier (twoPoints k)

end TwoPoints

end NestedHilbertScheme

end AlgebraicGeometry

