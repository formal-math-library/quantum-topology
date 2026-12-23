import Canon.AlgebraicTopology.Spectrum.Cyclotomic.Genuine

universe u

open CategoryTheory Simplicial

noncomputable section

namespace OrthogonalSpectrum.CyclotomicGenuineSanity

open OrthogonalCyclotomicSpectrum

/-- Stable equivalences are closed under composition. -/
theorem stable_comp {X Y Z : OrthogonalSpectrum.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : stableEquivalences f) (hg : stableEquivalences g) : stableEquivalences (f ≫ g) := by
  intro E hE
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  exact (hf E hE).comp (hg E hE)

/-- If `f` and `f ≫ g` are stable equivalences, so is `g`. -/
theorem stable_cancel_left {X Y Z : OrthogonalSpectrum.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : stableEquivalences f) (hfg : stableEquivalences (f ≫ g)) : stableEquivalences g := by
  intro E hE
  have h := hfg E hE
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at h
  exact (Function.Bijective.of_comp_iff' (hf E hE) _).1 h

/-- If `g` and `f ≫ g` are stable equivalences, so is `f`. -/
theorem stable_cancel_right {X Y Z : OrthogonalSpectrum.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : stableEquivalences (f ≫ g)) (hg : stableEquivalences g) : stableEquivalences f := by
  intro E hE
  have h := hfg E hE
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at h
  exact (Function.Bijective.of_comp_iff (fun k => _ ≫ k) (hg E hE)).1 h

/-- `F`-equivalences are closed under composition. -/
theorem fEquivalence_comp {X Y Z : CircleSpectrum.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : fEquivalence f) (hg : fEquivalence g) : fEquivalence (f ≫ g) := by
  intro H hH K
  change stableEquivalences ((geometricFixedPointsAt K).map
    ((Action.res _ H.subtype).map (f.hom ≫ g.hom)))
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact stable_comp (hf H hH K) (hg H hH K)

/-- If `f` and `f ≫ g` are `F`-equivalences, so is `g`. -/
theorem fEquivalence_cancel_left {X Y Z : CircleSpectrum.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : fEquivalence f) (hfg : fEquivalence (f ≫ g)) : fEquivalence g := by
  intro H hH K
  have h := hfg H hH K
  change stableEquivalences ((geometricFixedPointsAt K).map
    ((Action.res _ H.subtype).map (f.hom ≫ g.hom))) at h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  exact stable_cancel_left (hf H hH K) h

/-- If `g` and `f ≫ g` are `F`-equivalences, so is `f`. -/
theorem fEquivalence_cancel_right {X Y Z : CircleSpectrum.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : fEquivalence (f ≫ g)) (hg : fEquivalence g) : fEquivalence f := by
  intro H hH K
  have h := hfg H hH K
  change stableEquivalences ((geometricFixedPointsAt K).map
    ((Action.res _ H.subtype).map (f.hom ≫ g.hom))) at h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  exact stable_cancel_right h (hg H hH K)

/-- Isomorphisms of orthogonal `T`-spectra are `F`-equivalences. -/
theorem fEquivalence_of_isIso {X Y : CircleSpectrum.{u}} (f : X ⟶ Y) [IsIso f] :
    fEquivalence f := by
  intro H _ K
  have : IsIso f.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map f))
  exact MorphismProperty.of_isIso _ _

/-- Transport of a structure map along `n = n'`. -/
theorem eqToHom_frob {Φ : CyclotomicGeometricFixedPoints.{u}}
    (X : OrthogonalCyclotomicSpectrum Φ) {n n' : ℕ+} (hn : n = n')
    (h : (Φ.obj n).obj X.X = (Φ.obj n').obj X.X) : eqToHom h ≫ X.frob n' = X.frob n := by
  subst hn
  simp only [eqToHom_refl, Category.id_comp]

/-- `C_1` is trivial: `μ : Φ^{C_n}_U Φ^{C_1}_U X ⟶ Φ^{C_n}_U X` is an isomorphism (not merely an
`F`-equivalence).
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
theorem isIso_μ_one_left (Φ : CyclotomicGeometricFixedPoints.{u}) (n : ℕ+)
    (X : CircleSpectrum.{u}) : IsIso ((Φ.μ 1 n).app X) := by
  have : IsIso ((Φ.obj n).map (Φ.unitIso.inv.app X) ≫ (Φ.μ 1 n).app X) := by
    rw [Φ.μ_one_left n X]
    infer_instance
  exact IsIso.of_isIso_comp_left ((Φ.obj n).map (Φ.unitIso.inv.app X)) _

/-- `C_1` is trivial: `μ : Φ^{C_1}_U Φ^{C_n}_U X ⟶ Φ^{C_n}_U X` is an isomorphism.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
theorem isIso_μ_one_right (Φ : CyclotomicGeometricFixedPoints.{u}) (n : ℕ+)
    (X : CircleSpectrum.{u}) : IsIso ((Φ.μ n 1).app X) := by
  have : IsIso (Φ.unitIso.inv.app ((Φ.obj n).obj X) ≫ (Φ.μ n 1).app X) := by
    rw [Φ.μ_one_right n X]
    infer_instance
  exact IsIso.of_isIso_comp_left (Φ.unitIso.inv.app ((Φ.obj n).obj X)) _

/-- `Φ^{C_n}_U` is homotopical on underlying spectra: if the classical geometric fixed points
`Φ^{C_n}` of `f` are a stable equivalence, so is the underlying map of `Φ^{C_n}_U f` (false for
a family not tied to the geometric fixed points, e.g. `Φ^{C_n}_U = id`).
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
theorem map_stable_of_classical (Φ : CyclotomicGeometricFixedPoints.{u}) (n : ℕ+)
    (H : Subgroup Circle) [Finite H] (hH : ∀ z, z ∈ H ↔ z ^ (n : ℕ) = 1)
    (Ψ : GeometricFixedPoints.{u} H) {X Y : CircleSpectrum.{u}} (f : X ⟶ Y)
    (hf : stableEquivalences (Ψ.functor.map ((Action.res _ H.subtype).map f.hom))) :
    stableEquivalences ((Φ.obj n).map f).hom.hom := by
  obtain ⟨M, a, b, hab⟩ := Φ.comparison n H hH Ψ
  have hM : stableEquivalences (M.map f) := by
    refine stable_cancel_left (hab X).1 ?_
    rw [← a.naturality f]
    exact stable_comp hf (hab Y).1
  have key : stableEquivalences
      ((Φ.obj n ⋙ ObjectProperty.ι _ ⋙ Action.forget _ Circle).map f ≫ b.app Y) := by
    rw [b.naturality f]
    exact stable_comp (hab X).2 hM
  exact stable_cancel_right key (hab Y).2

/-- `Φ^{C_1}_U ≅ id` alone makes `Φ^{C_1}_U` preserve `F`-equivalences (the `n = 1` case of
`map_fEquivalence`, derived without it).
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
theorem obj_one_map_fEquivalence (Φ : CyclotomicGeometricFixedPoints.{u})
    {X Y : CircleSpectrum.{u}} (f : X ⟶ Y) (hf : fEquivalence f) :
    fEquivalence ((Φ.obj 1).map f) := by
  rw [← NatIso.naturality_2 Φ.unitIso f]
  exact fEquivalence_comp (fEquivalence_of_isIso _) (fEquivalence_comp hf (fEquivalence_of_isIso _))

/-- The composite `Φ_n ∘ Φ^{C_n}_U(Φ_m) : Φ^{C_n}_U Φ^{C_m}_U X ⟶ X` is an `F`-equivalence.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
theorem map_frob_comp_frob_fEquivalence {Φ : CyclotomicGeometricFixedPoints.{u}}
    (X : OrthogonalCyclotomicSpectrum Φ) (m n : ℕ+) :
    fEquivalence ((Φ.obj n).map (X.frob m) ≫ X.frob n) := by
  rw [X.frob_comm]
  exact fEquivalence_comp (Φ.μ_fEquivalence m n X.X) (X.frob_fEquivalence (m * n))

/-- The degree-one structure map `ψ = Φ_1 ∘ (X ≅ Φ^{C_1}_U X) : X ⟶ X` is idempotent.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
theorem frobOne_idempotent {Φ : CyclotomicGeometricFixedPoints.{u}}
    (X : OrthogonalCyclotomicSpectrum Φ) :
    (Φ.unitIso.inv.app X.X ≫ X.frob 1) ≫ (Φ.unitIso.inv.app X.X ≫ X.frob 1) =
      Φ.unitIso.inv.app X.X ≫ X.frob 1 := by
  have hnat : X.frob 1 ≫ Φ.unitIso.inv.app X.X =
      Φ.unitIso.inv.app ((Φ.obj 1).obj X.X) ≫ (Φ.obj 1).map (X.frob 1) :=
    Φ.unitIso.inv.naturality (X.frob 1)
  have key : X.frob 1 ≫ Φ.unitIso.inv.app X.X ≫ X.frob 1 = X.frob 1 := by
    rw [← Category.assoc, hnat, Category.assoc, X.frob_comm, reassoc_of% (Φ.μ_one_right 1 X.X)]
    exact eqToHom_frob X (mul_one 1).symm _
  simp only [Category.assoc, key]

/-- A map of orthogonal cyclotomic spectra commutes with the degree-one maps `ψ` of source and
target.
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
theorem hom_comm_frobOne {Φ : CyclotomicGeometricFixedPoints.{u}}
    {A B : OrthogonalCyclotomicSpectrum Φ} (f : A ⟶ B) :
    (Φ.unitIso.inv.app A.X ≫ A.frob 1) ≫ Hom.hom f =
      Hom.hom f ≫ (Φ.unitIso.inv.app B.X ≫ B.frob 1) := by
  have hnat : Hom.hom f ≫ Φ.unitIso.inv.app B.X =
      Φ.unitIso.inv.app A.X ≫ (Φ.obj 1).map (Hom.hom f) :=
    Φ.unitIso.inv.naturality (Hom.hom f)
  simp only [Category.assoc]
  rw [← Hom.comm f 1, ← reassoc_of% hnat]

/-- An equivalence of orthogonal cyclotomic spectra is a stable equivalence on the geometric fixed
points `Φ^H` of every finite `H ⊆ T` (false for underlying stable equivalences).
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
theorem equivalences_geometricFixedPoints {Φ : CyclotomicGeometricFixedPoints.{u}}
    {A B : OrthogonalCyclotomicSpectrum Φ} (f : A ⟶ B) (hf : equivalences Φ f)
    (H : Subgroup Circle) [Finite H] :
    stableEquivalences ((geometricFixedPointsAt (⊤ : Subgroup H)).map
      ((Action.res _ H.subtype).map (Hom.hom f).hom)) :=
  hf H inferInstance ⊤

/-- `Φ^{C_n}_U` of an equivalence of orthogonal cyclotomic spectra is an `F`-equivalence
(Proposition II.2.12; false for a family not preserving `F`-equivalences).
Catalogue: ht-def-cyclotomic-spectrum-hesselholt-madsen-point-set-model. -/
theorem equivalences_map_fEquivalence {Φ : CyclotomicGeometricFixedPoints.{u}}
    {A B : OrthogonalCyclotomicSpectrum Φ} (f : A ⟶ B) (hf : equivalences Φ f) (n : ℕ+) :
    fEquivalence ((Φ.obj n).map (Hom.hom f)) :=
  Φ.map_fEquivalence n _ hf

/-- The equivalences of orthogonal cyclotomic spectra satisfy two-out-of-three: if two of `f`,
`g`, `f ≫ g` are equivalences, so is the third.
Catalogue: ht-def-genuine-cyclotomic-spectra. -/
theorem equivalences_hasTwoOutOfThreeProperty (Φ : CyclotomicGeometricFixedPoints.{u}) :
    (equivalences Φ).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := fEquivalence_comp hf hg
  of_postcomp _ _ hg hfg := fEquivalence_cancel_right hfg hg
  of_precomp _ _ hf hfg := fEquivalence_cancel_left hf hfg

/-- `N(CycSp^O) ⟶ CycSp^gen` inverts `g` whenever `f` and `f ≫ g` are equivalences of
orthogonal cyclotomic spectra.
Catalogue: ht-def-genuine-cyclotomic-spectra. -/
theorem loc_inverts_of_comp {Φ : CyclotomicGeometricFixedPoints.{u}}
    (L : GenuineCyclotomicSpectra Φ) {A B C : OrthogonalCyclotomicSpectrum Φ} (f : A ⟶ B)
    (g : B ⟶ C) (hf : equivalences Φ f) (hfg : equivalences Φ (f ≫ g)) :
    L.obj.IsInvertibleEdge
      (L.loc.app _ (ComposableArrows.mk₁ g : (nerve (OrthogonalCyclotomicSpectrum Φ)) _⦋1⦌)) :=
  L.isLocalization.1 _ ((equivalences_hasTwoOutOfThreeProperty Φ).of_precomp f g hf hfg)

/-- `N(CycSp^O) ⟶ CycSp^gen` inverts every edge whose underlying map of orthogonal `T`-spectra
is an isomorphism.
Catalogue: ht-def-genuine-cyclotomic-spectra. -/
theorem loc_inverts_of_isIso {Φ : CyclotomicGeometricFixedPoints.{u}}
    (L : GenuineCyclotomicSpectra Φ) (e : (nerve (OrthogonalCyclotomicSpectrum Φ)) _⦋1⦌)
    [IsIso (Hom.hom (e : ComposableArrows (OrthogonalCyclotomicSpectrum Φ) 1).hom)] :
    L.obj.IsInvertibleEdge (L.loc.app _ e) :=
  L.isLocalization.1 e (fEquivalence_of_isIso _)

/-- `C_1` is trivial: every vector of `U` is `C_1`-fixed, `U^{C_1} = U`.
Catalogue: ht-con-the-complete-t-universe-used-for-thh-s-cyclotomic-structure. -/
theorem circleUniverseFixed_one : circleUniverseFixed 1 = ⊤ :=
  eq_top_iff.2 fun _ _ _ hk => absurd hk (by simp)

/-- `C_{1,0} ⊄ U^{C_2}`: `-1 ∈ C_2` acts on `C_{1,i}` by `-1`.
Catalogue: ht-con-the-complete-t-universe-used-for-thh-s-cyclotomic-structure. -/
theorem single_one_not_mem_circleUniverseFixed_two :
    CircleUniverse.single (1, 0) 1 ∉ circleUniverseFixed 2 := by
  intro h
  have h' := h ((1 : ℤ), (0 : ℕ)) (by norm_num)
  change (Pi.single ((1 : ℤ), (0 : ℕ)) (1 : ℂ) : ℤ × ℕ → ℂ) (1, 0) = 0 at h'
  simp only [Pi.single_eq_same, one_ne_zero] at h'

end OrthogonalSpectrum.CyclotomicGenuineSanity

