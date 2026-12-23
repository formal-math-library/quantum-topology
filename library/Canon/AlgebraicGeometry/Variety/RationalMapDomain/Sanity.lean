import Canon.AlgebraicGeometry.Variety.RationalMapDomain
import Mathlib.AlgebraicGeometry.Normalization

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {S X Y : Scheme.{u}}

/-- The rational map of an `S`-morphism `g : X ⟶ Y` is defined on all of `X`.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RR; [EGA I, 7.2.1].
Catalogue: nt-def-domain-of-definition. -/
theorem Scheme.Hom.domainOver_toRationalMap [X.Over S] [Y.Over S] (g : X ⟶ Y) [g.IsOver S] :
    g.toRationalMap.domainOver S = ⊤ :=
  top_le_iff.mp (le_sSup ⟨g.toPartialMap, inferInstance, rfl, rfl⟩)

/-- A rational map with no `S`-morphism in its class has empty `S`-domain of definition.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RR; [EGA I, 7.2.1].
Catalogue: nt-def-domain-of-definition. -/
theorem Scheme.RationalMap.domainOver_eq_bot [X.Over S] [Y.Over S] (f : X ⤏ Y)
    (hf : ¬ f.IsOver S) : f.domainOver S = ⊥ :=
  sSup_eq_bot.mpr fun _ ⟨g, hgS, hg, _⟩ ↦ absurd ⟨⟨g, hgS, hg⟩⟩ hf

/-- For `X` reduced and `S` separated, the domain of definition of an `S`-rational map is Mathlib's
domain `RationalMap.domain`, the union over all representatives.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RR; [EGA I, 7.2.1].
Catalogue: nt-def-domain-of-definition. -/
theorem Scheme.RationalMap.domainOver_eq_domain [X.Over S] [Y.Over S] [IsReduced X]
    [S.IsSeparated] (f : X ⤏ Y) [f.IsOver S] : f.domainOver S = f.domain := by
  apply le_antisymm
  · exact sSup_le_sSup fun U ⟨g, _, hg, hU⟩ ↦ ⟨g, hg, hU⟩
  · refine sSup_le ?_
    rintro U ⟨g, hg, hU⟩
    have : g.toRationalMap.IsOver S := by rw [hg]; infer_instance
    exact le_sSup ⟨g, PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp this, hg, hU⟩

/-- On a reduced scheme every topologically dense open is schematically dense, so pseudo-morphisms
only differ from rational maps for non-reduced `X`.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14, and Tag 01RA, Lemmas 29.7.5 and 29.7.8.
Catalogue: nt-def-pseudo-morphism. -/
theorem Scheme.isSchematicallyDense_of_dense [IsReduced X] {U : X.Opens}
    (hU : Dense (U : Set X)) : X.IsSchematicallyDense U := by
  intro V s t hst
  rw [← sub_eq_zero]
  apply eq_zero_of_basicOpen_eq_bot
  have h0 : X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op (s - t) = 0 := by
    rw [map_sub, hst, sub_self]
  have h := X.basicOpen_res (s - t) (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
  rw [h0, Scheme.basicOpen_zero] at h
  by_contra hne
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne
  obtain ⟨y, hyD, hyU⟩ := hU.inter_open_nonempty _ (X.basicOpen (s - t)).isOpen ⟨x, hx⟩
  have hy : y ∈ U ⊓ V ⊓ X.basicOpen (s - t) := ⟨⟨hyU, X.basicOpen_le (s - t) hyD⟩, hyD⟩
  rw [← h] at hy
  simp at hy

/-- If the basic open `D(f)` of a global function `f` is schematically dense, then `f` is not a
zero divisor. On `Spec ℤ[x]/(x², 2x)` the open `D(2)` is dense but `2x = 0`, so a dense open need
not be schematically dense.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14; Tonini, Stacks of ramified Galois covers,
arXiv:1307.1116, Proposition 2.2.2.
Catalogue: nt-def-pseudo-morphism. -/
theorem Scheme.IsSchematicallyDense.eq_zero_of_mul_eq_zero {f : Γ(X, ⊤)}
    (hf : X.IsSchematicallyDense (X.basicOpen f)) (a : Γ(X, ⊤)) (ha : a * f = 0) : a = 0 := by
  have hρ : X.presheaf.map (homOfLE (inf_le_right : X.basicOpen f ⊓ ⊤ ≤ ⊤)).op =
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op ≫
        X.presheaf.map (homOfLE (inf_le_left : X.basicOpen f ⊓ ⊤ ≤ X.basicOpen f)).op := by
    rw [← Functor.map_comp]; rfl
  have hu : IsUnit (X.presheaf.map (homOfLE (inf_le_left : X.basicOpen f ⊓ ⊤ ≤ X.basicOpen f)).op
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f)) :=
    (X.toRingedSpace.isUnit_res_basicOpen f).map
      (X.presheaf.map (homOfLE (inf_le_left : X.basicOpen f ⊓ ⊤ ≤ X.basicOpen f)).op).hom
  apply hf ⊤
  rw [hρ, CategoryTheory.comp_apply, map_zero]
  apply hu.mul_left_eq_zero.mp
  rw [← map_mul, ← map_mul, ha, map_zero, map_zero]

/-- There is no pseudo-morphism from a nonempty scheme to the empty scheme: a schematically dense
open of a nonempty scheme is nonempty.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14, and Tag 01RA, Lemmas 29.7.5 and 29.7.8.
Catalogue: nt-def-pseudo-morphism. -/
theorem Scheme.PseudoMorphism.isEmpty [X.Over S] [Y.Over S] [Nonempty X] [IsEmpty Y] :
    IsEmpty (Scheme.PseudoMorphism S X Y) := by
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨p, -⟩ := Quotient.exists_rep (s := Scheme.PseudoPartialMap.setoid) φ
  by_cases h : p.domain = ⊥
  · have hsub : Subsingleton Γ(X, p.domain ⊓ ⊤) := by rw [h, bot_inf_eq]; infer_instance
    have := (p.isSchematicallyDense_domain ⊤).subsingleton
    have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
    exact false_of_nontrivial_of_subsingleton Γ(X, ⊤)
  · obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp h
    exact isEmptyElim (p.hom (⟨x, hx⟩ : p.domain))

/-- Two pairs define the same pseudo-morphism iff they agree on a schematically dense open
contained in both domains.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14, and Tag 01RA, Lemmas 29.7.5 and 29.7.8.
Catalogue: nt-def-pseudo-morphism. -/
theorem Scheme.PseudoMorphism.mk_eq_mk_iff [X.Over S] [Y.Over S]
    (f g : Scheme.PseudoPartialMap S X Y) :
    (Quotient.mk Scheme.PseudoPartialMap.setoid f : Scheme.PseudoMorphism S X Y) =
        Quotient.mk Scheme.PseudoPartialMap.setoid g ↔
      ∃ (W : X.Opens) (_ : X.IsSchematicallyDense W) (hf : W ≤ f.domain) (hg : W ≤ g.domain),
        X.homOfLE hf ≫ f.hom = X.homOfLE hg ≫ g.hom :=
  Quotient.eq

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {x : X ⟶ Spec (.of K)}

/-- A `K`-scheme with a Néron model is smooth over `K`, being the generic fibre of a smooth
`R`-scheme.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2 and Remark
2.3(1).
Catalogue: nt-def-n-ron-model-3. -/
theorem NeronModel.smooth_genericFibre (N : NeronModel R K x) : Smooth x := by
  have e : x = N.genericFibreIso.inv ≫ pullback.snd _ _ := by
    rw [← N.genericFibreIso_hom_comp, Iso.inv_hom_id_assoc]
  have := N.smooth
  rw [e]
  infer_instance

/-- Two Néron models of the same `K`-scheme are isomorphic over `R` (Yoneda, using that each is a
smooth test scheme for the other).
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2 and Remark
2.3(1).
Catalogue: nt-def-n-ron-model-3. -/
theorem NeronModel.exists_iso (A B : NeronModel R K x) :
    ∃ e : A.model ≅ B.model, e.hom ≫ B.toBase = A.toBase := by
  have key : ∀ (P Q : NeronModel R K x) (a : P.model ⟶ Q.model) (b : Q.model ⟶ P.model)
      (ha : a ≫ Q.toBase = P.toBase) (hb : b ≫ P.toBase = Q.toBase),
      pullback.map _ _ _ _ a (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ha]) (by simp) ≫
        Q.genericFibreIso.hom = P.genericFibreIso.hom →
      pullback.map _ _ _ _ b (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hb]) (by simp) ≫
        P.genericFibreIso.hom = Q.genericFibreIso.hom →
      a ≫ b = 𝟙 _ := by
    intro P Q a b ha hb hae hbe
    obtain ⟨c, -, hc⟩ := P.existsUnique_extension P.model P.toBase P.smooth
      P.genericFibreIso.hom P.genericFibreIso_hom_comp
    refine (hc _ ⟨by rw [Category.assoc, hb, ha], ?_⟩).trans
      (hc _ ⟨Category.id_comp _, ?_⟩).symm
    · conv_rhs => rw [← hae, ← hbe]
      simp only [← Category.assoc]
      congr 1
      rw [pullback.map_comp]
      simp only [Category.comp_id]
    · conv_rhs => rw [← Category.id_comp P.genericFibreIso.hom]
      congr 1
      ext <;> simp
  obtain ⟨f, ⟨hf, hfe⟩, -⟩ := B.existsUnique_extension A.model A.toBase A.smooth
    A.genericFibreIso.hom A.genericFibreIso_hom_comp
  obtain ⟨g, ⟨hg, hge⟩, -⟩ := A.existsUnique_extension B.model B.toBase B.smooth
    B.genericFibreIso.hom B.genericFibreIso_hom_comp
  exact ⟨⟨f, g, key A B f g hf hg hfe hge, key B A g f hg hf hge hfe⟩, hf⟩

/-- The degenerate Néron model: the point `Spec ℚ` (the zero abelian variety over `ℚ`) has Néron
model `Spec ℤ` over `ℤ`, since `Spec ℤ` is terminal among `ℤ`-schemes.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2.
Catalogue: nt-def-n-ron-model-3. -/
noncomputable def NeronModel.pointSpecRat : NeronModel ℤ ℚ (𝟙 (Spec (.of ℚ))) where
  model := Spec (.of ℤ)
  toBase := 𝟙 _
  smooth := inferInstance
  genericFibreIso := asIso (pullback.snd (𝟙 _) _)
  genericFibreIso_hom_comp := Category.comp_id _
  existsUnique_extension T t _ h hh := by
    refine ⟨t, ⟨Category.comp_id t, ?_⟩, fun g ⟨w, _⟩ ↦ by simpa using w⟩
    rw [← Category.comp_id h, hh]
    simp only [asIso_hom, pullback.lift_snd, Category.comp_id]

/-- Degenerate case: the point `Spec ℚ` (the zero abelian variety over `ℚ = Frac ℤ`) has a Néron
model over `ℤ`, namely `Spec ℤ`.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2.
Catalogue: nt-def-n-ron-model-3. -/
theorem NeronModel.nonempty_point : Nonempty (NeronModel ℤ ℚ (𝟙 (Spec (.of ℚ)))) :=
  ⟨NeronModel.pointSpecRat⟩

section Inversion

/-- The affine line `𝔸¹_ℚ = Spec ℚ[x]` as a scheme over `Spec ℚ`. -/
@[instance_reducible]
noncomputable def affineLineOverRat : (Spec (.of (Polynomial ℚ))).Over (Spec (.of ℚ)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))⟩

attribute [local instance] affineLineOverRat

/-- The `ℚ`-algebra map `ℚ[x] → ℚ[x, 1/x]`, `x ↦ 1/x`. -/
noncomputable def affineLineInvAlgHom :
    Polynomial ℚ →ₐ[ℚ] Localization.Away (Polynomial.X : Polynomial ℚ) :=
  Polynomial.aeval (IsLocalization.Away.invSelf (Polynomial.X : Polynomial ℚ))

/-- The basic open `D(x) = 𝔸¹_ℚ ∖ {0}` of `𝔸¹_ℚ`. -/
noncomputable def affineLineBasicOpenX : (Spec (.of (Polynomial ℚ))).Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ)

/-- The basic open `D(x)` of `𝔸¹_ℚ` is dense.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14; Tonini, Stacks of ramified Galois covers,
arXiv:1307.1116, Proposition 2.2.2.
Catalogue: nt-def-pseudo-morphism. -/
theorem dense_affineLineBasicOpenX :
    Dense (affineLineBasicOpenX : Set (Spec (.of (Polynomial ℚ)))) := by
  have : IrreducibleSpace (PrimeSpectrum (Polynomial ℚ)) := inferInstance
  refine IsOpen.dense affineLineBasicOpenX.isOpen ?_
  have hX : PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ) ≠ ⊥ := by
    rw [Ne, PrimeSpectrum.basicOpen_eq_bot_iff]
    exact fun h ↦ Polynomial.X_ne_zero h.eq_zero
  exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hX

/-- The inversion `x ↦ 1/x` on `D(x) ⊆ 𝔸¹_ℚ` is a morphism over `Spec ℚ`.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14; Tonini, Stacks of ramified Galois covers,
arXiv:1307.1116, Proposition 2.2.2.
Catalogue: nt-def-pseudo-morphism. -/
theorem affineLineInversion_comp_over :
    (basicOpenIsoSpecAway (R := .of (Polynomial ℚ)) Polynomial.X).hom ≫
        Spec.map (CommRingCat.ofHom affineLineInvAlgHom.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))) =
      Scheme.Opens.ι (X := Spec (.of (Polynomial ℚ))) (PrimeSpectrum.basicOpen Polynomial.X) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))) := by
  refine Eq.trans ?_
    (basicOpenIsoSpecAway_hom_SpecMap_assoc (R := .of (Polynomial ℚ)) Polynomial.X _)
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun q ↦ ?_
  simp [affineLineInvAlgHom, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ)
    (Localization.Away (Polynomial.X : Polynomial ℚ))]

/-- The inversion `x ↦ 1/x` of the affine line `𝔸¹_ℚ = Spec ℚ[x]`, a `ℚ`-morphism on the
schematically dense open `D(x)`: a pair `(D(x), x ↦ 1/x)` representing a pseudo-morphism
`𝔸¹_ℚ ⇢ 𝔸¹_ℚ` over `Spec ℚ` that is not defined at `0`.
Original citation: Poonen, Rational Points on Varieties, §3.6.
See more: Stacks Project, Tag 01RX, Remark 29.49.14 (EGA IV 20.2.1).
Catalogue: nt-def-pseudo-morphism. -/
noncomputable def inversionPseudoPartialMap :
    Scheme.PseudoPartialMap (Spec (.of ℚ)) (Spec (.of (Polynomial ℚ)))
      (Spec (.of (Polynomial ℚ))) where
  domain := affineLineBasicOpenX
  isSchematicallyDense_domain := Scheme.isSchematicallyDense_of_dense dense_affineLineBasicOpenX
  hom := (basicOpenIsoSpecAway (R := .of (Polynomial ℚ)) Polynomial.X).hom ≫
    Spec.map (CommRingCat.ofHom affineLineInvAlgHom.toRingHom)
  hom_comp_over := (Category.assoc _ _ _).trans affineLineInversion_comp_over

end Inversion

section NeronField

/-- The map `Spec k → Spec k` induced by `algebraMap k k` is the identity. -/
theorem specMap_algebraMap_self (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

instance isIso_specMap_algebraMap_self (k : Type u) [Field k] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
  rw [specMap_algebraMap_self]; infer_instance

/-- Over a field `k`, regarded as its own fraction ring, a smooth `k`-scheme `z : Z ⟶ Spec k` is
its own Néron model: the base change along `Spec k → Spec k` is the identity, so every
`k`-morphism `T ×_k k ⟶ Z` comes from a unique `k`-morphism `T ⟶ Z`.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2.
Catalogue: nt-def-n-ron-model-3. -/
noncomputable def NeronModel.ofField (k : Type u) [Field k] {Z : Scheme.{u}}
    (z : Z ⟶ Spec (.of k)) [Smooth z] : NeronModel k k z where
  model := Z
  toBase := z
  smooth := inferInstance
  genericFibreIso := asIso (pullback.fst z (Spec.map (CommRingCat.ofHom (algebraMap k k))))
  genericFibreIso_hom_comp := by
    rw [asIso_hom, pullback.condition, specMap_algebraMap_self, Category.comp_id]
  existsUnique_extension T t _ h hh := by
    have ht : inv (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap k k)))) ≫
        pullback.snd _ _ = t := by
      rw [IsIso.inv_comp_eq, pullback.condition, specMap_algebraMap_self, Category.comp_id]
    refine ⟨inv (pullback.fst _ _) ≫ h, ⟨by rw [Category.assoc, hh, ht], ?_⟩, ?_⟩
    · rw [asIso_hom, pullback.lift_fst, IsIso.hom_inv_id_assoc]
    · rintro g ⟨_, hg⟩
      rw [asIso_hom, pullback.lift_fst] at hg
      rw [IsIso.eq_inv_comp, hg]

/-- The structure morphism `𝔸¹_ℚ = Spec ℚ[x] ⟶ Spec ℚ` is smooth. -/
instance smooth_affineLineRat :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact {}

/-- The Néron model of the affine line `𝔸¹_ℚ = Spec ℚ[x]` over `R = K = ℚ`: the smooth
`ℚ`-scheme `𝔸¹_ℚ` itself, with `N(T) = 𝔸¹_ℚ(T)` for every smooth `ℚ`-scheme `T`.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2 and Remark
2.3(1).
Catalogue: nt-def-n-ron-model-3. -/
noncomputable def neronModelAffineLineRat :
    NeronModel ℚ ℚ (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))) :=
  NeronModel.ofField ℚ _

end NeronField

section IntegralModel

variable (R K) [IsIntegrallyClosed R]

/-- The generic point `Spec K ⟶ Spec R` of `Spec R`, `K = Frac R`. -/
noncomputable abbrev specAlgebraMap : Spec (.of K) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

/-- For `R` integrally closed, the relative normalization of `Spec K ⟶ Spec R` is `Spec R`: the
integral closure of `R` in `K` is `R`.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2.
Catalogue: nt-def-n-ron-model-3. -/
theorem isIso_fromNormalization_specAlgebraMap :
    IsIso (Scheme.Hom.fromNormalization (specAlgebraMap R K)) := by
  have : IsAffine (specAlgebraMap R K).normalization :=
    isAffine_of_isAffineHom (specAlgebraMap R K).fromNormalization
  suffices h : IsIso (Scheme.Hom.fromNormalization (specAlgebraMap R K)).appTop from
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
      (arrowIsoSpecΓOfIsAffine _)).mpr (inferInstanceAs (IsIso (Spec.map _)))
  rw [Scheme.Hom.appTop, Scheme.Hom.fromNormalization_app _ (isAffineOpen_top _)]
  let := ((specAlgebraMap R K).app ⊤).hom.toAlgebra
  suffices h : IsIso (CommRingCat.ofHom (algebraMap Γ(Spec (.of R), ⊤) (integralClosure
      Γ(Spec (.of R), ⊤) Γ(Spec (.of K), specAlgebraMap R K ⁻¹ᵁ ⊤)))) from
    @IsIso.comp_isIso _ _ _ _ _ _ _ h (Iso.isIso_inv _)
  rw [ConcreteCategory.isIso_iff_bijective]
  have inj : ∀ {A B : CommRingCat.{u}} (e : A ≅ B), Function.Injective e.hom := fun e ↦
    ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).1
  have e : ∀ a, (Scheme.ΓSpecIso (.of K)).hom ((specAlgebraMap R K).app ⊤ a) =
      algebraMap R K ((Scheme.ΓSpecIso (.of R)).hom a) := fun a ↦
    congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K))) a)
  have hinj : Function.Injective ((specAlgebraMap R K).app ⊤) := fun a b hab ↦ by
    have h := congrArg (Scheme.ΓSpecIso (.of K)).hom hab
    rw [e, e] at h
    exact inj _ (IsFractionRing.injective R K h)
  refine ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), fun y ↦ ?_⟩
  have hy : _root_.IsIntegral R ((Scheme.ΓSpecIso (.of K)).hom y.1) :=
    _root_.IsIntegral.map_of_comp_eq (R := Γ(Spec (.of R), ⊤))
      (S := Γ(Spec (.of K), specAlgebraMap R K ⁻¹ᵁ ⊤)) (Scheme.ΓSpecIso (.of R)).hom.hom
      (Scheme.ΓSpecIso (.of K)).hom.hom (RingHom.ext fun a ↦ (e a).symm) y.2
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  refine ⟨(Scheme.ΓSpecIso (.of R)).inv r, Subtype.ext (inj (Scheme.ΓSpecIso (.of K)) ?_)⟩
  change (Scheme.ΓSpecIso (.of K)).hom ((specAlgebraMap R K).app ⊤ _) = _
  rw [e, ← hr, Iso.inv_hom_id_apply]

variable {R K} {N : Scheme.{u}} (p : N ⟶ Spec (.of R)) [IsIntegralHom p]

/-- Over `R` integrally closed, `K = Frac R`: for a smooth `R`-scheme `T`, two `R`-morphisms
`T ⟶ N` to an integral `R`-scheme `N` that agree on `T_K` are equal. The normalization of `T` in
`T_K` is `T` (normalization commutes with smooth base change).
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2.
Catalogue: nt-def-n-ron-model-3. -/
theorem NeronModel.hom_ext_of_isIntegralHom {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) [Smooth t]
    (g₁ g₂ : T ⟶ N) (h₁ : g₁ ≫ p = t) (h₂ : g₂ ≫ p = t)
    (e : pullback.fst t (specAlgebraMap R K) ≫ g₁ = pullback.fst t (specAlgebraMap R K) ≫ g₂) :
    g₁ = g₂ := by
  have := isIso_fromNormalization_specAlgebraMap R K
  let F := pullback.snd (specAlgebraMap R K) t
  have : IsIso F.fromNormalization := by
    rw [← Scheme.Hom.normalizationPullback_snd]; infer_instance
  let σ₁ : T ⟶ pullback t p := pullback.lift (𝟙 T) g₁ (by simp [h₁])
  let σ₂ : T ⟶ pullback t p := pullback.lift (𝟙 T) g₂ (by simp [h₂])
  have hσ : F.fromNormalization ≫ σ₁ = F.fromNormalization ≫ σ₂ := by
    refine Scheme.Hom.normalization.hom_ext F _ _ (pullback.fst t p) ?_
      (by rw [Category.assoc, pullback.lift_fst, Category.comp_id])
      (by rw [Category.assoc, pullback.lift_fst, Category.comp_id])
    rw [Scheme.Hom.toNormalization_fromNormalization_assoc,
      Scheme.Hom.toNormalization_fromNormalization_assoc]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        show F = (pullbackSymmetry _ _).hom ≫ pullback.fst t (specAlgebraMap R K) from
          (pullbackSymmetry_hom_comp_fst _ _).symm, Category.assoc, Category.assoc, e]
  have := congr($((cancel_epi _).mp hσ) ≫ pullback.snd t p)
  rwa [pullback.lift_snd, pullback.lift_snd] at this

/-- Over `R` integrally closed, `K = Frac R`, a smooth `R`-scheme `N` integral over `R` is the
Néron model of its generic fibre `N_K`: a `K`-morphism `T_K ⟶ N_K` gives a map from `T_K` to the
integral `T`-scheme `T ×_R N`, which extends over the normalization of `T` in `T_K`, and that is
`T` itself since normalization commutes with smooth base change (Stacks 03GV) and `R` is its own
integral closure in `K`.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2 and Remark
2.3(1).
Catalogue: nt-def-n-ron-model-3. -/
noncomputable def NeronModel.ofIntegral [Smooth p] :
    NeronModel R K (pullback.snd p (specAlgebraMap R K)) where
  model := N
  toBase := p
  smooth := inferInstance
  genericFibreIso := Iso.refl _
  genericFibreIso_hom_comp := Category.id_comp _
  existsUnique_extension T t _ h hh := by
    have := isIso_fromNormalization_specAlgebraMap R K
    let F := pullback.snd (specAlgebraMap R K) t
    have : IsIso F.fromNormalization := by
      rw [← Scheme.Hom.normalizationPullback_snd]; infer_instance
    let f₁ : pullback (specAlgebraMap R K) t ⟶ pullback t p :=
      pullback.lift F ((pullbackSymmetry _ _).hom ≫ h ≫ pullback.fst p (specAlgebraMap R K)) (by
        rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hh,
          pullbackSymmetry_hom_comp_snd_assoc, pullback.condition])
    let d := F.normalizationDesc f₁ (pullback.fst t p) (pullback.lift_fst ..).symm
    let g := inv F.fromNormalization ≫ d ≫ pullback.snd t p
    have hg : g ≫ p = t := by
      simp only [g, Category.assoc, ← pullback.condition, d,
        Scheme.Hom.normalizationDesc_comp_assoc, IsIso.inv_hom_id_assoc]
    have hgK : pullback.fst t (specAlgebraMap R K) ≫ g =
        h ≫ pullback.fst p (specAlgebraMap R K) := by
      have hF : pullback.fst t (specAlgebraMap R K) = (pullbackSymmetry _ _).hom ≫ F :=
        (pullbackSymmetry_hom_comp_snd _ _).symm
      have hE : F ≫ inv F.fromNormalization = F.toNormalization :=
        (IsIso.comp_inv_eq _).mpr F.toNormalization_fromNormalization.symm
      have hs : (pullbackSymmetry t (specAlgebraMap R K)).hom ≫ (pullbackSymmetry _ _).hom = 𝟙 _ :=
        pullback.hom_ext (by simp) (by simp)
      rw [hF, Category.assoc, reassoc_of% hE, Scheme.Hom.toNormalization_normalizationDesc_assoc,
        pullback.lift_snd, reassoc_of% hs]
    refine ⟨g, ⟨hg, ?_⟩, fun g' ⟨w, hw⟩ ↦
      NeronModel.hom_ext_of_isIntegralHom (K := K) p t g' g w hg ?_⟩
    · rw [Iso.refl_hom, Category.comp_id]
      exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans hgK)
        ((pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans hh.symm))
    · rw [hgK]
      have := congr($hw ≫ pullback.fst _ _)
      rw [Iso.refl_hom, Category.comp_id] at this
      exact (pullback.lift_fst _ _ _).symm.trans this

/-- The constant group scheme `ℤ/2` over `Spec ℤ`: the codiagonal `Spec ℤ ⨿ Spec ℤ ⟶ Spec ℤ`. -/
noncomputable abbrev codiagSpecInt : Spec (.of ℤ) ⨿ Spec (.of ℤ) ⟶ Spec (.of ℤ) :=
  coprod.desc (𝟙 _) (𝟙 _)

instance : Smooth codiagSpecInt := by
  have : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth.{0})
    (coprodOpenCover.{_, 0} _ _) ?_
  rintro (_ | _)
  · exact (coprod.inl_desc (𝟙 (Spec (.of ℤ))) (𝟙 _)).symm ▸ inferInstanceAs (Smooth (𝟙 _))
  · exact (coprod.inr_desc (𝟙 (Spec (.of ℤ))) (𝟙 _)).symm ▸ inferInstanceAs (Smooth (𝟙 _))

instance : IsIntegralHom codiagSpecInt := by
  infer_instance

/-- The Néron model over `ℤ` of the constant group `ℤ/2` over `ℚ`, i.e. of the smooth
`ℚ`-variety `Spec ℚ ⨿ Spec ℚ` (the generic fibre of `Spec ℤ ⨿ Spec ℤ`): the constant group scheme
`Spec ℤ ⨿ Spec ℤ`, finite étale over `ℤ`. For every smooth `ℤ`-scheme `T`, a decomposition of
`T_ℚ` into two clopen pieces extends uniquely to `T`.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu and Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2 and Remark
2.3(1).
Catalogue: nt-def-n-ron-model-3. -/
noncomputable def NeronModel.constTwoInt :
    NeronModel ℤ ℚ (pullback.snd codiagSpecInt (specAlgebraMap ℤ ℚ)) :=
  NeronModel.ofIntegral codiagSpecInt

end IntegralModel

end AlgebraicGeometry
