import Canon.AlgebraicGeometry.Variety.BaseChange
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.MvPolynomial.Ideal

universe u

open CategoryTheory Limits
open scoped TensorProduct

namespace AlgebraicGeometry.VarietyBaseChangeSanity

/-- The affine line `𝔸¹_k` is an algebraic variety over `k` (finite type, geometrically reduced,
separated since affine). -/
theorem isAlgebraicVariety_affineLine (k : Type u) [Field k] :
    IsAlgebraicVariety (𝔸(PUnit.{u+1}; Spec (.of k)) ↘ Spec (.of k)) where
  toLocallyOfFiniteType := inferInstance
  toQuasiCompact := inferInstance
  toGeometricallyReduced := inferInstance
  toIsSeparated := inferInstance

/-- Milne's example: for `X = Spec A`, the base change `X_K` is `Spec (A ⊗_k K)` as a `K`-scheme,
with structure morphism induced by `K → A ⊗_k K`. -/
theorem extendScalars_spec (k K A : Type u) [Field k] [Field K] [Algebra k K] [CommRing A]
    [Algebra k A] :
    Nonempty ((Scheme.extendScalars k K).obj
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : K →ₐ[k] A ⊗[k] K).toRingHom))) :=
  ⟨Over.isoMk (pullbackSpecIso k A K) (by
    change (pullbackSpecIso k A K).hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : K →ₐ[k] A ⊗[k] K).toRingHom) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    rw [← cancel_epi (pullbackSpecIso k A K).inv]
    simp)⟩

/-- Degenerate case: the base change of the point `Spec k` is the point `Spec K`. -/
theorem extendScalars_point (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Nonempty ((Scheme.extendScalars k K).obj (Over.mk (𝟙 (Spec (.of k)))) ≅
      Over.mk (𝟙 (Spec (.of K)))) :=
  ⟨Over.isoMk (@asIso _ _ _ _ (pullback.snd (𝟙 (Spec (.of k)))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (pullback_snd_iso_of_left_iso _ _)) (by
      change pullback.snd _ _ ≫ 𝟙 _ = pullback.snd _ _
      exact Category.comp_id _)⟩

/-- The identity of an irreducible scheme is generically Galois (trivial extension). -/
theorem isGenericallyGalois_id (X : Scheme.{u}) [IrreducibleSpace X] :
    Scheme.Hom.IsGenericallyGalois (𝟙 X) := by
  refine ⟨rfl, ?_⟩
  let _ : Algebra (X.residueField ((𝟙 X) (genericPoint X))) (X.residueField (genericPoint X)) :=
    (Scheme.Hom.residueFieldMap (𝟙 X) (genericPoint X)).hom.toAlgebra
  have hid : ∀ a, algebraMap (X.residueField ((𝟙 X) (genericPoint X)))
      (X.residueField (genericPoint X)) a = a := fun a =>
    congrArg (fun φ : X.residueField (genericPoint X) ⟶ X.residueField (genericPoint X) => φ.hom a)
      (Scheme.residueFieldMap_id (genericPoint X))
  exact IsGalois.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId
    (X.residueField ((𝟙 X) (genericPoint X))) (X.residueField (genericPoint X)))
    ⟨fun a b h => (algebraMap (X.residueField ((𝟙 X) (genericPoint X)))
      (X.residueField (genericPoint X))).injective h, fun b => ⟨b, hid b⟩⟩)

/-- The closed point `Spec 𝔽₂ ⟶ Spec ℤ` is not generically Galois: it is not dominant, although
the residue field extension `𝔽₂ / κ((2)) = 𝔽₂ / 𝔽₂` is Galois. -/
theorem not_isGenericallyGalois_closedPoint :
    ¬ (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))).IsGenericallyGalois := by
  rintro ⟨h, -⟩
  have h2 : (2 : ℤ) ∈ PrimeSpectrum.asIdeal ((Spec.map (CommRingCat.ofHom
      (Int.castRingHom (ZMod 2)))) (genericPoint (Spec (.of (ZMod 2))))) := by
    rw [genericPoint_eq_bot_of_affine]
    show Int.castRingHom (ZMod 2) 2 ∈ (⊥ : Ideal (ZMod 2))
    rw [Ideal.mem_bot]
    decide
  rw [h, genericPoint_eq_bot_of_affine] at h2
  exact two_ne_zero (Ideal.mem_bot.mp h2)

/-- `Spec ℚ(X) ⟶ Spec ℚ` is dominant (its target is a point) but not generically Galois: the
extension `ℚ(X) / ℚ` of function fields is transcendental, hence not normal. -/
theorem not_isGenericallyGalois_ratFunc :
    ¬ (Spec.map (CommRingCat.ofHom (algebraMap ℚ (RatFunc ℚ)))).IsGenericallyGalois := by
  set φ := Spec.map (CommRingCat.ofHom (algebraMap ℚ (RatFunc ℚ)))
  rintro ⟨-, h⟩
  set y := genericPoint (Spec (.of (RatFunc ℚ)))
  set K := (Spec (.of ℚ)).residueField (φ y)
  set L := (Spec (.of (RatFunc ℚ))).residueField y
  let _ : Algebra K L := (φ.residueFieldMap y).hom.toAlgebra
  let g : ℚ →+* K := ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (Spec (.of ℚ)).Γevaluation (φ y)).hom
  let ψ : RatFunc ℚ →+* L :=
    ((Scheme.ΓSpecIso (.of (RatFunc ℚ))).inv ≫ (Spec (.of (RatFunc ℚ))).Γevaluation y).hom
  have _ : CharZero K := charZero_of_injective_ringHom g.injective
  have _ : CharZero L := charZero_of_injective_ringHom (ψ.comp (algebraMap ℚ _)).injective
  let p : PrimeSpectrum ℚ := φ y
  have _ : p.asIdeal.IsMaximal := by
    rw [Ideal.eq_bot_of_prime p.asIdeal]; exact Ideal.bot_isMaximal
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨b, rfl⟩ :=
      (Scheme.Spec.residueFieldIso (.of ℚ) p).commRingCatIsoToRingEquiv.symm.surjective a
    obtain ⟨q, rfl⟩ := Ideal.algebraMap_residueField_surjective p.asIdeal b
    exact ⟨q, (congrArg (fun f => f.hom q)
      (Scheme.Spec.algebraMap_residueFieldIso_inv (.of ℚ) p)).symm⟩
  have _ : Algebra.IsAlgebraic ℚ K := ⟨fun a => by
    obtain ⟨q, rfl⟩ := hg a
    rw [RingHom.ext_rat g (algebraMap ℚ K)]
    exact isAlgebraic_algebraMap q⟩
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by simp
  have _ : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have hX : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
    convert RatFunc.transcendental_X (K := ℚ)
    exact Subsingleton.elim _ _
  exact hX ((isAlgebraic_algHom_iff ψ.toRatAlgHom ψ.injective).mp
    (Algebra.IsAlgebraic.isAlgebraic _))

/-- Residue degrees are multiplicative along composites. -/
theorem residueDegree_comp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z) (x : X) :
    (g ≫ f).residueDegree x = f.residueDegree (g x) * g.residueDegree x := by
  dsimp only [Scheme.Hom.residueDegree]
  let _ : Algebra (Z.residueField (f (g x))) (Y.residueField (g x)) :=
    (f.residueFieldMap (g x)).hom.toAlgebra
  let _ : Algebra (Y.residueField (g x)) (X.residueField x) := (g.residueFieldMap x).hom.toAlgebra
  let _ : Algebra (Z.residueField (f (g x))) (X.residueField x) :=
    ((g ≫ f).residueFieldMap x).hom.toAlgebra
  have _ : IsScalarTower (Z.residueField (f (g x))) (Y.residueField (g x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      congrArg (fun φ : Z.residueField (f (g x)) ⟶ X.residueField x => φ.hom a)
        (Scheme.residueFieldMap_comp g f x)
  exact (Module.finrank_mul_finrank (Z.residueField (f (g x))) (Y.residueField (g x))
    (X.residueField x)).symm

/-- `Spec 𝒪_{X,x} ⟶ X` has residue degree `1` at the closed point. -/
theorem residueDegree_fromSpecStalk (X : Scheme.{u}) (x : X) :
    (X.fromSpecStalk x).residueDegree (IsLocalRing.closedPoint (X.presheaf.stalk x)) = 1 := by
  dsimp only [Scheme.Hom.residueDegree]
  let p : Spec (X.presheaf.stalk x) := IsLocalRing.closedPoint (X.presheaf.stalk x)
  have key := congrArg (fun φ => ⇑(CommRingCat.Hom.hom φ))
    (Scheme.residue_residueFieldMap (X.fromSpecStalk x) p)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp] at key
  have hs : Function.Surjective ⇑((X.fromSpecStalk x).residueFieldMap p).hom := by
    apply Function.Surjective.of_comp (g := ⇑(X.residue ((X.fromSpecStalk x) p)).hom)
    rw [key]
    exact ((Spec (X.presheaf.stalk x)).residue_surjective _).comp
      ((X.fromSpecStalk x).stalkMap_surjective _)
  let _ : Algebra (X.residueField ((X.fromSpecStalk x) p))
      ((Spec (X.presheaf.stalk x)).residueField p) :=
    ((X.fromSpecStalk x).residueFieldMap p).hom.toAlgebra
  have hb : Function.Bijective (Algebra.ofId (X.residueField ((X.fromSpecStalk x) p))
      ((Spec (X.presheaf.stalk x)).residueField p)) :=
    ⟨fun a b h => (algebraMap (X.residueField ((X.fromSpecStalk x) p))
      ((Spec (X.presheaf.stalk x)).residueField p)).injective h, fun b => hs b⟩
  exact (AlgEquiv.ofBijective _ hb).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self _)

/-- Agreement with Mathlib: the degree of the rational map of a dominant morphism `f` is Mathlib's
residue degree `[κ(η_X) : κ(f η_X)]` of `f` at the generic point. -/
theorem degree_toRationalMap {X Y : Scheme.{u}} [IrreducibleSpace X] (f : X ⟶ Y)
    [IsDominant f] : f.toRationalMap.degree = f.residueDegree (genericPoint X) := by
  have hA : f.toRationalMap.fromFunctionField = X.fromSpecStalk (genericPoint X) ≫ f := by
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap]
    exact Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap f (genericPoint X)
  have h3 : X.fromSpecStalk (genericPoint X)
      (IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X))) = genericPoint X :=
    Scheme.fromSpecStalk_closedPoint
  rw [Scheme.RationalMap.degree, hA]
  exact (residueDegree_comp _ f _).trans ((congrArg₂ (· * ·) (congrArg f.residueDegree h3)
    (residueDegree_fromSpecStalk X (genericPoint X))).trans (mul_one _))

/-- The identity rational map has degree `1`. -/
theorem degree_id (X : Scheme.{u}) [IrreducibleSpace X] :
    (Scheme.Hom.toRationalMap (𝟙 X)).degree = 1 :=
  (degree_toRationalMap _).trans (Scheme.Hom.residueDegree_id _)

/-- Blow-ups are unique up to unique isomorphism over `X`. -/
theorem blowUp_unique {X : Scheme.{u}} {P : X} (B B' : Scheme.BlowUp X P) :
    ∃ e : B.Y ≅ B'.Y, e.hom ≫ B'.π = B.π := by
  obtain ⟨g, hg, -⟩ := B'.universal B.π B.isEffectiveCartierPreimage
  obtain ⟨h, hh, -⟩ := B.universal B'.π B'.isEffectiveCartierPreimage
  have h1 : g ≫ h = 𝟙 B.Y :=
    (B.universal B.π B.isEffectiveCartierPreimage).unique
      (by rw [Category.assoc, hh, hg]) (Category.id_comp _)
  have h2 : h ≫ g = 𝟙 B'.Y :=
    (B'.universal B'.π B'.isEffectiveCartierPreimage).unique
      (by rw [Category.assoc, hg, hh]) (Category.id_comp _)
  exact ⟨⟨g, h, h1, h2⟩, hg⟩

/-- Blowing up the point `Spec k` at itself gives the empty scheme: the maximal ideal of the
point is `0`, which is not generated by a nonzerodivisor anywhere. -/
theorem blowUp_point_isEmpty (k : Type u) [Field k] (B : Scheme.BlowUp (Spec (.of k)) default) :
    IsEmpty B.Y := by
  refine ⟨fun y => ?_⟩
  obtain ⟨t, ht, hspan⟩ := B.isEffectiveCartierPreimage y (Subsingleton.elim _ _)
  let _ : Algebra (CommRingCat.of k) ((Spec (.of k)).presheaf.stalk (B.π y)) :=
    StructureSheaf.stalkAlgebra (CommRingCat.of k) (B.π y)
  have _ : (PrimeSpectrum.asIdeal (B.π y)).IsPrime := PrimeSpectrum.isPrime _
  have _ : IsLocalization.AtPrime ((Spec (.of k)).presheaf.stalk (B.π y))
      (PrimeSpectrum.asIdeal (B.π y)) :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of k) (B.π y)
  have hp : PrimeSpectrum.asIdeal (B.π y) = ⊥ :=
    @Ideal.eq_bot_of_prime k _ (PrimeSpectrum.asIdeal (B.π y)) (PrimeSpectrum.isPrime _)
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (PrimeSpectrum.asIdeal (B.π y))
    ((Spec (.of k)).presheaf.stalk (B.π y)), hp,
    Ideal.map_bot, Ideal.map_bot, eq_comm, Ideal.span_singleton_eq_bot] at hspan
  exact zero_notMem_nonZeroDivisors (hspan ▸ ht)

/-- For a domain `R` and a prime `p = (a)` with `a ≠ 0`, `p` pulls back along `𝟙 (Spec R)` to an
effective Cartier divisor: `𝔪_p 𝒪_{Spec R, p} = (a)` with `a` a nonzerodivisor of the stalk. -/
theorem isEffectiveCartierPreimage_id_spec (R : CommRingCat.{u}) [IsDomain R]
    (p : PrimeSpectrum R) (a : R) (ha : a ≠ 0) (hp : p.asIdeal = Ideal.span {a}) :
    Scheme.Hom.IsEffectiveCartierPreimage (𝟙 (Spec R)) p := by
  intro w hw
  obtain rfl : w = p := hw
  let _ : Algebra R ((Spec R).presheaf.stalk w) := StructureSheaf.stalkAlgebra R w
  have _ : (PrimeSpectrum.asIdeal w).IsPrime := PrimeSpectrum.isPrime _
  have _ : IsLocalization.AtPrime ((Spec R).presheaf.stalk w) (PrimeSpectrum.asIdeal w) :=
    StructureSheaf.IsLocalization.to_stalk R w
  have _ : IsDomain ((Spec R).presheaf.stalk w) :=
    IsLocalization.isDomain_of_atPrime _ (PrimeSpectrum.asIdeal w)
  refine ⟨algebraMap R _ a, mem_nonZeroDivisors_of_ne_zero ?_, ?_⟩
  · exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _
      (PrimeSpectrum.asIdeal w).primeCompl_le_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
  · rw [Scheme.Hom.stalkMap_id]
    change Ideal.map (RingHom.id _) (IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk w)) = _
    rw [Ideal.map_id, ← IsLocalization.AtPrime.map_eq_maximalIdeal (PrimeSpectrum.asIdeal w),
      hp, Ideal.map_span, Set.image_singleton]

/-- Degenerate case `m = 1`: blowing up the origin `(X)` of the line `𝔸¹_ℚ = Spec ℚ[X]`, a
Cartier divisor, does nothing: `π = 𝟙`, with no exceptional `ℙ^{m-1}`. -/
noncomputable def blowUpAffineLineOrigin :
    Scheme.BlowUp (Spec (.of (Polynomial ℚ)))
      ⟨Ideal.span {Polynomial.X}, (PrincipalIdealRing.isMaximal_of_irreducible
        Polynomial.irreducible_X).isPrime⟩ where
  Y := Spec (.of (Polynomial ℚ))
  π := 𝟙 _
  isClosed_point := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X)
  isEffectiveCartierPreimage :=
    isEffectiveCartierPreimage_id_spec (.of (Polynomial ℚ)) _ Polynomial.X Polynomial.X_ne_zero rfl
  universal f _ := ⟨f, Category.comp_id f, fun g hg => (Category.comp_id g).symm.trans hg⟩

namespace CuspPrep

open Opposite

section

variable {S : Type*} [CommRing S]

/-- If `a` is a nonzerodivisor with `a ∣ b` and `b² = a³`, then `τ² = a, τ³ = b` has exactly one
solution, `τ = b / a`. -/
theorem existsUnique_cusp_root {a b : S} (ha : a ∈ nonZeroDivisors S) (hab : a ∣ b)
    (h : b ^ 2 = a ^ 3) : ∃! τ : S, τ ^ 2 = a ∧ τ ^ 3 = b := by
  obtain ⟨s, rfl⟩ := hab
  have ha2 : a * a ∈ nonZeroDivisors S := Submonoid.mul_mem _ ha ha
  have hs : s ^ 2 = a := by
    rw [← mul_cancel_left_mem_nonZeroDivisors ha2]
    linear_combination h
  refine ⟨s, ⟨hs, by linear_combination s * hs⟩, fun σ hσ => ?_⟩
  rw [← mul_cancel_left_mem_nonZeroDivisors ha]
  linear_combination hσ.2 - σ * hσ.1

/-- In a local ring, if `b² = a³` and `(a, b) = (t)` for a nonzerodivisor `t`, then `a` is a
nonzerodivisor dividing `b`. -/
theorem cusp_nzd_dvd [IsLocalRing S] {a b t : S} (h : b ^ 2 = a ^ 3)
    (ht : t ∈ nonZeroDivisors S) (hspan : Ideal.span {a, b} = Ideal.span {t}) :
    a ∈ nonZeroDivisors S ∧ a ∣ b := by
  obtain ⟨a', rfl⟩ : ∃ a', a' * t = a :=
    Ideal.mem_span_singleton'.1 (hspan ▸ Ideal.subset_span (by simp))
  obtain ⟨b', rfl⟩ : ∃ b', b' * t = b :=
    Ideal.mem_span_singleton'.1 (hspan ▸ Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 (hspan ▸ Ideal.mem_span_singleton_self t)
  have h1 : c * a' + d * b' = 1 := by
    rw [← mul_cancel_right_mem_nonZeroDivisors ht]
    linear_combination hcd
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with hu | hu
  · obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_right hu
    refine ⟨hu ▸ Submonoid.mul_mem _ u.isUnit.mem_nonZeroDivisors ht,
      ⟨b' * ↑u⁻¹, ?_⟩⟩
    rw [← hu]
    linear_combination (-(b' * t)) * u.inv_mul
  · have hb' := isUnit_of_mul_isUnit_right hu
    have ht2 : t * t ∈ nonZeroDivisors S := Submonoid.mul_mem _ ht ht
    have h2 : b' ^ 2 = a' ^ 3 * t := by
      rw [← mul_cancel_left_mem_nonZeroDivisors ht2]
      linear_combination h
    have htu : IsUnit t := isUnit_of_mul_isUnit_right (h2 ▸ hb'.pow 2)
    have hbu : IsUnit (b' * t) := hb'.mul htu
    have hau : IsUnit (a' * t) := (isUnit_pow_iff (n := 3) (by norm_num)).1 (h ▸ hbu.pow 2)
    exact ⟨hau.mem_nonZeroDivisors, hau.dvd⟩

end

section

variable {W : Scheme.{u}}

/-- Sections with equal germs at `w` have equal germs on a neighbourhood of `w`. -/
theorem exists_nhds_germ_eq {U : W.Opens} {w : W} (hw : w ∈ U) (s t : Γ(W, U))
    (h : W.presheaf.germ U w hw s = W.presheaf.germ U w hw t) :
    ∃ V : W.Opens, ∃ hV : V ≤ U, w ∈ V ∧
      ∀ z (hz : z ∈ V), W.presheaf.germ U z (hV hz) s = W.presheaf.germ U z (hV hz) t := by
  obtain ⟨V, hwV, iU, iV, e⟩ := W.presheaf.germ_eq w hw hw s t h
  obtain rfl : iU = iV := Subsingleton.elim _ _
  refine ⟨V, iU.le, hwV, fun z hz => ?_⟩
  rw [← TopCat.Presheaf.germ_res_apply W.presheaf iU z hz s, e,
    TopCat.Presheaf.germ_res_apply]

/-- A stalkwise root of `τ² = a, τ³ = b` extends to a section over a neighbourhood that is a
root at every point of it. -/
theorem exists_local_cusp_root (a b : Γ(W, ⊤)) (w : W) (τ : W.presheaf.stalk w)
    (h2 : τ ^ 2 = W.presheaf.germ ⊤ w trivial a) (h3 : τ ^ 3 = W.presheaf.germ ⊤ w trivial b) :
    ∃ V : W.Opens, w ∈ V ∧ ∃ s : Γ(W, V), ∀ z (hz : z ∈ V),
      W.presheaf.germ V z hz s ^ 2 = W.presheaf.germ ⊤ z trivial a ∧
        W.presheaf.germ V z hz s ^ 3 = W.presheaf.germ ⊤ z trivial b := by
  obtain ⟨U, hwU, s, hs⟩ := W.presheaf.exists_germ_eq τ
  have res : ∀ c : Γ(W, ⊤), ∀ z (hz : z ∈ U),
      W.presheaf.germ U z hz (W.presheaf.map (homOfLE le_top).op c) =
        W.presheaf.germ ⊤ z trivial c := fun c z hz =>
    TopCat.Presheaf.germ_res_apply W.presheaf _ z hz c
  obtain ⟨V₁, hV₁, hw₁, e₁⟩ := exists_nhds_germ_eq hwU (s ^ 2)
    (W.presheaf.map (homOfLE le_top).op a) (by rw [map_pow, hs, h2, res])
  obtain ⟨V₂, hV₂, hw₂, e₂⟩ := exists_nhds_germ_eq hwU (s ^ 3)
    (W.presheaf.map (homOfLE le_top).op b) (by rw [map_pow, hs, h3, res])
  refine ⟨V₁ ⊓ V₂, ⟨hw₁, hw₂⟩, W.presheaf.map (homOfLE (inf_le_left.trans hV₁)).op s,
    fun z hz => ?_⟩
  rw [TopCat.Presheaf.germ_res_apply, ← map_pow, ← map_pow, e₁ z hz.1, e₂ z hz.2, res, res]
  exact ⟨rfl, rfl⟩

/-- Sections of `𝒪_W` are determined by their germs. -/
theorem section_ext' {U : W.Opens} (s t : Γ(W, U))
    (h : ∀ z (hz : z ∈ U), W.presheaf.germ U z hz s = W.presheaf.germ U z hz t) : s = t :=
  TopCat.Presheaf.section_ext W.sheaf U s t h

/-- If `τ² = a, τ³ = b` has exactly one solution in every stalk of `W`, it has exactly one
global solution. -/
theorem existsUnique_global_cusp_root (a b : Γ(W, ⊤))
    (h : ∀ w : W, ∃! τ : W.presheaf.stalk w,
      τ ^ 2 = W.presheaf.germ ⊤ w trivial a ∧ τ ^ 3 = W.presheaf.germ ⊤ w trivial b) :
    ∃! τ : Γ(W, ⊤), τ ^ 2 = a ∧ τ ^ 3 = b := by
  choose V hwV s hs using fun w =>
    exists_local_cusp_root a b w _ (h w).exists.choose_spec.1 (h w).exists.choose_spec.2
  have compat : TopCat.Presheaf.IsCompatible W.presheaf V s := by
    intro i j
    refine section_ext' _ _ fun z hz => ?_
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact (h z).unique (hs i z hz.1) (hs j z hz.2)
  obtain ⟨τ, hτ, -⟩ : ∃! τ : Γ(W, ⊤), ∀ i, W.presheaf.map (homOfLE le_top).op τ = s i :=
    TopCat.Sheaf.existsUnique_gluing' W.sheaf V ⊤ (fun _ => homOfLE le_top)
      (fun w _ => TopologicalSpace.Opens.mem_iSup.2 ⟨w, hwV w⟩) s compat
  have hgerm : ∀ z, W.presheaf.germ ⊤ z trivial τ = W.presheaf.germ (V z) z (hwV z) (s z) :=
    fun z => by
      rw [← hτ z]
      exact (TopCat.Presheaf.germ_res_apply W.presheaf _ z (hwV z) τ).symm
  have hsol : τ ^ 2 = a ∧ τ ^ 3 = b := by
    constructor <;> refine section_ext' _ _ fun z _ => ?_ <;> rw [map_pow, hgerm]
    exacts [(hs z z (hwV z)).1, (hs z z (hwV z)).2]
  refine ⟨τ, hsol, fun σ hσ => section_ext' _ _ fun z _ => ?_⟩
  refine (h z).unique (y₁ := W.presheaf.germ ⊤ z trivial σ) (y₂ := W.presheaf.germ ⊤ z trivial τ)
    ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> rw [← map_pow]
  exacts [congrArg _ hσ.1, congrArg _ hσ.2, congrArg _ hsol.1, congrArg _ hsol.2]

end

section

variable {W : Scheme.{u}} {R : CommRingCat.{u}}

/-- For `f : W ⟶ Spec R` and `(f w) = (s)`, the maximal ideal of `𝒪_{Spec R, f w}` generates in
`𝒪_{W,w}` the ideal spanned by the germs at `w` of the pull-backs `f^* r`, `r ∈ s`. -/
theorem map_maximalIdeal_stalk (f : W ⟶ Spec R) (w : W) (s : Set R)
    (hs : (f w).asIdeal = Ideal.span s) :
    Ideal.map (f.stalkMap w).hom (IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk (f w))) =
      Ideal.span ((fun r => W.presheaf.germ ⊤ w trivial
        (((Scheme.ΓSpecIso R).inv ≫ f.appTop) r)) '' s) := by
  let _ : Algebra R ((Spec R).presheaf.stalk (f w)) := StructureSheaf.stalkAlgebra R (f w)
  have _ : (f w).asIdeal.IsPrime := (f w).isPrime
  have _ : IsLocalization.AtPrime ((Spec R).presheaf.stalk (f w)) (f w).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R (f w)
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (f w).asIdeal
    ((Spec R).presheaf.stalk (f w)), hs, Ideal.map_span, Ideal.map_span, Set.image_image]
  congr 1
  refine Set.image_congr fun r _ => ?_
  exact Scheme.Hom.germ_stalkMap_apply f ⊤ w trivial ((Scheme.ΓSpecIso R).inv r)

/-- For `f : W ⟶ Spec R` and `r ∉ f w`, the germ of `f^* r` at `w` is a unit. -/
theorem isUnit_germ_of_notMem (f : W ⟶ Spec R) (w : W) (r : R) (hr : r ∉ (f w).asIdeal) :
    IsUnit (W.presheaf.germ ⊤ w trivial (((Scheme.ΓSpecIso R).inv ≫ f.appTop) r)) := by
  let _ : Algebra R ((Spec R).presheaf.stalk (f w)) := StructureSheaf.stalkAlgebra R (f w)
  have _ : (f w).asIdeal.IsPrime := (f w).isPrime
  have _ : IsLocalization.AtPrime ((Spec R).presheaf.stalk (f w)) (f w).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R (f w)
  have hu := (IsLocalization.map_units ((Spec R).presheaf.stalk (f w))
    (⟨r, hr⟩ : (f w).asIdeal.primeCompl)).map (f.stalkMap w).hom
  convert hu using 1
  exact (Scheme.Hom.germ_stalkMap_apply f ⊤ w trivial ((Scheme.ΓSpecIso R).inv r)).symm

end

section

variable (k : Type u) [Field k]

/-- The cusp relation `y² - x³` in `k[x, y] = k[X₀, X₁]`. -/
noncomputable def cuspRel : MvPolynomial (Fin 2) k := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3

/-- The coordinate ring `k[x, y]/(y² - x³)` of the cuspidal cubic. -/
abbrev CuspRing : Type u := MvPolynomial (Fin 2) k ⧸ Ideal.span {cuspRel k}

/-- The coordinate `x` on the cusp. -/
noncomputable def cuspX : CuspRing k := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coordinate `y` on the cusp. -/
noncomputable def cuspY : CuspRing k := Ideal.Quotient.mk _ (MvPolynomial.X 1)

theorem cuspY_sq : cuspY k ^ 2 = cuspX k ^ 3 := by
  rw [← sub_eq_zero, cuspX, cuspY, ← map_pow, ← map_pow, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Evaluation at the singular point `(0, 0)`. -/
noncomputable def cuspEval : CuspRing k →+* k :=
  Ideal.Quotient.lift _ MvPolynomial.constantCoeff fun p hp => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    simp [cuspRel]

theorem cuspEval_surjective : Function.Surjective (cuspEval k) := fun c =>
  ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), by simp [cuspEval]⟩

/-- The singular point `P = (x, y)` of the cusp. -/
noncomputable def cuspPoint : PrimeSpectrum (CuspRing k) :=
  ⟨RingHom.ker (cuspEval k), RingHom.ker_isPrime _⟩

instance cuspPoint_isMaximal : (cuspPoint k).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (cuspEval_surjective k)

theorem cuspPoint_asIdeal : (cuspPoint k).asIdeal = Ideal.span {cuspX k, cuspY k} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hp : p ∈ Ideal.span (MvPolynomial.X '' Set.univ : Set (MvPolynomial (Fin 2) k)) := by
      rw [MvPolynomial.mem_ideal_span_X_image]
      intro m hm
      by_contra hne
      push Not at hne
      obtain rfl : m = 0 := Finsupp.ext fun i => hne i (Set.mem_univ i)
      apply MvPolynomial.mem_support_iff.1 hm
      rw [← congrFun MvPolynomial.constantCoeff_eq p]
      exact ha
    have hq := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {cuspRel k})) hp
    rw [Ideal.map_span] at hq
    refine Ideal.span_mono ?_ hq
    rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr rfl]
  · rw [Ideal.span_le]
    rintro _ (rfl | rfl) <;> simp [cuspPoint, cuspEval, cuspX, cuspY]

/-- The normalization `x ↦ t², y ↦ t³` of the cusp ring into `k[t]`. -/
noncomputable def cuspNormalization : CuspRing k →+* Polynomial k :=
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X ^ 2, Polynomial.X ^ 3]) fun p hp => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
      simp only [cuspRel, map_mul, map_sub, map_pow, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

@[simp] theorem cuspNormalization_x : cuspNormalization k (cuspX k) = Polynomial.X ^ 2 := by
  simp [cuspNormalization, cuspX]

@[simp] theorem cuspNormalization_y : cuspNormalization k (cuspY k) = Polynomial.X ^ 3 := by
  simp [cuspNormalization, cuspY]

@[simp] theorem cuspNormalization_algebraMap (c : k) :
    cuspNormalization k (algebraMap k (CuspRing k) c) = Polynomial.C c := by
  change cuspNormalization k (Ideal.Quotient.mk _ (MvPolynomial.C c)) = _
  simp [cuspNormalization]

/-- The cuspidal cubic `C = Spec k[x, y]/(y² - x³)`. -/
noncomputable abbrev cusp : Scheme.{u} := Spec (.of (CuspRing k))

/-- The blow-down `π : 𝔸¹_k = Spec k[t] ⟶ C`, `t ↦ (t², t³)`. -/
noncomputable def cuspBlowDown : Spec (.of (Polynomial k)) ⟶ cusp k :=
  Spec.map (CommRingCat.ofHom (cuspNormalization k))

variable {k}

/-- Pulling back along `g ≫ π` is pulling back along `π`, then along `g`. -/
theorem ΓSpecIso_inv_comp_cuspBlowDown {W : Scheme.{u}} (g : W ⟶ Spec (.of (Polynomial k))) :
    (Scheme.ΓSpecIso _).inv ≫ (g ≫ cuspBlowDown k).appTop =
      CommRingCat.ofHom (cuspNormalization k) ≫ (Scheme.ΓSpecIso _).inv ≫ g.appTop := by
  rw [Scheme.Hom.comp_appTop, cuspBlowDown, Scheme.ΓSpecIso_inv_naturality_assoc]

/-- Every `f(t², t³)` has no linear term. -/
theorem coeff_one_cuspNormalization (a : CuspRing k) : (cuspNormalization k a).coeff 1 = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X ^ 2, Polynomial.X ^ 3] p).coeff 1 = 0
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [MvPolynomial.eval₂_mul, Polynomial.coeff_mul_X_pow']

/-- The blow-down `π : 𝔸¹ ⟶ C` is not an isomorphism: `t` is not a polynomial in `t², t³`. -/
theorem cuspBlowDown_not_isIso : ¬ IsIso (cuspBlowDown k) := by
  intro h
  have h0 : IsIso (Scheme.Spec.map (CommRingCat.ofHom (cuspNormalization k)).op) := h
  have h1 : IsIso (CommRingCat.ofHom (cuspNormalization k)).op :=
    isIso_of_fully_faithful Scheme.Spec _
  have h2 : IsIso (CommRingCat.ofHom (cuspNormalization k)) := isIso_of_op _
  obtain ⟨a, ha⟩ :=
    (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (cuspNormalization k))).2
      (Polynomial.X : Polynomial k)
  have h3 := coeff_one_cuspNormalization a
  change cuspNormalization k a = Polynomial.X at ha
  rw [ha, Polynomial.coeff_X_one] at h3
  exact one_ne_zero h3

end

section

variable {k : Type u} [Field k]

/-- If `f⁻¹(P)` is effective Cartier, then `τ² = f^*x, τ³ = f^*y` has exactly one solution in
`Γ(W, 𝒪_W)`. -/
theorem existsUnique_root_of_isEffectiveCartierPreimage {W : Scheme.{u}} (f : W ⟶ cusp k)
    (hf : f.IsEffectiveCartierPreimage (cuspPoint k)) :
    ∃! τ : Γ(W, ⊤), τ ^ 2 = ((Scheme.ΓSpecIso _).inv ≫ f.appTop) (cuspX k) ∧
      τ ^ 3 = ((Scheme.ΓSpecIso _).inv ≫ f.appTop) (cuspY k) := by
  apply existsUnique_global_cusp_root
  intro w
  set φ := (Scheme.ΓSpecIso (.of (CuspRing k))).inv ≫ f.appTop
  have hab : W.presheaf.germ ⊤ w trivial (φ (cuspY k)) ^ 2 =
      W.presheaf.germ ⊤ w trivial (φ (cuspX k)) ^ 3 := by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, cuspY_sq]
  by_cases hw : f w = cuspPoint k
  · obtain ⟨t, ht, hspan⟩ := hf w hw
    rw [map_maximalIdeal_stalk f w {cuspX k, cuspY k} (by rw [hw]; exact cuspPoint_asIdeal k),
      Set.image_pair] at hspan
    obtain ⟨ha, hdvd⟩ := cusp_nzd_dvd hab ht hspan
    exact existsUnique_cusp_root ha hdvd hab
  · have hx : cuspX k ∉ (f w).asIdeal := by
      intro hx
      apply hw
      have hy : cuspY k ∈ (f w).asIdeal := (f w).isPrime.mem_of_pow_mem 2
        (by rw [cuspY_sq]; exact Ideal.pow_mem_of_mem _ hx 3 (by norm_num))
      have hle : (cuspPoint k).asIdeal ≤ (f w).asIdeal := by
        rw [cuspPoint_asIdeal, Ideal.span_le]
        rintro _ (rfl | rfl) <;> assumption
      exact PrimeSpectrum.ext
        ((cuspPoint_isMaximal k).eq_of_le (f w).isPrime.ne_top hle).symm
    have hu := isUnit_germ_of_notMem f w _ hx
    exact existsUnique_cusp_root hu.mem_nonZeroDivisors hu.dvd hab

/-- The universal property of `π : 𝔸¹ ⟶ C`: every `f : W ⟶ C` pulling `P` back to an effective
Cartier divisor factors uniquely through `π`. -/
theorem cuspBlowDown_universal {W : Scheme.{u}} (f : W ⟶ cusp k)
    (hf : f.IsEffectiveCartierPreimage (cuspPoint k)) :
    ∃! g : W ⟶ Spec (.of (Polynomial k)), g ≫ cuspBlowDown k = f := by
  set φ := (Scheme.ΓSpecIso (.of (CuspRing k))).inv ≫ f.appTop with hφ
  obtain ⟨τ, hτ, huniq⟩ := existsUnique_root_of_isEffectiveCartierPreimage f hf
  let ψ : Polynomial k →+* Γ(W, ⊤) :=
    Polynomial.eval₂RingHom (φ.hom.comp (algebraMap k (CuspRing k))) τ
  have hext : ∀ χ : CuspRing k →+* Γ(W, ⊤), χ (cuspX k) = φ (cuspX k) →
      χ (cuspY k) = φ (cuspY k) → χ.comp (algebraMap k _) = φ.hom.comp (algebraMap k _) →
      χ = φ.hom := by
    intro χ hx hy hc
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_)
    · exact RingHom.congr_fun hc c
    · fin_cases i
      exacts [hx, hy]
  have hψ : ∀ g : W ⟶ Spec (.of (Polynomial k)), g ≫ cuspBlowDown k = f →
      (Scheme.ΓSpecIso _).inv ≫ g.appTop = CommRingCat.ofHom ψ := by
    intro g hg
    have hc := ΓSpecIso_inv_comp_cuspBlowDown g
    rw [hg] at hc
    set ψ' := (Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ g.appTop
    have e : ∀ r, φ r = ψ' (cuspNormalization k r) := fun r =>
      congrArg (fun χ : CommRingCat.of (CuspRing k) ⟶ Γ(W, ⊤) => χ r) hc
    have hT : ψ' Polynomial.X = τ := huniq _ ⟨by rw [← map_pow, e, cuspNormalization_x],
      by rw [← map_pow, e, cuspNormalization_y]⟩
    ext1
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · change ψ' (Polynomial.C c) = ψ (Polynomial.C c)
      rw [← cuspNormalization_algebraMap, ← e]
      simp [ψ]
    · change ψ' Polynomial.X = ψ Polynomial.X
      simp [ψ, hT]
  have hψ' : ∀ g : W ⟶ Spec (.of (Polynomial k)),
      (Scheme.ΓSpecIso _).inv ≫ g.appTop = CommRingCat.ofHom ψ → g ≫ cuspBlowDown k = f := by
    intro g hg
    apply ext_to_Spec
    have key : (Scheme.ΓSpecIso _).inv ≫ (g ≫ cuspBlowDown k).appTop = φ := by
      rw [ΓSpecIso_inv_comp_cuspBlowDown, hg]
      ext1
      refine hext _ ?_ ?_ ?_
      · simp [ψ, hτ.1]
        rfl
      · simp [ψ, hτ.2]
        rfl
      · ext c
        simp [ψ]
    exact key
  let g₀ : W ⟶ Spec (.of (Polynomial k)) :=
    ΓSpec.adjunction.homEquiv W (op (CommRingCat.of (Polynomial k))) (CommRingCat.ofHom ψ).op
  have hg₀ : (Scheme.ΓSpecIso _).inv ≫ g₀.appTop = CommRingCat.ofHom ψ :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _
  exact ⟨g₀, hψ' g₀ hg₀, fun g hg => ext_to_Spec ((hψ g hg).trans hg₀.symm)⟩

/-- `π⁻¹(P)` is the effective Cartier divisor `V(t²)`: at `w` over `P`, `(x, y)` generates
`(t², t³) = (t²)` in the domain `𝒪_{𝔸¹, w}`. -/
theorem cuspBlowDown_isEffectiveCartierPreimage :
    (cuspBlowDown k).IsEffectiveCartierPreimage (cuspPoint k) := by
  intro w hw
  rw [map_maximalIdeal_stalk (cuspBlowDown k) w {cuspX k, cuspY k}
    (by rw [hw]; exact cuspPoint_asIdeal k), Set.image_pair]
  have hφ : ∀ r, ((Scheme.ΓSpecIso _).inv ≫ (cuspBlowDown k).appTop) r =
      (Scheme.ΓSpecIso (.of (Polynomial k))).inv (cuspNormalization k r) := fun r => by
    rw [cuspBlowDown, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  simp only [hφ, cuspNormalization_x, cuspNormalization_y]
  let R := CommRingCat.of (Polynomial k)
  let _ : Algebra (Polynomial k) ((Spec R).presheaf.stalk w) := StructureSheaf.stalkAlgebra R w
  have _ : w.asIdeal.IsPrime := w.isPrime
  have _ : IsLocalization.AtPrime ((Spec R).presheaf.stalk w) w.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R w
  have _ : IsDomain ((Spec R).presheaf.stalk w) := IsLocalization.isDomain_of_atPrime _ w.asIdeal
  refine ⟨algebraMap (Polynomial k) _ (Polynomial.X ^ 2), mem_nonZeroDivisors_of_ne_zero ?_, ?_⟩
  · exact IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _
      w.asIdeal.primeCompl_le_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero))
  · have hmem : algebraMap (Polynomial k) ((Spec R).presheaf.stalk w) (Polynomial.X ^ 3) ∈
        Ideal.span {algebraMap (Polynomial k) ((Spec R).presheaf.stalk w) (Polynomial.X ^ 2)} :=
      Ideal.mem_span_singleton'.2
        ⟨algebraMap _ _ Polynomial.X, by rw [← map_mul]; congr 1; ring⟩
    rw [Set.pair_comm]
    exact Submodule.span_insert_eq_span hmem

end

end CuspPrep

/-- The blow-up of the cuspidal cubic `y² = x³` over `ℚ` at its singular point `P = (0, 0)`: the
affine line `𝔸¹_ℚ = Spec ℚ[t]` with `π : t ↦ (t², t³)` and exceptional divisor
`π⁻¹(P) = V(t²)` (Hartshorne, *Algebraic Geometry*, Exercise I.4.10 with Corollary II.7.15).
Catalogue: nt-def-blow-up. -/
noncomputable def blowUpCusp_prepWitness :
    Scheme.BlowUp (CuspPrep.cusp ℚ) (CuspPrep.cuspPoint ℚ) where
  Y := Spec (.of (Polynomial ℚ))
  π := CuspPrep.cuspBlowDown ℚ
  isClosed_point := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (CuspPrep.cuspPoint_isMaximal ℚ)
  isEffectiveCartierPreimage := CuspPrep.cuspBlowDown_isEffectiveCartierPreimage
  universal f hf := CuspPrep.cuspBlowDown_universal f hf

/-- The blow-up of the cusp at its singular point is not an isomorphism: the blow-down
`π : 𝔸¹_ℚ ⟶ C`, `t ↦ (t², t³)`, has no inverse since `t` is not a polynomial in `t², t³`.
Catalogue: nt-def-blow-up. -/
theorem blowUpCusp_prepWitness_not_isIso : ¬ IsIso blowUpCusp_prepWitness.π :=
  CuspPrep.cuspBlowDown_not_isIso

end AlgebraicGeometry.VarietyBaseChangeSanity
