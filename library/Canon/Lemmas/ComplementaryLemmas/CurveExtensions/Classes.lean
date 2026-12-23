import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.FormClasses
import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.GluedExtension
import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.SectionClasses

/-!
# Classes of extensions on a curve

Let `C` be a smooth projective curve with canonical bundle `Ω` over an algebraically closed field
`k` of characteristic zero, and let `T` be an affine scheme over `k`. An extension on `C × T` of the
pullback of `Ω^b` by the pullback of `Ω^{b+1}` has sections away from a closed point and near it.
They can be chosen with the difference `r dt / t`, for a coordinate `t` at the point and one
function `r` on `T`, which does not depend on the choices. It is the class of the extension.

## Main results

* `ComplementaryLemmas.CurveExtensions.existsUnique_class`: every extension has exactly one class.
* `ComplementaryLemmas.CurveExtensions.exists_splitting_of_class_zero`: an extension of class zero splits.
* `ComplementaryLemmas.CurveExtensions.exists_extension_of_class`: every function on `T` is a class.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon ClassicalLanglands
open AlgebraicGeometry.Scheme.Modules
open LanglandsStatement (IsLogDifferential)

namespace ComplementaryLemmas.CurveExtensions

variable {k : Type u} [Field k] {C T : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {P : C.left.Modules} {E : (family C.hom T).Modules}
  {ι : family.const C.hom T (tensorObj P (Scheme.canonicalBundle C.hom)) ⟶ E}
  {π : E ⟶ family.const C.hom T P} {w : ι ≫ π = 0} {r r' : Γ(T.left, ⊤)}

variable (ι π r) in
/-- Sections of the extension away from a closed point and near it differ by `r dt / t`, divided by
the degree of the point. -/
private def HasClass : Prop :=
  let g := pullback.fst C.hom T.hom
  ∃ (x : C.left) (U V : C.left.Opens) (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V))
    (s : localHoms (family.const C.hom T P) E (g ⁻¹ᵁ U))
    (s' : localHoms (family.const C.hom T P) E (g ⁻¹ᵁ V)),
    IsLogDifferential x U V c ∧ (C.hom.residueDegree x : k) ≠ 0 ∧
      (∀ W m, π.app W.1 (s.1 W m) = m) ∧ (∀ W m, π.app W.1 (s'.1 W m) = m) ∧
      ∀ (W : C.left.Opens) (hU : W ≤ U) (hV : W ≤ V) (m : Γ(P, W)),
        C.hom.residueDegree x • (s.1 ⟨g ⁻¹ᵁ W, g.preimage_mono hU⟩ (pullbackSec g _ W m) -
            s'.1 ⟨g ⁻¹ᵁ W, g.preimage_mono hV⟩ (pullbackSec g _ W m)) =
          (pullback.snd C.hom T.hom).appLE ⊤ (g ⁻¹ᵁ W) le_top r •
            ι.app (g ⁻¹ᵁ W) (pullbackSec g _ W (tmul m (sectionRes _ (le_inf hU hV) c)))

variable [IsAlgClosed k] [IsAffine T.left] [CharZero k]

/-- Every extension has a class. -/
private theorem exists_hasClass (hP : P.IsInvertible) (hE : (ShortComplex.mk ι π w).ShortExact) :
    ∃ r, HasClass ι π r := by
  let g := pullback.fst C.hom T.hom
  have := isAffineHom_fst C T
  have hΩ := isInvertible_canonicalBundle C
  have hiso := hP.isVectorBundle.isIso_tensorPullback g hΩ.isVectorBundle
  have hE' := productInclusion_shortExact hE
  obtain ⟨x, U, V, c, hV, hx⟩ := LanglandsStatement.exists_isLogDifferential_isAffineOpen C
  have hU := hx.isAffineOpen
  have hqc : (family.const C.hom T (tensorObj P (Scheme.canonicalBundle C.hom))).IsQuasicoherent :=
    ((hP.tensorObj hΩ).pullback g).isQuasicoherent
  have hsurj {W : C.left.Opens} (hW : IsAffineOpen W) : Function.Surjective (π.app (g ⁻¹ᵁ W)) :=
    app_surjective_of_openCohomology_eq_zero hE
      (isAcyclicOn_of_isAffineOpen (M := family.const C.hom T _) (hW.preimage g) 0)
  obtain ⟨s, hs⟩ := exists_section (hP.pullback g).isVectorBundle (hU.preimage g) (hsurj hU)
  obtain ⟨s', hs'⟩ := exists_section (hP.pullback g).isVectorBundle (hV.preimage g) (hsurj hV)
  obtain ⟨n, hn⟩ := exists_sub_eq_tmul_inf (hP.pullback g) (hΩ.pullback g) hE' hs hs'
  obtain ⟨r, p, p', hr⟩ := exists_sub_add_smul (T := T) hx hV n
  refine ⟨r, x, U, V, c, s - tmulMap (productInclusion ι) p, s' - tmulMap (productInclusion ι) p',
    hx, ?_, app_sub_tmulMap (productInclusion_comp w) hs p,
    app_sub_tmulMap (productInclusion_comp w) hs' p', fun W hWU hWV m ↦ ?_⟩
  · rw [CurveBridge.residueDegree_eq_one C.hom ⟨x, hx.isClosed⟩, Nat.cast_one]
    exact one_ne_zero
  · rw [CurveBridge.residueDegree_eq_one C.hom ⟨x, hx.isClosed⟩, one_smul]
    exact (sub_tmulMap_sub (U := g ⁻¹ᵁ U) (V := g ⁻¹ᵁ V) hn hr (g ⁻¹ᵁ W)
      (g.preimage_mono (le_inf hWU hWV)) (pullbackSec g P W m)).trans
        (productInclusion_tmul_smul ι (le_inf hWU hWV) r m c)

omit [IsAffine T.left] [CharZero k] in
/-- The sections of a class, with an affine neighbourhood of the point. -/
private theorem HasClass.exists_sub_eq (hP : P.IsInvertible)
    (hE : (ShortComplex.mk ι π w).ShortExact)
    [IsIso (tensorPullback (pullback.fst C.hom T.hom) P (Scheme.canonicalBundle C.hom))]
    (h : HasClass ι π r) :
    ∃ (x : C.left) (U V : C.left.Opens) (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V))
      (s : localHoms (family.const C.hom T P) E (pullback.fst C.hom T.hom ⁻¹ᵁ U))
      (s' : localHoms (family.const C.hom T P) E (pullback.fst C.hom T.hom ⁻¹ᵁ V)),
      IsLogDifferential x U V c ∧ IsAffineOpen V ∧
        (∀ W m, π.app W.1 (s.1 W m) = m) ∧ (∀ W m, π.app W.1 (s'.1 W m) = m) ∧
        ∀ (W : (family C.hom T).Opens)
          (hW : W ≤ pullback.fst C.hom T.hom ⁻¹ᵁ U ⊓ pullback.fst C.hom T.hom ⁻¹ᵁ V)
          (t : Γ(family.const C.hom T P, W)),
          s.1 ⟨W, hW.trans inf_le_left⟩ t - s'.1 ⟨W, hW.trans inf_le_right⟩ t =
            (productInclusion ι).app W (tmul t (sectionRes _ hW
              (constantsOn C T (U ⊓ V) r •
                pullbackSec (pullback.fst C.hom T.hom) _ (U ⊓ V) c))) := by
  let g := pullback.fst C.hom T.hom
  have hΩ := isInvertible_canonicalBundle C
  have hE' := productInclusion_shortExact hE
  have : Mono (productInclusion ι) := hE'.mono_f
  obtain ⟨x, U, V, c, s, s', hx, -, hs, hs', h⟩ := h
  obtain ⟨_, ⟨V', hV', rfl⟩, hxV', hV⟩ := C.left.isBasis_affineOpens.exists_subset_of_mem_open
    hx.2.1 V.2
  have hV : V' ≤ V := hV
  have hx' := hx.res hxV' hV
  let s'' := restrictLocalHoms (g.preimage_mono hV) s'
  have hs'' (W m) : π.app W.1 (s''.1 W m) = m := hs' ⟨W.1, _⟩ m
  obtain ⟨n, hn⟩ := exists_sub_eq_tmul_inf (hP.pullback g) (hΩ.pullback g) hE' hs hs''
  refine ⟨x, U, V', _, s, s'', hx', hV', hs, hs'', ?_⟩
  have e : n = constantsOn C T (U ⊓ V') r • pullbackSec g _ (U ⊓ V')
      (sectionRes _ (inf_le_inf_left U hV) c) := by
    refine eq_of_forall_tmul_pullbackSec (U := U ⊓ V') hP fun W hW m ↦
      app_injective_of_mono (productInclusion ι) _ ?_
    have h₁ := h W (hW.trans inf_le_left) ((hW.trans inf_le_right).trans hV) m
    rw [CurveBridge.residueDegree_eq_one C.hom ⟨x, hx.isClosed⟩, one_smul] at h₁
    refine (hn (g ⁻¹ᵁ W) (g.preimage_mono hW) (pullbackSec g P W m)).symm.trans (h₁.trans ?_)
    refine Eq.trans ?_ (productInclusion_tmul_smul ι hW r m _).symm
    rw [sectionRes_sectionRes]
  subst e
  exact hn

/-- An extension has at most one class. -/
private theorem HasClass.eq (hP : P.IsInvertible) (hE : (ShortComplex.mk ι π w).ShortExact)
    (h : HasClass ι π r) (h' : HasClass ι π r') : r = r' := by
  let g := pullback.fst C.hom T.hom
  have hΩ := isInvertible_canonicalBundle C
  have hiso := hP.isVectorBundle.isIso_tensorPullback g hΩ.isVectorBundle
  obtain ⟨x, U, V, c, s, s', hx, hV, hs, hs', h⟩ := h.exists_sub_eq hP hE
  obtain ⟨y, U', V', c', t, t', hy, hV', ht, ht', h'⟩ := h'.exists_sub_eq hP hE
  exact eq_of_haveSameClass hx hV hy hV' (haveSameClass_of_sections (hP.pullback g)
    (hΩ.pullback g) (productInclusion_shortExact hE) hs hs' ht ht' h h')

/-- **Every extension of `Ω^b` by `Ω^{b+1}` with coefficients has exactly one class**: there is one
function `r` on the affine scheme `T` such that sections of the extension away from a closed point
`x` and near it differ by `r dt / t`, divided by the degree of `x`. -/
theorem existsUnique_class {b : ℕ} {E : (family C.hom T).Modules}
    {ι : family.const C.hom T (tensorPower (Scheme.canonicalBundle C.hom) (b + 1)) ⟶ E}
    {π : E ⟶ family.const C.hom T (tensorPower (Scheme.canonicalBundle C.hom) b)} {w : ι ≫ π = 0}
    (hE : (ShortComplex.mk ι π w).ShortExact) :
    ∃! r : Γ(T.left, ⊤), ∃ (x : C.left) (U V : C.left.Opens)
      (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V))
      (s : localHoms (family.const C.hom T (tensorPower (Scheme.canonicalBundle C.hom) b)) E
        (pullback.fst C.hom T.hom ⁻¹ᵁ U))
      (s' : localHoms (family.const C.hom T (tensorPower (Scheme.canonicalBundle C.hom) b)) E
        (pullback.fst C.hom T.hom ⁻¹ᵁ V)),
      IsLogDifferential x U V c ∧ (C.hom.residueDegree x : k) ≠ 0 ∧
        (∀ W m, π.app W.1 (s.1 W m) = m) ∧ (∀ W m, π.app W.1 (s'.1 W m) = m) ∧
        ∀ (W : C.left.Opens) (hU : W ≤ U) (hV : W ≤ V)
          (m : Γ(tensorPower (Scheme.canonicalBundle C.hom) b, W)),
          C.hom.residueDegree x •
              (s.1 ⟨_, (pullback.fst C.hom T.hom).preimage_mono hU⟩ (pullbackSec _ _ W m) -
                s'.1 ⟨_, (pullback.fst C.hom T.hom).preimage_mono hV⟩ (pullbackSec _ _ W m)) =
            (pullback.snd C.hom T.hom).appLE ⊤ (pullback.fst C.hom T.hom ⁻¹ᵁ W) le_top r •
              ι.app _ (pullbackSec _ _ W (tmul m (sectionRes _ (le_inf hU hV) c))) :=
  have hP := isInvertible_tensorPower C b
  let ⟨r, hr⟩ := exists_hasClass hP hE
  ⟨r, hr, fun _ h ↦ HasClass.eq hP hE h hr⟩

omit [IsSmoothProjectiveCurve C.hom] [IsAlgClosed k] [IsAffine T.left] [CharZero k] in
/-- **An extension with the class zero splits**: sections over two opens that cover `C` and agree at
the pulled back sections come from a splitting. -/
theorem exists_splitting_of_class_zero (hP : P.IsInvertible)
    {E : (family C.hom T).Modules} {π : E ⟶ family.const C.hom T P} 
    {U V : C.left.Opens} (hUV : U ⊔ V = ⊤)
    {s : localHoms (family.const C.hom T P) E (pullback.fst C.hom T.hom ⁻¹ᵁ U)}
    {s' : localHoms (family.const C.hom T P) E (pullback.fst C.hom T.hom ⁻¹ᵁ V)}
    (hs : ∀ W m, π.app W.1 (s.1 W m) = m) (hs' : ∀ W m, π.app W.1 (s'.1 W m) = m)
    (h : ∀ (W : C.left.Opens) (hU : W ≤ U) (hV : W ≤ V) (m : Γ(P, W)),
      s.1 ⟨_, (pullback.fst C.hom T.hom).preimage_mono hU⟩ (pullbackSec _ _ W m) =
        s'.1 ⟨_, (pullback.fst C.hom T.hom).preimage_mono hV⟩ (pullbackSec _ _ W m)) :
    ∃ σ : family.const C.hom T P ⟶ E, σ ≫ π = 𝟙 _ :=
  exists_splitting_of_sections (congrArg (pullback.fst C.hom T.hom ⁻¹ᵁ ·) hUV) hs hs'
    fun _ hU hV t ↦ apply_eq_of_forall_pullbackSec hP h hU hV t

omit [IsAffine T.left] in
variable (r) in
/-- Every function on `T` is a class. -/
private theorem exists_extension_hasClass (hP : P.IsInvertible) :
    ∃ (E : (family C.hom T).Modules)
      (ι : family.const C.hom T (tensorObj P (Scheme.canonicalBundle C.hom)) ⟶ E)
      (π : E ⟶ family.const C.hom T P) (w : ι ≫ π = 0),
      (ShortComplex.mk ι π w).ShortExact ∧ HasClass ι π r := by
  let g := pullback.fst C.hom T.hom
  have hΩ := isInvertible_canonicalBundle C
  have hiso := hP.isVectorBundle.isIso_tensorPullback g hΩ.isVectorBundle
  obtain ⟨x, U, V, c, hV, hx⟩ := LanglandsStatement.exists_isLogDifferential_isAffineOpen C
  obtain ⟨E, ι, π, w, s, s', hE, hs, hs', h⟩ := exists_extension (hP.pullback g)
    (A := g ⁻¹ᵁ U) (B := g ⁻¹ᵁ V) (congrArg (g ⁻¹ᵁ ·) hx.sup_eq_top)
    (constantsOn C T (U ⊓ V) r • pullbackSec g _ (U ⊓ V) c)
  have e : productInclusion (tensorPullback g _ _ ≫ ι) = ι := IsIso.inv_hom_id_assoc _ ι
  refine ⟨E, tensorPullback g _ _ ≫ ι, π, by rw [Category.assoc, w, comp_zero], ?_,
    x, U, V, c, s, s', hx, ?_, hs, hs', fun W hU hV m ↦ ?_⟩
  · exact ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk ι π w) (ShortComplex.isoMk
      (asIso (tensorPullback g _ _)).symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)) hE
  · rw [CurveBridge.residueDegree_eq_one C.hom ⟨x, hx.isClosed⟩, Nat.cast_one]
    exact one_ne_zero
  · rw [CurveBridge.residueDegree_eq_one C.hom ⟨x, hx.isClosed⟩, one_smul]
    refine (h (g ⁻¹ᵁ W) (g.preimage_mono hU) (g.preimage_mono hV) (pullbackSec g _ W m)).trans ?_
    refine Eq.trans ?_ (productInclusion_tmul_smul (tensorPullback g _ _ ≫ ι) (le_inf hU hV) r m c)
    rw [e]
    rfl

omit [IsAffine T.left] in
/-- **Every function on `T` is the class of an extension** of `Ω^b` by `Ω^{b+1}` with
coefficients. -/
theorem exists_extension_of_class (b : ℕ) (r : Γ(T.left, ⊤)) :
    ∃ (E : (family C.hom T).Modules)
      (ι : family.const C.hom T (tensorPower (Scheme.canonicalBundle C.hom) (b + 1)) ⟶ E)
      (π : E ⟶ family.const C.hom T (tensorPower (Scheme.canonicalBundle C.hom) b)) (w : ι ≫ π = 0),
      (ShortComplex.mk ι π w).ShortExact ∧ ∃ (x : C.left) (U V : C.left.Opens)
      (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V))
      (s : localHoms (family.const C.hom T (tensorPower (Scheme.canonicalBundle C.hom) b)) E
        (pullback.fst C.hom T.hom ⁻¹ᵁ U))
      (s' : localHoms (family.const C.hom T (tensorPower (Scheme.canonicalBundle C.hom) b)) E
        (pullback.fst C.hom T.hom ⁻¹ᵁ V)),
      IsLogDifferential x U V c ∧ (C.hom.residueDegree x : k) ≠ 0 ∧
        (∀ W m, π.app W.1 (s.1 W m) = m) ∧ (∀ W m, π.app W.1 (s'.1 W m) = m) ∧
        ∀ (W : C.left.Opens) (hU : W ≤ U) (hV : W ≤ V)
          (m : Γ(tensorPower (Scheme.canonicalBundle C.hom) b, W)),
          C.hom.residueDegree x •
              (s.1 ⟨_, (pullback.fst C.hom T.hom).preimage_mono hU⟩ (pullbackSec _ _ W m) -
                s'.1 ⟨_, (pullback.fst C.hom T.hom).preimage_mono hV⟩ (pullbackSec _ _ W m)) =
            (pullback.snd C.hom T.hom).appLE ⊤ (pullback.fst C.hom T.hom ⁻¹ᵁ W) le_top r •
              ι.app _ (pullbackSec _ _ W (tmul m (sectionRes _ (le_inf hU hV) c))) :=
  exists_extension_hasClass r (isInvertible_tensorPower C b)

end ComplementaryLemmas.CurveExtensions

end
