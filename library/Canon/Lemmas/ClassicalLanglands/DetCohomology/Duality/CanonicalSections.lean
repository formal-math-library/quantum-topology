import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Canon.Lemmas.ClassicalLanglands.Curve.DifferentialsComparison
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Relative differentials on affine opens

The sections of the sheaf of relative differentials over an affine open `U` of a scheme over
`Spec R` are the Kähler differentials of the functions on `U`.

## Main statements

* `AlgebraicGeometry.Scheme.kaehlerSections_bijective`,
  `AlgebraicGeometry.Scheme.canonicalSections_bijective`.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

/-- The functions on an open as an algebra over the base. -/
@[reducible]
def constAlgebra (U : X.Opens) : Algebra R Γ(X, U) :=
  (f.constToPresheaf.app (op U)).hom.toAlgebra

/-- Differentials of the functions on an open as sections of the sheaf of differentials. -/
def kaehlerSections (U : X.Opens) :
    letI := constAlgebra f U
    Ω[Γ(X, U)⁄R] →ₗ[Γ(X, U)] Γ(relativeDifferentials f, U) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' f.constToPresheaf)).app
      (op U)).hom

/-- Restriction of functions is a map of algebras over the base. -/
def constResHom {U V : X.Opens} (h : V ≤ U) :
    letI := constAlgebra f U
    letI := constAlgebra f V
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  letI := constAlgebra f U
  letI := constAlgebra f V
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := fun c =>
      ((ConcreteCategory.congr_hom (f.constToPresheaf.naturality (homOfLE h).op) c).symm) }

/-- Restriction in the presheaf of Kähler differentials is the map of differentials. -/
theorem presheaf_map_eq {U V : X.Opens} (h : V ≤ U) :
    letI := constAlgebra f U
    letI := constAlgebra f V
    letI := (constResHom f h).toRingHom.toAlgebra
    haveI : IsScalarTower R Γ(X, U) Γ(X, V) :=
      IsScalarTower.of_algebraMap_eq fun c => ((constResHom f h).commutes c).symm
    ∀ η : Ω[Γ(X, U)⁄R], (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
      f.constToPresheaf).presheaf.map (homOfLE h).op η =
        KaehlerDifferential.map R R Γ(X, U) Γ(X, V) η := by
  let := constAlgebra f U
  let := constAlgebra f V
  let := (constResHom f h).toRingHom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(X, V) :=
    IsScalarTower.of_algebraMap_eq fun c => ((constResHom f h).commutes c).symm
  intro η
  let P := PresheafOfModules.DifferentialsConstruction.relativeDifferentials' f.constToPresheaf
  induction (KaehlerDifferential.span_range_derivation R Γ(X, U) ▸ Submodule.mem_top :
      η ∈ Submodule.span Γ(X, U) (Set.range (KaehlerDifferential.D R Γ(X, U))))
    using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d
      f.constToPresheaf (homOfLE h).op b).trans (KaehlerDifferential.map_D R R _ _ b).symm
  | zero => rw [map_zero]; exact map_zero (P.presheaf.map (homOfLE h).op).hom
  | add x y _ _ hx hy =>
    rw [map_add, ← hx, ← hy]
    exact map_add (P.presheaf.map (homOfLE h).op).hom x y
  | smul a x _ hx =>
    refine (P.map_smul (homOfLE h).op a x).trans ?_
    rw [(KaehlerDifferential.map R R Γ(X, U) Γ(X, V)).map_smul, ← algebraMap_smul Γ(X, V) a]
    exact congrArg (_ • ·) hx

/-- On an affine open the differentials of a basic open are the localisation. -/
theorem isLocalizedModule_kaehlerMap {U : X.Opens} (hU : IsAffineOpen U) (g : Γ(X, U))
    {V : X.Opens} (h : V ≤ U) (hV : V = X.basicOpen g) :
    letI := constAlgebra f U
    letI := constAlgebra f V
    letI := (constResHom f h).toRingHom.toAlgebra
    haveI : IsScalarTower R Γ(X, U) Γ(X, V) :=
      IsScalarTower.of_algebraMap_eq fun c => ((constResHom f h).commutes c).symm
    IsLocalizedModule (Submonoid.powers g) (KaehlerDifferential.map R R Γ(X, U) Γ(X, V)) := by
  let := constAlgebra f U
  let := constAlgebra f V
  let := (constResHom f h).toRingHom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(X, V) :=
    IsScalarTower.of_algebraMap_eq fun c => ((constResHom f h).commutes c).symm
  have : IsLocalization.Away g Γ(X, V) := hU.isLocalization_of_eq_basicOpen g (homOfLE h) hV
  exact KaehlerDifferential.isLocalizedModule_map R Γ(X, U) Γ(X, V) (Submonoid.powers g)

/-- The comparison commutes with restriction. -/
theorem kaehlerSections_res {U V : X.Opens} (h : V ≤ U) :
    letI := constAlgebra f U
    letI := constAlgebra f V
    letI := (constResHom f h).toRingHom.toAlgebra
    haveI : IsScalarTower R Γ(X, U) Γ(X, V) :=
      IsScalarTower.of_algebraMap_eq fun c => ((constResHom f h).commutes c).symm
    ∀ η, kaehlerSections f V (KaehlerDifferential.map R R Γ(X, U) Γ(X, V) η) =
      (relativeDifferentials f).res h (kaehlerSections f U η) := by
  let := constAlgebra f U
  let := constAlgebra f V
  let := (constResHom f h).toRingHom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(X, V) :=
    IsScalarTower.of_algebraMap_eq fun c => ((constResHom f h).commutes c).symm
  intro η
  induction (KaehlerDifferential.span_range_derivation R Γ(X, U) ▸ Submodule.mem_top :
      η ∈ Submodule.span Γ(X, U) (Set.range (KaehlerDifferential.D R Γ(X, U))))
    using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [KaehlerDifferential.map_D]
    exact ((PresheafOfModules.DifferentialsConstruction.derivation' f.constToPresheaf).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
          f.constToPresheaf))).d_map (homOfLE h).op b
  | zero => rw [map_zero, map_zero, map_zero]; exact (map_zero _).symm
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]; exact (map_add _ _ _).symm
  | smul a x _ hx =>
    rw [(KaehlerDifferential.map R R Γ(X, U) Γ(X, V)).map_smul, ← algebraMap_smul Γ(X, V) a,
      (kaehlerSections f V).map_smul, (kaehlerSections f U).map_smul, Modules.res_smul, ← hx]
    rfl

/-- An ideal containing powers of functions whose basic opens cover an affine open contains one. -/
theorem one_mem_of_basicOpen_cover {U : X.Opens} (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (hJ : ∀ x ∈ U, ∃ g : Γ(X, U), x ∈ X.basicOpen g ∧ ∃ n : ℕ, g ^ n ∈ J) : (1 : Γ(X, U)) ∈ J := by
  rw [← Ideal.eq_top_iff_one, ← Ideal.radical_eq_top, eq_top_iff,
    ← (hU.iSup_basicOpen_eq_self_iff (s := (J.radical : Set Γ(X, U)))).1
      (show ⨆ g : (J.radical : Set Γ(X, U)), X.basicOpen (g : Γ(X, U)) = U from ?_)]
  · exact Ideal.span_le.2 le_rfl
  · refine le_antisymm (iSup_le fun g => X.basicOpen_le _) fun x hx => ?_
    obtain ⟨g, hxg, n, hn⟩ := hJ x hx
    exact Opens.mem_iSup.2 ⟨⟨g, n, hn⟩, hxg⟩

/-- The comparison is injective on affine opens. -/
theorem kaehlerSections_injective {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Injective (kaehlerSections f U) := by
  let := constAlgebra f U
  refine (injective_iff_map_eq_zero _).2 fun η hη => ?_
  let P := PresheafOfModules.DifferentialsConstruction.relativeDifferentials' f.constToPresheaf
  let e := toSheafify (Opens.grothendieckTopology X) P.presheaf
  suffices h1 : (1 : Γ(X, U)) ∈ LinearMap.ker (LinearMap.toSpanSingleton Γ(X, U) _ η) by
    simpa using h1
  refine one_mem_of_basicOpen_cover hU fun x hx => ?_
  have h0 : e.app (op U) η = e.app (op U) 0 :=
    hη.trans (map_zero (e.app (op U)).hom).symm
  obtain ⟨V, i, hi, hxV⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X) e _ _ h0 x hx
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
  refine ⟨g, hxg, ?_⟩
  let := constAlgebra f (X.basicOpen g)
  let := (constResHom f (X.basicOpen_le g)).toRingHom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun c => ((constResHom f (X.basicOpen_le g)).commutes c).symm
  have := isLocalizedModule_kaehlerMap f hU g (X.basicOpen_le g) rfl
  have hg : KaehlerDifferential.map R R Γ(X, U) Γ(X, X.basicOpen g) η = 0 := by
    rw [← presheaf_map_eq f (X.basicOpen_le g)]
    refine (ConcreteCategory.congr_hom
      (P.presheaf.map_comp i.op (homOfLE hgV).op) η).trans ?_
    exact (congrArg (P.presheaf.map (homOfLE hgV).op) hi).trans
      ((congrArg _ (map_zero (P.presheaf.map i.op).hom)).trans (map_zero _))
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers g) _).1 hg
  exact ⟨n, hn⟩

/-- Every section of the differentials is locally a Kähler differential. -/
theorem exists_kaehlerSections_eq {U : X.Opens} (hU : IsAffineOpen U)
    (s : Γ(relativeDifferentials f, U)) (x : X) (hx : x ∈ U) :
    ∃ g : Γ(X, U), x ∈ X.basicOpen g ∧ ∃ p, kaehlerSections f (X.basicOpen g) p =
      (relativeDifferentials f).res (X.basicOpen_le g) s := by
  let P := PresheafOfModules.DifferentialsConstruction.relativeDifferentials' f.constToPresheaf
  let e := toSheafify (Opens.grothendieckTopology X) P.presheaf
  obtain ⟨V, i, ⟨p, hp⟩, hxV⟩ :=
    Presheaf.imageSieve_mem (Opens.grothendieckTopology X) e s x hx
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
  refine ⟨g, hxg, P.presheaf.map (homOfLE hgV).op p, ?_⟩
  refine (NatTrans.naturality_apply e (homOfLE hgV).op p).trans ?_
  exact (congrArg _ hp).trans (Modules.res_res i.le hgV s)

/-- A section which vanishes on a basic open is killed by a power of its function. -/
theorem exists_pow_smul_eq_zero {U : X.Opens} (hU : IsAffineOpen U) (g : Γ(X, U))
    (z : Γ(relativeDifferentials f, U))
    (hz : (relativeDifferentials f).res (X.basicOpen_le g) z = 0) :
    ∃ n : ℕ, g ^ n • z = 0 := by
  classical
  let S : Set Γ(X, U) := {h | ∃ n : ℕ, (relativeDifferentials f).res (X.basicOpen_le h) (g ^ n • z) = 0}
  have hS : ∀ x ∈ U, ∃ h ∈ S, x ∈ X.basicOpen h := by
    intro x hx
    obtain ⟨h, hxh, q, hq⟩ := exists_kaehlerSections_eq f hU z x hx
    refine ⟨h, ?_, hxh⟩
    let g' := X.presheaf.map (homOfLE (X.basicOpen_le h)).op g
    let := constAlgebra f (X.basicOpen h)
    let := constAlgebra f (X.basicOpen g')
    let := (constResHom f (X.basicOpen_le g')).toRingHom.toAlgebra
    have : IsScalarTower R Γ(X, X.basicOpen h) Γ(X, X.basicOpen g') :=
      IsScalarTower.of_algebraMap_eq fun c => ((constResHom f (X.basicOpen_le g')).commutes c).symm
    have := isLocalizedModule_kaehlerMap f (hU.basicOpen h) g' (X.basicOpen_le g') rfl
    have hle : X.basicOpen g' ≤ X.basicOpen g :=
      (X.basicOpen_res g (homOfLE (X.basicOpen_le h)).op).le.trans inf_le_right
    have h0 : KaehlerDifferential.map R R Γ(X, X.basicOpen h) Γ(X, X.basicOpen g') q = 0 := by
      refine (injective_iff_map_eq_zero _).1
        (kaehlerSections_injective f ((hU.basicOpen h).basicOpen g')) _ ?_
      rw [kaehlerSections_res f (X.basicOpen_le g'), hq, Modules.res_res,
        ← Modules.res_res (X.basicOpen_le g) hle, hz, Modules.res, map_zero]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers g') _).1 h0
    refine ⟨n, ?_⟩
    rw [Modules.res_smul, map_pow, ← hq, ← (kaehlerSections f (X.basicOpen h)).map_smul]
    exact (congrArg _ hn).trans (map_zero _)
  have hspan : Ideal.span S = ⊤ := (hU.iSup_basicOpen_eq_self_iff (s := S)).1 <|
    le_antisymm (iSup_le fun h => X.basicOpen_le _) fun x hx => by
      obtain ⟨h, hh, hxh⟩ := hS x hx
      exact Opens.mem_iSup.2 ⟨⟨h, hh⟩, hxh⟩
  obtain ⟨T, hTS, hT⟩ := (Ideal.span_eq_top_iff_finite S).1 hspan
  choose n hn using fun h : (T : Set Γ(X, U)) => hTS h.2
  refine ⟨Finset.univ.sup n, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨(relativeDifferentials f).presheaf, (relativeDifferentials f).isSheaf⟩ :
      TopCat.Sheaf Ab X) (fun h : (T : Set Γ(X, U)) => X.basicOpen (h : Γ(X, U))) U
    (fun h => homOfLE (X.basicOpen_le _))
    ((hU.iSup_basicOpen_eq_self_iff (s := (T : Set Γ(X, U)))).2 hT).ge _ 0 fun h => ?_
  refine Eq.trans ?_ (map_zero _).symm
  obtain ⟨d, hd⟩ := Nat.le.dest (Finset.le_sup (f := n) (Finset.mem_univ h))
  show (relativeDifferentials f).res _ _ = 0
  rw [← hd, add_comm (n h) d, pow_add, mul_smul, Modules.res_smul, hn h, smul_zero]

/-- **The sections of the differentials on an affine open are the Kähler differentials.** -/
theorem kaehlerSections_bijective {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (kaehlerSections f U) := by
  refine ⟨kaehlerSections_injective f hU, fun s => ?_⟩
  let := constAlgebra f U
  suffices h1 : (1 : Γ(X, U)) ∈ Submodule.comap (LinearMap.toSpanSingleton Γ(X, U) _ s)
      (LinearMap.range (kaehlerSections f U)) by
    obtain ⟨η, hη⟩ := h1
    exact ⟨η, by simpa using hη⟩
  refine one_mem_of_basicOpen_cover hU fun x hx => ?_
  obtain ⟨g, hxg, p, hp⟩ := exists_kaehlerSections_eq f hU s x hx
  refine ⟨g, hxg, ?_⟩
  let := constAlgebra f (X.basicOpen g)
  let := (constResHom f (X.basicOpen_le g)).toRingHom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun c => ((constResHom f (X.basicOpen_le g)).commutes c).symm
  have := isLocalizedModule_kaehlerMap f hU g (X.basicOpen_le g) rfl
  obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := IsLocalizedModule.surj (Submonoid.powers g)
    (KaehlerDifferential.map R R Γ(X, U) Γ(X, X.basicOpen g)) p
  obtain ⟨l, hl⟩ := exists_pow_smul_eq_zero f hU g (kaehlerSections f U m - g ^ n • s) (by
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    show (relativeDifferentials f).res _ _ = (relativeDifferentials f).res _ _
    rw [← kaehlerSections_res f (X.basicOpen_le g), Modules.res_smul, ← hp, ← hm]
    show kaehlerSections f _ (g ^ n • p) = _
    rw [← algebraMap_smul Γ(X, X.basicOpen g) (g ^ n),
      (kaehlerSections f (X.basicOpen g)).map_smul]
    rfl)
  refine ⟨l + n, g ^ l • m, ?_⟩
  rw [(kaehlerSections f U).map_smul, LinearMap.toSpanSingleton_apply, pow_add, mul_smul]
  exact sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hl)

section Canonical

variable [SmoothOfRelativeDimension 1 f]

/-- Differentials of the functions on an open as sections of the canonical bundle. -/
def canonicalSections (U : X.Opens) :
    letI := constAlgebra f U
    Ω[Γ(X, U)⁄R] →ₗ[Γ(X, U)] Γ(canonicalBundle f, U) :=
  ((DifferentialsComparison.relativeDifferentialsIso f).hom.val.app (op U)).hom ∘ₗ
    kaehlerSections f U

/-- The comparison takes `db` to the differential of `b`. -/
theorem canonicalSections_D (U : X.Opens) (b : Γ(X, U)) :
    letI := constAlgebra f U
    canonicalSections f U (KaehlerDifferential.D R Γ(X, U) b) = canonicalDifferential f U b :=
  DifferentialsComparison.relativeDifferentialsIso_hom_d f (op U) b

/-- The comparison commutes with restriction. -/
theorem canonicalSections_res {U V : X.Opens} (h : V ≤ U) :
    letI := constAlgebra f U
    letI := constAlgebra f V
    letI := (constResHom f h).toRingHom.toAlgebra
    haveI : IsScalarTower R Γ(X, U) Γ(X, V) :=
      IsScalarTower.of_algebraMap_eq fun c => ((constResHom f h).commutes c).symm
    ∀ η : Ω[Γ(X, U)⁄R],
      canonicalSections f V (KaehlerDifferential.map R R Γ(X, U) Γ(X, V) η) =
        (canonicalBundle f).res h (canonicalSections f U η) := fun η =>
  (congrArg ((DifferentialsComparison.relativeDifferentialsIso f).hom.app V)
    (kaehlerSections_res f h η)).trans (ConcreteCategory.congr_hom
      ((DifferentialsComparison.relativeDifferentialsIso f).hom.mapPresheaf.naturality
        (homOfLE h).op) _)

/-- **The sections of the canonical bundle on an affine open are the Kähler differentials.** -/
theorem canonicalSections_bijective {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (canonicalSections f U) :=
  (ConcreteCategory.bijective_of_isIso
    ((DifferentialsComparison.relativeDifferentialsIso f).hom.app U)).comp
      (kaehlerSections_bijective f hU)

end Canonical

end AlgebraicGeometry.Scheme
