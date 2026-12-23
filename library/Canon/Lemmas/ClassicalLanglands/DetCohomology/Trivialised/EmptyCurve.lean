import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.AlgebraicGeometry.Modules.VectorBundle
import Canon.ClassicalLanglands.WeilPairing
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.ZeroSections
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Determinants of cohomology over the empty curve

Over the empty scheme every determinant of cohomology is trivialised by the values at empty
resolutions. An automorphism of the structure sheaf of each base then gives families of
isomorphisms of the shapes of multiplicativity, duality and the twist formula; they are natural
in isomorphisms, and commute with base change exactly as far as the automorphisms do.

## Main definitions

* `AlgebraicGeometry.DetCohomology.EmptyCurve.multiplicativity`, `duality`, `twist`.
* `AlgebraicGeometry.DetCohomology.EmptyCurve.pointSign`: signs that depend on the base.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.DetCohomology.EmptyCurve

open Scheme.Modules

/-- An isomorphism made of trivialisations and automorphisms of the structure sheaves commutes
with maps that respect trivialisations, if the automorphisms commute with pullback. -/
theorem comp_trivialised {X Y : Scheme.{u}} (g : X ⟶ Y) {A B : Y.Modules} {A' B' : X.Modules}
    {tA : A ≅ structureModule Y} {tB : B ≅ structureModule Y} {tA' : A' ≅ structureModule X}
    {tB' : B' ≅ structureModule X} {α : (pullback g).obj A ⟶ A'} {β : (pullback g).obj B ⟶ B'}
    (hA : TrivCompat g tA tA' α) (hB : TrivCompat g tB tB' β)
    {c : structureModule Y ≅ structureModule Y} {c' : structureModule X ≅ structureModule X}
    (hc : (pullback g).map c.hom ≫ unitPullback g = unitPullback g ≫ c'.hom) :
    α ≫ (tA' ≪≫ c' ≪≫ tB'.symm).hom = (pullback g).map (tA ≪≫ c ≪≫ tB.symm).hom ≫ β := by
  rw [← cancel_mono tB'.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Functor.map_comp]
  rw [show β ≫ tB'.hom = (pullback g).map tB.hom ≫ unitPullback g from hB, ← Category.assoc,
    show α ≫ tA'.hom = (pullback g).map tA.hom ≫ unitPullback g from hA, Category.assoc, ← hc,
    ← Functor.map_comp_assoc (pullback g) tB.inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Conversely, if the square commutes then the automorphisms commute with pullback. -/
theorem comp_eq_of_trivialised {X Y : Scheme.{u}} (g : X ⟶ Y) {A B : Y.Modules}
    {A' B' : X.Modules} {tA : A ≅ structureModule Y} {tB : B ≅ structureModule Y}
    {tA' : A' ≅ structureModule X} {tB' : B' ≅ structureModule X}
    {α : (pullback g).obj A ⟶ A'} {β : (pullback g).obj B ⟶ B'} (hA : TrivCompat g tA tA' α)
    (hB : TrivCompat g tB tB' β) {c : structureModule Y ≅ structureModule Y}
    {c' : structureModule X ≅ structureModule X}
    (h : α ≫ (tA' ≪≫ c' ≪≫ tB'.symm).hom = (pullback g).map (tA ≪≫ c ≪≫ tB.symm).hom ≫ β) :
    (pullback g).map c.hom ≫ unitPullback g = unitPullback g ≫ c'.hom := by
  rw [← cancel_mono tB'.hom] at h
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Functor.map_comp] at h
  rw [show β ≫ tB'.hom = (pullback g).map tB.hom ≫ unitPullback g from hB, ← Category.assoc,
    show α ≫ tA'.hom = (pullback g).map tA.hom ≫ unitPullback g from hA, Category.assoc,
    ← Functor.map_comp_assoc (pullback g) tB.inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, cancel_epi] at h
  exact h.symm

/-- An isomorphism made of trivialisations commutes with maps that respect trivialisations. -/
theorem comp_trivialised_self {X : Scheme.{u}} {A B A' B' : X.Modules}
    {tA : A ≅ structureModule X} {tB : B ≅ structureModule X} {tA' : A' ≅ structureModule X}
    {tB' : B' ≅ structureModule X} {α : A ⟶ A'} {β : B ⟶ B'} (hA : α ≫ tA'.hom = tA.hom)
    (hB : β ≫ tB'.hom = tB.hom) (c : structureModule X ≅ structureModule X) :
    α ≫ (tA' ≪≫ c ≪≫ tB'.symm).hom = (tA ≪≫ c ≪≫ tB.symm).hom ≫ β := by
  rw [← cancel_mono tB'.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hB, Iso.inv_hom_id, Category.comp_id, ← Category.assoc, hA]

/-- On the empty scheme the empty cover covers. -/
def emptyGenerators {Y : Scheme.{u}} [IsEmpty Y] (M : Y.Modules) :
    SheafOfModules.LocalGeneratorsData.{u} M where
  I := PEmpty
  X i := i.elim
  coversTop _ x _ := isEmptyElim (α := Y) x
  generators i := i.elim

/-- On the empty scheme every module is locally free of each rank. -/
theorem isLocallyFreeOfRank_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] (r : ℕ) (M : Y.Modules) :
    IsLocallyFreeOfRank r M :=
  by
  refine ⟨emptyGenerators M, ?_, fun i => PEmpty.elim i⟩
  constructor
  exact fun i => PEmpty.elim i

/-- On the empty scheme every module is a vector bundle. -/
theorem isVectorBundle_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] (M : Y.Modules) :
    M.IsVectorBundle :=
  by
  refine ⟨emptyGenerators M, ?_, ?_⟩ <;> constructor <;> exact fun i => PEmpty.elim i

/-- On the empty scheme every module is invertible. -/
theorem isInvertible_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] (M : Y.Modules) :
    M.IsInvertible :=
  fun x => isEmptyElim (α := Y) x

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsEmpty X] {f : X ⟶ Spec (.of k)}

/-- The trivialisation of a determinant of cohomology over the empty curve. -/
def triv {S : Over (Spec (.of k))} (E : (Total f S).Modules) :
    detCohomology f S E ≅ structureModule S.left :=
  zeroTriv (subsingleton_sections_of_isEmpty E)

theorem map_triv {S : Over (Spec (.of k))} {E E' : (Total f S).Modules} (e : E ≅ E') :
    detCohomologyMap e ≫ (triv E').hom = (triv E).hom :=
  detCohomologyMap_zeroTriv _ _ e

/-- Base change respects the trivialisations. -/
theorem exists_baseChange {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) (E : (Total f S).Modules) :
    ∃ b : (pullback φ.left).obj (detCohomology f S E) ≅
        detCohomology f S' ((pullback (totalMap f φ)).obj E),
      IsDetBaseChange φ E b.hom ∧ TrivCompat φ.left (triv E) (triv _) b.hom :=
  exists_baseChange_zeroTriv φ _ (subsingleton_sections_of_isEmpty _)

/-- Base change followed by an identification respects the trivialisations. -/
theorem exists_baseChangeTo {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) {E : (Total f S).Modules}
    {E' : (Total f S').Modules} (u : (pullback (totalMap f φ)).obj E ⟶ E') :
    ∃ b : (pullback φ.left).obj (detCohomology f S E) ≅ detCohomology f S' E',
      IsDetBaseChangeTo φ E u b.hom ∧ TrivCompat φ.left (triv E) (triv E') b.hom := by
  obtain ⟨b, hb, ht⟩ := exists_baseChange φ E
  have := isIso_of_subsingleton u (subsingleton_sections_of_isEmpty _)
    (subsingleton_sections_of_isEmpty _)
  let v := asIso u
  have hv : IsIso (detCohomologyMap v) := by
    rw [show detCohomologyMap v = (triv _).hom ≫ (triv E').inv from by
      rw [← Category.comp_id (detCohomologyMap v), ← (triv E').hom_inv_id, ← Category.assoc,
        map_triv]]
    infer_instance
  refine ⟨b ≪≫ asIso (detCohomologyMap v), ⟨v, b.hom, rfl, hb, rfl⟩, ?_⟩
  rw [TrivCompat, Iso.trans_hom, asIso_hom, Category.assoc, map_triv]
  exact ht

/-- Every base change map respects the trivialisations. -/
theorem trivCompat_of_isDetBaseChange {S S' : Over (Spec (.of k))} {φ : S' ⟶ S}
    {E : (Total f S).Modules}
    {β : (pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((pullback (totalMap f φ)).obj E)}
    (hβ : IsDetBaseChange φ E β) : TrivCompat φ.left (triv E) (triv _) β := by
  obtain ⟨b, hb, ht⟩ := exists_baseChange φ E
  have hcov : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution E V) :=
    fun x => by
      obtain ⟨W, hW, hxW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
        S.left.isBasis_affineOpens (show x ∈ (⊤ : S.left.Opens) from trivial)
      exact ⟨⟨W, hW⟩, hxW, ⟨zeroResolution (subsingleton_sections_of_isEmpty E) _⟩⟩
  obtain ⟨β₀, -, huniq⟩ := existsUnique_isDetBaseChange hcov φ fun V a V' h =>
    isQuasiIso_pullback_of_subsingleton (subsingleton_sections_of_isEmpty E)
      (subsingleton_sections_of_isEmpty _) a.isQuasiIso_self h
  rwa [huniq β hβ, ← huniq b.hom hb]

/-- Every base change map followed by an identification respects the trivialisations. -/
theorem trivCompat_of_isDetBaseChangeTo {S S' : Over (Spec (.of k))} {φ : S' ⟶ S}
    {E : (Total f S).Modules} {E' : (Total f S').Modules}
    {u : (pullback (totalMap f φ)).obj E ⟶ E'}
    {β : (pullback φ.left).obj (detCohomology f S E) ⟶ detCohomology f S' E'}
    (hβ : IsDetBaseChangeTo φ E u β) : TrivCompat φ.left (triv E) (triv E') β := by
  obtain ⟨v, β₀, -, hβ₀, rfl⟩ := hβ
  rw [TrivCompat, Category.assoc, map_triv]
  exact trivCompat_of_isDetBaseChange hβ₀

/-- A product with the empty curve is empty. -/
theorem isEmpty_total (S : Over (Spec (.of k))) : IsEmpty (Limits.pullback f S.hom : Scheme.{u}) :=
  Function.isEmpty (Limits.pullback.fst f S.hom)

/-- Over the empty curve every sequence of modules is short exact. -/
theorem shortExact {S : Over (Spec (.of k))}
    (T : ShortComplex (Limits.pullback f S.hom).Modules) : T.ShortExact := by
  have h : ∀ M : (Limits.pullback f S.hom).Modules, Limits.IsZero M := fun M =>
    (Limits.IsZero.iff_id_eq_zero M).2 (Scheme.Modules.hom_ext _ _ fun U => by
      ext x
      exact (subsingleton_sections_of_isEmpty (f := f) (S := S) M U).elim _ _)
  exact
    { exact := ShortComplex.exact_of_isZero_X₂ T (h _)
      mono_f := ⟨fun _ _ _ => (h T.X₁).eq_of_tgt _ _⟩
      epi_g := ⟨fun _ _ _ => (h T.X₃).eq_of_src _ _⟩ }

/-! ### The families -/

variable (c : ∀ S : Over (Spec (.of k)), structureModule S.left ≅ structureModule S.left)

variable (f) in
/-- A family of the shape of multiplicativity, twisted by automorphisms of structure sheaves. -/
def multiplicativity (S : Over (Spec (.of k)))
    (T : ShortComplex (Limits.pullback f S.hom).Modules) (_ : T.ShortExact)
    (_ : T.X₁.IsVectorBundle) (_ : T.X₂.IsVectorBundle) (_ : T.X₃.IsVectorBundle) :
    detCohomology f S T.X₂ ≅ tensorObj (detCohomology f S T.X₁) (detCohomology f S T.X₃) :=
  triv T.X₂ ≪≫ c S ≪≫ (tensorTriv (triv T.X₁) (triv T.X₃)).symm

variable (f) in
/-- A family of the shape of duality, twisted by automorphisms of structure sheaves. -/
def duality (ω : X.Modules) (S : Over (Spec (.of k)))
    (E : (Limits.pullback f S.hom).Modules) (_ : E.IsVectorBundle) :
    detCohomology f S E ≅ detCohomology f S (tensorObj (X := Limits.pullback f S.hom) (dual E)
      ((pullback (Limits.pullback.fst f S.hom)).obj ω)) :=
  triv E ≪≫ c S ≪≫ (triv _).symm

/-- The trivialisation of a Weil pairing over the empty curve. -/
def weilTriv {S : Over (Spec (.of k))} (L M : (Total f S).Modules) :
    weilPairing L M ≅ structureModule S.left :=
  tensorTriv (tensorTriv (tensorTriv (triv (tensorObj L M)) (dualTriv (triv L)))
    (dualTriv (triv M))) (triv _)

theorem map_weilTriv {S : Over (Spec (.of k))} {L L' M M' : (Total f S).Modules} (e : L ≅ L')
    (e' : M ≅ M') : weilPairingMap e e' ≫ (weilTriv L' M').hom = (weilTriv L M).hom := by
  have dual' : ∀ {E E' : (Total f S).Modules} (a : E ≅ E'),
      dualMap (detCohomologyMap a.symm) ≫ (dualTriv (triv E')).hom = (dualTriv (triv E)).hom := by
    intro E E' a
    let i : detCohomology f S E ≅ detCohomology f S E' := triv E ≪≫ (triv E').symm
    have h : detCohomologyMap a.symm = i.inv := by
      rw [show i.inv = (triv E').hom ≫ (triv E).inv from rfl, ← map_triv a.symm, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [h]
    exact dualMap_dualTriv i (by simp [i])
  exact tensorMap_tensorTriv (tensorMap_tensorTriv (tensorMap_tensorTriv (map_triv _) (dual' e))
    (dual' e')) (Category.id_comp _)

variable (f) in
/-- A family of the shape of the twist formula, twisted by automorphisms of structure sheaves. -/
def twist (S : Over (Spec (.of k))) (r : ℕ) (E L : (Limits.pullback f S.hom).Modules)
    (_ : IsLocallyFreeOfRank r E) (_ : IsInvertible L) :
    tensorObj (detCohomology f S (tensorObj (X := Limits.pullback f S.hom) E L))
        (tensorPower (detCohomology f S
          (SheafOfModules.unit (Limits.pullback f S.hom).ringCatSheaf)) r) ≅
      tensorObj (tensorObj (detCohomology f S E) (tensorPower (detCohomology f S L) r))
        (weilPairing (det (X := Limits.pullback f S.hom) E r) L) :=
  tensorTriv (triv _) (tensorPowerTriv (triv _) r) ≪≫ c S ≪≫
    (tensorTriv (tensorTriv (triv E) (tensorPowerTriv (triv L) r)) (weilTriv _ L)).symm

/-! ### Signs depending on the base -/

/-- A sign of `±1` on each base. -/
def signAuto {S : Scheme.{u}} (p : Prop) [Decidable p] :
    structureModule S ≅ structureModule S :=
  if p then Iso.refl _ else
    { hom := -𝟙 _
      inv := -𝟙 _
      hom_inv_id := by simp
      inv_hom_id := by simp }

/-- The sign `1` on bases with at most one point and `-1` on the others. -/
def pointSign (S : Over (Spec (.of k))) : structureModule S.left ≅ structureModule S.left :=
  open Classical in signAuto (Subsingleton S.left)

/-- The base `Spec (ℚ × ℚ)`, with two points. -/
def twoPoints : Over (Spec (.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ))))

/-- The base `Spec ℚ`. -/
def onePoint : Over (Spec (.of ℚ)) :=
  Over.mk (𝟙 _)

/-- The first of the two points. -/
def firstPoint : onePoint ⟶ twoPoints :=
  Over.homMk (Spec.map (CommRingCat.ofHom (RingHom.fst ℚ ℚ))) <| by
    show Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim _ _))

/-- The sign that depends on the number of points does not commute with pullback. -/
theorem pointSign_not_natural :
    ¬ (pullback firstPoint.left).map (pointSign twoPoints).hom ≫ unitPullback firstPoint.left =
      unitPullback firstPoint.left ≫ (pointSign onePoint).hom := by
  have h₂ : ¬ Subsingleton twoPoints.left := fun h => by
    let p : PrimeSpectrum (ℚ × ℚ) := PrimeSpectrum.comap (RingHom.fst ℚ ℚ) ⊥
    let q : PrimeSpectrum (ℚ × ℚ) := PrimeSpectrum.comap (RingHom.snd ℚ ℚ) ⊥
    have e : p = q := @Subsingleton.elim _ h p q
    have : ((0, 1) : ℚ × ℚ) ∈ p.asIdeal := by simp [p]
    rw [e] at this
    simp [q] at this
  have h₁ : Subsingleton onePoint.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℚ))
  intro h
  simp only [pointSign, signAuto, if_pos h₁, if_neg h₂, Iso.refl_hom, Category.comp_id,
    Functor.map_neg, CategoryTheory.Functor.map_id, Preadditive.neg_comp, Category.id_comp] at h
  have h' : (1 : Γ(Spec (.of ℚ), ⊤)) = -1 := by
    have e := congrArg (fun χ => χ.app (firstPoint.left ⁻¹ᵁ ⊤)
      (pullbackSec firstPoint.left (structureModule twoPoints.left) ⊤
        (show Γ(structureModule twoPoints.left, ⊤) from (1 : Γ(twoPoints.left, ⊤))))) h
    have e₁ := unitPullback_pullbackSec firstPoint.left
      (show Γ(structureModule twoPoints.left, ⊤) from (1 : Γ(twoPoints.left, ⊤)))
    refine ((map_one (firstPoint.left.app ⊤).hom).symm.trans e₁.symm).trans (e.symm.trans ?_)
    exact congrArg Neg.neg (e₁.trans (map_one (firstPoint.left.app ⊤).hom))
  have h'' := congrArg (Scheme.ΓSpecIso (.of ℚ)).hom h'
  rw [map_neg, map_one] at h''
  norm_num at h''

end AlgebraicGeometry.DetCohomology.EmptyCurve
