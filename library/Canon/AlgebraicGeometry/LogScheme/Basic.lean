import Canon.AlgebraicGeometry.Variety.GoodReduction
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry
namespace Scheme

/-- A pre-log structure on `X` (Zariski site): a sheaf of commutative monoids `M`, `α : M → 𝒪_X`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-scheme. -/
structure PreLogStructure (X : Scheme.{u}) where
  monoid : TopCat.Presheaf CommMonCat.{u} X.carrier
  isSheaf : monoid.IsSheaf
  /-- The structure map `α : M → 𝒪_X`. -/
  α : monoid ⟶ X.presheaf ⋙ forget₂ CommRingCat CommMonCat

/-- The log condition: on every open, `α` restricts to a bijection `α⁻¹(𝒪_X^×) → 𝒪_X^×`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-scheme. -/
def PreLogStructure.IsLogStructure {X : Scheme.{u}} (P : X.PreLogStructure) : Prop :=
  ∀ U, Set.BijOn (P.α.app U).hom {m | IsUnit ((P.α.app U).hom m)} {a | IsUnit a}

/-- A log structure on `X`: a pre-log structure with `α⁻¹(𝒪_X^×) ≅ 𝒪_X^×`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-scheme. -/
structure LogStructure (X : Scheme.{u}) extends X.PreLogStructure where
  isLogStructure : toPreLogStructure.IsLogStructure

/-- A morphism of log structures on `X`: a map of monoid sheaves commuting with the maps to `𝒪_X`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-scheme. -/
structure LogStructure.Hom {X : Scheme.{u}} (L L' : X.LogStructure) where
  hom : L.monoid ⟶ L'.monoid
  comm : hom ≫ L'.α = L.α

/-- A log map over `f : X ⟶ Y`: `f♭ : M_Y → f_* M_X` with `α_X ∘ f♭ = f♯ ∘ α_Y`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-smooth-morphism. -/
structure Hom.LogMap {X Y : Scheme.{u}} (f : X ⟶ Y) (LX : X.LogStructure)
    (LY : Y.LogStructure) where
  hom : LY.monoid ⟶ f.base _* LX.monoid
  comm : ∀ (U : Y.Opens) (m : LY.monoid.obj (op U)),
    (LX.α.app (op (f ⁻¹ᵁ U))).hom ((hom.app (op U)).hom m) = f.app U ((LY.α.app (op U)).hom m)

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {LX : X.LogStructure} {LY : Y.LogStructure}
/-- `φ` is strict (`M_X = f*M_Y`): every log map over `f` factors as `φ` then a unique `M_X → L`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-smooth-morphism. -/
def Hom.LogMap.IsStrict (φ : Hom.LogMap f LX LY) : Prop :=
  ∀ (L : X.LogStructure) (ψ : Hom.LogMap f L LY),
    ∃! χ : LX.Hom L, ψ.hom = φ.hom ≫ (TopCat.Presheaf.pushforward _ f.base).map χ.hom

/-- The composite of log maps over `f` and `g`, a log map over `f ≫ g`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-smooth-morphism. -/
def Hom.LogMap.comp {g : Y ⟶ Z} {LZ : Z.LogStructure} (φ : Hom.LogMap f LX LY)
    (ψ : Hom.LogMap g LY LZ) : Hom.LogMap (f ≫ g) LX LZ where
  hom := ψ.hom ≫ (TopCat.Presheaf.pushforward _ g.base).map φ.hom
  comm U m := (φ.comm (g ⁻¹ᵁ U) ((ψ.hom.app (op U)).hom m)).trans
    (congrArg (fun x ↦ f.app (g ⁻¹ᵁ U) x) (ψ.comm U m))

/-- The monoid of sections of `𝒪_X(U)` invertible on `U ∩ X[1/p]`: `U ∩ D(p) ⊆ D(a)`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-con-canonical-log-structure. -/
def canonicalLogSubmonoid (X : Scheme.{u}) (p : ℕ) (U : X.Opens) : Submonoid Γ(X, U) where
  carrier := {a | U ⊓ X.basicOpen (p : Γ(X, ⊤)) ≤ X.basicOpen a}
  one_mem' := by change _ ≤ X.basicOpen (1 : Γ(X, U)); rw [basicOpen_one]; exact inf_le_left
  mul_mem' {a b} ha hb := by change _ ≤ X.basicOpen (a * b); rw [basicOpen_mul]; exact le_inf ha hb

/-- The presheaf of monoids `U ↦ {a ∈ 𝒪_X(U) | a invertible on U[1/p]}`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-con-canonical-log-structure. -/
def canonicalLogMonoid (X : Scheme.{u}) (p : ℕ) : TopCat.Presheaf CommMonCat.{u} X.carrier where
  obj U := CommMonCat.of (X.canonicalLogSubmonoid p U.unop)
  map {U V} i := CommMonCat.ofHom <| ((X.presheaf.map i).hom.toMonoidHom.comp
      (X.canonicalLogSubmonoid p U.unop).subtype).codRestrict
      (X.canonicalLogSubmonoid p V.unop) fun a ↦ by
    change _ ≤ X.basicOpen (X.presheaf.map i a.1); rw [basicOpen_res]
    exact le_inf inf_le_left ((inf_le_inf_right _ (leOfHom i.unop)).trans a.2)
  map_id U := CommMonCat.hom_ext (MonoidHom.ext fun a ↦
    Subtype.ext (ConcreteCategory.congr_hom (X.presheaf.map_id U) a.1))
  map_comp i j := CommMonCat.hom_ext (MonoidHom.ext fun a ↦
    Subtype.ext (ConcreteCategory.congr_hom (X.presheaf.map_comp i j) a.1))

/-- The canonical log structure `X_log`: sections of `𝒪_X` invertible once `p` is inverted.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-con-canonical-log-structure. -/
def canonicalLogStructure (X : Scheme.{u}) (p : ℕ) : X.LogStructure where
  monoid := X.canonicalLogMonoid p
  isSheaf := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ by
    obtain ⟨s, hs, huniq⟩ := TopCat.Sheaf.existsUnique_gluing X.sheaf U (fun i ↦ (sf i).1)
      fun i j ↦ congrArg Subtype.val (hsf i j)
    refine ⟨⟨s, fun x hx ↦ ?_⟩, fun i ↦ Subtype.ext (hs i),
      fun t ht ↦ Subtype.ext (huniq t.1 fun i ↦ congrArg Subtype.val (ht i))⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx.1
    have h : U i ⊓ X.basicOpen (p : Γ(X, ⊤)) ≤ X.basicOpen (sf i).1 := (sf i).2
    have hsi : X.presheaf.map (Opens.leSupr U i).op s = (sf i).1 := hs i
    rw [← hsi] at h
    exact ((h.trans (basicOpen_res X s (Opens.leSupr U i).op).le) ⟨hi, hx.2⟩).2
  α := { app U := CommMonCat.ofHom (X.canonicalLogSubmonoid p U.unop).subtype
         naturality _ _ _ := rfl }
  isLogStructure U := ⟨fun _ h ↦ h, fun _ _ _ _ h ↦ Subtype.ext h,
    fun a ha ↦ ⟨⟨a, le_of_le_of_eq inf_le_left (X.basicOpen_of_isUnit ha).symm⟩, ha, rfl⟩⟩

/-- The log map `X_log → Y_log` over any `f : X ⟶ Y` (e.g. `X_log → (Spec O_K)_log`): `f♯`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-con-canonical-log-structure. -/
def Hom.canonicalLogMap (f : X ⟶ Y) (p : ℕ) :
    Hom.LogMap f (X.canonicalLogStructure p) (Y.canonicalLogStructure p) where
  hom :=
    { app U := CommMonCat.ofHom <| ((f.app U.unop).hom.toMonoidHom.comp
          (Y.canonicalLogSubmonoid p U.unop).subtype).codRestrict
          (X.canonicalLogSubmonoid p (f ⁻¹ᵁ U.unop)) fun a x hx ↦ by
        have hx2 : x ∈ f ⁻¹ᵁ Y.basicOpen (p : Γ(Y, ⊤)) := by
          rw [preimage_basicOpen_top, map_natCast]; exact hx.2
        change x ∈ X.basicOpen (f.app U.unop a.1); rw [← preimage_basicOpen]
        exact a.2 ⟨hx.1, hx2⟩
      naturality U V i := CommMonCat.hom_ext (MonoidHom.ext fun a ↦
        Subtype.ext (ConcreteCategory.congr_hom (f.naturality i) a.1)) }
  comm _ _ := rfl

end Scheme
end AlgebraicGeometry

namespace ComplementaryLemmas

open AlgebraicGeometry

variable {X : Scheme.{u}} (L : X.LogStructure)

/-- `β : Q → M(U)` is a chart of the log structure `M` on `U`: there `M` is the log structure
associated to `Q → 𝒪_X`. So locally every section is `β(q)` times a unit, and `β(q) w = β(q')`, `w`
a unit, holds only if locally `q p = q' p'` and `β(p) = w β(p')` with `β(p')` a unit.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-smooth-morphism. -/
structure LogStructure.IsChart {U : X.Opens} {Q : Type*} [CommMonoid Q]
    (β : Q →* L.monoid.obj (op U)) : Prop where
  exists_associated {V : X.Opens} (hV : V ≤ U) (m : L.monoid.obj (op V)) {x : X} (hx : x ∈ V) :
    ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧ ∃ q,
      Associated (L.monoid.map (homOfLE (hW.trans hV)).op (β q)) (L.monoid.map (homOfLE hW).op m)
  exists_mul_eq_mul {V : X.Opens} (hV : V ≤ U) {q q' : Q} {w : L.monoid.obj (op V)} (hw : IsUnit w)
    (h : L.monoid.map (homOfLE hV).op (β q) * w = L.monoid.map (homOfLE hV).op (β q')) {x : X}
    (hx : x ∈ V) :
    ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧ ∃ p p', q * p = q' * p' ∧
      IsUnit (L.monoid.map (homOfLE (hW.trans hV)).op (β p')) ∧
      L.monoid.map (homOfLE (hW.trans hV)).op (β p) =
        L.monoid.map (homOfLE hW).op w * L.monoid.map (homOfLE (hW.trans hV)).op (β p')

/-- A log structure is fine if locally it has a chart by a finitely generated monoid with
cancellation.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-smooth-morphism. -/
def LogStructure.IsFine : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ (Q : Type) (_ : CancelCommMonoid Q)
    (β : Q →* L.monoid.obj (op U)), Monoid.FG Q ∧ LogStructure.IsChart L β

end ComplementaryLemmas

namespace AlgebraicGeometry
/-- A log scheme: a scheme with a log structure.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-scheme. -/
structure LogScheme where
  toScheme : Scheme.{u}
  logStructure : toScheme.LogStructure
/-- A morphism of log schemes: a morphism of schemes with a log map over it.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-smooth-morphism. -/
structure LogScheme.Hom (X Y : LogScheme.{u}) where
  base : X.toScheme ⟶ Y.toScheme
  logMap : Scheme.Hom.LogMap base X.logStructure Y.logStructure
/-- Composition of morphisms of log schemes.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-smooth-morphism. -/
def LogScheme.Hom.comp {X Y Z : LogScheme.{u}} (f : X.Hom Y) (g : Y.Hom Z) : X.Hom Z :=
  ⟨f.base ≫ g.base, f.logMap.comp g.logMap⟩
/-- Log-smooth (Kato): locally of finite presentation, and lifts `g` (`g ∘ i = a`, `f ∘ g = b`)
for squares `f ∘ a = b ∘ i` with `i : T₀ ↪ T` a strict square-zero closed immersion, `T` affine
and its log structure fine. Kato works on the étale site, defines log-smoothness only for fine `X`
and `Y`, and asks for the lifts étale-locally on `T`, not assumed affine; here log structures are
Zariski sheaves, `X` and `Y` are any log schemes, and the lift is asked on all of the affine `T`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-log-smooth-morphism. -/
def LogScheme.Hom.IsLogSmooth {X Y : LogScheme.{u}} (f : X.Hom Y) : Prop :=
  LocallyOfFinitePresentation f.base ∧
  ∀ (T₀ T : LogScheme.{u}) (i : T₀.Hom T) (a : T₀.Hom X) (b : T.Hom Y),
    IsAffine T.toScheme → ComplementaryLemmas.LogStructure.IsFine T.logStructure →
    IsClosedImmersion i.base → i.logMap.IsStrict →
    RingHom.ker i.base.appTop.hom ^ 2 = ⊥ → a.comp f = i.comp b →
    ∃ g : T.Hom X, i.comp g = a ∧ g.comp f = b

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K] {X : Scheme.{u}}
variable (R) in
/-- Good log-reduction: some integral model `𝒳` has `𝒳_log → (Spec O_K)_log` log-smooth.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-def-good-log-reduction. -/
def HasGoodLogReduction (p : ℕ) (f : X ⟶ Spec (.of K)) : Prop :=
  ∃ 𝒳 : IntegralModel R f, (⟨𝒳.hom, Scheme.Hom.canonicalLogMap 𝒳.hom p⟩ : LogScheme.Hom
    ⟨𝒳.model, 𝒳.model.canonicalLogStructure p⟩
    ⟨Spec (.of R), (Spec (.of R)).canonicalLogStructure p⟩).IsLogSmooth
/-- The log special fibre `X_log,k`: a log structure on `X_k = 𝒳 ×_R k` with a strict log map to
`𝒳_log` over `i : X_k ↪ 𝒳`, i.e. the log structure associated to `i*S_𝒳 → 𝒪_{X_k}`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.4, unnumbered (p. 175).
Catalogue: nt-con-the-log-special-fibre-x-log-k-of-a-log-smooth-integral-model. -/
structure IntegralModel.LogSpecialFibre [IsLocalRing R] (p : ℕ) {f : X ⟶ Spec (.of K)}
    (𝒳 : IntegralModel R f) where
  logStructure :
    Scheme.LogStructure (pullback 𝒳.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
  logMap : Scheme.Hom.LogMap (pullback.fst _ _) logStructure (𝒳.model.canonicalLogStructure p)
  isStrict : logMap.IsStrict

end AlgebraicGeometry
