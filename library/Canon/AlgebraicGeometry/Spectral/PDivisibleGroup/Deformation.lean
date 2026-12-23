import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

universe w v u

open CategoryTheory ComplementaryLemmas

noncomputable section

namespace CommAlgCat

variable {S T U : Type u} [CommRing S] [CommRing T] [CommRing U]

/-- `Res_φ ∘ Res_ψ ≅ Res_χ` when `ψ ∘ φ = χ`: base change along a composite (identity on rings).
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 3.0.7.
Catalogue: ht-con-first-order-deformation-from-a-point-and-a-derivation. -/
def restrictScalarsCompIso (φ : S →+* T) (ψ : T →+* U) (χ : S →+* U) (h : ∀ s, ψ (φ s) = χ s) :
    restrictScalars ψ ⋙ restrictScalars φ ≅ restrictScalars χ :=
  NatIso.ofComponents (fun A =>
    letI : Algebra T A := Algebra.compHom _ ψ
    letI : Algebra S A := Algebra.compHom _ φ
    isoMk (@AlgEquiv.ofRingEquiv S A A _ _ _ _ (Algebra.compHom _ χ) (RingEquiv.refl A)
      fun s => congrArg (algebraMap U A) (h s)))
    fun _ => hom_ext (AlgHom.ext fun _ => rfl)

/-- `𝟭 ≅ Res_{id}`: base change along the identity (identity on underlying rings).
See more: Lurie, Elliptic Cohomology II: Orientations, Example 3.0.6 (First Order Deformation).
Catalogue: ht-def-first-order-deformation. -/
def restrictScalarsIdIso : 𝟭 (CommAlgCat.{u} S) ≅ restrictScalars (RingHom.id S) :=
  NatIso.ofComponents (fun A => isoMk (@AlgEquiv.ofRingEquiv S A A _ _ _ _
    (Algebra.compHom _ (RingHom.id S)) (RingEquiv.refl A) fun _ => rfl))
    fun _ => hom_ext (AlgHom.ext fun _ => rfl)

end CommAlgCat

open CommAlgCat (restrictScalars restrictScalarsCompIso restrictScalarsIdIso)
open CategoryTheory.Functor (whiskerLeft whiskerRight isoWhiskerLeft isoWhiskerRight whiskeringLeft)

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} (p : ℕ) [Fact p.Prime]

/-- Let every object `X` of `D` have a functor `Φ X` on commutative `S`-algebras. The category of
pairs of an object `X` and an isomorphism of a given functor `G₀` on `R₀`-algebras with the
restriction of `Φ X` along `ρ : S → R₀`. -/
abbrev _root_.ComplementaryLemmas.DeformationPair {D : Type v} [Category.{w} D] {V : Type*} [Category* V]
    {S R₀ : Type u} [CommRing S] [CommRing R₀] (Φ : D ⥤ CommAlgCat.{u} S ⥤ V)
    (G₀ : CommAlgCat.{u} R₀ ⥤ V) (ρ : S →+* R₀) :=
  ObjectProperty.FullSubcategory fun X : StructuredArrow G₀
    (Φ ⋙ (whiskeringLeft _ _ V).obj (restrictScalars ρ)) => IsIso X.hom

section

variable {A : EInfinityRingSpace P} (A₀ : A.Pi0Ring) {R₀ : Type u} [CommRing R₀]
  (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) (ρ : A₀.ring →+* R₀)

/-- A map of deformations `(G, α) → (G', α')` is an equivalence if `G → G'` is one. -/
def _root_.ComplementaryLemmas.deformationEquivalences : MorphismProperty (DeformationPair
    ((ObjectProperty.ι (IsPDivisibleGroup A₀ p)).op ⋙ familyPoints A₀ p)
      (torsionPresheaf p G₀.obj) ρ) :=
  (pDivisibleGroupEquivalences A₀ p).inverseImage (ObjectProperty.ι _ ⋙ StructuredArrow.proj _ _)

/-- `Def_{G₀}(A, ρ_A)`, the infinity-category of deformations of a p-divisible group `G₀` over a
commutative ring `R₀` along `ρ_A : A → R₀`, with `ρ = π₀ρ_A`: pairs `(G, α)` of a p-divisible group
`G` over the `E∞`-ring `A` and an isomorphism `α` of `G₀` with `G_{R₀}`, stated for the torsion.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.0.3.
Catalogue: ht-def-deformation-of-a-p-divisible-group. -/
def PDivisibleGroupDeformation : SSet.{u + 1} :=
  localizedNerve (deformationEquivalences p A₀ G₀ ρ)

end

variable {κ : Type u} [Field κ]

/-- A *first order deformation* of `G₀` over a field `κ`: a deformation along `κ[ε]/(ε²) → κ`, where
`κ[ε]/(ε²)` is an ordinary ring.
See more: Lurie, Elliptic Cohomology II: Orientations, Example 3.0.6 (First Order Deformation).
Catalogue: ht-def-first-order-deformation. -/
abbrev FirstOrderDeformation (G₀ : PDivisibleGroupCat (discretePi0 P κ) p) :=
  DeformationPair (ObjectProperty.ι (IsClassicalPDivisibleGroup (discretePi0 P (DualNumber κ)) p))
    G₀.obj (TrivSqZeroExt.fstHom κ κ κ).toRingHom

/-- `(G, α : G₀ ≅ G_κ)` is *trivial*: some `β : (G₀)_{κ[ε]} ≅ G` reduces to `α` along `ε ↦ 0`.
See more: Lurie, Elliptic Cohomology II: Orientations, Example 3.0.6 (First Order Deformation).
Catalogue: ht-def-first-order-deformation. -/
def IsTrivialFirstOrderDeformation (G₀ : CommAlgCat.{u} κ ⥤ AddCommGrpCat.{u})
    (G : CommAlgCat.{u} (DualNumber κ) ⥤ AddCommGrpCat.{u})
    (α : G₀ ≅ restrictScalars (TrivSqZeroExt.fstHom κ κ κ).toRingHom ⋙ G) : Prop :=
  ∃ β : restrictScalars (TrivSqZeroExt.inlHom κ κ) ⋙ G₀ ≅ G,
    α.hom ≫ whiskerLeft _ β.inv = whiskerRight (restrictScalarsIdIso.hom ≫
      (restrictScalarsCompIso (TrivSqZeroExt.inlHom κ κ) _ (RingHom.id κ) fun _ => rfl).inv) G₀

variable {p} in
/-- A first order deformation is *trivial* if its `α` lifts to `(G₀)_{κ[ε]} ≅ G`.
See more: Lurie, Elliptic Cohomology II: Orientations, Example 3.0.6 (First Order Deformation).
Catalogue: ht-def-first-order-deformation. -/
def FirstOrderDeformation.IsTrivial {G₀ : PDivisibleGroupCat (discretePi0 P κ) p}
    (D : FirstOrderDeformation p G₀) : Prop :=
  IsTrivialFirstOrderDeformation G₀.obj D.obj.right.obj (@asIso _ _ _ _ D.obj.hom D.property)

end EInfinityRingSpace

variable {R : Type u} [CommRing R] {x : PrimeSpectrum R}

/-- `β : R → κ(x)[ε]/(ε²)`, `β(t) = β₀(t) + d(t)ε`, for a derivation `d : R → κ(x)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 3.0.7.
Catalogue: ht-con-first-order-deformation-from-a-point-and-a-derivation. -/
def Derivation.liftDualNumber (d : Derivation ℤ R x.asIdeal.ResidueField) :
    R →+* DualNumber x.asIdeal.ResidueField where
  toFun t := (algebraMap R _ t, d t)
  map_one' := TrivSqZeroExt.ext (map_one _) d.map_one_eq_zero
  map_mul' a b := TrivSqZeroExt.ext (map_mul _ a b)
    (show d (a * b) = algebraMap R _ a * d b + d a * algebraMap R _ b by
      rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]; ring)
  map_zero' := TrivSqZeroExt.ext (map_zero _) d.map_zero
  map_add' a b := TrivSqZeroExt.ext (map_add _ a b) (d.map_add a b)

namespace EInfinityRingSpace

variable (x)

/-- `G_d = G_{κ(x)[ε]}` along `β = β₀ + dε`, a first order deformation of `G_{κ(x)}`.
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 3.0.7.
Catalogue: ht-con-first-order-deformation-from-a-point-and-a-derivation. -/
def derivationDeformation (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u})
    (d : Derivation ℤ R x.asIdeal.ResidueField) :
    CommAlgCat.{u} (DualNumber x.asIdeal.ResidueField) ⥤ AddCommGrpCat.{u} :=
  restrictScalars d.liftDualNumber ⋙ G

/-- `α_d : G_{κ(x)} ≅ (G_d)_{κ(x)}` (`ε ↦ 0` after `β` is `β₀`).
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 3.0.7.
Catalogue: ht-con-first-order-deformation-from-a-point-and-a-derivation. -/
def derivationDeformationIso (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u})
    (d : Derivation ℤ R x.asIdeal.ResidueField) :
    restrictScalars (algebraMap R x.asIdeal.ResidueField) ⋙ G ≅
      restrictScalars (TrivSqZeroExt.fstHom x.asIdeal.ResidueField x.asIdeal.ResidueField
        x.asIdeal.ResidueField).toRingHom ⋙ derivationDeformation x G d :=
  isoWhiskerRight (restrictScalarsCompIso d.liftDualNumber _ _ fun _ => rfl).symm G

/-- `G` is *nonstationary*: `G_d` is nontrivial for all `x ∈ |Spec R|`, `d : R → κ(x)`, `d ≠ 0`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.0.8.
Catalogue: ht-def-nonstationary-p-divisible-group. -/
def IsNonstationary (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) : Prop :=
  ∀ (x : PrimeSpectrum R) (d : Derivation ℤ R x.asIdeal.ResidueField), d ≠ 0 →
    ¬ IsTrivialFirstOrderDeformation _ _ (derivationDeformationIso x G d)

end EInfinityRingSpace

namespace AdicEInfinityRing

open EInfinityRingSpace (discretePi0 PDivisibleGroupCat IsPDivisibleGroup)

variable {P : Operad.EInfinityPair.{u}} {V : Type v} [Category.{w} V]

/-- A commutative ring `R₀` as an adic `E∞`-ring: discrete, ideal of definition `0`.
See more: Lurie, Elliptic Cohomology II: Orientations, Example 3.1.2.
Catalogue: ht-con-tautological-g-0-tagging-of-g-0-itself. -/
abbrev ofCommRing (R₀ : Type u) [CommRing R₀] : AdicEInfinityRing P :=
  letI : TopologicalSpace R₀ := ⊥
  haveI : DiscreteTopology R₀ := ⟨rfl⟩
  { ring := EInfinityRingSpace.ofCommRing P R₀, pi0 := EInfinityRingSpace.discretePi0 P R₀,
    top := ⊥, isAdicTopology := ⟨⊥, Submodule.fg_bot, is_bot_adic_iff.2 ‹_›⟩ }

/-- A `G₀`-tagging `(I, μ, α)` of `G` over an adic `A`: an ideal of definition `I ⊆ π₀A`,
`μ : R₀ → π₀A/I` and `α : (G₀)_{π₀A/I} ≅ G_{π₀A/I}` (`G₀` along `μ`, `G` along `π₀A → π₀A/I`).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.1.
Catalogue: ht-def-g-0-tagging-of-a-p-divisible-group. -/
structure Tagging (A : AdicEInfinityRing P) {R₀ : Type u} [CommRing R₀]
    (G₀ : CommAlgCat.{u} R₀ ⥤ V) (G : CommAlgCat.{u} A.pi0.ring ⥤ V) where
  /-- `I`. -/ I : Ideal A.pi0.ring
  isIdealOfDefinition : IsIdealOfDefinition I
  /-- `μ`. -/ μ : R₀ →+* A.pi0.ring ⧸ I
  /-- `α`. -/ α : restrictScalars μ ⋙ G₀ ≅ restrictScalars (Ideal.Quotient.mk I) ⋙ G

namespace Tagging

variable {A : AdicEInfinityRing P} {R₀ : Type u} [CommRing R₀] {G₀ : CommAlgCat.{u} R₀ ⥤ V}
  {G : CommAlgCat.{u} A.pi0.ring ⥤ V}

/-- `α` over `π₀A/J`, `J ⊇ I`: `(G₀)_{π₀A/J} ≅ G_{π₀A/J}`, `G₀` along `χ = (R₀ → π₀A/I → π₀A/J)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.1.
Catalogue: ht-def-g-0-tagging-of-a-p-divisible-group. -/
def reduce (t : Tagging A G₀ G) {J : Ideal A.pi0.ring} (h : t.I ≤ J)
    (χ : R₀ →+* A.pi0.ring ⧸ J) (hχ : ∀ r, Ideal.Quotient.factor h (t.μ r) = χ r) :
    restrictScalars χ ⋙ G₀ ≅ restrictScalars (Ideal.Quotient.mk J) ⋙ G :=
  isoWhiskerRight (restrictScalarsCompIso t.μ _ χ hχ).symm G₀ ≪≫
    isoWhiskerLeft (restrictScalars (Ideal.Quotient.factor h)) t.α ≪≫
      isoWhiskerRight (restrictScalarsCompIso _ _ _ (Ideal.Quotient.factor_mk h)) G

/-- `t ~ t'`: some ideal of definition `J ⊇ I, I'` has `μ = μ'` and `α = α'` over `π₀A/J`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.1.
Catalogue: ht-def-g-0-tagging-of-a-p-divisible-group. -/
def Rel (t t' : Tagging A G₀ G) : Prop :=
  ∃ (J : Ideal A.pi0.ring) (_ : IsIdealOfDefinition J) (h : t.I ≤ J) (h' : t'.I ≤ J)
    (hμ : ∀ r, Ideal.Quotient.factor h' (t'.μ r) = (Ideal.Quotient.factor h).comp t.μ r),
    (t.reduce h _ fun _ => rfl).hom = (t'.reduce h' _ hμ).hom

/-- The tautological `G₀`-tagging `(0, id, id)` of `G₀` over the discrete `R₀` (`R₀ = π₀R₀/0`).
See more: Lurie, Elliptic Cohomology II: Orientations, Example 3.1.2.
Catalogue: ht-con-tautological-g-0-tagging-of-g-0-itself. -/
def tautological (R₀ : Type u) [CommRing R₀] (G₀ : CommAlgCat.{u} R₀ ⥤ V) :
    Tagging (ofCommRing (P := P) R₀) G₀ G₀ where
  I := ⊥
  isIdealOfDefinition :=
    letI : TopologicalSpace R₀ := ⊥
    haveI : DiscreteTopology R₀ := ⟨rfl⟩
    ⟨Submodule.fg_bot, is_bot_adic_iff.2 ‹_›⟩
  μ := Ideal.Quotient.mk ⊥
  α := Iso.refl _

end Tagging

namespace Tagging

variable {A : AdicEInfinityRing P} {R₀ : Type u} [CommRing R₀] {G₀ : CommAlgCat.{u} R₀ ⥤ V}
  {G G' : CommAlgCat.{u} A.pi0.ring ⥤ V}

/-- `f : G → G'` carries `t` to `t'`: over `π₀A/J`, `J ⊇ I, I'` an ideal of definition, `μ = μ'`
(`= χ`) and `f_{π₀A/J} ∘ α = α'` (a map of the fibre product at `J`).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.4.
Catalogue: ht-def-deformation-functor-of-a-p-divisible-group. -/
def IsCompatible (f : G ⟶ G') (t : Tagging A G₀ G) (t' : Tagging A G₀ G') : Prop :=
  ∃ (J : Ideal A.pi0.ring) (_ : IsIdealOfDefinition J) (h : t.I ≤ J) (h' : t'.I ≤ J)
    (χ : R₀ →+* A.pi0.ring ⧸ J) (hχ : ∀ r, Ideal.Quotient.factor h (t.μ r) = χ r)
    (hχ' : ∀ r, Ideal.Quotient.factor h' (t'.μ r) = χ r),
    (t.reduce h χ hχ).hom ≫ whiskerLeft (restrictScalars (Ideal.Quotient.mk J)) f =
      (t'.reduce h' χ hχ').hom

end Tagging

/-- `J ⊔ J'` is an ideal of definition: `(J ⊔ J')^(n + mn) ⊆ Jⁿ` once `J'^m ⊆ J`. Serves the
`Category` instance on `ComplementaryLemmas.TaggedObject` (`comp`).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.4.
Catalogue: ht-def-deformation-functor-of-a-p-divisible-group. -/
private theorem isIdealOfDefinition_sup {A : AdicEInfinityRing P} {J J' : Ideal A.pi0.ring}
    (hJ : IsIdealOfDefinition J) (hJ' : IsIdealOfDefinition J') : IsIdealOfDefinition (J ⊔ J') := by
  have : IsTopologicalRing A.pi0.ring := by
    have h := hJ.2
    unfold IsAdic at h
    rw [h]
    exact (Ideal.nonarchimedean J).toIsTopologicalRing
  obtain ⟨hJo, hJn⟩ := isAdic_iff.1 hJ.2
  obtain ⟨-, hJ'n⟩ := isAdic_iff.1 hJ'.2
  refine ⟨Submodule.FG.sup hJ.1 hJ'.1, isAdic_iff.2 ⟨fun n => Submodule.isOpen_mono
    (Ideal.pow_right_mono le_sup_left n) (hJo n), fun s hs => ?_⟩⟩
  obtain ⟨n, hn⟩ := hJn s hs
  obtain ⟨m, hm⟩ := hJ'n J ((pow_one J ▸ hJo 1).mem_nhds J.zero_mem)
  refine ⟨n + m * n, fun x hx => hn ?_⟩
  have hle : J ^ n ⊔ J' ^ (m * n) ≤ J ^ n :=
    sup_le le_rfl (pow_mul J' m n ▸ Ideal.pow_right_mono hm n)
  exact hle (Ideal.sup_pow_add_le_pow_sup_pow hx)

/-- `F(u) ≫ F(v) = F(w) ≫ F(v')` for maps of algebras with `v ∘ u = v' ∘ w`. Serves the
`Category` instance on `ComplementaryLemmas.TaggedObject` (`comp`).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.4.
Catalogue: ht-def-deformation-functor-of-a-p-divisible-group. -/
private theorem map_comp_map_eq {S : Type u} [CommRing S]
    (F : CommAlgCat.{u} S ⥤ V) {X Y Z W : CommAlgCat.{u} S} (u : X ⟶ Y)
    (v : Y ⟶ Z) (w : X ⟶ W) (v' : W ⟶ Z) (e : ∀ x, v.hom (u.hom x) = v'.hom (w.hom x)) :
    F.map u ≫ F.map v = F.map w ≫ F.map v' := by
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (CommAlgCat.hom_ext (AlgHom.ext e))

namespace Tagging

variable {A : AdicEInfinityRing P} {R₀ : Type u} [CommRing R₀] {G₀ : CommAlgCat.{u} R₀ ⥤ V}

/-- Reducing along `I ⊆ J ⊆ K` is reducing along `I ⊆ K`. Serves the `Category` instance on
`ComplementaryLemmas.TaggedObject` (`comp`).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.4.
Catalogue: ht-def-deformation-functor-of-a-p-divisible-group. -/
private theorem reduce_hom_app_trans {G : CommAlgCat.{u} A.pi0.ring ⥤ V}
    (t : Tagging A G₀ G) {J K : Ideal A.pi0.ring} (h : t.I ≤ J) (hJK : J ≤ K)
    (χ : R₀ →+* A.pi0.ring ⧸ J) (hχ : ∀ r, Ideal.Quotient.factor h (t.μ r) = χ r)
    (χK : R₀ →+* A.pi0.ring ⧸ K) (hK : ∀ r, Ideal.Quotient.factor hJK (χ r) = χK r)
    (hχK : ∀ r, Ideal.Quotient.factor (h.trans hJK) (t.μ r) = χK r)
    (B : CommAlgCat.{u} (A.pi0.ring ⧸ K)) :
    (t.reduce (h.trans hJK) χK hχK).hom.app B =
      G₀.map ((restrictScalarsCompIso χ _ χK hK).inv.app B) ≫
        (t.reduce h χ hχ).hom.app ((restrictScalars (Ideal.Quotient.factor hJK)).obj B) ≫
          G.map ((restrictScalarsCompIso (Ideal.Quotient.mk J) _ _
            (Ideal.Quotient.factor_mk hJK)).hom.app B) := by
  let d := (restrictScalarsCompIso (Ideal.Quotient.factor h) (Ideal.Quotient.factor hJK)
    (Ideal.Quotient.factor (h.trans hJK)) (Ideal.Quotient.factor_comp_apply h hJK)).inv.app B
  have hn := t.α.hom.naturality d
  simp only [Functor.comp_map] at hn
  simp only [Tagging.reduce, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.symm_hom, Category.assoc]
  conv_rhs => rw [← Category.assoc, map_comp_map_eq G₀
    ((restrictScalarsCompIso χ _ χK hK).inv.app B) ((restrictScalarsCompIso t.μ _ χ hχ).inv.app
      ((restrictScalars (Ideal.Quotient.factor hJK)).obj B)) ((restrictScalarsCompIso t.μ
    (Ideal.Quotient.factor (h.trans hJK)) χK hχK).inv.app B) ((restrictScalars t.μ).map d)
    fun _ => rfl, Category.assoc, reassoc_of% hn, ← G.map_comp, ← G.map_comp]
  exact congrArg (fun k => _ ≫ _ ≫ G.map k) (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

/-- Compatibility over `π₀A/J` persists over `π₀A/K`, `K ⊇ J`. Serves the `Category` instance
on `ComplementaryLemmas.TaggedObject` (`comp`).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.4.
Catalogue: ht-def-deformation-functor-of-a-p-divisible-group. -/
private theorem reduce_hom_whiskerLeft_of_le
    {G G' : CommAlgCat.{u} A.pi0.ring ⥤ V} (f : G ⟶ G') (t : Tagging A G₀ G)
    (t' : Tagging A G₀ G') {J K : Ideal A.pi0.ring}
    (h : t.I ≤ J) (h' : t'.I ≤ J) (hJK : J ≤ K) (χ : R₀ →+* A.pi0.ring ⧸ J)
    (hχ : ∀ r, Ideal.Quotient.factor h (t.μ r) = χ r)
    (hχ' : ∀ r, Ideal.Quotient.factor h' (t'.μ r) = χ r) (χK : R₀ →+* A.pi0.ring ⧸ K)
    (hK : ∀ r, Ideal.Quotient.factor hJK (χ r) = χK r)
    (e : (t.reduce h χ hχ).hom ≫ whiskerLeft (restrictScalars (Ideal.Quotient.mk J)) f =
      (t'.reduce h' χ hχ').hom) :
    (t.reduce (h.trans hJK) χK fun r => by
        rw [← hK, ← hχ, Ideal.Quotient.factor_comp_apply]).hom ≫
      whiskerLeft (restrictScalars (Ideal.Quotient.mk K)) f =
    (t'.reduce (h'.trans hJK) χK fun r => by
        rw [← hK, ← hχ', Ideal.Quotient.factor_comp_apply]).hom := by
  refine NatTrans.ext (funext fun B => ?_)
  have e' := congrArg (fun θ => θ.app ((restrictScalars (Ideal.Quotient.factor hJK)).obj B)) e
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at e' ⊢
  rw [reduce_hom_app_trans t h hJK χ hχ χK hK, reduce_hom_app_trans t' h' hJK χ hχ' χK hK,
    Category.assoc, Category.assoc, f.naturality, reassoc_of% e']

/-- Composites are compatible over `π₀A/(J ⊔ J')`. Serves the `Category` instance on
`ComplementaryLemmas.TaggedObject` (`comp`).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.4.
Catalogue: ht-def-deformation-functor-of-a-p-divisible-group. -/
private theorem isCompatible_comp {G G' G'' : CommAlgCat.{u} A.pi0.ring ⥤ V}
    {f : G ⟶ G'} {g : G' ⟶ G''} {t : Tagging A G₀ G} {t' : Tagging A G₀ G'}
    {t'' : Tagging A G₀ G''} : t.IsCompatible f t' → t'.IsCompatible g t'' →
    t.IsCompatible (f ≫ g) t'' := by
  rintro ⟨J, hJ, h, h', χ, hχ, hχ', e⟩ ⟨J', hJ', k', k'', χ', hk', hk'', e'⟩
  have hK : ∀ r, Ideal.Quotient.factor (le_sup_right : J' ≤ J ⊔ J') (χ' r) =
      (Ideal.Quotient.factor le_sup_left).comp χ r := fun r => by
    rw [RingHom.comp_apply, ← hχ', ← hk', Ideal.Quotient.factor_comp_apply,
      Ideal.Quotient.factor_comp_apply]
  refine ⟨J ⊔ J', isIdealOfDefinition_sup hJ hJ', h.trans le_sup_left, k''.trans le_sup_right,
    (Ideal.Quotient.factor le_sup_left).comp χ,
    fun r => by rw [RingHom.comp_apply, ← hχ, Ideal.Quotient.factor_comp_apply],
    fun r => by rw [← hK, ← hk'', Ideal.Quotient.factor_comp_apply], ?_⟩
  rw [Functor.whiskerLeft_comp, ← Category.assoc,
    reduce_hom_whiskerLeft_of_le f t t' h h' le_sup_left χ hχ hχ' _ (fun _ => rfl) e]
  exact reduce_hom_whiskerLeft_of_le g t' t'' k' k'' le_sup_right χ' hk' hk'' _ hK e'

/-- Taggings in one class are compatible under the identity. Serves the `Category` instance on
`ComplementaryLemmas.TaggedObject` (`comp`).
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.4.
Catalogue: ht-def-deformation-functor-of-a-p-divisible-group. -/
private theorem isCompatible_id_of_eqvGen {G : CommAlgCat.{u} A.pi0.ring ⥤ V}
    {t t' : Tagging A G₀ G} (e : Relation.EqvGen Tagging.Rel t t') : t.IsCompatible (𝟙 G) t' := by
  induction e with
  | rel t t' r =>
    obtain ⟨J, hJ, h, h', hμ, e⟩ := r
    exact ⟨J, hJ, h, h', _, fun _ => rfl, hμ, by
      rw [Functor.whiskerLeft_id', Category.comp_id]; exact e⟩
  | refl t =>
    exact ⟨t.I, t.isIdealOfDefinition, le_rfl, le_rfl, (Ideal.Quotient.factor le_rfl).comp t.μ,
      fun _ => rfl, fun _ => rfl, by rw [Functor.whiskerLeft_id', Category.comp_id]⟩
  | symm t t' _ ih =>
    obtain ⟨J, hJ, h, h', χ, hχ, hχ', e⟩ := ih
    refine ⟨J, hJ, h', h, χ, hχ', hχ, ?_⟩
    rw [Functor.whiskerLeft_id', Category.comp_id] at e ⊢
    exact e.symm
  | trans t t' t'' _ _ ih ih' =>
    have := isCompatible_comp ih ih'
    rwa [Category.comp_id] at this

end Tagging

/-- Let every object `X` of `D` have a functor `Φ X` on commutative `π₀A`-algebras. The objects are
the objects `X` of `D` with a class of `G₀`-taggings of `Φ X`. -/
def _root_.ComplementaryLemmas.TaggedObject {D : Type*} [Category* D] (A : AdicEInfinityRing P)
    (Φ : D ⥤ CommAlgCat.{u} A.pi0.ring ⥤ V) {R₀ : Type u} [CommRing R₀]
    (G₀ : CommAlgCat.{u} R₀ ⥤ V) :=
  Σ X : D, Quot (Tagging.Rel (A := A) (G₀ := G₀) (G := Φ.obj X))

section

variable {D : Type*} [Category* D] (A : AdicEInfinityRing P)
  (Φ : D ⥤ CommAlgCat.{u} A.pi0.ring ⥤ V) {R₀ : Type u} [CommRing R₀] (G₀ : CommAlgCat.{u} R₀ ⥤ V)

/-- A map `(X, [t]) → (X', [t'])` is a map `X → X'` that carries some `t ∈ [t]` to some `t' ∈ [t']`
over some `π₀A/J`. Composites are compatible over `π₀A/(J + J')`, an ideal of definition. -/
instance : Category (TaggedObject A Φ G₀) where
  Hom X Y := { f : X.1 ⟶ Y.1 // ∃ t t', Quot.mk _ t = X.2 ∧ Quot.mk _ t' = Y.2 ∧
    Tagging.IsCompatible (Φ.map f) t t' }
  id X := ⟨𝟙 X.1, by
    obtain ⟨t, ht⟩ := Quot.exists_rep X.2
    rw [Φ.map_id]
    exact ⟨t, t, ht, ht, Tagging.isCompatible_id_of_eqvGen (Relation.EqvGen.refl t)⟩⟩
  comp f g := ⟨f.1 ≫ g.1, by
    obtain ⟨t₁, t₂, h₁, h₂, hf⟩ := f.2
    obtain ⟨t₂', t₃, h₂', h₃, hg⟩ := g.2
    have := Tagging.isCompatible_comp (Tagging.isCompatible_comp hf
      (Tagging.isCompatible_id_of_eqvGen (Quot.eqvGen_exact (h₂.trans h₂'.symm)))) hg
    rw [Category.comp_id, ← Φ.map_comp] at this
    exact ⟨t₁, t₃, h₁, h₃, this⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The functor that forgets the taggings. -/
def _root_.ComplementaryLemmas.TaggedObject.forget : TaggedObject A Φ G₀ ⥤ D where
  obj X := X.1
  map f := f.1

end

variable (p : ℕ) [Fact p.Prime] (A : AdicEInfinityRing P) {R₀ : Type u} [CommRing R₀]
  (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p)

/-- The category of deformations of `G₀` over the ordinary adic ring `π₀A`: p-divisible groups over
this ring with a class of `G₀`-taggings. -/
abbrev _root_.ComplementaryLemmas.ClassicalDeformation :=
  TaggedObject A (ObjectProperty.ι (IsClassicalPDivisibleGroup A.pi0 p)) G₀.obj

/-- `Def_{G₀}(A)`, the infinity-category of deformations of a p-divisible group `G₀` over an adic
`E∞`-ring `A`: p-divisible groups `G` over `A` with a class of `G₀`-taggings of `G`, stated for the
torsion of `G₀` and `G`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.1.4.
Catalogue: ht-def-deformation-functor-of-a-p-divisible-group. -/
def PDivisibleGroupDeformation : SSet.{u + 1} :=
  localizedNerve ((pDivisibleGroupEquivalences A.pi0 p).inverseImage
    (TaggedObject.forget A ((ObjectProperty.ι (IsPDivisibleGroup A.pi0 p)).op ⋙
      familyPoints A.pi0 p) (torsionPresheaf p G₀.obj)))

end AdicEInfinityRing

end
