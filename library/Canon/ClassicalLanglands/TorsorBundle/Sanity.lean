import Canon.ClassicalLanglands.AdjointComodule.Sanity
import Canon.ClassicalLanglands.TorsorBundle
import Canon.Comodule.Monoidal
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.AlongSection
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Constant
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Invariant
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointEval
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.ProductThickening
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorBaseChange
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the bundles associated with a torsor

* An associated bundle is a vector bundle of the dimension of the representation. A section of the
  torsor identifies it with the functions with values in the representation; on a point each
  rational point of the torsor gives an isomorphism with the representation, which depends on it.
* The bundle is compatible with maps of torsors and of representations.
* A fixed vector of a representation gives a constant section of the associated bundle; for the
  trivial representation the sections over every open are the functions on that open and no others.
* The sections of the adjoint bundle are the infinitesimal automorphisms of the torsor, by the
  infinitesimal translation `p ↦ p (1 + ε s(p))`.
* For a commutative group every tangent vector at the unit gives a section of the adjoint bundle.
* A tangent vector moved by the adjoint representation gives none on a torsor with a rational
  point; so for `SL₂` some tangent vector gives none on the trivial torsor.
* The infinitesimal translation by the section of a tangent vector `ξ` is the point
  `f ↦ f(1) + ξ(f) ε`; for the multiplicative group and `ξ = d/dt` at one the coordinate becomes
  `1 + ε`.
-/

namespace AlgebraicGeometry.SchemeTorsorBundleTests

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TensorProduct HopfAlgebra
open Coalgebra (IsCocomm)
open scoped MonObj
open ClassicalLanglands (totalSections overSections projMap actMap evalCoact)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- An associated bundle is a vector bundle of the dimension of the representation. -/
theorem isLocallyFreeOfRank (V : FDComod.{u, u} k H) :
    Scheme.Modules.IsLocallyFreeOfRank (Module.finrank k V) (P.associatedBundle V) :=
  P.isTorsorAction.isLocallyFreeOfRank_associatedBundle V

/-- The composite `s ∘ σ` of a section `s` of an associated bundle with a section `σ` of the torsor:
a function on `U` with values in the representation. -/
def compSection {σ : Y ⟶ P.tot} (hσ : σ ≫ P.proj = 𝟙 Y) (V : FDComod.{u, u} k H) (U : Y.left.Opens)
    (s : Γ(P.associatedBundle V, U)) : overSections Y.hom U ⊗[k] V :=
  (ClassicalLanglands.overMap σ.left (by rw [Over.w P.proj, Over.w σ])
    (SchemeTorsor.le_preimage_section hσ U)).toLinearMap.rTensor V
      (show ClassicalLanglands.equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
        V U from s).1

/-- A section `σ` of the torsor identifies the sections of an associated bundle over `U` with the
functions on `U` with values in the representation, by `s ↦ s ∘ σ`. -/
theorem bijective_compSection {σ : Y ⟶ P.tot} (hσ : σ ≫ P.proj = 𝟙 Y) (V : FDComod.{u, u} k H)
    (U : Y.left.Opens) : Function.Bijective (compSection P hσ V U) :=
  SchemeTorsor.bijective_valuesAlong hσ V U

section Point

variable {S : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
  (Over.mk (𝟙 (Spec (CommRingCat.of k))))} (V : FDComod.{u, u} k H)

/-- The value of a section at a rational point `x` of a torsor on a point. -/
def valueAt (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S.tot)
    (s : Γ(S.associatedBundle V, ⊤)) : V :=
  ClassicalLanglands.evalSection _ S.proj.left V x.left (by
    rw [Over.w S.proj, Over.w x]
    exact (Spec.map_id _).symm)
    (show ClassicalLanglands.equivariantSections _ S.proj.left S.schemeAct S.schemeAct_proj V ⊤
      from s).1

/-- On a point the value at a rational point of the torsor identifies the sections of the
associated bundle with the representation. -/
theorem bijective_valueAt (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S.tot) :
    Function.Bijective (valueAt V x) := by
  have hx : x ≫ S.proj = 𝟙 _ := Over.OverMorphism.ext
    ((Category.comp_id _).symm.trans (Over.w (x ≫ S.proj)))
  have h₁ : 𝟙 (Spec (CommRingCat.of k)) ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap k k)) :=
    (Category.comp_id _).trans (Spec.map_id _).symm
  let c := ClassicalLanglands.functionEval (z := 𝟙 (Spec (CommRingCat.of k))) ⊤ (𝟙 _) h₁ le_rfl
  have hc : Function.Bijective c := by
    refine (AlgEquiv.ofBijective (ClassicalLanglands.toSpecSections (k := k) k)
      ClassicalLanglands.bijective_toSpecSections).symm.bijective.comp ?_
    have e : Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of k))) ⊤ ⊤ le_rfl = 𝟙 _ :=
      (Category.id_comp _).trans ((Spec (CommRingCat.of k)).presheaf.map_id _)
    have h : ∀ a, ClassicalLanglands.overMap (z := 𝟙 (Spec (CommRingCat.of k))) (W := ⊤) (W' := ⊤)
        (𝟙 _) h₁ le_rfl a = a := fun a => congrArg (fun φ => φ.hom a) e
    exact (funext h : _ = id) ▸ Function.bijective_id
  let c' := LinearEquiv.ofBijective c.toLinearMap hc
  have h := ((c'.rTensor V).trans (TensorProduct.lid k V)).bijective.comp
    (bijective_compSection S hx V ⊤)
  convert! h using 1
  funext s
  refine congrArg (TensorProduct.lid k V) ?_
  refine Eq.trans ?_ (LinearMap.rTensor_comp_apply V c.toLinearMap
    (SchemeTorsor.alongSection hx ⊤).toLinearMap _)
  refine LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext fun a => ?_)) _
  exact (ClassicalLanglands.functionEval_overMap _ (by rw [Over.w S.proj, Over.w x]; rfl)
    _ _ _ _ (Category.id_comp _) _ _ a).symm

/-- The value at `x` is `g` times the value at `x g`: the identification depends on the point. -/
theorem valueAt_eq (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S.tot)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (γ : WithConv (H →ₐ[k] k))
    (hγ : g.left = Spec.map (CommRingCat.ofHom γ.ofConv.toRingHom))
    (s : Γ(S.associatedBundle V, ⊤)) :
    valueAt V x s = ClassicalLanglands.pointOp V γ (valueAt V (lift x g ≫ S.act) s) := by
  refine (ClassicalLanglands.evalSection_eq_pointOp _ S.proj.left S.schemeAct S.schemeAct_proj V
    x.left _ γ s).trans ?_
  have e : ClassicalLanglands.productPoint (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom S.proj.left
      x.left (by rw [Over.w S.proj, Over.w x]; exact (Spec.map_id _).symm) γ ≫ S.schemeAct =
        (lift x g ≫ S.act).left := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.act.left) ?_)
    apply Limits.pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Limits.pullback.lift_fst _ _ _).trans
        (Category.comp_id _))).trans ?_)
      exact (ClassicalLanglands.productPoint_fst _ _ _ _ _).trans
        (congrArg CommaMorphism.left (lift_fst x g)).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Limits.pullback.lift_snd _ _ _).trans
        (Category.comp_id _))).trans ?_)
      exact (ClassicalLanglands.productPoint_snd _ _ _ _ _).trans
        (hγ.symm.trans (congrArg CommaMorphism.left (lift_snd x g)).symm)
  simp only [valueAt, e]

end Point

variable {P} in
/-- Along a map of torsors over `f` the inverse image of an associated bundle is the associated
bundle, naturally in the representation. -/
theorem isIso_bundleComparison {Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
    (m : SchemeTorsor.MapOver f Q P) (V : FDComod.{u, u} k H) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _).symm
      (SchemeTorsor.bundleComparison m V)) :=
  ClassicalLanglands.isIso_comparison _ _ _ _ _ V P.isTorsorAction Q.isTorsorAction

variable {P} in
/-- The comparison is natural in the representation. -/
theorem bundleComparison_natural {Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
    (m : SchemeTorsor.MapOver f Q P) {V W : FDComod.{u, u} k H} (φ : V ⟶ W) :
    ClassicalLanglands.associatedBundleMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj φ ≫
        SchemeTorsor.bundleComparison m W =
      SchemeTorsor.bundleComparison m V ≫ (Scheme.Modules.pushforward f.left).map
        (ClassicalLanglands.associatedBundleMap Y'.hom Q.proj.left Q.schemeAct Q.schemeAct_proj
          φ) :=
  (ClassicalLanglands.associatedBundleComparison _ _ _ _ _ _ _ _ _ _ _ _ _).naturality φ

/-- A vector fixed by the group gives a constant section over every open. -/
theorem exists_constant_section (V : FDComod.{u, u} k H) (v : V)
    (hv : V.coact v = v ⊗ₜ[k] (1 : H)) (U : Y.left.Opens) :
    ∃ s : Γ(P.associatedBundle V, U),
      Subtype.val (p := fun x => x ∈ ClassicalLanglands.equivariantSections Y.hom P.proj.left
        P.schemeAct P.schemeAct_proj V U) s =
          (1 : totalSections Y.hom P.proj.left U) ⊗ₜ[k] v := by
  exact ⟨⟨_, ClassicalLanglands.one_tmul_mem_equivariantSections Y.hom P.proj.left
    P.schemeAct P.schemeAct_proj V hv U⟩, rfl⟩

/-- The basis vector of the trivial representation. -/
def unitVector : FDComod.unitObj k H :=
  (1 : k)

theorem tmul_unitVector_inj {M : Type u} [AddCommGroup M] [Module k M] {a b : M}
    (h : a ⊗ₜ[k] unitVector (k := k) (H := H) = b ⊗ₜ[k] unitVector) : a = b :=
  (one_smul k a).symm.trans ((TensorProduct.rid_tmul a (1 : k)).symm.trans
    ((congrArg (TensorProduct.rid k M) h).trans
      ((TensorProduct.rid_tmul b (1 : k)).trans (one_smul k b))))

/-- The bundle of the trivial representation is the sheaf of functions of the base: every
section over an open is the pullback of exactly one function on it. -/
theorem unitObj_sections (U : Y.left.Opens) (s : Γ(P.associatedBundle (FDComod.unitObj k H), U)) :
    ∃! r : Γ(Y.left, U),
      TensorProduct.rid k (totalSections Y.hom P.proj.left U)
          (Subtype.val (p := fun x => x ∈ ClassicalLanglands.equivariantSections Y.hom P.proj.left
            P.schemeAct P.schemeAct_proj (FDComod.unitObj k H) U) s) =
        (show totalSections Y.hom P.proj.left U from (P.proj.left.app U).hom r) := by
  obtain ⟨x, hx⟩ := s
  obtain ⟨a, rfl⟩ : ∃ a : totalSections Y.hom P.proj.left U,
      a ⊗ₜ[k] unitVector (k := k) (H := H) = x :=
    ⟨TensorProduct.rid k _ x, (TensorProduct.rid k _).symm_apply_apply x⟩
  change ClassicalLanglands.constTwist _ _ _ U (a ⊗ₜ[k] unitVector (k := k) (H := H)) =
    ClassicalLanglands.actTwist _ _ _ _ _ U (a ⊗ₜ[k] unitVector (k := k) (H := H)) at hx
  have he : evalCoact (H := H) Y.hom P.proj.left (FDComod.unitObj k H) U unitVector =
      1 ⊗ₜ[k] unitVector (k := k) (H := H) := by
    simp [evalCoact, unitVector]
  rw [ClassicalLanglands.actTwist_tmul, he, ClassicalLanglands.constTwist,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one] at hx
  have ha : projMap (H := H) Y.hom P.proj.left U a =
      actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj U a := tmul_unitVector_inj hx
  have := P.flat
  have := P.surjective
  have := P.locallyOfFinitePresentation
  have hpb : IsPullback P.schemeAct (pullback.fst _ _) P.proj.left P.proj.left :=
    (P.isPullback.map (Over.forget _)).of_iso
      (pullback.congrHom (Over.w P.proj) rfl).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (Iso.inv_hom_id_assoc _ _).symm)
      (by
        refine (Category.comp_id _).trans ?_
        rw [Iso.symm_hom, pullback.congrHom_inv]
        exact ((pullback.lift_fst (pullback.fst _ _ ≫ 𝟙 _) (pullback.snd _ _ ≫ 𝟙 _) _).trans
          (Category.comp_id _)).symm) (by simp) (by simp)
  obtain ⟨r, hr, huniq⟩ := ClassicalLanglands.existsUnique_app_eq_of_projMap_eq_actMap Y.hom
    P.proj.left P.schemeAct P.schemeAct_proj hpb ha
  have hrid : TensorProduct.rid k _ (a ⊗ₜ[k] (1 : k)) = a :=
    (TensorProduct.rid_tmul a (1 : k)).trans (one_smul k a)
  exact ⟨r, hrid.trans hr.symm, fun r' hr' => huniq r' (hr'.symm.trans hrid)⟩

variable [Algebra.FiniteType k H]

/-- The adjoint bundle is a vector bundle of the dimension of the group. -/
theorem isLocallyFreeOfRank_adjointBundle :
    Scheme.Modules.IsLocallyFreeOfRank (Module.finrank k (PointDerivation k H)) P.adjointBundle :=
  isLocallyFreeOfRank P (adjointComodule k H)

variable (Y) in
/-- The adjoint bundle of the trivial torsor: composition with the unit section identifies its
sections over `U` with the functions on `U` with values in the Lie algebra. -/
theorem bijective_trivial_adjointBundle
    [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
    (U : Y.left.Opens) :
    Function.Bijective (compSection (SchemeTorsor.trivial
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y) (σ := lift (𝟙 Y) 1)
        (lift_fst _ _) (adjointComodule k H) U) :=
  bijective_compSection _ _ _ U

section InfinitesimalAutomorphisms

open ClassicalLanglands (squareZeroBase squareZeroPoint)

/-- The torsor `P × Spec k[ε]`. -/
abbrev overDualNumbers : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (Y ⊗ squareZeroBase k k) :=
  P.pullback (fst Y (squareZeroBase k k))

/-- The inclusion of `P` at `ε = 0`. -/
def atZero : P.tot ⟶ (overDualNumbers P).tot :=
  (P.isPullback_pullbackFst _).lift (𝟙 P.tot)
    (lift P.proj (Over.homMk P.tot.hom (Category.comp_id _) ≫ squareZeroPoint k k)) (by simp)

/-- The function `ε` on `P × Spec k[ε]`. -/
def epsilon : overSections (overDualNumbers P).tot.hom ⊤ :=
  ClassicalLanglands.overMap ((overDualNumbers P).proj ≫ snd _ (squareZeroBase k k)).left
    (Over.w _) le_top (ClassicalLanglands.toSpecSections (TrivSqZeroExt k k) (TrivSqZeroExt.inr 1))

omit [Algebra.FiniteType k H] in
theorem epsilon_mul_self : epsilon P * epsilon P = 0 :=
  ClassicalLanglands.epsilonFunction_mul_self _

/-- The map `p ↦ p (1 + ε s(p))` of `P × Spec k[ε]`. -/
def move (s : Γ(P.adjointBundle, ⊤)) : (overDualNumbers P).tot ⟶ (overDualNumbers P).tot :=
  lift (𝟙 _) (SchemeTorsor.infinitesimalTranslation (P.pullbackFst _) (epsilon P)
    (epsilon_mul_self P) s) ≫ (overDualNumbers P).act

/-- **The sections of the adjoint bundle are the infinitesimal automorphisms of the torsor**: on a
quasi-compact quasi-separated base the maps `p ↦ p (1 + ε s(p))` are the automorphisms of the
torsor `P × Spec k[ε]` that are the identity on `P`, each for one section `s`, and they compose as
the sections add. -/
theorem exists_equiv_infinitesimalAut [CompactSpace Y.left] [QuasiSeparatedSpace Y.left] :
    ∃ e : Γ(P.adjointBundle, ⊤) ≃
        {φ : overDualNumbers P ⟶ overDualNumbers P // atZero P ≫ φ.hom = atZero P},
      (∀ s, (e s).1.hom = move P s) ∧ ∀ s s', (e (s + s')).1 = (e s).1 ≫ (e s').1 := by
  have h := ClassicalLanglands.isTrivialThickening_pullback (E := P) (i := atZero P)
    (p := Over.homMk P.tot.hom (Category.comp_id _)) ((P.isPullback_pullbackFst _).lift_fst _ _ _)
    (by rw [atZero, (P.isPullback_pullbackFst _).lift_snd_assoc, lift_snd])
  let f (s : Γ(P.adjointBundle, ⊤)) :
      {φ : overDualNumbers P ⟶ overDualNumbers P // atZero P ≫ φ.hom = atZero P} :=
    ⟨⟨move P s, SchemeTorsor.translate_proj _ _, h.act_translate s⟩, h.comp_translate s⟩
  have hf : Function.Bijective f := Function.bijective_iff_existsUnique f |>.2 fun φ => by
    obtain ⟨s, hs, huniq⟩ := h.existsUnique_section φ.1 φ.2
    exact ⟨s, Subtype.ext (SchemeTorsor.hom_ext hs), fun t ht =>
      huniq t (congrArg (fun φ => φ.1.hom) ht)⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl, fun s s' =>
    SchemeTorsor.hom_ext (h.translate_add s s')⟩

end InfinitesimalAutomorphisms

/-- For a commutative group every tangent vector at the unit gives a section of the adjoint
bundle, the constant one. -/
theorem exists_adjoint_section [IsCocomm k H] (ξ : PointDerivation k H) :
    ∃ s : Γ(P.adjointBundle, ⊤), SchemeTorsor.sectionFunction P s = 1 ⊗ₜ[k] ξ := by
  obtain ⟨s, hs⟩ := exists_constant_section P (adjointComodule k H) ξ
    (adjointCoact_of_isCocomm ξ) ⊤
  exact ⟨s, hs⟩

omit [Algebra.FiniteType k H] in
/-- On a torsor with a rational point a vector that some rational point of the group moves gives
no constant section. -/
theorem one_tmul_notMem (V : FDComod.{u, u} k H) (v : V)
    (σ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P.tot) (g : WithConv (H →ₐ[k] k))
    (hg : ClassicalLanglands.pointOp V g v ≠ v) :
    (1 : totalSections Y.hom P.proj.left ⊤) ⊗ₜ[k] v ∉ ClassicalLanglands.equivariantSections
      Y.hom P.proj.left P.schemeAct P.schemeAct_proj V ⊤ := by
  intro hx
  have hσ : σ.left ≫ P.proj.left ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    rw [Over.w P.proj, Over.w σ]
    exact (Spec.map_id _).symm
  have key := ClassicalLanglands.evalSection_eq_pointOp Y.hom P.proj.left P.schemeAct
    P.schemeAct_proj V σ.left hσ g ⟨_, hx⟩
  simp [ClassicalLanglands.evalSection] at key
  exact hg key.symm

/-- On a torsor with a rational point a tangent vector that some rational point of the group
moves gives no constant section of the adjoint bundle. -/
theorem not_exists_adjoint_section (σ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P.tot)
    (g : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H)
    (hg : ClassicalLanglands.pointOp (adjointComodule k H) g ξ ≠ ξ) :
    ¬ ∃ s : Γ(P.adjointBundle, ⊤), SchemeTorsor.sectionFunction P s = 1 ⊗ₜ[k] ξ := by
  rintro ⟨⟨x, hx⟩, h⟩
  exact one_tmul_notMem P (adjointComodule k H) ξ σ g hg
    ((show x = (1 : totalSections Y.hom P.proj.left ⊤) ⊗ₜ[k] ξ from h) ▸ hx)

variable {P} {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ P.tot)
  (ε : overSections T.hom (⊤ : T.left.Opens)) (hε : ε * ε = 0)

/-- The sum of two sections gives the product of the points of the group. -/
theorem translation_add (s s' : Γ(P.adjointBundle, ⊤)) :
    SchemeTorsor.infinitesimalTranslation g ε hε (s + s') =
      SchemeTorsor.infinitesimalTranslation g ε hε s *
        SchemeTorsor.infinitesimalTranslation g ε hε s' :=
  SchemeTorsor.infinitesimalTranslation_add g ε hε s s'

/-- The zero section gives the unit of the group. -/
theorem translation_zero :
    SchemeTorsor.infinitesimalTranslation g ε hε (0 : Γ(P.adjointBundle, ⊤)) = 1 := by
  have h := translation_add g ε hε (0 : Γ(P.adjointBundle, ⊤)) 0
  rw [add_zero] at h
  exact mul_eq_left.1 h.symm

/-- The translation by the section of a tangent vector `ξ` pulls a function `f` back to
`f(1) + ξ(f) ε`. -/
theorem translation_constant (s : Γ(P.adjointBundle, ⊤)) (ξ : PointDerivation k H)
    (hs : SchemeTorsor.sectionFunction P s = 1 ⊗ₜ[k] ξ) (f : H) :
    (show overSections T.hom (⊤ : T.left.Opens) from
      (SchemeTorsor.infinitesimalTranslation g ε hε s).left.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom f)) =
      Coalgebra.counit (R := k) f • 1 + PointDerivation.toForm k H ξ f • ε := by
  let φ := SchemeTorsor.infinitesimalPointHom g ε hε s
  have h1 : (SchemeTorsor.infinitesimalTranslation g ε hε s).left.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom f) = φ f := by
    have h : (Scheme.ΓSpecIso (CommRingCat.of H)).inv ≫
        (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop =
          CommRingCat.ofHom φ.toRingHom := by
      simp
      rfl
    exact congrArg (fun t => t.hom f) h
  refine h1.trans ?_
  simp [φ, SchemeTorsor.infinitesimalPointHom, hs, Algebra.smul_def, mul_comm ε]
  rfl

end

section MultiplicativeGroup

open CategoryTheory HopfAlgebra MonoidalCategory TensorProduct

/-- The derivative at one in the coordinate of the multiplicative group: `T ^ n ↦ n`. -/
noncomputable def gmTangent : PointDerivation ℚ (LaurentPolynomial ℚ) :=
  PointDerivation.mk (Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap) fun a b => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
    | single m c =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
      | single n d =>
        rw [AddMonoidAlgebra.single_mul_single]
        simp [-LaurentPolynomial.single_eq_C_mul_T]
        ring

/-- For the multiplicative group the section `d/dt` moves a point by `1 + ε`. -/
theorem gm_translation {Y T : Over (Spec (CommRingCat.of ℚ))}
    (P : SchemeTorsor ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver
      (Spec (CommRingCat.of ℚ))) Y) (g : T ⟶ P.tot)
    (ε : ClassicalLanglands.overSections T.hom (⊤ : T.left.Opens)) (hε : ε * ε = 0) :
    ∃ s : Γ(P.adjointBundle, ⊤), SchemeTorsor.sectionFunction P s = 1 ⊗ₜ[ℚ] gmTangent ∧
      (show ClassicalLanglands.overSections T.hom (⊤ : T.left.Opens) from
        (SchemeTorsor.infinitesimalTranslation g ε hε s).left.appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℚ))).inv.hom
            (LaurentPolynomial.T 1))) = 1 + ε := by
  obtain ⟨s, hs⟩ := exists_adjoint_section P gmTangent
  refine ⟨s, hs, (translation_constant g ε hε s gmTangent hs _).trans ?_⟩
  simp [gmTangent, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]

end MultiplicativeGroup

section SpecialLinear

open CategoryTheory CartesianMonoidalCategory HopfAlgebra MonoidalCategory TensorProduct
open SpecialLinearFunctions (entry)

/-- `SL₂` is flat over `ℚ`. -/
instance flat_specialLinear : Flat ((Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver
    (Spec (CommRingCat.of ℚ))).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2
    (inferInstanceAs (Module.Flat ℚ (SpecialLinearFunctions ℚ 2))))

/-- `SL₂` is of finite presentation over `ℚ`. -/
instance locallyOfFinitePresentation_specialLinear : LocallyOfFinitePresentation
    ((Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver (Spec (CommRingCat.of ℚ))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 inferInstance))

/-- For the trivial `SL₂`-torsor on a point the adjoint bundle is twisted: some tangent vector
gives no constant section. -/
theorem specialLinear_not_exists_adjoint_section :
    ∃ ξ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2),
      ¬ ∃ s : Γ((SchemeTorsor.trivial ((Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver
          (Spec (CommRingCat.of ℚ))) (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))))).adjointBundle, ⊤),
        SchemeTorsor.sectionFunction _ s = 1 ⊗ₜ[ℚ] ξ := by
  obtain ⟨ξ, hξ⟩ := PointDerivationSanity.exists_toMatrix_eq (k := ℚ) !![0, 1; 0, 0]
    (by simp [Matrix.trace_fin_two])
  have hξ1 : PointDerivation.toForm ℚ _ ξ (entry ℚ 2 0 1) = 1 := congrFun (congrFun hξ 0) 1
  let c : SpecialLinearFunctions ℚ 2 →ₐ[ℚ] ℚ :=
    SpecialLinearFunctions.lift !![(2 : ℚ), 0; 0, 1 / 2] (by simp [Matrix.det_fin_two])
  let Y := Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))
  let e : Y ⟶ (Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver
      (Spec (CommRingCat.of ℚ)) := Over.homMk (Spec.map (CommRingCat.ofHom c.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext c.comp_algebraMap))
  refine ⟨ξ, not_exists_adjoint_section (SchemeTorsor.trivial _ Y) (lift (𝟙 Y) e)
    (WithConv.toConv c) ξ fun h => ?_⟩
  have h4 := AdjointComoduleSanity.adjointComodule_specialLinear c ξ (by simp [c]) (by simp [c])
    (by simp [c]) (by simp [c]) hξ1
  have h4' : PointDerivation.toForm ℚ _ ξ (entry ℚ 2 0 1) = 4 :=
    (congrArg (fun η => PointDerivation.toForm ℚ _ η (entry ℚ 2 0 1)) h).symm.trans h4
  rw [hξ1] at h4'
  norm_num at h4'

end SpecialLinear

end AlgebraicGeometry.SchemeTorsorBundleTests
