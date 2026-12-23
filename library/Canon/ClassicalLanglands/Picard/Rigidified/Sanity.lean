import Canon.ClassicalLanglands.Picard.Rigidified
import Canon.Lemmas.ClassicalLanglands.Picard.CubicWitness
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.ClassicalLanglands.Picard.RigidifiedKernel
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.DegreeSplit
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.FurtherNotions.DetCohomology.PointClass
import Canon.Lemmas.StatementNotions.AmpleGenerator.ProjectiveLine
import Mathlib.AlgebraicGeometry.Properties

/-!
# Rigidified line bundles: tests

The classes form commutative groups under the tensor product, and inverse images are homomorphisms.
A line bundle on `X ×_B S` differs from exactly one rigidified class by a bundle on `S`, so the
functor is the relative Picard functor. On a pointed smooth projective curve rigidified bundles
have no automorphisms, and the functor is represented by a smooth scheme; the classes of the
projective line are the integers. Over the base itself all rigidified bundles are isomorphic. A
non-trivial bundle on an affine cubic with a rational point gives two classes, and a non-trivial
bundle pulled back from the parameter scheme has no rigidification.
-/

namespace AlgebraicGeometry.RigidifiedSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Limits

variable {B : Scheme.{u}} {X : Over B}

/-- The structure sheaf has a rigidification. -/
theorem exists_trivial (x : 𝟙_ (Over B) ⟶ X) (S : Over B) :
    ∃ L : RigidifiedLineBundle x S,
      Nonempty (L.bundle.1 ≅ SheafOfModules.unit (X ⊗ S).left.ringCatSheaf) :=
  ⟨⟨Scheme.LineBundle.trivial _, Scheme.Modules.pullbackUnitIso _⟩, ⟨Iso.refl _⟩⟩

/-- The trivialisation is along `x × S`, a section of the projection to `S`. -/
theorem sectionAlong_comp (x : 𝟙_ (Over B) ⟶ X) (S : Over B) :
    sectionAlong x S ≫ snd X S = 𝟙 S ∧ sectionAlong x S ≫ fst X S = toUnit S ≫ x :=
  ⟨lift_snd _ _, lift_fst _ _⟩

/-- Isomorphic rigidified bundles have isomorphic bundles. -/
theorem nonempty_iso_of_isomorphic {x : 𝟙_ (Over B) ⟶ X} {S : Over B}
    {L L' : RigidifiedLineBundle x S} (h : L.Isomorphic L') : Nonempty (L.bundle.1 ≅ L'.bundle.1) :=
  ⟨h.choose⟩

/-- Two rigidified bundles are isomorphic when their bundles are: a function on `S` extends to
`X ×_B S`, which makes up for the difference of the trivialisations. -/
theorem isomorphic_of_nonempty_iso {x : 𝟙_ (Over B) ⟶ X} {S : Over B}
    {L L' : RigidifiedLineBundle x S} (h : Nonempty (L.bundle.1 ≅ L'.bundle.1)) : L.Isomorphic L' :=
  FurtherNotions.RigidifiedPicard.isomorphic_iff.2 h

/-- A change of trivialisation by an automorphism that extends to the bundle gives an isomorphic
rigidified bundle. -/
theorem isomorphic_of_extends {x : 𝟙_ (Over B) ⟶ X} {S : Over B} (L : RigidifiedLineBundle x S)
    (φ : L.bundle.1 ≅ L.bundle.1) :
    (⟨L.bundle, (Scheme.Modules.pullback (sectionAlong x S).left).mapIso φ ≪≫ L.rigidification⟩ :
      RigidifiedLineBundle x S).Isomorphic L :=
  ⟨φ, rfl⟩

/-- Over the base itself, any two rigidified bundles are isomorphic: the trivialisation fixes the
isomorphism. -/
theorem isomorphic_tensorUnit (S : Over B) (L L' : RigidifiedLineBundle (𝟙 (𝟙_ (Over B))) S) :
    L.Isomorphic L' := by
  let s := (sectionAlong (𝟙 (𝟙_ (Over B))) S).left
  let p := (snd (𝟙_ (Over B)) S).left
  have hps : p ≫ s = 𝟙 _ := by
    rw [← Over.comp_left, ← Over.id_left]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _)
      (by simp [sectionAlong])
  have hsp : s ≫ p = 𝟙 _ := by
    rw [← Over.comp_left, ← Over.id_left]
    congr 1
    exact lift_snd _ _
  let E : (𝟙_ (Over B) ⊗ S).left.Modules ≌ S.left.Modules :=
    CategoryTheory.Equivalence.mk (Scheme.Modules.pullback s) (Scheme.Modules.pullback p)
      ((Scheme.Modules.pullbackId _).symm ≪≫ (Scheme.Modules.pullbackCongr hps).symm ≪≫
        (Scheme.Modules.pullbackComp p s).symm)
      (Scheme.Modules.pullbackComp s p ≪≫ Scheme.Modules.pullbackCongr hsp ≪≫
        Scheme.Modules.pullbackId _)
  refine ⟨E.functor.preimageIso (L.rigidification ≪≫ L'.rigidification.symm), ?_⟩
  exact (congrArg (· ≫ _) (E.functor.map_preimage _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) L'.rigidification.inv_hom_id).trans
      (Category.comp_id _)))

/-- Over the base itself the rigidified Picard functor has one class. -/
theorem subsingleton_rigidifiedPicard_tensorUnit (S : Over B) :
    Subsingleton ((rigidifiedPicard (𝟙 (𝟙_ (Over B)))).obj (op S)) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun L L' => Quotient.sound (isomorphic_tensorUnit S L L')⟩

section Group

open FurtherNotions Scheme

/-- **The group law.** The values are commutative groups, functorially, in which the product of the
classes of `L` and `L'` is the class of `M` exactly when `M` is isomorphic to `L ⊗ L'`. -/
theorem exists_commGrpFunctor (x : 𝟙_ (Over B) ⟶ X) :
    ∃ (G : (Over B)ᵒᵖ ⥤ CommGrpCat.{u + 1}) (e : rigidifiedPicard x ≅ G ⋙ forget CommGrpCat),
      ∀ (S : Over B) (L L' M : RigidifiedLineBundle x S),
        (e.hom.app (op S) (Quotient.mk'' L) * e.hom.app (op S) (Quotient.mk'' L') : G.obj (op S)) =
            e.hom.app (op S) (Quotient.mk'' M) ↔
          Nonempty (Scheme.Modules.tensorObj L.bundle.1 L'.bundle.1 ≅ M.bundle.1) :=
  ⟨RigidifiedPicard.groupFunctor x, Iso.refl _, fun _ L L' _ =>
    RigidifiedPicard.lineClass_injective.eq_iff.symm.trans ((Eq.congr_left
      (RigidifiedPicard.lineClass_mul (RigidifiedPicard.mk L) (RigidifiedPicard.mk L'))).trans
        LineClass.mk_eq_mk_iff)⟩

/-- The inverse image of the class of `L` is the class of every `M` isomorphic to the inverse image
of `L`, whatever its trivialisation. -/
theorem rigidifiedPicard_map_eq_iff (x : 𝟙_ (Over B) ⟶ X) {S T : Over B} (f : T ⟶ S)
    (L : RigidifiedLineBundle x S) (M : RigidifiedLineBundle x T) :
    (rigidifiedPicard x).map f.op (Quotient.mk'' L) = Quotient.mk'' M ↔
      Nonempty ((Scheme.Modules.pullback (X ◁ f).left).obj L.bundle.1 ≅ M.bundle.1) :=
  RigidifiedPicard.lineClass_injective.eq_iff.symm.trans LineClass.mk_eq_mk_iff

/-- In particular the class moves by inverse image along `X × f`. -/
theorem rigidifiedPicard_map (x : 𝟙_ (Over B) ⟶ X) {S T : Over B} (f : T ⟶ S)
    (L : RigidifiedLineBundle x S) :
    ∃ M : RigidifiedLineBundle x T,
      (rigidifiedPicard x).map f.op (Quotient.mk'' L) = Quotient.mk'' M ∧
      Nonempty (M.bundle.1 ≅ (Scheme.Modules.pullback (X ◁ f).left).obj L.bundle.1) :=
  ⟨L.pullback f, rfl, ⟨Iso.refl _⟩⟩

/-- **The relative Picard group.** A line bundle on `X ×_B S` is the product of a rigidified one and
of the inverse image of a bundle on `S`, for exactly one class of rigidified bundles. -/
theorem existsUnique_class (x : 𝟙_ (Over B) ⟶ X) (S : Over B) (L : (X ⊗ S).left.LineBundle) :
    ∃! c : (rigidifiedPicard x).obj (op S),
      ∃ (M : RigidifiedLineBundle x S) (N : S.left.LineBundle), Quotient.mk'' M = c ∧
        Nonempty (L.1 ≅ Scheme.Modules.tensorObj M.bundle.1
          ((Scheme.Modules.pullback (snd X S).left).obj N.1)) := by
  let a := LineClass.mk L.1 L.2
  let s := (sectionAlong x S).left
  let p := (snd X S).left
  have hsp (b : S.left.LineClass) : LineClass.pullback s (LineClass.pullback p b) = b := by
    have h : s ≫ p = 𝟙 _ := by
      rw [← Over.comp_left, sectionAlong, lift_snd, Over.id_left]
    rw [LineClass.pullback_pullback, h, LineClass.pullback_id]
  obtain ⟨c, hc⟩ := (RigidifiedPicard.exists_lineClass_eq_iff (x := x)
    (a / LineClass.pullback p (LineClass.pullback s a))).2 (by rw [map_div, hsp, div_self'])
  obtain ⟨M, rfl⟩ := Quotient.exists_rep c
  obtain ⟨N, hN, hn⟩ := LineClass.mk_surjective (LineClass.pullback s a)
  refine ⟨_, ⟨M, ⟨N, hN⟩, rfl, LineClass.mk_eq_mk_iff.1 (?_ : a = RigidifiedPicard.lineClass
    (RigidifiedPicard.mk M) * LineClass.pullback p (LineClass.mk N hN))⟩, ?_⟩
  · rw [hn]
    exact (div_eq_iff_eq_mul.1 hc.symm)
  · rintro _ ⟨M', N', rfl, ⟨e⟩⟩
    refine RigidifiedPicard.lineClass_injective (Eq.trans ?_ hc.symm)
    have h : a = RigidifiedPicard.lineClass (RigidifiedPicard.mk M') *
        LineClass.pullback p (LineClass.mk N'.1 N'.2) := LineClass.mk_eq_mk_iff.2 ⟨e⟩
    have h' : LineClass.pullback s a = LineClass.mk N'.1 N'.2 := by
      rw [h, map_mul, (RigidifiedPicard.exists_lineClass_eq_iff _).1 ⟨_, rfl⟩, hsp, one_mul]
    rw [h']
    exact eq_div_of_mul_eq' h.symm

end Group

/-- A non-trivial bundle on an affine cubic, trivial at a rational point, gives two rigidified
bundles that are not isomorphic. -/
theorem exists_not_isomorphic :
    ∃ (B : Scheme.{0}) (X : Over B) (x : 𝟙_ (Over B) ⟶ X)
      (L L' : RigidifiedLineBundle x (𝟙_ (Over B))), ¬ L.Isomorphic L' := by
  obtain ⟨B, X, x, M, hM, ⟨α⟩⟩ := exists_nontrivial_lineBundle_point
  let q := (fst X (𝟙_ (Over B))).left
  have hx : (sectionAlong x (𝟙_ (Over B))).left ≫ q = x.left := by
    rw [← Over.comp_left, sectionAlong, lift_fst, toUnit_unit, Category.id_comp]
  let L : RigidifiedLineBundle x (𝟙_ (Over B)) := ⟨(Scheme.LineBundle.pullback q).obj M,
    (Scheme.Modules.pullbackComp _ q).app M.1 ≪≫ (Scheme.Modules.pullbackCongr hx).app M.1 ≪≫ α⟩
  let r := (lift (𝟙 X) (toUnit X)).left
  have hr : r ≫ q = 𝟙 _ := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
  refine ⟨B, X, x, L, ⟨Scheme.LineBundle.trivial _, Scheme.Modules.pullbackUnitIso _⟩,
    fun ⟨e, _⟩ => hM.false ?_⟩
  exact ((Scheme.Modules.pullbackId _).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackCongr hr).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackComp r q).app M.1).symm ≪≫ (Scheme.Modules.pullback r).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso r

/-- The rigidified Picard functor of that cubic has two classes over the base. -/
theorem exists_nontrivial_rigidifiedPicard :
    ∃ (B : Scheme.{0}) (X : Over B) (x : 𝟙_ (Over B) ⟶ X),
      Nontrivial ((rigidifiedPicard x).obj (op (𝟙_ (Over B)))) := by
  obtain ⟨B, X, x, L, L', h⟩ := exists_not_isomorphic
  exact ⟨B, X, x, Quotient.mk'' L, Quotient.mk'' L', fun he => h (Quotient.exact he)⟩

/-- A non-trivial bundle coming from the parameter scheme has no rigidification. -/
theorem exists_not_rigidified :
    ∃ (B : Scheme.{0}) (S : Over B) (L : (𝟙_ (Over B) ⊗ S).left.LineBundle),
      ∀ L' : RigidifiedLineBundle (𝟙 (𝟙_ (Over B))) S, IsEmpty (L'.bundle.1 ≅ L.1) := by
  obtain ⟨B, S, x, M, hM, -⟩ := exists_nontrivial_lineBundle_point
  let p := (snd (𝟙_ (Over B)) S).left
  have hs : (sectionAlong (𝟙 (𝟙_ (Over B))) S).left ≫ p = 𝟙 _ := by
    rw [← Over.comp_left, sectionAlong, lift_snd, Over.id_left]
  refine ⟨B, S, (Scheme.LineBundle.pullback p).obj M, fun L' => ⟨fun e => hM.false ?_⟩⟩
  exact ((Scheme.Modules.pullbackId _).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackCongr hs).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackComp _ p).app M.1).symm ≪≫
    (Scheme.Modules.pullback (sectionAlong (𝟙 (𝟙_ (Over B))) S).left).mapIso e.symm ≪≫
    L'.rigidification

/-- The zero module carries no rigidified bundle. -/
theorem not_isZero_bundle {x : 𝟙_ (Over B) ⟶ X} {S : Over B} [Nonempty S.left]
    (L : RigidifiedLineBundle x S) : ¬ IsZero L.bundle.1 := by
  intro h
  have hz : IsZero (SheafOfModules.unit S.left.ringCatSheaf : S.left.Modules) :=
    IsZero.of_iso ((Scheme.Modules.pullback (sectionAlong x S).left).map_isZero h)
      L.rigidification.symm
  have : Nonempty (⊤ : S.left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  have h1 : (1 : Γ(S.left, ⊤)) = 0 :=
    congrArg (fun φ => (Scheme.Modules.Hom.app φ ⊤).hom
      (show Γ(SheafOfModules.unit S.left.ringCatSheaf, ⊤) from (1 : Γ(S.left, ⊤))))
      ((IsZero.iff_id_eq_zero _).1 hz)
  exact one_ne_zero h1

section Curve

open ClassicalLanglands.Picard FurtherNotions Scheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **No automorphisms.** On a smooth projective curve with a point the identity is the only
endomorphism of a line bundle that keeps a trivialisation. -/
theorem eq_id_of_map_comp_rigidification {X S : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
    (L : RigidifiedLineBundle x S) {φ : L.bundle.1 ⟶ L.bundle.1}
    (h : (Scheme.Modules.pullback (sectionAlong x S).left).map φ ≫ L.rigidification.hom =
      L.rigidification.hom) : φ = 𝟙 _ := by
  let s := (sectionAlong x S).left
  let p := (snd X S).left
  have hs : p.appTop ≫ s.appTop = 𝟙 _ := by
    have h : s ≫ p = 𝟙 _ := by
      rw [← Over.comp_left, sectionAlong, lift_snd, Over.id_left]
    rw [← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop]
  obtain ⟨c, hc⟩ := Scheme.Modules.exists_scalar (M := L.bundle.1) (P := ⊤)
    (fun z _ => by
      obtain ⟨W, hz, e, he⟩ := L.bundle.2.exists_isGenerator z
      exact ⟨W, e, hz, le_top, he⟩)
    (fun W _ => { toFun := Scheme.Modules.Hom.app φ W
                  map_add' := map_add _
                  map_smul' := Scheme.Modules.Hom.app_smul φ })
    fun _ h y => (ConcreteCategory.congr_hom
      ((Scheme.Modules.Hom.mapPresheaf φ).naturality (homOfLE h).op) y).symm
  obtain ⟨v, rfl⟩ := surjective_app_snd_left x S ⊤ c
  obtain rfl : φ = Scheme.Modules.scale _ (p.appTop v) := Scheme.Modules.hom_ext _ _ fun U =>
    ConcreteCategory.hom_ext _ _ fun y => hc U le_top y
  have hv : Scheme.Modules.scale (SheafOfModules.unit S.left.ringCatSheaf) v = 𝟙 _ := by
    refine (L.rigidification.inv_hom_id_assoc _).symm.trans
      ((congrArg (L.rigidification.inv ≫ ·) ?_).trans L.rigidification.inv_hom_id)
    refine (Scheme.Modules.scale_naturality L.rigidification.hom v).symm.trans (Eq.trans ?_ h)
    refine congrArg (· ≫ _) (Eq.trans ?_ (RigidifiedPicard.pullback_map_scale s _ _).symm)
    exact congrArg _ (ConcreteCategory.congr_hom hs v).symm
  obtain rfl : v = 1 := by
    refine Eq.trans ?_ (congrArg Scheme.Modules.unitEndEval hv)
    refine Eq.trans ?_ (mul_one (S.left.presheaf.map (𝟙 (op ⊤)) v)).symm
    exact (ConcreteCategory.congr_hom (S.left.presheaf.map_id (op ⊤)) v).symm
  rw [map_one, Scheme.Modules.scale_one]

/-- For a smooth projective curve with a point the functor is represented by a smooth scheme. -/
theorem exists_representableBy_curve (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ P : Over (Spec (CommRingCat.of k)), Smooth P.hom ∧
      Nonempty ((rigidifiedPicard x).RepresentableBy P) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  choose P r j hj hcov hju hsm using fun d : ℤ ↦ C.exists_picardScheme x (d := d)
  refine ⟨∐ P, ?_, nonempty_representableBy_sigma P x (surjective_app_snd_left x) r
    fun S L q ↦ C.exists_hasFibreDegree_near x L q⟩
  have : IsZariskiLocalAtSource (@Smooth.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
  have h : Smooth ((sigmaLeftIso P).inv ≫ (∐ P).hom) := by
    refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
      (sigmaOpenCover fun d => (P d).left)).2 fun d => ?_
    have e : (sigmaOpenCover fun d => (P d).left).f d ≫ (sigmaLeftIso P).inv ≫ (∐ P).hom =
        (P d).hom := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ (∐ P).hom) ((Iso.comp_inv_eq _).2
        (sigmaι_left_sigmaLeftIso_hom P d).symm)).trans (Over.w (Sigma.ι P d))
    have := hsm d
    rw [e]
    exact SmoothOfRelativeDimension.smooth
      (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1 (P d).hom
  rw [← (sigmaLeftIso P).hom_inv_id_assoc (∐ P).hom]
  infer_instance

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The `n`-th power of the ideal of a rational point, spread over any parameter scheme, has degree
`-n` on the fibres. -/
theorem hasFibreDegree_of_mk_eq_zpow {X S : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
    (hI : (Scheme.Modules.idealModule x.left).IsInvertible) {L : (X ⊗ S).left.Modules}
    (hL : L.IsInvertible) {n : ℤ}
    (h : LineClass.mk L hL = LineClass.pullback (fst X S).left (LineClass.mk _ hI) ^ n) :
    HasFibreDegree L (-n) := fun K _ b s => by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = b := ⟨_, Spec.map_preimage b⟩
  let := ψ.hom.toAlgebra
  let T : Over (Spec (CommRingCat.of k)) := specOver k K
  let M := (Scheme.Modules.pullback (X ◁ s).left).obj L
  have hM : M.IsInvertible := hL.pullback _
  have hc : LineClass.mk M hM = LineClass.along (fst X T) (LineClass.mk _ hI) ^ n := by
    refine (LineClass.pullback_mk (X ◁ s).left hL).symm.trans ?_
    rw [h, map_zpow]
    refine congrArg (· ^ n) ((LineClass.along_along (X ◁ s) (fst X S) _).trans ?_)
    rw [whiskerLeft_fst]
    rfl
  change Scheme.Modules.HasLineDegree (snd X T).left M (-n)
  rw [C.hasLineDegree_iff ⟨M, hM⟩]
  have h := Autoduality.degreeHom_idealModule C hI K
  have h' : Autoduality.degreeHom C K (LineClass.mk M hM) = Multiplicative.ofAdd (-n) := by
    rw [hc, map_zpow]
    refine (congrArg (· ^ n) h).trans ?_
    rw [← ofAdd_zsmul, smul_eq_mul, mul_neg, mul_one]
  rw [Autoduality.degreeHom_mk] at h'
  have := Multiplicative.ofAdd.injective h'
  omega

/-- **The projective line.** Every class over the ground field has a degree, and there is exactly
one class of each degree. -/
theorem exists_equiv_int_projectiveLine
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ projectiveLine k) :
    ∃ e : (rigidifiedPicard x).obj (op (𝟙_ (Over (Spec (CommRingCat.of k))))) ≃ ℤ,
      ∀ L : RigidifiedLineBundle x (𝟙_ _), HasFibreDegree L.bundle.1 (e (Quotient.mk'' L)) := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  let S := 𝟙_ (Over (Spec (CommRingCat.of k)))
  let P := projectiveLine k
  let y : Spec (CommRingCat.of k) ⟶ P.left := x.left
  have hy : y ≫ P.hom = 𝟙 _ := Over.w x
  have hI := DetCohomology.isInvertible_idealModule_point hy
  let i : P.left.LineClass := LineClass.mk _ hI
  -- the ideal of the point generates
  have hi (c : P.left.LineClass) : ∃ n : ℤ, c = i ^ n := by
    obtain ⟨δ, hd⟩ := exists_hom_mk_idealModule hy
    have hg := StatementNotions.zpowers_twist_one k
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hg.ge (Subgroup.mem_top i))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg.ge (Subgroup.mem_top c))
    generalize LineClass.mk _ _ = t at ha hn
    change δ i = _ at hd
    have h : a * (δ t).toAdd = -1 := by
      rw [← ha, map_zpow] at hd
      simpa using congrArg Multiplicative.toAdd hd
    have h' := Int.isUnit_mul_self (.of_mul_eq_one (-(δ t).toAdd) (by rw [mul_neg, h, neg_neg]))
    exact ⟨a * n, by rw [← ha, ← zpow_mul, ← mul_assoc, h', one_mul, hn]⟩
  let q := (fst P S).left
  let r := (lift (𝟙 P) (toUnit P)).left
  have hrq : r ≫ q = 𝟙 _ := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
  have hqr : q ≫ r = 𝟙 _ := by
    rw [← Over.comp_left, ← Over.id_left]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _ (by
      rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]) (toUnit_unique _ _)
  let g := LineClass.pullback q i
  have hg (c : (P ⊗ S).left.LineClass) : ∃ n : ℤ, c = g ^ n := by
    obtain ⟨n, hn⟩ := hi (LineClass.pullback r c)
    refine ⟨n, ?_⟩
    rw [← map_zpow, ← hn, LineClass.pullback_pullback, hqr, LineClass.pullback_id]
  have hinj {m n : ℤ} (h : g ^ m = g ^ n) : m = n := by
    have h' := congrArg (LineClass.pullback r) h
    rw [map_zpow, map_zpow, LineClass.pullback_pullback, hrq, LineClass.pullback_id] at h'
    exact sub_eq_zero.1 ((mk_idealModule_zpow_eq_one_iff hy _).1
      ((zpow_sub i m n).trans (mul_inv_eq_one.2 h')))
  choose f hf using fun c : (rigidifiedPicard x).obj (op S) => hg (RigidifiedPicard.lineClass c)
  refine ⟨Equiv.ofBijective (fun c => -f c) ⟨fun c d h => RigidifiedPicard.lineClass_injective ?_,
    fun n => ?_⟩, fun L => hasFibreDegree_of_mk_eq_zpow hI L.bundle.2 (hf (Quotient.mk'' L))⟩
  · rw [hf c, hf d, neg_injective h]
  · have : Subsingleton S.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    obtain ⟨c, hc⟩ := (RigidifiedPicard.exists_lineClass_eq_iff (x := x) (g ^ (-n))).2
      (LineClass.eq_one_of_subsingleton _)
    exact ⟨c, neg_eq_iff_eq_neg.2 (hinj ((hf c).symm.trans hc))⟩

end Curve

end AlgebraicGeometry.RigidifiedSanity
