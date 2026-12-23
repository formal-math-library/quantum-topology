import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety.Sanity
import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.ClassicalLanglands.Picard.LineBundle.Sanity
import Canon.ClassicalLanglands.Picard.Rigidified.Sanity
import Canon.ClassicalLanglands.VectorBundle.Sanity
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.ClassicalLanglands.Mukai.PointBundle
import Canon.Lemmas.ClassicalLanglands.Picard.CubicWitness
import Canon.Lemmas.ClassicalLanglands.Picard.EllipticWitness.Jacobian
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedFree

/-!
# The dual abelian variety: tests

The trivial bundle lies in `Pic⁰`; on a point exactly the trivial families do, while every family
has its fibres there, and the free module of rank two does not. The dual of a point is a point, and a dual is determined up to a unique
isomorphism carrying one Poincaré bundle to the other. For the Jacobian `J` of a plane cubic there
are non-trivial members of `Pic⁰`, the Poincaré family is not constant, and on `J × J^∨` its bundle
is a line bundle outside `Pic⁰`.
-/

namespace AlgebraicGeometry.DualSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

variable {B : Scheme.{u}} {A : Over B} [GrpObj A]

/-- The trivial family lies in `Pic⁰`. -/
theorem isPicZero_unit (T : Over B) :
    IsPicZero A (SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) := by
  obtain ⟨e⟩ := Scheme.Modules.nonempty_tensorObj_unit_iso
    (SheafOfModules.unit ((A ⊗ A) ⊗ T).left.ringCatSheaf : ((A ⊗ A) ⊗ T).left.Modules)
  exact ⟨Scheme.Modules.isInvertible_unit _, ⟨Scheme.Modules.pullbackUnitIso _ ≪≫ e.symm ≪≫
    Scheme.Modules.tensorMapIso (Scheme.Modules.pullbackUnitIso _).symm
      (Scheme.Modules.pullbackUnitIso _).symm⟩⟩

/-- No module which fails to be a line bundle, such as the zero module, lies in `Pic⁰`. -/
theorem not_isPicZero_of_isZero {T : Over B} [Nonempty (A ⊗ T).left]
    {L : (A ⊗ T).left.Modules} (hL : Limits.IsZero L) : ¬ IsPicZero A L := fun h =>
  Scheme.Modules.not_isInvertible_initial _
    (h.1.of_iso (hL.isInitial.uniqueUpToIso Limits.initialIsInitial))

/-- The trivial family has its fibres in `Pic⁰`. -/
theorem hasPicZeroFibres_unit (S : Over B) :
    HasPicZeroFibres (A := A) (SheafOfModules.unit (A ⊗ S).left.ringCatSheaf) := fun _ _ b _ =>
  (isPicZero_unit (Over.mk b)).of_iso (Scheme.Modules.pullbackUnitIso _).symm

/-- On a point, a family of line bundles lies in `Pic⁰` exactly when it is trivial. -/
theorem isPicZero_tensorUnit_iff (T : Over B) (L : (𝟙_ (Over B) ⊗ T).left.LineBundle) :
    IsPicZero (𝟙_ (Over B)) L.1 ↔
      Nonempty (L.1 ≅ SheafOfModules.unit (𝟙_ (Over B) ⊗ T).left.ringCatSheaf) := by
  refine ⟨fun ⟨_, ⟨φ⟩⟩ => ?_, fun ⟨e⟩ => (isPicZero_unit T).of_iso e.symm⟩
  -- the three maps `1 × 1 × T ⟶ 1 × T` agree, and have a section
  let s := (lift (toUnit (𝟙_ (Over B))) (toUnit (𝟙_ (Over B))) ▷ T).left
  have h : ∀ m : 𝟙_ (Over B) ⊗ 𝟙_ (Over B) ⟶ 𝟙_ (Over B),
      s ≫ (m ▷ T).left = 𝟙 _ := fun m => by
    rw [← Over.comp_left, ← comp_whiskerRight, toUnit_unique (_ ≫ m) (𝟙 _), id_whiskerRight,
      Over.id_left]
  have pull : ∀ m : 𝟙_ (Over B) ⊗ 𝟙_ (Over B) ⟶ 𝟙_ (Over B),
      Nonempty ((Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback (m ▷ T).left).obj L.1) ≅
        L.1) := fun m =>
    ⟨(Scheme.Modules.pullbackComp s _).app L.1 ≪≫ (Scheme.Modules.pullbackCongr (h m)).app L.1 ≪≫
      (Scheme.Modules.pullbackId _).app L.1⟩
  obtain ⟨a⟩ := pull μ
  obtain ⟨b⟩ := pull (fst _ _)
  obtain ⟨c⟩ := pull (snd _ _)
  obtain ⟨d⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso s
    (L.2.pullback (fst (𝟙_ (Over B)) (𝟙_ (Over B)) ▷ T).left)
    (L.2.pullback (snd (𝟙_ (Over B)) (𝟙_ (Over B)) ▷ T).left)
  -- so `L ≅ L ⊗ L`, and an invertible module can be cancelled
  let ψ : Scheme.Modules.tensorObj L.1 L.1 ≅ L.1 :=
    (Scheme.Modules.tensorMapIso b c).symm ≪≫ d.symm ≪≫
      ((Scheme.Modules.pullback s).mapIso φ).symm ≪≫ a
  have := Scheme.Modules.isIso_dualEval (M := L.1) L.2.exists_frame
  obtain ⟨u⟩ := Scheme.Modules.nonempty_tensorObj_unit_right_iso L.1
  exact ⟨u.symm ≪≫
    Scheme.Modules.tensorMapIso (Iso.refl L.1) (asIso (Scheme.Modules.dualEval L.1)).symm ≪≫
    (Scheme.Modules.tensorAssocOfFrames L.2.hasFrames L.2.hasFrames L.2.dual.hasFrames).symm ≪≫
    Scheme.Modules.tensorMapIso ψ (Iso.refl _) ≪≫ asIso (Scheme.Modules.dualEval L.1)⟩

/-- On a point every family of line bundles has its fibres in `Pic⁰`. -/
theorem hasPicZeroFibres_tensorUnit (S : Over B) (L : (𝟙_ (Over B) ⊗ S).left.LineBundle) :
    HasPicZeroFibres L.1 := fun K _ b s => by
  refine (isPicZero_tensorUnit_iff (Over.mk b)
    ((Scheme.LineBundle.pullback (𝟙_ (Over B) ◁ s).left).obj L)).2 ?_
  let M := (Scheme.Modules.pullback (𝟙_ (Over B) ◁ s).left).obj L.1
  let p := (snd (𝟙_ (Over B)) (Over.mk b)).left
  let q := (lift (toUnit (Over.mk b)) (𝟙 (Over.mk b))).left
  have hpq : p ≫ q = 𝟙 _ := by
    rw [← Over.comp_left, ← Over.id_left]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (by simp)
  -- over the spectrum of a field every line bundle is trivial
  obtain ⟨U, hU, ⟨ψ⟩⟩ := (L.2.pullback (𝟙_ (Over B) ◁ s).left).pullback q
    (show Spec (CommRingCat.of K) from (default : PrimeSpectrum K))
  obtain rfl : U = ⊤ := top_unique fun y _ => by
    rwa [Subsingleton.elim (α := PrimeSpectrum K) y default]
  let N := (Scheme.Modules.pullback q).obj M
  let t := (Scheme.topIso (Spec (CommRingCat.of K))).inv
  have ht : t ≫ (⊤ : (Spec (CommRingCat.of K)).Opens).ι = 𝟙 _ := Iso.inv_hom_id _
  refine ⟨((Scheme.Modules.pullbackId _).app M).symm ≪≫
    ((Scheme.Modules.pullbackCongr hpq).app M).symm ≪≫
    ((Scheme.Modules.pullbackComp p q).app M).symm ≪≫ (Scheme.Modules.pullback p).mapIso ?_ ≪≫
    Scheme.Modules.pullbackUnitIso p⟩
  exact ((Scheme.Modules.pullbackId _).app N).symm ≪≫
    ((Scheme.Modules.pullbackCongr ht).app N).symm ≪≫
    ((Scheme.Modules.pullbackComp t _).app N).symm ≪≫ (Scheme.Modules.pullback t).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback
        (⊤ : (Spec (CommRingCat.of K)).Opens).ι).app N).symm ≪≫
    (Scheme.Modules.pullback t).mapIso ψ ≪≫ Scheme.Modules.pullbackUnitIso t

/-- A non-trivial bundle on the parameter scheme gives a family on a point outside `Pic⁰`. -/
theorem exists_not_isPicZero :
    ∃ (B : Scheme.{0}) (T : Over B) (L : (𝟙_ (Over B) ⊗ T).left.LineBundle),
      ¬ IsPicZero (𝟙_ (Over B)) L.1 := by
  obtain ⟨B, X, x, M, hM, -⟩ := exists_nontrivial_lineBundle_point
  let p := (snd (𝟙_ (Over B)) X).left
  let q := (lift (toUnit X) (𝟙 X)).left
  have hqp : q ≫ p = 𝟙 _ := by rw [← Over.comp_left, lift_snd, Over.id_left]
  refine ⟨B, X, (Scheme.LineBundle.pullback p).obj M, fun h => ?_⟩
  obtain ⟨e⟩ := (isPicZero_tensorUnit_iff X _).1 h
  exact hM.false (((Scheme.Modules.pullbackId _).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackCongr hqp).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackComp q p).app M.1).symm ≪≫ (Scheme.Modules.pullback q).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso q)

/-- The free module of rank two on a point has its fibre outside `Pic⁰`. -/
theorem exists_not_hasPicZeroFibres :
    ∃ (B : Scheme.{0}) (L : (𝟙_ (Over B) ⊗ 𝟙_ (Over B)).left.Modules),
      ¬ HasPicZeroFibres (A := 𝟙_ (Over B)) L := by
  let B := Spec (CommRingCat.of ℚ)
  let O := 𝟙_ (Over B)
  refine ⟨B, Scheme.Modules.freeModule (O ⊗ O).left (Fin 2), fun h => ?_⟩
  let T : Over B := Over.mk (𝟙 B)
  obtain ⟨-, ⟨φ⟩⟩ := h ℚ (𝟙 B) (toUnit T)
  let W := ((O ⊗ O) ⊗ T).left
  have pull : ∀ m : O ⊗ O ⟶ O, Nonempty ((Scheme.Modules.pullback (m ▷ T).left).obj
      ((Scheme.Modules.pullback (O ◁ toUnit T).left).obj
        (Scheme.Modules.freeModule (O ⊗ O).left (Fin 2))) ≅
      Scheme.Modules.freeModule W (Fin 2)) := fun m =>
    ⟨(Scheme.Modules.pullback (m ▷ T).left).mapIso (Scheme.Modules.freePullback _ _) ≪≫
      Scheme.Modules.freePullback _ _⟩
  obtain ⟨a⟩ := pull μ
  obtain ⟨b⟩ := pull (fst O O)
  obtain ⟨c⟩ := pull (snd O O)
  let ψ := a.symm ≪≫ φ ≪≫ Scheme.Modules.tensorMapIso b c
  -- frames of two and of four members
  let F := Scheme.Modules.freeModule W (Fin 2)
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → Γ(F, ⊤), ClassicalLanglands.CurveBridge.IsFrame F e := by
    let g (i : Fin 2) : Scheme.Modules.structureModule W ⟶ F := Scheme.Modules.freeGen i
    refine ⟨fun i => (g i).app ⊤
      (show Γ(Scheme.Modules.structureModule W, ⊤) from (1 : Γ(W, ⊤))), fun V h => ?_⟩
    convert! ClassicalLanglands.CurveBridge.bijective_sum_app_of_isIso (𝟙 F) V using 1
    funext a
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : Scheme.Modules.sectionRes F h ((g i).app ⊤
        (show Γ(Scheme.Modules.structureModule W, ⊤) from (1 : Γ(W, ⊤)))) =
        (g i).app V (show Γ(Scheme.Modules.structureModule W, V) from (1 : Γ(W, V))) :=
      (ConcreteCategory.congr_hom ((g i).mapPresheaf.naturality (homOfLE h).op) _).symm.trans
        (congrArg ((g i).app V) (map_one (W.presheaf.map (homOfLE h).op).hom))
    exact (congrArg (fun z => a i • z) h1).trans ((Scheme.Modules.Hom.app_smul (g i) (a i) _).symm
      |>.trans (congrArg ((g i).app V) (mul_one (a i))))
  have h2 := (Scheme.Modules.VectorBundleSanity.isFrame_of_iso ψ he).basis le_rfl
  have h4 := (he.tmul he).basis le_rfl
  have : Nonempty W := ⟨(lift (lift (toUnit T) (toUnit T)) (𝟙 T)).left
    (show B from (default : PrimeSpectrum ℚ))⟩
  have : Nonempty (⊤ : W.Opens) := ⟨⟨this.some, trivial⟩⟩
  have := Fintype.card_congr (h2.indexEquiv h4)
  simp at this

variable {k : Type u} [Field k]

/-- The dual of a point is a point, with the trivial bundle. -/
theorem exists_isDualAbelianVariety_point :
    ∃ (_ : IsAbelianVariety (𝟙_ (Over (Spec (CommRingCat.of k)))))
      (P : RigidifiedLineBundle η[𝟙_ (Over (Spec (CommRingCat.of k)))]
        (𝟙_ (Over (Spec (CommRingCat.of k))))),
      IsDualAbelianVariety (𝟙_ (Over (Spec (CommRingCat.of k))))
        (𝟙_ (Over (Spec (CommRingCat.of k)))) P ∧ P.IsTensorLaw := by
  let O := 𝟙_ (Over (Spec (CommRingCat.of k)))
  have hA := isAbelianVariety_tensorUnit (k := k)
  have hη : η[O] = 𝟙 O := toUnit_unique _ _
  have hiso : ∀ (T : Over (Spec (CommRingCat.of k))) (L L' : RigidifiedLineBundle η[O] T),
      L.Isomorphic L' := by
    rw [hη]
    exact RigidifiedSanity.isomorphic_tensorUnit
  obtain ⟨P, -⟩ := RigidifiedSanity.exists_trivial η[O] O
  refine ⟨hA, P, ⟨hasPicZeroFibres_tensorUnit _ P.bundle, fun T L _ =>
    ⟨toUnit T, hiso T _ L, fun f _ => toUnit_unique _ _⟩⟩, fun T f g => ?_⟩
  -- all rigidified bundles on a point are trivial
  obtain ⟨Q, ⟨v⟩⟩ := RigidifiedSanity.exists_trivial η[O] T
  obtain ⟨a⟩ := RigidifiedSanity.nonempty_iso_of_isomorphic (hiso T (P.pullback (f * g)) Q)
  obtain ⟨b⟩ := RigidifiedSanity.nonempty_iso_of_isomorphic (hiso T (P.pullback f) Q)
  obtain ⟨c⟩ := RigidifiedSanity.nonempty_iso_of_isomorphic (hiso T (P.pullback g) Q)
  obtain ⟨w⟩ := Scheme.Modules.nonempty_tensorObj_unit_iso
    (SheafOfModules.unit (O ⊗ T).left.ringCatSheaf : (O ⊗ T).left.Modules)
  exact ⟨a ≪≫ v ≪≫ w.symm ≪≫ Scheme.Modules.tensorMapIso (b ≪≫ v).symm (c ≪≫ v).symm⟩

/-- The dual is unique: the maps between two duals that carry one Poincaré bundle to the other are
inverse to each other, and there is exactly one each way. -/
theorem isDualAbelianVariety_unique {A D D' : Over (Spec (CommRingCat.of k))} [GrpObj A]
    [IsAbelianVariety A] {P : RigidifiedLineBundle η[A] D}
    {P' : RigidifiedLineBundle η[A] D'} (h : IsDualAbelianVariety A D P)
    (h' : IsDualAbelianVariety A D' P') :
    ∃! e : D' ≅ D, (P.pullback e.hom).Isomorphic P' := by
  obtain ⟨f, hf, hf'⟩ := h.universal D' P' h'.hasPicZeroFibres
  obtain ⟨g, hg, -⟩ := h'.universal D P h.hasPicZeroFibres
  have hfg : g ≫ f = 𝟙 D := (h.universal D P h.hasPicZeroFibres).unique
    ((RigidifiedLineBundle.pullback_comp P f g).symm.trans ((hf.pullback g).trans hg))
    P.pullback_id
  have hgf : f ≫ g = 𝟙 D' := (h'.universal D' P' h'.hasPicZeroFibres).unique
    ((RigidifiedLineBundle.pullback_comp P' g f).symm.trans ((hg.pullback f).trans hf))
    P'.pullback_id
  exact ⟨⟨f, g, hgf, hfg⟩, hf, fun e he => Iso.ext (hf' _ he)⟩

/-- The dual of a point has exactly one point over every scheme. -/
theorem subsingleton_dual_point {D : Over (Spec (CommRingCat.of k))}
    [IsAbelianVariety (𝟙_ (Over (Spec (CommRingCat.of k))))]
    {P : RigidifiedLineBundle η[𝟙_ (Over (Spec (CommRingCat.of k)))] D}
    (h : IsDualAbelianVariety (𝟙_ (Over (Spec (CommRingCat.of k)))) D P)
    (T : Over (Spec (CommRingCat.of k))) : Subsingleton (T ⟶ D) := by
  have hiso : ∀ (L L' : RigidifiedLineBundle η[𝟙_ (Over (Spec (CommRingCat.of k)))] T),
      L.Isomorphic L' := by
    rw [show η[𝟙_ (Over (Spec (CommRingCat.of k)))] = 𝟙 _ from toUnit_unique _ _]
    exact RigidifiedSanity.isomorphic_tensorUnit T
  exact ⟨fun f g => (h.universal T (P.pullback f) (h.hasPicZeroFibres.pullback f)).unique
    (hiso _ _) (hiso _ _)⟩

/-- The trivial family over a point has the tensor product as its law; a non-trivial bundle on an
affine cubic, read as a family over a point, has not. -/
theorem exists_not_isTensorLaw :
    ∃ (B : Scheme.{0}) (X : Over B) (x : 𝟙_ (Over B) ⟶ X)
      (P : RigidifiedLineBundle x (𝟙_ (Over B))), ¬ P.IsTensorLaw := by
  obtain ⟨B, X, x, M, hM, ⟨α⟩⟩ := exists_nontrivial_lineBundle_point
  let q := (fst X (𝟙_ (Over B))).left
  have hx : (sectionAlong x (𝟙_ (Over B))).left ≫ q = x.left := by
    rw [← Over.comp_left, sectionAlong, lift_fst, toUnit_unit, Category.id_comp]
  let P : RigidifiedLineBundle x (𝟙_ (Over B)) := ⟨(Scheme.LineBundle.pullback q).obj M,
    (Scheme.Modules.pullbackComp _ q).app M.1 ≪≫ (Scheme.Modules.pullbackCongr hx).app M.1 ≪≫ α⟩
  let r := (lift (𝟙 X) (toUnit X)).left
  have hr : r ≫ q = 𝟙 _ := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
  refine ⟨B, X, x, P, fun h => ?_⟩
  obtain ⟨φ⟩ := h (𝟙_ (Over B)) (𝟙 _) (𝟙 _)
  have h1 : ∀ f : 𝟙_ (Over B) ⟶ 𝟙_ (Over B), Nonempty ((P.pullback f).bundle.1 ≅ P.bundle.1) :=
    fun f => by
      obtain rfl : f = 𝟙 _ := toUnit_unique _ _
      exact RigidifiedSanity.nonempty_iso_of_isomorphic P.pullback_id
  obtain ⟨a⟩ := h1 (𝟙 _ * 𝟙 _)
  obtain ⟨b⟩ := h1 (𝟙 _)
  let L := P.bundle
  let ψ : Scheme.Modules.tensorObj L.1 L.1 ≅ L.1 :=
    (Scheme.Modules.tensorMapIso b b).symm ≪≫ φ.symm ≪≫ a
  have := Scheme.Modules.isIso_dualEval (M := L.1) L.2.exists_frame
  have u := (Scheme.Modules.nonempty_tensorObj_unit_right_iso L.1).some
  let t : L.1 ≅ SheafOfModules.unit (X ⊗ 𝟙_ (Over B)).left.ringCatSheaf :=
    u.symm ≪≫
    Scheme.Modules.tensorMapIso (Iso.refl L.1) (asIso (Scheme.Modules.dualEval L.1)).symm ≪≫
    (Scheme.Modules.tensorAssocOfFrames L.2.hasFrames L.2.hasFrames L.2.dual.hasFrames).symm ≪≫
    Scheme.Modules.tensorMapIso ψ (Iso.refl _) ≪≫ asIso (Scheme.Modules.dualEval L.1)
  exact hM.false <| ((Scheme.Modules.pullbackId _).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackCongr hr).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackComp r q).app M.1).symm ≪≫ (Scheme.Modules.pullback r).mapIso t ≪≫
    Scheme.Modules.pullbackUnitIso r

noncomputable section

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Scheme.{u}} {A T : Over B} [GrpObj A]

/-- `Pic⁰` in classes: the class of `m^*L` is the product of those of `p^*L` and `q^*L`. -/
theorem class_eq_of_isPicZero {L : (A ⊗ T).left.Modules} (hL : L.IsInvertible)
    (h : IsPicZero A L) :
    Scheme.LineClass.along (μ[A] ▷ T) (Scheme.LineClass.mk L hL) =
      Scheme.LineClass.along (fst A A ▷ T) (Scheme.LineClass.mk L hL) *
        Scheme.LineClass.along (snd A A ▷ T) (Scheme.LineClass.mk L hL) :=
  Scheme.LineClass.mk_eq_mk_iff.2 h.2

/-- `Pic⁰` is closed under the tensor product. -/
theorem isPicZero_tensorObj {L M : (A ⊗ T).left.Modules} (hL : L.IsInvertible)
    (hM : M.IsInvertible) (h : IsPicZero A L) (h' : IsPicZero A M) :
    IsPicZero A (tensorObj L M) := by
  let c := Scheme.LineClass.mk _ (hL.tensorObj hM)
  suffices e : Scheme.LineClass.along (μ[A] ▷ T) c =
      Scheme.LineClass.along (fst A A ▷ T) c * Scheme.LineClass.along (snd A A ▷ T) c from
    ⟨hL.tensorObj hM, Scheme.LineClass.mk_eq_mk_iff.1 e⟩
  simp only [c]
  rw [← Scheme.LineClass.mk_mul_mk hL hM, Scheme.LineClass.along_mul,
    Scheme.LineClass.along_mul, Scheme.LineClass.along_mul, class_eq_of_isPicZero hL h,
    class_eq_of_isPicZero hM h']
  exact mul_mul_mul_comm _ _ _ _

/-- A bundle in `Pic⁰` is additive on points: at `x + y` it is the product of its values at `x`
and at `y`. -/
theorem class_mul_of_isPicZero {L : (A ⊗ T).left.Modules} (hL : L.IsInvertible)
    (h : IsPicZero A L) {S : Over B} (x y : S ⟶ A) (t : S ⟶ T) :
    Scheme.LineClass.along (lift (x * y) t) (Scheme.LineClass.mk L hL) =
      Scheme.LineClass.along (lift x t) (Scheme.LineClass.mk L hL) *
        Scheme.LineClass.along (lift y t) (Scheme.LineClass.mk L hL) := by
  have key := congrArg (Scheme.LineClass.along (lift (lift x y) t)) (class_eq_of_isPicZero hL h)
  rw [Scheme.LineClass.along_mul, Scheme.LineClass.along_along, Scheme.LineClass.along_along,
    Scheme.LineClass.along_along, lift_whiskerRight, lift_whiskerRight, lift_whiskerRight,
    lift_fst, lift_snd] at key
  rwa [← Hom.mul_def] at key

/-- A bundle in `Pic⁰` is trivial at the origin. -/
theorem class_one_of_isPicZero {L : (A ⊗ T).left.Modules} (hL : L.IsInvertible)
    (h : IsPicZero A L) {S : Over B} (t : S ⟶ T) :
    Scheme.LineClass.along (lift (1 : S ⟶ A) t) (Scheme.LineClass.mk L hL) = 1 := by
  have key := class_mul_of_isPicZero hL h (1 : S ⟶ A) 1 t
  rw [_root_.one_mul] at key
  exact mul_eq_left.1 key.symm

/-- Negation inverts a bundle in `Pic⁰`. -/
theorem class_inv_of_isPicZero {L : (A ⊗ T).left.Modules} (hL : L.IsInvertible)
    (h : IsPicZero A L) {S : Over B} (x : S ⟶ A) (t : S ⟶ T) :
    Scheme.LineClass.along (lift x⁻¹ t) (Scheme.LineClass.mk L hL) =
      (Scheme.LineClass.along (lift x t) (Scheme.LineClass.mk L hL))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← class_mul_of_isPicZero hL h, inv_mul_cancel, class_one_of_isPicZero hL h]

/-- Translation by a point at which a bundle in `Pic⁰` is trivial fixes it, here for a point `a`
of `A` over the base. -/
theorem nonempty_translate_iso {L : (A ⊗ 𝟙_ (Over B)).left.Modules} (hL : L.IsInvertible)
    (h : IsPicZero A L) (a : 𝟙_ (Over B) ⟶ A)
    (ha : Nonempty ((Scheme.Modules.pullback (lift a (𝟙 _)).left).obj L ≅
      SheafOfModules.unit _)) :
    Nonempty ((Scheme.Modules.pullback
        (lift (fst A (𝟙_ (Over B)) * (toUnit _ ≫ a)) (snd A (𝟙_ (Over B)))).left).obj L ≅ L) := by
  have key := class_mul_of_isPicZero hL h (fst A (𝟙_ (Over B))) (toUnit _ ≫ a) (snd _ _)
  have ha' : Scheme.LineClass.along (lift (toUnit (A ⊗ 𝟙_ (Over B)) ≫ a) (snd A (𝟙_ (Over B))))
      (Scheme.LineClass.mk L hL) = 1 := by
    rw [show lift (toUnit (A ⊗ 𝟙_ (Over B)) ≫ a) (snd A (𝟙_ (Over B))) =
        toUnit _ ≫ lift a (𝟙 _) from CartesianMonoidalCategory.hom_ext _ _
          (by rw [lift_fst, Category.assoc, lift_fst]) (toUnit_unique _ _),
      ← Scheme.LineClass.along_along]
    refine (congrArg _ (?_ : Scheme.LineClass.along (lift a (𝟙 _))
      (Scheme.LineClass.mk L hL) = 1)).trans (Scheme.LineClass.along_one _)
    exact Scheme.LineClass.mk_eq_one_iff.2 ha
  rw [ha', _root_.mul_one, lift_fst_snd] at key
  exact Scheme.LineClass.mk_eq_mk_iff.1 (key.trans (Scheme.LineClass.pullback_id _))

/-- `Pic⁰` is stable under base change. -/
theorem isPicZero_pullback {L : (A ⊗ T).left.Modules} (h : IsPicZero A L) {T' : Over B}
    (f : T' ⟶ T) : IsPicZero A ((Scheme.Modules.pullback (A ◁ f).left).obj L) := by
  let c := Scheme.LineClass.mk L h.1
  suffices e : Scheme.LineClass.along (μ[A] ▷ T') (Scheme.LineClass.along (A ◁ f) c) =
      Scheme.LineClass.along (fst A A ▷ T') (Scheme.LineClass.along (A ◁ f) c) *
        Scheme.LineClass.along (snd A A ▷ T') (Scheme.LineClass.along (A ◁ f) c) from
    ⟨h.1.pullback _, Scheme.LineClass.mk_eq_mk_iff.1 e⟩
  have key := congrArg (Scheme.LineClass.along ((A ⊗ A) ◁ f)) (class_eq_of_isPicZero h.1 h)
  rw [Scheme.LineClass.along_mul, Scheme.LineClass.along_along, Scheme.LineClass.along_along,
    Scheme.LineClass.along_along, whisker_exchange, whisker_exchange, whisker_exchange] at key
  rwa [Scheme.LineClass.along_along, Scheme.LineClass.along_along, Scheme.LineClass.along_along]

/-- Over the spectrum of a field `k`, the fibre at a rational point of a family with fibres in
`Pic⁰` lies in `Pic⁰(A)`. -/
theorem isPicZero_fibre {k : Type u} [Field k] {A S : Over (Spec (CommRingCat.of k))} [GrpObj A]
    {L : (A ⊗ S).left.Modules} (h : HasPicZeroFibres L)
    (s : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ S) :
    IsPicZero A ((Scheme.Modules.pullback (A ◁ s).left).obj L) :=
  h k (𝟙 _) s

/-- For a single bundle on an abelian variety over a field, having fibres in `Pic⁰` is lying in
`Pic⁰`: the extensions of the field add no condition. -/
theorem hasPicZeroFibres_iff_isPicZero {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))}
    [GrpObj A] (L : (A ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.Modules) :
    HasPicZeroFibres L ↔ IsPicZero A L := by
  refine ⟨fun h => (isPicZero_fibre h (𝟙 _)).of_iso ?_, fun h _ _ _ s => isPicZero_pullback h s⟩
  exact (Scheme.Modules.pullbackCongr (by
    rw [← Over.id_left, ← MonoidalCategory.whiskerLeft_id])).app L ≪≫
      (Scheme.Modules.pullbackId _).app L

/-- `A^∨(k) = Pic⁰(A)`: each rigidified line bundle in `Pic⁰` is the fibre of the Poincaré bundle
at exactly one rational point of the dual. -/
theorem existsUnique_point {k : Type u} [Field k] {A D : Over (Spec (CommRingCat.of k))} [GrpObj A]
    [IsAbelianVariety A] {P : RigidifiedLineBundle η[A] D} (h : IsDualAbelianVariety A D P)
    (L : RigidifiedLineBundle η[A] (𝟙_ (Over (Spec (CommRingCat.of k)))))
    (hL : IsPicZero A L.bundle.1) :
    ∃! b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ D, (P.pullback b).Isomorphic L :=
  h.universal _ L fun _ _ _ s => isPicZero_pullback hL s

/-- Under the tensor law the bundle at the origin is trivial. -/
theorem class_one_of_isTensorLaw {X S : Over B} [GrpObj S] {x : 𝟙_ (Over B) ⟶ X}
    {P : RigidifiedLineBundle x S} (h : P.IsTensorLaw) (T : Over B) :
    Scheme.LineClass.along (X ◁ (1 : T ⟶ S)) (Scheme.LineClass.mk _ P.bundle.2) = 1 := by
  have key : Scheme.LineClass.along (X ◁ ((1 : T ⟶ S) * 1)) (Scheme.LineClass.mk _ P.bundle.2) =
      Scheme.LineClass.along (X ◁ (1 : T ⟶ S)) (Scheme.LineClass.mk _ P.bundle.2) *
        Scheme.LineClass.along (X ◁ (1 : T ⟶ S)) (Scheme.LineClass.mk _ P.bundle.2) :=
    Scheme.LineClass.mk_eq_mk_iff.2 (h T 1 1)
  rw [_root_.one_mul] at key
  exact mul_eq_left.1 key.symm

/-- Under the tensor law the inverse point carries the inverse bundle. -/
theorem class_inv_of_isTensorLaw {X S : Over B} [GrpObj S] {x : 𝟙_ (Over B) ⟶ X}
    {P : RigidifiedLineBundle x S} (h : P.IsTensorLaw) {T : Over B} (f : T ⟶ S) :
    Scheme.LineClass.along (X ◁ f⁻¹) (Scheme.LineClass.mk _ P.bundle.2) =
      (Scheme.LineClass.along (X ◁ f) (Scheme.LineClass.mk _ P.bundle.2))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have key : Scheme.LineClass.along (X ◁ (f⁻¹ * f)) (Scheme.LineClass.mk _ P.bundle.2) =
      Scheme.LineClass.along (X ◁ f⁻¹) (Scheme.LineClass.mk _ P.bundle.2) *
        Scheme.LineClass.along (X ◁ f) (Scheme.LineClass.mk _ P.bundle.2) :=
    Scheme.LineClass.mk_eq_mk_iff.2 (h T f⁻¹ f)
  rw [← key, inv_mul_cancel, class_one_of_isTensorLaw h]

/-- Over an algebraically closed field of characteristic zero some abelian variety of positive
dimension has a non-trivial line bundle in `Pic⁰`. -/
theorem exists_isPicZero_nontrivial :
    ∃ (A : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) (_ : GrpObj A)
      (_ : IsAbelianVariety A) (L : (A ⊗ 𝟙_ _).left.LineBundle),
      0 < topologicalKrullDim A.left ∧ IsPicZero A L.1 ∧
        IsEmpty (L.1 ≅ SheafOfModules.unit (A ⊗ 𝟙_ _).left.ringCatSheaf) := by
  obtain ⟨A, _, hA, D, _, Q, hQ, hT, -, hdim, b, hb⟩ :=
    exists_isDualAbelianVariety_positive (AlgebraicClosure ℚ)
  exact ⟨A, _, hA, (Q.pullback b).bundle, hdim, hQ.hasPicZeroFibres _ (𝟙 _) b,
    ⟨fun e => hb (hQ.eq_one_of_pullback_iso_unit hT ⟨e⟩)⟩⟩

/-- An abelian variety of positive dimension has a dual whose Poincaré family follows the tensor
law, has its fibres in `Pic⁰`, and is not constant. -/
theorem exists_hasPicZeroFibres_nonconstant :
    ∃ (A D : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) (_ : GrpObj A)
      (_ : IsAbelianVariety A) (_ : GrpObj D) (Q : RigidifiedLineBundle η[A] D)
      (b : 𝟙_ _ ⟶ D), 0 < topologicalKrullDim A.left ∧ IsDualAbelianVariety A D Q ∧
        Q.IsTensorLaw ∧ HasPicZeroFibres Q.bundle.1 ∧
        IsEmpty ((Q.pullback b).bundle.1 ≅ (Q.pullback 1).bundle.1) := by
  obtain ⟨A, _, hA, D, _, Q, hQ, hT, -, hdim, b, hb⟩ :=
    exists_isDualAbelianVariety_positive (AlgebraicClosure ℚ)
  obtain ⟨u⟩ := hQ.nonempty_pullback_one_iso_unit hT (𝟙_ _)
  exact ⟨A, D, _, hA, _, Q, b, hdim, hQ, hT, hQ.hasPicZeroFibres,
    ⟨fun e => hb (hQ.eq_one_of_pullback_iso_unit hT ⟨e ≪≫ u⟩)⟩⟩

/-- The Poincaré bundle is a line bundle on the abelian variety `A × A^∨` outside `Pic⁰`, so on
some abelian variety of positive dimension being invertible is not enough. -/
theorem exists_not_isPicZero_abelianVariety :
    ∃ (A : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) (_ : GrpObj A)
      (_ : IsAbelianVariety A) (L : (A ⊗ 𝟙_ _).left.LineBundle),
      ¬ IsPicZero A L.1 ∧ ¬ HasPicZeroFibres L.1 := by
  obtain ⟨A, _, hA, D, _, Q, hQ, hT, hD, -, b, hb⟩ :=
    exists_isDualAbelianVariety_positive (AlgebraicClosure ℚ)
  have hAD : IsAbelianVariety (A ⊗ D) := by
    have := IsAbelianVariety.smooth A
    have := IsAbelianVariety.smooth D
    have := IsAbelianVariety.isIntegral A
    have := IsAbelianVariety.isIntegral D
    have : IsIntegral (A ⊗ D).left := isIntegral_pullback_of_smooth A.hom D.hom
    have : IsProper (A ⊗ D).hom :=
      inferInstanceAs (IsProper (Limits.pullback.fst A.hom D.hom ≫ A.hom))
    have : Smooth (A ⊗ D).hom :=
      inferInstanceAs (Smooth (Limits.pullback.fst A.hom D.hom ≫ A.hom))
    have := GeometricallyReduced.of_smooth (A ⊗ D).hom
    have : IsAlgebraicVariety (A ⊗ D).hom := {}
    have : IsGroupVariety (A ⊗ D) := {}
    exact { connectedSpace := inferInstance }
  let O := 𝟙_ (Over (Spec (CommRingCat.of (AlgebraicClosure ℚ))))
  let L := (Scheme.LineBundle.pullback (ρ_ (A ⊗ D)).hom.left).obj Q.bundle
  have hL : ¬ IsPicZero (A ⊗ D) L.1 := fun h => by
    let q := Scheme.LineClass.mk _ Q.bundle.2
    have key := class_mul_of_isPicZero (S := A ⊗ D) L.2 h
      (lift (fst A D) (1 : A ⊗ D ⟶ D)) (lift (1 : A ⊗ D ⟶ A) (snd A D)) (toUnit _)
    have hmul : lift (fst A D) (1 : A ⊗ D ⟶ D) * lift (1 : A ⊗ D ⟶ A) (snd A D) = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [MonObj.mul_comp, lift_fst, lift_fst, _root_.mul_one, Category.id_comp]
      · rw [MonObj.mul_comp, lift_snd, lift_snd, _root_.one_mul, Category.id_comp]
    have hc : Scheme.LineClass.mk L.1 L.2 =
        Scheme.LineClass.along (ρ_ (A ⊗ D)).hom q := (Scheme.LineClass.pullback_mk _ _).symm
    have hal : ∀ y : A ⊗ D ⟶ A ⊗ D, Scheme.LineClass.along (lift y (toUnit _))
        (Scheme.LineClass.mk L.1 L.2) = Scheme.LineClass.along y q := fun y => by
      rw [hc, Scheme.LineClass.along_along, rightUnitor_hom, lift_fst]
    rw [hal, hal, hal, hmul] at key
    have hfst : Scheme.LineClass.along (lift (fst A D) (1 : A ⊗ D ⟶ D)) q = 1 := by
      rw [show lift (fst A D) (1 : A ⊗ D ⟶ D) =
          lift (fst A D) (toUnit _) ≫ A ◁ (1 : O ⟶ D) by
            rw [lift_whiskerLeft, MonObj.comp_one],
        ← Scheme.LineClass.along_along, class_one_of_isTensorLaw hT, Scheme.LineClass.along_one]
    have hsnd : Scheme.LineClass.along (lift (1 : A ⊗ D ⟶ A) (snd A D)) q = 1 := by
      rw [show lift (1 : A ⊗ D ⟶ A) (snd A D) = snd A D ≫ sectionAlong η[A] D by
            rw [sectionAlong, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit]
            rfl,
        ← Scheme.LineClass.along_along]
      exact (congrArg _ (Scheme.LineClass.mk_eq_one_iff.2 ⟨Q.rigidification⟩ :
        Scheme.LineClass.along (sectionAlong η[A] D) q = 1)).trans (Scheme.LineClass.along_one _)
    rw [hfst, hsnd, _root_.one_mul] at key
    have hq : q = 1 := (Scheme.LineClass.pullback_id q).symm.trans key
    obtain ⟨e⟩ := Scheme.LineClass.mk_eq_one_iff.1 hq
    exact hb (hQ.eq_one_of_pullback_iso_unit hT
      ⟨(Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _⟩)
  refine ⟨A ⊗ D, _, hAD, L, hL, fun h => hL ((h _ (𝟙 _) (𝟙 _)).of_iso ?_)⟩
  exact (Scheme.Modules.pullbackCongr (by
    rw [← Over.id_left, ← MonoidalCategory.whiskerLeft_id]; rfl)).app L.1 ≪≫
      (Scheme.Modules.pullbackId _).app L.1

end

end AlgebraicGeometry.DualSanity
