import Canon.Lemmas.ClassicalLanglands.Picard.Functor.BundleClassMul
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.FibreDegree
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.DegreeAdd
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Group
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Coproduct
import Canon.Lemmas.SatakeTheory.RankOne.GroundPoint

/-!
# Translation between the degree pieces of the Picard functor

On a pointed curve the fibre degree is additive in tensor products and depends only on the
rigidified class, and over the ground field there are classes of every degree. So multiplication
by a constant class identifies any two degree pieces of the rigidified Picard functor: their
representing schemes are isomorphic, and each has a rational point.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.BundleClass.exists_euler_eq`.
* `ClassicalLanglands.Picard.TwoChartCover.nonempty_picardDegreeFunctor_iso`,
  `nonempty_iso_of_representableBy`, `nonempty_left_of_representableBy`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {X : Over B}

/-- Modules isomorphic locally on the base have the same fibre degree. -/
theorem HasFibreDegree.of_isLocallyIsoOverBase {S : Over B} {L L' : (X ⊗ S).left.Modules} {d : ℤ}
    (hL : HasFibreDegree L d) (h : IsLocallyIsoOverBase L L') : HasFibreDegree L' d := by
  intro K _ b s
  have : Subsingleton (Over.mk b).left := inferInstanceAs (Subsingleton (Spec (CommRingCat.of K)))
  let q := s.left (IsLocalRing.closedPoint K)
  obtain ⟨U, j, hj, hq, ⟨e⟩⟩ := h q
  have hs : Set.range s.left ⊆ Set.range j.left := by
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p (IsLocalRing.closedPoint K)]
  let a : Over.mk b ⟶ U := Over.homMk (IsOpenImmersion.lift j.left s.left hs) (by
    rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w s])
  have ha : a ≫ j = s := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hs)
  have key := hL K b s
  rw [← ha] at key ⊢
  exact (key.of_iso (pullbackWhiskerIso a j L).symm).of_iso
    ((Scheme.Modules.pullback (X ◁ a).left).mapIso e) |>.of_iso (pullbackWhiskerIso a j L')

variable (x : 𝟙_ (Over B) ⟶ X)
  (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))

/-- The class of a line bundle lies in the degree `d` piece exactly when the line bundle has
degree `d` on the fibres. -/
theorem exists_hasFibreDegree_classOf_iff {S : Over B} (L : (X ⊗ S).left.LineBundle) (d : ℤ) :
    (∃ M : RigidifiedLineBundle x S,
      classOf x hS L = Quotient.mk'' M ∧ HasFibreDegree M.bundle.1 d) ↔ HasFibreDegree L.1 d := by
  refine ⟨fun ⟨M, hM, hd⟩ ↦ hd.of_isLocallyIsoOverBase ?_, fun hd ↦ ?_⟩
  · exact (classOf_eq_classOf_iff x hS M.bundle L).1 ((classOf_bundle x hS M).trans hM.symm)
  · obtain ⟨M, hM⟩ := Quotient.exists_rep (classOf x hS L)
    exact ⟨M, hM.symm, hd.of_isLocallyIsoOverBase
      ((classOf_eq_classOf_iff x hS L M.bundle).1 (hM.symm.trans (classOf_bundle x hS M).symm))⟩

end AlgebraicGeometry

namespace ClassicalLanglands.Picard

open AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over the ground field every integer is the Euler characteristic of a class. -/
theorem TwoChartCurve.BundleClass.exists_euler_eq (C : TwoChartCurve k) (n : ℤ) :
    ∃ a : C.BundleClass k, a.euler = n := by
  have := C.infinite_point
  let g : C.A →ₐ[k] k := Classical.arbitrary _
  let p : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k) := .inl (g.comp C.i₁)
  have h : ∀ m : ℤ, (ofPoint C p ^ m).euler = (1 : C.BundleClass k).euler + m := fun m ↦ by
    induction m using Int.induction_on with
    | zero => rw [zpow_zero, add_zero]
    | succ m ih => rw [zpow_add_one, euler_mul_ofPoint, ih]; omega
    | pred m ih =>
      have h1 := euler_mul_ofPoint (C := C) (ofPoint C p ^ (-(m : ℤ) - 1)) p
      rw [← zpow_add_one, sub_add_cancel, ih] at h1
      omega
  exact ⟨_, (h (n - (1 : C.BundleClass k).euler)).trans (by omega)⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

namespace TwoChartCover

variable (C : TwoChartCover X.hom)

include C in
/-- Over the ground field there are line bundles of every fibre degree, each with an inverse of
the opposite degree. -/
theorem exists_hasFibreDegree (n : ℤ) :
    ∃ L L' : (X ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.LineBundle,
      HasFibreDegree L.1 n ∧ HasFibreDegree L'.1 (-n) ∧
        Nonempty (Scheme.Modules.tensorObj L.1 L'.1 ≅
          (Scheme.LineBundle.trivial (X ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left).1) := by
  obtain ⟨a, ha⟩ := TwoChartCurve.BundleClass.exists_euler_eq C.toTwoChartCurve
    ((1 : C.toTwoChartCurve.BundleClass k).euler + n)
  have ha' : a⁻¹.euler = (1 : C.toTwoChartCurve.BundleClass k).euler + -n := by
    have h := TwoChartCurve.BundleClass.euler_mul a a⁻¹
    rw [mul_inv_cancel] at h
    omega
  obtain ⟨L, hL⟩ := C.bundleClass_surjective a
  obtain ⟨L', hL'⟩ := C.bundleClass_surjective a⁻¹
  have hdeg : ∀ (M : (X ⊗ specOver k k).left.LineBundle) (m : ℤ),
      (C.bundleClass M).euler = (1 : C.toTwoChartCurve.BundleClass k).euler + m →
      HasFibreDegree M.1 m := fun M m hM ↦ (C.hasFibreDegree_iff M m).2 fun K _ i₁ i₂ _ ↦ by
    obtain rfl : i₁ = i₂ := Algebra.algebra_ext i₁ i₂ fun c ↦
      @IsScalarTower.algebraMap_apply k k K _ _ _ _ i₂ i₁ _ c
    have h1 := TwoChartCurve.BundleClass.euler_baseChange K
      (1 : C.toTwoChartCurve.BundleClass k)
    rw [map_one] at h1
    rw [TwoChartCurve.BundleClass.euler_baseChange, hM, h1]
  obtain ⟨i⟩ : Nonempty (Scheme.Modules.tensorObj L.1 L'.1 ≅
      (SheafOfModules.unit (X ⊗ specOver k k).left.ringCatSheaf : _)) :=
    (C.bundleClass_eq_iff ⟨_, L.2.tensorObj L'.2⟩
      (Scheme.LineBundle.trivial (X ⊗ specOver k k).left)).1 (by
        rw [C.bundleClass_tensorObj, hL, hL', mul_inv_cancel]
        exact (C.bundleClass_unit _).symm)
  obtain ⟨u, -⟩ := SatakeTheory.RankOne.exists_groundPoint k
  obtain ⟨t⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso (X ◁ u).left L.2 L'.2
  exact ⟨(Scheme.LineBundle.pullback (X ◁ u).left).obj L,
    (Scheme.LineBundle.pullback (X ◁ u).left).obj L',
    (hdeg L n (hL ▸ ha)).pullback u, (hdeg L' (-n) (hL' ▸ ha')).pullback u,
    ⟨t.symm ≪≫ (Scheme.Modules.pullback (X ◁ u).left).mapIso i ≪≫
      Scheme.Modules.pullbackUnitIso _⟩⟩

variable (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

include C in
/-- Any two degree pieces of the rigidified Picard functor are isomorphic. -/
theorem nonempty_picardDegreeFunctor_iso (d e : ℤ) :
    Nonempty (picardDegreeFunctor x d ≅ picardDegreeFunctor x e) := by
  let hS := surjective_app_snd_left x
  obtain ⟨L₀, L₁, hL₀, hL₁, ⟨i⟩⟩ := C.exists_hasFibreDegree (X := X) (e - d)
  let : ∀ S, CommGroup ((rigidifiedPicard x).obj (op S)) := picardGroup x hS
  let c₀ := classOf x hS L₀
  let c₁ := classOf x hS L₁
  have hc : c₀ * c₁ = 1 := (classOf_tensorObj x hS L₀ L₁).symm.trans
    ((classOf_eq_of_iso x hS (L' := Scheme.LineBundle.trivial _) i).trans (classOf_trivial x hS _))
  -- multiplication by a constant class of degree `n` shifts the degree by `n`
  have hshift : ∀ (S : Over (Spec (CommRingCat.of k))) (q : (rigidifiedPicard x).obj (op S))
      (m n : ℤ) (L : (X ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.LineBundle),
      HasFibreDegree L.1 n →
      (∃ M : RigidifiedLineBundle x S, q = Quotient.mk'' M ∧ HasFibreDegree M.bundle.1 m) →
      ∃ M : RigidifiedLineBundle x S,
        q * (rigidifiedPicard x).map (toUnit S).op (classOf x hS L) = Quotient.mk'' M ∧
          HasFibreDegree M.bundle.1 (m + n) := by
    intro S q m n L hL hq
    obtain ⟨M, rfl, hM⟩ := hq
    rw [← classOf_bundle x hS M, ← classOf_pullback, ← classOf_tensorObj,
      exists_hasFibreDegree_classOf_iff]
    exact HasFibreDegree.tensorObj C hM (hL.pullback _) M.bundle.2 (L.2.pullback _)
  have hinv : ∀ S, (rigidifiedPicard x).map (toUnit S).op c₀ *
      (rigidifiedPicard x).map (toUnit S).op c₁ = 1 := fun S ↦ by
    rw [← picardGroup_map_mul x hS, hc, picardGroup_map_one x hS]
  refine ⟨NatIso.ofComponents (fun S ↦ Equiv.toIso ?_) ?_⟩
  · exact
    { toFun := fun q ↦ ⟨q.1 * (rigidifiedPicard x).map (toUnit S.unop).op c₀, by
        have := hshift S.unop q.1 d (e - d) L₀ hL₀ q.2
        rwa [add_sub_cancel] at this⟩
      invFun := fun q ↦ ⟨q.1 * (rigidifiedPicard x).map (toUnit S.unop).op c₁, by
        have := hshift S.unop q.1 e (-(e - d)) L₁ hL₁ q.2
        rwa [← sub_eq_add_neg, sub_sub_cancel] at this⟩
      left_inv := fun q ↦ Subtype.ext ((mul_assoc _ _ _).trans (by rw [hinv, mul_one]))
      right_inv := fun q ↦ Subtype.ext ((mul_assoc _ _ _).trans (by
        rw [mul_comm _ ((rigidifiedPicard x).map (toUnit S.unop).op c₀), hinv, mul_one])) }
  · intro S T f
    ext q
    refine Subtype.ext ?_
    change (rigidifiedPicard x).map f q.1 * _ =
      (rigidifiedPicard x).map f (q.1 * (rigidifiedPicard x).map (toUnit S.unop).op c₀)
    rw [← Quiver.Hom.op_unop f, picardGroup_map_mul x hS, ← Functor.map_comp_apply, ← op_comp,
      toUnit_unique (f.unop ≫ toUnit S.unop) (toUnit T.unop)]

include C in
/-- Schemes representing two degree pieces are isomorphic. -/
theorem nonempty_iso_of_representableBy {d e : ℤ} {P Q : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor x d).RepresentableBy P)
    (r' : (picardDegreeFunctor x e).RepresentableBy Q) : Nonempty (P ≅ Q) := by
  obtain ⟨i⟩ := C.nonempty_picardDegreeFunctor_iso x d e
  exact ⟨(r.ofIso i).uniqueUpToIso r'⟩

include C in
/-- A scheme representing a degree piece has a point. -/
theorem nonempty_left_of_representableBy {d : ℤ} {P : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor x d).RepresentableBy P) : Nonempty P.left := by
  obtain ⟨L, -, hL, -⟩ := C.exists_hasFibreDegree (X := X) d
  let a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ P := r.homEquiv.symm
    ⟨classOf x (surjective_app_snd_left x) L,
      (exists_hasFibreDegree_classOf_iff x (surjective_app_snd_left x) L d).2 hL⟩
  exact ⟨a.left (IsLocalRing.closedPoint k)⟩

end TwoChartCover

end ClassicalLanglands.Picard
