import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.Lemmas.DerivedGeometry.OperatorOrder
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Transfer
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Sections of the sheaf of differential operators on affine opens

On an affine open `U` of a scheme over `k`, evaluation at `U` identifies the sections of the sheaf
of differential operators with the differential operators of the ring of functions on `U`: an
operator extends uniquely to each basic open set, as localisation is formally étale.

## Main results

* `eval_injective_of_isAffineOpen`, `exists_eval_eq_of_isAffineOpen`: the identification.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace DerivedGeometry.SmoothCrystals

/-- An algebra structure on a ring which is the identity one gives the same orders. -/
theorem isDifferentialOperatorLE_of_algebra_eq {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {n : ℕ} {P : Module.End k A} (α : Algebra A A) (hα : α = Algebra.id A)
    {hs : @IsScalarTower k A A _ α.toSMul _}
    (h : @IsDifferentialOperatorLE k A _ _ _ A A _ Algebra.toModule Semiring.toModule
      IsScalarTower.right _ Algebra.toModule α.toModule hs n P) :
    IsDifferentialOperatorLE A n P := by
  subst hα
  exact h

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

section Basic

variable {U : X.left.Opens} (hU : IsAffineOpen U)

include hU

/-- The restriction to a basic open set is formally étale. -/
theorem formallyEtale_basicOpen (f : Γ(X.left, U)) :
    letI := (restrictSections X (X.left.basicOpen_le f)).toRingHom.toAlgebra
    Algebra.FormallyEtale Γ(X.left, U) Γ(X.left, X.left.basicOpen f) :=
  letI := (restrictSections X (X.left.basicOpen_le f)).toRingHom.toAlgebra
  haveI : IsLocalization.Away f Γ(X.left, X.left.basicOpen f) := hU.isLocalization_basicOpen f
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)

/-- An operator on an affine open extends uniquely to a basic open, and operators from the
functions on a basic open to those on a smaller open are determined on the affine open. -/
theorem restrictOperator_bijOn_basicOpen (f : Γ(X.left, U)) {V : X.left.Opens}
    (hV : V ≤ X.left.basicOpen f) (n : ℕ) :
    letI := (restrictSections X hV).toRingHom.toAlgebra
    letI := (restrictSections X (hV.trans (X.left.basicOpen_le f))).toRingHom.toAlgebra
    letI := (restrictSections X (X.left.basicOpen_le f)).toRingHom.toAlgebra
    haveI : IsScalarTower k Γ(X.left, U) Γ(X.left, X.left.basicOpen f) :=
      IsScalarTower.of_algebraMap_eq' (restrictSections X _).comp_algebraMap.symm
    Set.BijOn
      (restrictOperator k Γ(X.left, U) Γ(X.left, X.left.basicOpen f) Γ(X.left, V))
      {P | IsDifferentialOperatorLE Γ(X.left, X.left.basicOpen f) n P}
      {P | IsDifferentialOperatorLE Γ(X.left, U) n P} := by
  let := (restrictSections X hV).toRingHom.toAlgebra
  let := (restrictSections X (hV.trans (X.left.basicOpen_le f))).toRingHom.toAlgebra
  let := (restrictSections X (X.left.basicOpen_le f)).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, X.left.basicOpen f) :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X _).comp_algebraMap.symm
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, V) :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X _).comp_algebraMap.symm
  have : IsScalarTower k Γ(X.left, X.left.basicOpen f) Γ(X.left, V) :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X _).comp_algebraMap.symm
  have : IsScalarTower Γ(X.left, U) Γ(X.left, X.left.basicOpen f) Γ(X.left, V) :=
    IsScalarTower.of_algebraMap_eq fun s =>
      (restrictSections_restrictSections X (X.left.basicOpen_le f) hV s).symm
  have := formallyEtale_basicOpen X hU f
  exact restrictOperator_bijOn n

omit hU in
/-- An endomorphism followed by a restriction keeps its order, over the ring on the larger
open. -/
theorem isDifferentialOperatorLE_restrictSections_comp {V W : X.left.Opens} (h : V ≤ W)
    {n : ℕ} {P : Module.End k Γ(X.left, W)} (hP : IsDifferentialOperatorLE Γ(X.left, W) n P) :
    letI := (restrictSections X h).toRingHom.toAlgebra
    IsDifferentialOperatorLE Γ(X.left, W) n ((restrictSections X h).toLinearMap ∘ₗ P) := by
  let := (restrictSections X h).toRingHom.toAlgebra
  induction n generalizing P with
  | zero =>
    intro a s
    change restrictSections X h (P (a • s)) = restrictSections X h a * restrictSections X h (P s)
    rw [hP a s, smul_eq_mul, map_mul (restrictSections X h)]
  | succ n ih =>
    intro a
    have e : scalarCommutator ((restrictSections X h).toLinearMap ∘ₗ P) a =
        (restrictSections X h).toLinearMap ∘ₗ scalarCommutator P a := by
      ext s
      change restrictSections X h (P (a • s)) - restrictSections X h a * restrictSections X h (P s) =
        restrictSections X h (P (a • s) - a • P s)
      rw [map_sub, smul_eq_mul, smul_eq_mul, map_mul (restrictSections X h)]
    rw [e]
    exact ih (hP a)

omit hU in
/-- An endomorphism after a restriction keeps its order, over the ring on the smaller open. -/
theorem isDifferentialOperatorLE_comp_restrictSections {V W : X.left.Opens} (h : V ≤ W)
    {n : ℕ} {P : Module.End k Γ(X.left, V)} (hP : IsDifferentialOperatorLE Γ(X.left, V) n P) :
    letI := (restrictSections X h).toRingHom.toAlgebra
    IsDifferentialOperatorLE Γ(X.left, W) n (P ∘ₗ (restrictSections X h).toLinearMap) := by
  let := (restrictSections X h).toRingHom.toAlgebra
  induction n generalizing P with
  | zero =>
    intro a s
    change P (restrictSections X h (a • s)) = restrictSections X h a * P (restrictSections X h s)
    rw [smul_eq_mul, map_mul]
    exact hP _ _
  | succ n ih =>
    intro a
    have e : scalarCommutator (P ∘ₗ (restrictSections X h).toLinearMap) a =
        scalarCommutator P (restrictSections X h a) ∘ₗ (restrictSections X h).toLinearMap := by
      ext s
      change P (restrictSections X h (a • s)) -
          restrictSections X h a * P (restrictSections X h s) = _
      rw [smul_eq_mul, map_mul]
      rfl
    rw [e]
    exact ih (hP _)

/-- The functions on an affine open determine endomorphisms of finite order on a basic open. -/
theorem eq_of_restrict_basicOpen {f g : Γ(X.left, U)}
    (hg : X.left.basicOpen g ≤ X.left.basicOpen f) {n : ℕ}
    {P : Module.End k Γ(X.left, X.left.basicOpen f)}
    {Q : Module.End k Γ(X.left, X.left.basicOpen g)}
    (hP : IsDifferentialOperatorLE Γ(X.left, X.left.basicOpen f) n P)
    (hQ : IsDifferentialOperatorLE Γ(X.left, X.left.basicOpen g) n Q)
    (h : ∀ s, restrictSections X hg (P (restrictSections X (X.left.basicOpen_le f) s)) =
      Q (restrictSections X (X.left.basicOpen_le g) s)) (t : Γ(X.left, X.left.basicOpen f)) :
    restrictSections X hg (P t) = Q (restrictSections X hg t) := by
  have hb := restrictOperator_bijOn_basicOpen X hU f hg n
  refine DFunLike.congr_fun (hb.injOn (isDifferentialOperatorLE_restrictSections_comp X hg hP)
    (isDifferentialOperatorLE_comp_restrictSections X hg hQ) (LinearMap.ext fun s => ?_)) t
  change restrictSections X hg (P (restrictSections X (X.left.basicOpen_le f) s)) =
    Q (restrictSections X hg (restrictSections X (X.left.basicOpen_le f) s))
  rw [restrictSections_restrictSections]
  exact h s

/-- An endomorphism of the functions on an affine open extends to each basic open. -/
theorem exists_extension_basicOpen {n : ℕ} {P : Module.End k Γ(X.left, U)}
    (hP : IsDifferentialOperatorLE Γ(X.left, U) n P) (f : Γ(X.left, U)) :
    ∃ Q : Module.End k Γ(X.left, X.left.basicOpen f),
      IsDifferentialOperatorLE Γ(X.left, X.left.basicOpen f) n Q ∧
        ∀ s, Q (restrictSections X (X.left.basicOpen_le f) s) =
          restrictSections X (X.left.basicOpen_le f) (P s) := by
  have hb := restrictOperator_bijOn_basicOpen X hU f le_rfl n
  obtain ⟨Q, hQ, hQP⟩ := hb.surjOn
    (isDifferentialOperatorLE_restrictSections_comp X (X.left.basicOpen_le f) hP)
  have he : (restrictSections X (le_refl (X.left.basicOpen f))).toRingHom.toAlgebra =
      Algebra.id Γ(X.left, X.left.basicOpen f) :=
    Algebra.algebra_ext _ _ fun a => restrictSections_self X _ a
  exact ⟨Q, isDifferentialOperatorLE_of_algebra_eq _ he hQ,
    fun s => DFunLike.congr_fun hQP s⟩

/-- Evaluation at an affine open is injective on differential operators. -/
theorem eval_injective_of_isAffineOpen {P Q : differentialOperatorsOn X U}
    (h : P.1 ⟨U, le_rfl⟩ = Q.1 ⟨U, le_rfl⟩) : P = Q := by
  have hbasic : ∀ (f : Γ(X.left, U)) (s : Γ(X.left, X.left.basicOpen f)),
      P.1 ⟨_, X.left.basicOpen_le f⟩ s = Q.1 ⟨_, X.left.basicOpen_le f⟩ s := by
    intro f s
    have hf := hU.basicOpen f
    obtain ⟨a, ha⟩ := exists_isDifferentialOperatorLE_of_isCompact X P
      ⟨_, X.left.basicOpen_le f⟩ hf.isCompact
    obtain ⟨b, hb⟩ := exists_isDifferentialOperatorLE_of_isCompact X Q
      ⟨_, X.left.basicOpen_le f⟩ hf.isCompact
    have := eq_of_restrict_basicOpen X hU (f := f) (g := f) le_rfl
      (ha.mono (le_max_left a b)) (hb.mono (le_max_right a b)) (fun t => by
        rw [restrictSections_self, ← P.2.1 ⟨U, le_rfl⟩ ⟨_, X.left.basicOpen_le f⟩, h,
          Q.2.1 ⟨U, le_rfl⟩ ⟨_, X.left.basicOpen_le f⟩]) s
    simpa using this
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  refine eq_of_restrictSections_eq X
    (fun f : {f : Γ(X.left, U) // X.left.basicOpen f ≤ V.1} => X.left.basicOpen f.1)
    (fun f => f.2) (fun x hx => ?_) _ _ fun f => ?_
  · obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (V.2 hx)
    exact Opens.mem_iSup.2 ⟨⟨f, hf⟩, hxf⟩
  · rw [P.2.1 V ⟨_, X.left.basicOpen_le f.1⟩ f.2, Q.2.1 V ⟨_, X.left.basicOpen_le f.1⟩ f.2]
    exact hbasic f.1 _

/-- Every operator of finite order on the functions on an affine open comes from the sheaf. -/
theorem exists_eval_eq_of_isAffineOpen {n : ℕ} (P : Module.End k Γ(X.left, U))
    (hP : IsDifferentialOperatorLE Γ(X.left, U) n P) :
    ∃ Q : differentialOperatorsOn X U, Q.1 ⟨U, le_rfl⟩ = P := by
  choose F hF hFP using fun f => exists_extension_basicOpen X hU hP f
  have hcompat : ∀ (f g : Γ(X.left, U)) (hg : X.left.basicOpen g ≤ X.left.basicOpen f) t,
      restrictSections X hg (F f t) = F g (restrictSections X hg t) := fun f g hg =>
    eq_of_restrict_basicOpen X hU hg (hF f) (hF g) fun s => by
      rw [hFP, hFP, restrictSections_restrictSections]
  have hglue : ∀ (V : {V : X.left.Opens // V ≤ U}) (s : Γ(X.left, V.1)),
      ∃! t : Γ(X.left, V.1), ∀ f : {f : Γ(X.left, U) // X.left.basicOpen f ≤ V.1},
        restrictSections X f.2 t = F f.1 (restrictSections X f.2 s) := by
    intro V s
    refine X.left.sheaf.existsUnique_gluing'
      (fun f : {f : Γ(X.left, U) // X.left.basicOpen f ≤ V.1} => X.left.basicOpen f.1) V.1
      (fun f => homOfLE f.2) (fun x hx => ?_) _ fun f g => ?_
    · obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (V.2 hx)
      exact Opens.mem_iSup.2 ⟨⟨f, hf⟩, hxf⟩
    · change restrictSections X inf_le_left (F f.1 _) = restrictSections X inf_le_right (F g.1 _)
      have he : X.left.basicOpen (f.1 * g.1) = X.left.basicOpen f.1 ⊓ X.left.basicOpen g.1 :=
        X.left.basicOpen_mul _ _
      refine eq_of_restrictSections_eq X (fun _ : PUnit.{u + 1} => X.left.basicOpen (f.1 * g.1))
        (fun _ => he.le) (fun x hx => Opens.mem_iSup.2 ⟨⟨⟩, he.ge hx⟩) _ _ fun _ => ?_
      rw [restrictSections_restrictSections, restrictSections_restrictSections,
        hcompat f.1 (f.1 * g.1) (he.le.trans inf_le_left),
        hcompat g.1 (f.1 * g.1) (he.le.trans inf_le_right), restrictSections_restrictSections,
        restrictSections_restrictSections]
  choose G hG hGuniq using hglue
  let Q : SectionwiseEnd X U := fun V =>
    { toFun := G V
      map_add' := fun s t => (hGuniq V (s + t) _ fun f => by simp [hG V s f, hG V t f]).symm
      map_smul' := fun c s => (hGuniq V (c • s) _ fun f => by simp [hG V s f]).symm }
  have hQ : ∀ V W (h : W.1 ≤ V.1) s,
      restrictSections X h (Q V s) = Q W (restrictSections X h s) := fun V W h s => by
    refine hGuniq W _ _ fun f => ?_
    have hV := hG V s ⟨f.1, f.2.trans h⟩
    rw [restrictSections_restrictSections, restrictSections_restrictSections]
    exact hV
  have hQF : ∀ f, Q ⟨_, X.left.basicOpen_le f⟩ = F f := fun f =>
    LinearMap.ext fun s => (hGuniq ⟨_, X.left.basicOpen_le f⟩ s _ fun g =>
      hcompat f g.1 g.2 s).symm
  refine ⟨⟨Q, hQ, fun x _ => ⟨⊤, trivial, n, fun V _ => ?_⟩⟩, LinearMap.ext fun s => ?_⟩
  · refine isDifferentialOperatorLE_of_cover X n Q hQ
      (fun f : {f : Γ(X.left, U) // X.left.basicOpen f ≤ V.1} => X.left.basicOpen f.1) V
      (fun f => f.2) (fun y hy => ?_) fun f => (hQF f.1).symm ▸ hF f.1
    obtain ⟨f, hf, hyf⟩ := hU.exists_basicOpen_le ⟨y, hy⟩ (V.2 hy)
    exact Opens.mem_iSup.2 ⟨⟨f, hf⟩, hyf⟩
  · exact (hGuniq ⟨U, le_rfl⟩ s _ fun f => (hFP f.1 s).symm).symm

end Basic

end DerivedGeometry.SmoothCrystals
