import Canon.Lemmas.DerivedGeometry.RanContractible.Charts
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect

/-!
# Roots of separable polynomials on a geometrically connected scheme

A root of a separable polynomial modulo nilpotents lifts to exactly one root, and compatible roots
on an affine cover of a geometrically connected scheme of finite type are a constant.

## Main results

* `DerivedGeometry.RanContractible.exists_root_lift`: the lift.
* `DerivedGeometry.RanContractible.exists_separable_aeval_eq_zero`: integral elements of reduced
  algebras are roots of separable polynomials.
* `DerivedGeometry.RanContractible.exists_eq_algebraMap_of_roots`: compatible roots are constant.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Polynomial

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k]

section Algebra

variable {B : Type*} [CommRing B] [Algebra k B] {P : k[X]}

/-- The derivative of a separable polynomial is a unit at an approximate root. -/
theorem isUnit_aeval_derivative (hP : P.Separable) {r : B} (h : IsNilpotent (aeval r P)) :
    IsUnit (aeval r (derivative P)) := by
  obtain ⟨a, b, hab⟩ := hP
  have h1 : aeval r b * aeval r (derivative P) = 1 - aeval r a * aeval r P := by
    rw [eq_sub_iff_add_eq', ← map_mul, ← map_mul, ← map_add, hab, map_one]
  have h2 : IsUnit (aeval r b * aeval r (derivative P)) := by
    rw [h1]
    exact ((Commute.all _ _).isNilpotent_mul_left h).isUnit_one_sub
  exact isUnit_of_mul_isUnit_right h2

/-- Two roots of a separable polynomial which differ by a nilpotent element are equal. -/
theorem eq_of_aeval_eq_zero (hP : P.Separable) {r s : B} (h : IsNilpotent (r - s))
    (hr : aeval r P = 0) (hs : aeval s P = 0) : r = s := by
  have h0 : IsNilpotent (aeval r P) := hr ▸ IsNilpotent.zero
  exact (existsUnique_nilpotent_sub_and_aeval_eq_zero h0 (isUnit_aeval_derivative hP h0)).unique
    ⟨by simp, hr⟩ ⟨h, hs⟩

/-- A root of a separable polynomial in the reduced quotient lifts to a root. -/
theorem exists_root_lift (hP : P.Separable) (x : B ⧸ nilradical B) (hx : aeval x P = 0) :
    ∃ r : B, Ideal.Quotient.mk (nilradical B) r = x ∧ aeval r P = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : IsNilpotent (aeval r P) := by
    rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem, ← hx]
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ k (nilradical B)) r P).symm
  obtain ⟨s, ⟨hs, hs0⟩, -⟩ :=
    existsUnique_nilpotent_sub_and_aeval_eq_zero h (isUnit_aeval_derivative hP h)
  exact ⟨s, (Ideal.Quotient.eq.2 (mem_nilradical.2 hs)).symm, hs0⟩

/-- An integral element of a reduced algebra over a perfect field is a root of a separable
polynomial. -/
theorem exists_separable_aeval_eq_zero [PerfectField k] [IsReduced B] {x : B}
    (hx : IsIntegral k x) : ∃ P : k[X], P.Separable ∧ aeval x P = 0 :=
  ⟨minpoly k x, PerfectField.separable_iff_squarefree.2
    ((minpoly.isRadical k x).squarefree (minpoly.ne_zero hx)), minpoly.aeval k x⟩

end Algebra

variable [CharZero k] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [GeometricallyConnected X.hom]

/-- Compatible roots of a separable polynomial on an affine cover of a geometrically connected
scheme of finite type are one constant. -/
theorem exists_eq_algebraMap_of_roots {ι : Type u} (U : ι → X.left.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ p, ∃ i, p ∈ U i) (P : k[X]) (hP : P.Separable)
    (r : ∀ i, (piece X (hU i)).1) (hr : ∀ i, aeval (r i) P = 0)
    (hcomp : ∀ i j, X.left.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (r i) =
      X.left.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (r j)) :
    ∃ c : k, ∀ i, r i = algebraMap k _ c := by
  let S := (Scheme.schemePoints (.of k)).obj X
  let sf : ∀ i, Γ(X.left, U i) := fun i => r i
  have hle : (⊤ : X.left.Opens) ≤ iSup U := fun p _ => Opens.mem_iSup.2 (hcov p)
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.left.sheaf U ⊤
    (fun _ => homOfLE le_top) hle sf fun i j => hcomp i j
  let φ : k →+* Γ(X.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ ⊤ le_top).hom
  have hg0 : P.eval₂ φ g = 0 := by
    refine TopCat.Sheaf.eq_of_locally_eq' X.left.sheaf U ⊤ (fun _ => homOfLE le_top) hle _ 0
      fun i => ?_
    refine Eq.trans ?_ (map_zero _).symm
    refine ((hom_eval₂ _ _ (X.left.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom _).trans ?_)
    refine Eq.trans ?_ (hr i)
    rw [aeval_def]
    congr 1
    · refine RingHom.ext fun c => ?_
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (HorizontalFamily.algebraMap_comp_appLE X (V := U i) (U := ⊤) le_top le_top)) c
    · exact hg i
  let ev : ∀ (A : CommAlgCat.{u} k), S.obj A → (Γ(X.left, ⊤) ⟶ CommRingCat.of A) :=
    fun A x => x.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom
  have hev : ∀ (A : CommAlgCat.{u} k) (x : S.obj A),
      (ev A x).hom.comp φ = algebraMap k A := by
    intro A x
    have h1 : (Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ ⊤ le_top ≫ ev A x =
        CommRingCat.ofHom (algebraMap k A) := by
      have hT : X.hom.appLE ⊤ ⊤ le_top = X.hom.appTop := X.hom.app_eq_appLE.symm
      have hw : X.hom.appTop ≫ x.left.appTop =
          (Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop :=
        (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop x.w)
      rw [hT]
      refine (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom) hw))).trans ?_
      exact (Iso.inv_comp_eq _).2 (Scheme.ΓSpecIso_naturality _)
    exact congrArg CommRingCat.Hom.hom h1
  have hroot : ∀ (A : CommAlgCat.{u} k) (x : S.obj A), aeval (ev A x g) P = 0 := fun A x => by
    rw [aeval_def, ← hev A x]
    refine (hom_eval₂ P φ (ev A x).hom g).symm.trans ?_
    rw [hg0, map_zero]
  have hnat : ∀ (A B : CommAlgCat.{u} k) (f : A ⟶ B) (x : S.obj A),
      ev B (S.map f x) g = f.hom (ev A x g) := by
    intro A B f x
    let f' : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom f.hom.toRingHom
    have h : ev B (S.map f x) = ev A x ≫ f' := by
      change (Spec.map f' ≫ x.left).appTop ≫ _ = (x.left.appTop ≫ _) ≫ f'
      refine ((congrArg (· ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom)
        (Scheme.Hom.comp_appTop _ _)).trans (Category.assoc _ _ _)).trans ?_
      exact (congrArg (_ ≫ ·) (Scheme.ΓSpecIso_naturality f')).trans (Category.assoc _ _ _).symm
    exact congr(($h).hom g)
  obtain ⟨c, hc⟩ := HorizontalFamily.exists_eq_algebraMap X (fun A _ x => ev A x g)
    (fun A B _ _ f x => hnat A B f x) fun A _ x y hxy => by
      refine eq_of_aeval_eq_zero hP ?_ (hroot A x) (hroot A y)
      rw [← mem_nilradical, ← Ideal.Quotient.eq]
      have h := congrArg (fun z => ev _ z g) hxy
      exact ((hnat _ _ _ x).symm.trans h).trans (hnat _ _ _ y)
  refine ⟨c, fun i => ?_⟩
  refine Eq.trans ?_ (@hc (piece X (hU i)).1 (piece X (hU i)).2 (piecePoint X (hU i)))
  refine (hg i).symm.trans ?_
  change _ = ((hU i).fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(X.left, U i)).hom).hom g
  have h : (hU i).fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(X.left, U i)).hom =
      X.left.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op := by
    refine (congrArg (· ≫ (Scheme.ΓSpecIso Γ(X.left, U i)).hom)
      ((hU i).fromSpec_app_of_le ⊤ le_top)).trans ?_
    have hid : (Spec Γ(X.left, U i)).presheaf.map
        (homOfLE (le_top : (hU i).fromSpec ⁻¹ᵁ ⊤ ≤ ⊤)).op = 𝟙 _ :=
      (Spec Γ(X.left, U i)).presheaf.map_id _
    refine ((congrArg (fun t => (X.left.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op ≫
      (Scheme.ΓSpecIso Γ(X.left, U i)).inv ≫ t) ≫ (Scheme.ΓSpecIso Γ(X.left, U i)).hom) hid)).trans ?_
    exact (congrArg (· ≫ _) (congrArg (_ ≫ ·) (Category.comp_id _))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))
  exact congr(($h.symm).hom g)

end DerivedGeometry.RanContractible
