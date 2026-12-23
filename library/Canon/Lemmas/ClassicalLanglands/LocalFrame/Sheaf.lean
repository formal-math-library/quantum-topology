/-
The sheaf of differential operators on a smooth scheme in local coordinates.
-/
import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Extension
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# `D_X` in local coordinates

Over a field of characteristic zero the sections of `D_X` on an affine open with coordinates are
the differential operators of its ring, hence the operators of polynomials in the coordinate
derivations; smooth schemes are covered by such opens.

## Main results

* `DerivedGeometry.isDifferentialOperatorLE_of_basis`: orders may be checked on a basis of opens.
* `DerivedGeometry.evalOperators_bijective`: `D_X(U) ≅ D(Γ(U)/k)` in coordinates.
* `DerivedGeometry.exists_isAffineOpen_coordinateSystem`: coordinates exist near every point.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MvPolynomial

section Ring

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- Sections agree when they agree near every point. -/
theorem sections_ext_nhds {V : X.left.Opens} {s t : Γ(X.left, V)}
    (h : ∀ x ∈ V, ∃ (T : X.left.Opens) (hT : T ≤ V),
      x ∈ T ∧ restrictSections X hT s = restrictSections X hT t) : s = t := by
  choose T hT hx he using h
  refine X.left.sheaf.eq_of_locally_eq' (fun x : V => T x x.2) V (fun x => homOfLE (hT x x.2))
    (fun x hxV => Opens.mem_iSup.2 ⟨⟨x, hxV⟩, hx x hxV⟩) s t fun x => ?_
  exact he x x.2

/-- The order of a compatible family of operators may be checked on a basis of opens. -/
theorem isDifferentialOperatorLE_of_basis {n : ℕ} {U : X.left.Opens} {P : SectionwiseEnd X U}
    (hP : ∀ (V W : {V : X.left.Opens // V ≤ U}) (h : W.1 ≤ V.1) (s : Γ(X.left, V.1)),
      restrictSections X h (P V s) = P W (restrictSections X h s))
    (p : X.left.Opens → Prop) (hp : ∀ V ≤ U, ∀ x ∈ V, ∃ T ≤ V, x ∈ T ∧ p T)
    (h : ∀ V : {V : X.left.Opens // V ≤ U}, p V.1 → IsDifferentialOperatorLE Γ(X.left, V.1) n (P V))
    (V : {V : X.left.Opens // V ≤ U}) : IsDifferentialOperatorLE Γ(X.left, V.1) n (P V) := by
  induction n generalizing U with
  | zero =>
    intro a m
    refine sections_ext_nhds X fun x hx => ?_
    obtain ⟨T, hT, hxT, hpT⟩ := hp V.1 V.2 x hx
    refine ⟨T, hT, hxT, ?_⟩
    simp only [smul_eq_mul, map_mul, hP V ⟨T, hT.trans V.2⟩ hT]
    exact h ⟨T, hT.trans V.2⟩ hpT _ _
  | succ n ih =>
    intro a
    let P' : SectionwiseEnd X V.1 := fun W =>
      scalarCommutator (P ⟨W.1, W.2.trans V.2⟩) (restrictSections X W.2 a)
    have := ih (U := V.1) (P := P')
      (fun W W' h s => by simp [P', hP ⟨W.1, W.2.trans V.2⟩ ⟨W'.1, W'.2.trans V.2⟩ h])
      (fun W hW => hp W (hW.trans V.2)) (fun W hW => h ⟨W.1, W.2.trans V.2⟩ hW _) ⟨V.1, le_rfl⟩
    simpa [P'] using this

/-- On a quasi-compact open a differential operator has bounded order. -/
theorem exists_isDifferentialOperatorLE {U : X.left.Opens} (hU : IsCompact (U : Set X.left))
    (P : differentialOperatorsOn X U) : ∃ n, ∀ V : {V : X.left.Opens // V ≤ U},
      IsDifferentialOperatorLE Γ(X.left, V.1) n (P.1 V) := by
  choose W hW n hn using P.2.2
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover (fun x : U => (W x x.2 : Set X.left))
    (fun x => (W x x.2).isOpen) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hW x hx⟩
  refine ⟨t.sup fun x => n x x.2, isDifferentialOperatorLE_of_basis X P.2.1
    (fun T => ∃ x ∈ t, T ≤ W x.1 x.2) (fun V hV y hy => ?_) fun V ⟨x, hxt, hx⟩ => ?_⟩
  · obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.1 (ht (hV hy))
    exact ⟨V ⊓ W x x.2, inf_le_left, ⟨hy, hx⟩, x, hxt, inf_le_right⟩
  · exact (hn x x.2 V hx).mono (Finset.le_sup (f := fun x : U => n x x.2) hxt)

/-- Evaluation of operators on a quasi-compact open `U` on the functions on `U`. -/
def evalOperators {U : X.left.Opens} (hU : IsCompact (U : Set X.left)) :
    differentialOperatorsOn X U →ₐ[k] differentialOperators k Γ(X.left, U) :=
  ((Pi.evalAlgHom k (fun V : {V : X.left.Opens // V ≤ U} => Module.End k Γ(X.left, V.1))
    ⟨U, le_rfl⟩).comp (differentialOperatorsOn X U).val).codRestrict _ fun P =>
      (exists_isDifferentialOperatorLE X hU P).imp fun _ h => h ⟨U, le_rfl⟩

@[simp]
theorem evalOperators_apply {U : X.left.Opens} (hU : IsCompact (U : Set X.left))
    (P : differentialOperatorsOn X U) :
    (evalOperators X hU P).1 = P.1 ⟨U, le_rfl⟩ :=
  rfl

/-- Restriction makes the functions on a smaller open an algebra over those on a larger one. -/
@[implicit_reducible]
def restrictionAlgebra {U V : X.left.Opens} (h : V ≤ U) : Algebra Γ(X.left, U) Γ(X.left, V) :=
  (restrictSections X h).toRingHom.toAlgebra

/-- Functions on opens form towers over `k`. -/
theorem isScalarTower_restriction {U V : X.left.Opens} (h : V ≤ U) :
    letI := restrictionAlgebra X h
    IsScalarTower k Γ(X.left, U) Γ(X.left, V) :=
  letI := restrictionAlgebra X h
  IsScalarTower.of_algebraMap_eq fun c => ((restrictSections X h).commutes c).symm

/-- On an affine open two differential operators agree once they agree on its functions. -/
theorem evalOperators_injective {U : X.left.Opens} (hU : IsAffineOpen U) :
    Function.Injective (evalOperators X hU.isCompact) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP => Subtype.ext (funext fun V =>
    LinearMap.ext fun s => sections_ext_nhds X fun x hx => ?_)
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (V.2 hx)
  refine ⟨_, hgV, hxg, ?_⟩
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  obtain ⟨n, hn⟩ := exists_isDifferentialOperatorLE X hU.isCompact P
  have h0 : P.1 ⟨X.left.basicOpen g, X.left.basicOpen_le g⟩ = 0 := by
    refine ((hn _).restrictScalars (A := Γ(X.left, U))).eq_zero_of_localization
      (Submonoid.powers g) (fun a ha m hm => ?_) fun a => ?_
    · rw [Algebra.smul_def] at hm
      exact (IsLocalization.map_units _ (⟨a, ha⟩ : Submonoid.powers g)).mul_right_eq_zero.1 hm
    · have ha : P.1 ⟨U, le_rfl⟩ a = 0 := LinearMap.congr_fun (congrArg Subtype.val hP) a
      change P.1 ⟨X.left.basicOpen g, X.left.basicOpen_le g⟩
        (restrictSections X (X.left.basicOpen_le g) a) = 0
      rw [← P.2.1 ⟨U, le_rfl⟩ ⟨_, X.left.basicOpen_le g⟩ (X.left.basicOpen_le g), ha, map_zero]
  rw [P.2.1 V ⟨_, X.left.basicOpen_le g⟩ hgV, h0]
  exact (map_zero _).symm

end Ring

section Field

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

omit [CharZero k] in
/-- Every operator of a polynomial in the coordinate derivations is the value on `U` of a section
of `D_X`. -/
theorem exists_evalOperators_eq_operator {U : X.left.Opens} (hU : IsAffineOpen U) {ι : Type*}
    (c : CoordinateSystem k Γ(X.left, U) ι) (p : MvPolynomial ι Γ(X.left, U)) :
    ∃ P : differentialOperatorsOn X U, (evalOperators X hU.isCompact P).1 = c.operator p := by
  classical
  let alg (g : Γ(X.left, U)) := restrictionAlgebra X (X.left.basicOpen_le g)
  have tower (g : Γ(X.left, U)) := isScalarTower_restriction X (X.left.basicOpen_le g)
  have hloc (g : Γ(X.left, U)) :
      IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  -- the operators on basic opens, their values on `U` and their compatibility
  let Q (g : Γ(X.left, U)) : Module.End k Γ(X.left, X.left.basicOpen g) :=
    (c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)).operator
      (MvPolynomial.map (algebraMap Γ(X.left, U) Γ(X.left, X.left.basicOpen g)) p)
  have hQU : ∀ g a, Q g (restrictSections X (X.left.basicOpen_le g) a) =
      restrictSections X (X.left.basicOpen_le g) (c.operator p a) := fun g a =>
    c.operator_localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) p a
  have hQord : ∀ g, IsDifferentialOperatorLE Γ(X.left, X.left.basicOpen g) p.totalDegree (Q g) :=
    fun g => CoordinateSystem.isDifferentialOperatorLE_operator _
      (Finset.sup_mono (support_map_subset _ p))
  have hQ : ∀ (g g' : Γ(X.left, U)) (h : X.left.basicOpen g' ≤ X.left.basicOpen g) s,
      restrictSections X h (Q g s) = Q g' (restrictSections X h s) := by
    intro g g' h s
    let r := (restrictSections X h).toLinearMap
    have hr : IsDifferentialOperatorLE Γ(X.left, U) 0 r := fun a m => by
      simp only [r, AlgHom.toLinearMap_apply, Algebra.smul_def, map_mul]
      congr 1
      exact restrictSections_restrictSections X (X.left.basicOpen_le g) h a
    have h1 := ((hr.comp ((hQord g).restrictScalars (A := Γ(X.left, U)))).mono
      (Nat.zero_add _).le).add
      ((((hQord g').restrictScalars (A := Γ(X.left, U))).comp hr).smul (-1 : k))
    have h2 := h1.eq_zero_of_localization (Submonoid.powers g)
      (fun a ha m hm => by
        rw [Algebra.smul_def] at hm
        have hu := (IsLocalization.map_units Γ(X.left, X.left.basicOpen g)
          (⟨a, ha⟩ : Submonoid.powers g)).map (restrictSections X h)
        rw [show restrictSections X h (algebraMap _ _ a) =
            algebraMap Γ(X.left, U) Γ(X.left, X.left.basicOpen g') a from
          restrictSections_restrictSections X (X.left.basicOpen_le g) h a] at hu
        exact hu.mul_right_eq_zero.1 hm)
      fun a => by
        change restrictSections X h (Q g (restrictSections X (X.left.basicOpen_le g) a)) +
          (-1 : k) • Q g' (restrictSections X h (restrictSections X (X.left.basicOpen_le g) a)) = 0
        rw [hQU, restrictSections_restrictSections, restrictSections_restrictSections, hQU,
          neg_one_smul, add_neg_cancel]
    have h3 := LinearMap.congr_fun h2 s
    rw [LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, LinearMap.zero_apply,
      add_neg_eq_zero] at h3
    exact h3
  -- gluing
  have hglue : ∀ (V : {V : X.left.Opens // V ≤ U}) (s : Γ(X.left, V.1)),
      ∃! t : Γ(X.left, V.1), ∀ g : {g : Γ(X.left, U) // X.left.basicOpen g ≤ V.1},
        restrictSections X g.2 t = Q g.1 (restrictSections X g.2 s) := by
    intro V s
    refine X.left.sheaf.existsUnique_gluing'
      (fun g : {g : Γ(X.left, U) // X.left.basicOpen g ≤ V.1} => X.left.basicOpen g.1) V.1
      (fun g => homOfLE g.2) (fun x hx => ?_) _ fun g g' => ?_
    · obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (V.2 hx)
      exact Opens.mem_iSup.2 ⟨⟨g, hgV⟩, hxg⟩
    · change restrictSections X (inf_le_left : X.left.basicOpen g.1 ⊓ X.left.basicOpen g'.1 ≤ _) _ =
        restrictSections X (inf_le_right : X.left.basicOpen g.1 ⊓ X.left.basicOpen g'.1 ≤ _) _
      have e := (X.left.basicOpen_mul g.1 g'.1).le
      have e' := (X.left.basicOpen_mul g.1 g'.1).ge
      rw [← restrictSections_restrictSections X (e.trans inf_le_left) e',
        ← restrictSections_restrictSections X (e.trans inf_le_right) e', hQ, hQ]
      simp
  choose F hF hFuniq using hglue
  let P : SectionwiseEnd X U := fun V =>
    { toFun := F V
      map_add' := fun s t => (hFuniq V (s + t) _ fun g => by simp [hF V s g, hF V t g]).symm
      map_smul' := fun a s => (hFuniq V (a • s) _ fun g => by simp [hF V s g]).symm }
  have hP : ∀ (V W : {V : X.left.Opens // V ≤ U}) (h : W.1 ≤ V.1) (s : Γ(X.left, V.1)),
      restrictSections X h (P V s) = P W (restrictSections X h s) := fun V W h s =>
    hFuniq W _ _ fun g => by
      rw [restrictSections_restrictSections, restrictSections_restrictSections]
      exact hF V s ⟨g.1, g.2.trans h⟩
  have hbound := isDifferentialOperatorLE_of_basis X (n := p.totalDegree) hP
    (fun T => ∃ g : Γ(X.left, U), T = X.left.basicOpen g)
    (fun V hV x hx => by
      obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hV hx)
      exact ⟨_, hgV, hxg, g, rfl⟩)
    (by
      rintro ⟨T, hT⟩ ⟨g, rfl⟩
      convert hQord g
      refine LinearMap.ext fun s => ?_
      simpa [P] using hF ⟨_, hT⟩ s ⟨g, le_rfl⟩)
  refine ⟨⟨P, hP, fun x _ => ⟨⊤, trivial, _, fun V _ => hbound V⟩⟩, ?_⟩
  ext s
  exact (hFuniq ⟨U, le_rfl⟩ s _ fun g => (hQU g.1 s).symm).symm

/-- On an affine open with coordinates, `D_X(U)` is the algebra of differential operators of
`Γ(U)`. -/
theorem evalOperators_bijective {U : X.left.Opens} (hU : IsAffineOpen U) {ι : Type*} [Finite ι]
    (c : CoordinateSystem k Γ(X.left, U) ι) : Function.Bijective (evalOperators X hU.isCompact) := by
  refine ⟨evalOperators_injective X hU, fun Q => ?_⟩
  obtain ⟨p, hp⟩ := c.mem_differentialOperators_iff.1 Q.2
  obtain ⟨P, hP⟩ := exists_evalOperators_eq_operator X hU c p
  exact ⟨P, Subtype.ext (hP.trans hp)⟩

omit [CharZero k] in
/-- A smooth scheme has an affine open with coordinates around each of its points. -/
theorem exists_isAffineOpen_coordinateSystem [Smooth X.hom] (x : X.left) :
    ∃ U : X.left.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∃ n : ℕ, Nonempty (CoordinateSystem k Γ(X.left, U) (Fin n)) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens (U := ⊤) (x := x) trivial
  have hsm : (algebraMap k Γ(X.left, U)).Smooth :=
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
      (X.hom.smooth_appLE (isAffineOpen_top _) hU _)
  have : Algebra.Smooth k Γ(X.left, U) := RingHom.smooth_algebraMap.1 hsm
  obtain ⟨f, hf, hc⟩ := exists_coordinateSystem_away (k := k) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  let := restrictionAlgebra X (X.left.basicOpen_le f)
  have := isScalarTower_restriction X (X.left.basicOpen_le f)
  have : IsLocalization.Away f Γ(X.left, X.left.basicOpen f) := hU.isLocalization_basicOpen f
  refine ⟨X.left.basicOpen f, ?_, hU.basicOpen f, hc _⟩
  have hpre : hU.primeIdealOf ⟨x, hxU⟩ ∈ hU.fromSpec ⁻¹ᵁ X.left.basicOpen f := by
    rw [hU.fromSpec_preimage_basicOpen f]
    exact hf
  have hmem : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) ∈ X.left.basicOpen f := hpre
  rwa [hU.fromSpec_primeIdealOf] at hmem

end Field

end DerivedGeometry
