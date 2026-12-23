/-
Tests for equivariant coherent sheaves on torus-stable affine covers.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Basic
import Canon.AlgebraicGeometry.EquivariantSheaf.CoherentDerived
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Point
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent
import Canon.Lemmas.Checks.EquivariantSheaf.LineModules
import Canon.Lemmas.Checks.EquivariantSheaf.TwistedFunctions
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.TrivialAction
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.TwistAutomorphism
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoherentPushforward
import Canon.Lemmas.StatementNotions.EquivariantSheaf.LineBundleCoherent
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Tests for equivariant coherent sheaves

On the covers of varieties coherent modules are the quasi-coherent ones with finitely generated
sections.  The line bundles on the projective line are examples, the functions on its open orbit are
not coherent.

Coherent sheaves on a smooth variety form an abelian category.  Its bounded derived category is
equivalent to the category tested here: every complex of modules with bounded coherent cohomology
comes from one of coherent sheaves.  In that of the projective line there are maps from `O(k)` to
`O(l)` only for `k ≤ l`.

A point covered by two equal opens shows that the extension by zero from the smaller open and the
sheaf that lives on the larger open alone are not coherent, and that coherence and boundedness of
cohomology are both asked in the derived category.  In the affine space with infinitely many
coordinates the functions on the origin are finitely generated and not coherent.

The twist by `m` raises weights by `m`: it is the twist `{-m}` of authors who lower them.  It is an
automorphism of the derived category as a triangulated category.  On the affine line the coordinate,
of weight one, is a map from the functions to their twist by `-1`, and in the Grothendieck group of
a point the twist by `m` is the multiplication by `q ^ m`.
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.EquivariantBasicSanity

open CategoryTheory Limits LaurentPolynomial LaurentCoaction Opposite ZeroObject

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-! ### Coherent modules -/

/-- On the cover of a variety coherent modules are the quasi-coherent ones, whose sections on a
smaller open are those on the larger one extended to more functions, with finitely generated
sections. -/
theorem isCoherent_iff [IsLocalizing X] (M : X.Modules) :
    IsCoherent M ↔ StatementNotions.EquivariantSheaf.isQuasicoherent X M ∧
      ∀ U, Module.Finite (X.ring U) (Tot M U) :=
  StatementNotions.EquivariantSheaf.isCoherent_iff

/-- On a point coherent means of finite total dimension. -/
theorem isCoherent_point_iff_finite (M : point.Modules) :
    IsCoherent M ↔ (∀ j, Module.Finite ℂ (M.obj.obj ⟨PUnit.unit, j⟩)) ∧
      ∃ t : Finset ℤ, ∀ j ∉ t, Module.finrank ℂ (M.obj.obj ⟨PUnit.unit, j⟩) = 0 :=
  isCoherent_point_iff M

/-- The line bundles on the projective line are coherent. -/
theorem isCoherent_lineBundle (k : ℤ) :
    IsCoherent (ProjectiveLine.lineBundle k) :=
  FurtherTheory.EquivariantSheaf.isCoherent_lineBundle k

/-- The functions on the open orbit of the projective line are not. -/
theorem not_isCoherent_orbitSheaf : ¬ IsCoherent FurtherTheory.EquivariantSheaf.orbitSheaf :=
  FurtherTheory.EquivariantSheaf.not_isCoherent_orbitSheaf

/-- The free module with one generator at an open and a weight. -/
def freeModule (A₀ : X.Site) : X.Modules where
  obj := (linearCoyoneda ℂ X.Site).obj (op A₀)
  property A _ r f g := ModuleCat.hom_ext (LinearMap.ext fun (h : A₀ ⟶ A) =>
    (Preadditive.comp_add _ _ _ h (r • f) g).trans
      (congrArg (· + h ≫ g) (Linear.comp_smul _ _ _ h r f)))

/-- A free module on an open that contains all the others is coherent. -/
theorem isCoherent_freeModule (U₀ : P) (hU : ∀ V, U₀ ≤ V) (w₀ : ℤ) :
    IsCoherent (freeModule (⟨U₀, w₀⟩ : X.Site)) := fun U => by
  refine ⟨1, 0, fun _ => w₀, Fin.elim0,
    fun _ => (⟨(1 : X.ring U), by rw [show w₀ - w₀ = (0 : ℤ) by ring]; exact one_mem_piece U,
      fun h => absurd (hU U) h⟩ : (⟨U₀, w₀⟩ : X.Site) ⟶ ⟨U, w₀⟩),
    fun _ j => j.elim0, fun A hA => ?_⟩
  have key : ∀ f : (⟨U, w₀⟩ : X.Site) ⟶ A,
      ((⟨(1 : X.ring U), by rw [show w₀ - w₀ = (0 : ℤ) by ring]; exact one_mem_piece U,
        fun h => absurd (hU U) h⟩ : (⟨U₀, w₀⟩ : X.Site) ⟶ ⟨U, w₀⟩) ≫ f).1 = f.1 := fun f => by
    rw [Site.comp_coe, Site.compVal_eq (fun h => absurd (hU U) h) _ hA, map_one, one_mul]
  refine ⟨fun y => ⟨fun _ => ⟨y.1, y.2.1, fun h => absurd hA h⟩, ?_⟩, fun f => ?_⟩
  · rw [Fin.sum_univ_one]
    exact Subtype.ext (key _)
  · rw [Fin.sum_univ_one]
    constructor
    · intro h
      refine ⟨fun j => j.elim0, fun i => ?_⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty, Subsingleton.elim i 0]
      exact Subtype.ext ((key (f 0)).symm.trans (congrArg Subtype.val h))
    · rintro ⟨g, hg⟩
      rw [show f 0 = 0 by rw [hg 0, Finset.univ_eq_empty, Finset.sum_empty]]
      exact Limits.comp_zero (C := X.Site) (X := ⟨U₀, w₀⟩) (Y := ⟨U, w₀⟩) (Z := A)

/-- The structure sheaf of a point is coherent. -/
theorem isCoherent_point_unit :
    IsCoherent (freeModule (⟨PUnit.unit, 0⟩ : point.Site)) :=
  isCoherent_freeModule _ (fun _ => le_rfl) 0

/-! ### A point covered by two equal opens -/

/-- A point covered by itself twice, the second copy later in the order. -/
def twoCopies : GradedRingDiagram Bool where
  ring _ := ℂ
  res _ := AlgHom.id ℂ ℂ
  res_self _ _ := rfl
  res_trans _ _ _ := rfl
  coaction _ := Algebra.ofId ℂ ℂ[T;T⁻¹]
  isCoaction _ := point.isCoaction PUnit.unit
  res_equivariant _ f :=
    point.res_equivariant (U := PUnit.unit) (V := PUnit.unit) le_rfl f

/-- One is a morphism from weight `0` to weight `0` wherever there is a restriction. -/
def unitHom {U V : Bool} (h : U ≤ V) : (⟨U, 0⟩ : twoCopies.Site) ⟶ ⟨V, 0⟩ :=
  ⟨(1 : ℂ), by rw [show (0 : ℤ) - 0 = 0 by ring]; exact one_mem_piece (X := twoCopies) V,
    fun hn => absurd h hn⟩

/-- The extension by zero from the second copy is not coherent. -/
theorem not_isCoherent_extensionByZero :
    ¬ IsCoherent (freeModule (⟨true, 0⟩ : twoCopies.Site)) := fun h => by
  obtain ⟨a, b, w, v, x, c, hh⟩ := h false
  obtain ⟨f, hf⟩ := (hh ⟨true, 0⟩ (by decide)).1 (𝟙 _)
  have h0 : ∀ i, x i = 0 := fun i => Subtype.ext ((x i).2.2 (by simp))
  simp only [h0, map_zero, Finset.sum_const_zero] at hf
  exact one_ne_zero (α := ℂ) (congrArg Subtype.val hf).symm

/-- The scalar of a morphism. -/
def scalar {A B : twoCopies.Site} (f : A ⟶ B) : ℂ := f.1

/-- The scalar of a morphism has its weight. -/
theorem scalar_mem {A B : twoCopies.Site} (f : A ⟶ B) :
    scalar f ∈ twoCopies.piece B.pos (B.wt - A.wt) :=
  f.2.1

/-- Nothing leads back from the second copy. -/
theorem scalar_eq_zero {A B : twoCopies.Site} (h : ¬A.pos ≤ B.pos) (f : A ⟶ B) : scalar f = 0 :=
  f.2.2 h

/-- Scalars multiply. -/
theorem scalar_comp {A B D : twoCopies.Site} (f : A ⟶ B) (g : B ⟶ D) :
    scalar (f ≫ g) = scalar f * scalar g := by
  by_cases h : B.pos ≤ D.pos
  · exact (Site.compVal_eq f.2.2 g.1 h : _)
  · rw [scalar_eq_zero h g, mul_zero]
    exact Site.compVal_of_not_le _ g h

/-- Scalars of sums of composites. -/
theorem scalar_sum_comp {A D : twoCopies.Site} {ι : Type} [Fintype ι] {B : ι → twoCopies.Site}
    (c : ∀ j, A ⟶ B j) (g : ∀ j, B j ⟶ D) :
    scalar (∑ j, c j ≫ g j) = ∑ j, scalar (c j) * scalar (g j) :=
  (map_sum ({ toFun := scalar, map_zero' := rfl, map_add' := fun _ _ => rfl } : (A ⟶ D) →+ ℂ)
    _ _).trans (Finset.sum_congr rfl fun _ _ => scalar_comp _ _)

/-- The scalars allowed on the first copy in weight zero, and none on the second. -/
def firstCopySections (A : twoCopies.Site) : Submodule ℂ ℂ where
  carrier := {r : ℂ | r ∈ twoCopies.piece A.pos A.wt ∧ (A.pos = true → r = 0)}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun e => by rw [h.2 e, h'.2 e, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
  smul_mem' s _ h := ⟨Submodule.smul_mem _ s h.1, fun e => by rw [h.2 e, smul_zero]⟩

/-- Multiplication by a morphism, cut off on the second copy. -/
def firstCopyMap {A B : twoCopies.Site} (f : A ⟶ B) :
    firstCopySections A →ₗ[ℂ] firstCopySections B where
  toFun r := ⟨if B.pos = false then r.1 * scalar f else 0, by
    split_ifs with hB
    · refine ⟨?_, fun e => by rw [hB] at e; exact absurd e (by decide)⟩
      rw [show B.wt = A.wt + (B.wt - A.wt) by ring]
      exact mul_mem_piece (X := twoCopies) (U := B.pos) r.2.1 (scalar_mem f)
    · exact zero_mem _⟩
  map_add' r s := Subtype.ext (by split_ifs <;> simp [*, add_mul])
  map_smul' c r := Subtype.ext (by split_ifs <;> simp [*, mul_assoc])

/-- The functions on the first copy, extended by zero to the second. -/
def firstCopyOnly : twoCopies.Modules where
  obj :=
    { obj := fun A => ModuleCat.of ℂ (firstCopySections A)
      map := fun f => ModuleCat.ofHom (firstCopyMap f)
      map_id := fun A => ModuleCat.hom_ext (LinearMap.ext fun r => Subtype.ext (by
        show (if A.pos = false then r.1 * scalar (𝟙 A) else 0) = r.1
        split_ifs with hA
        · exact mul_one r.1
        · exact (r.2.2 (by simpa using hA)).symm))
      map_comp := fun {A B D} f g => ModuleCat.hom_ext (LinearMap.ext fun r => Subtype.ext (by
        show (if D.pos = false then r.1 * scalar (f ≫ g) else 0) =
          if D.pos = false then (if B.pos = false then r.1 * scalar f else 0) * scalar g else 0
        split_ifs with hD hB
        · rw [scalar_comp, mul_assoc]
        · rw [scalar_comp, scalar_eq_zero (f := g) (by simp [hD, hB]), mul_zero, mul_zero,
            mul_zero]
        · rfl)) }
  property A B c f g := ModuleCat.hom_ext (LinearMap.ext fun r => Subtype.ext (by
    show (if B.pos = false then r.1 * (c * scalar f + scalar g) else 0) =
      c * (if B.pos = false then r.1 * scalar f else 0) +
        if B.pos = false then r.1 * scalar g else 0
    split_ifs <;> ring))

/-- A sheaf that lives on the larger open alone is not coherent: it is generated there, and the
relations found there do not generate the relations on the smaller open. -/
theorem not_isCoherent_firstCopyOnly : ¬ IsCoherent firstCopyOnly := fun h => by
  obtain ⟨a, b, w, v, x, c, hh⟩ := h false
  have hsum : ∀ (A : twoCopies.Site) (f : ∀ i, (⟨false, w i⟩ : twoCopies.Site) ⟶ A),
      A.pos = false → ((∑ i, firstCopyOnly.obj.map (f i) (x i) : firstCopyOnly.obj.obj A) :
        firstCopySections A).1 = ∑ i, (x i : firstCopySections _).1 * scalar (f i) :=
    fun A f hA => (map_sum (firstCopySections A).subtype _ _).trans
      (Finset.sum_congr rfl fun i _ => if_pos hA)
  obtain ⟨f₀, hf₀⟩ := (hh ⟨false, 0⟩ le_rfl).1
    (⟨(1 : ℂ), one_mem_piece (X := twoCopies) false, fun e => absurd e (by decide)⟩ :
      firstCopySections ⟨false, 0⟩)
  have hone : ∑ i, (x i : firstCopySections _).1 * scalar (f₀ i) = 1 :=
    (hsum _ f₀ rfl).symm.trans (congrArg Subtype.val hf₀)
  have hrel : ∀ j, ∑ i, (x i : firstCopySections _).1 * scalar (c i j) = 0 := fun j => by
    refine (hsum _ (fun i => c i j) rfl).symm.trans (congrArg Subtype.val
      (((hh ⟨false, v j⟩ le_rfl).2 fun i => c i j).2
        ⟨fun k => if hk : k = j then eqToHom (by rw [hk]) else 0, fun i => ?_⟩))
    rw [Finset.sum_eq_single j] <;> simp +contextual
  obtain ⟨g, hg⟩ := ((hh ⟨true, 0⟩ (by decide)).2
    fun i => f₀ i ≫ unitHom (U := false) (V := true) (by decide)).1
    (Subtype.ext ((Subtype.prop (_ : firstCopySections ⟨true, 0⟩)).2 rfl))
  have hval : ∀ i, scalar (f₀ i) = ∑ j, scalar (c i j) * scalar (g j) := fun i => by
    rw [← scalar_sum_comp, ← hg i, scalar_comp]
    exact (mul_one _).symm
  refine one_ne_zero (α := ℂ) (hone.symm.trans ?_)
  simp only [hval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, hrel j, zero_mul]

/-! ### Infinitely many coordinates -/

section InfinitelyMany

open FurtherTheory.EquivariantSheaf

/-- The affine space with infinitely many coordinates, all of weight zero. -/
def infiniteSpace : GradedRingDiagram PUnit where
  ring _ := MvPolynomial ℕ ℂ
  res _ := AlgHom.id ℂ _
  res_self _ _ := rfl
  res_trans _ _ _ := rfl
  coaction _ := trivialCoaction _
  isCoaction _ := isCoaction_trivialCoaction
  res_equivariant _ := trivialCoaction_equivariant _

/-- The value of functions at the origin. -/
def atOrigin : infiniteSpace.Site ⥤ point.Site where
  obj A := ⟨A.pos, A.wt⟩
  map {A B} f := ⟨MvPolynomial.aeval (0 : ℕ → ℂ) (show MvPolynomial ℕ ℂ from f.1),
    map_mem_piece _ (trivialCoaction_equivariant (MvPolynomial.aeval (0 : ℕ → ℂ))) f.2.1,
    fun h => absurd le_rfl h⟩
  map_id A := Subtype.ext (map_one _)
  map_comp {A B D} f g := Subtype.ext <| by
    refine (congrArg _ (Site.compVal_eq f.2.2 g.1 le_rfl)).trans ((map_mul _ _ _).trans ?_)
    exact (Site.compVal_eq (X := point) (A := ⟨A.pos, A.wt⟩) (B := ⟨B.pos, B.wt⟩)
      (D := ⟨D.pos, D.wt⟩) (fun h => absurd le_rfl h) _ le_rfl).symm

instance : atOrigin.Additive where
  map_add := Subtype.ext (map_add _ _ _)

instance : atOrigin.Linear ℂ where
  map_smul _ _ := Subtype.ext (map_smul _ _ _)

/-- The functions on the origin. -/
def originSheaf : infiniteSpace.Modules :=
  (Linear.RightModule.restrict atOrigin).obj (freeModule (⟨PUnit.unit, 0⟩ : point.Site))

/-- The coordinate `n`. -/
def coordinate (n : ℕ) : (⟨PUnit.unit, 0⟩ : infiniteSpace.Site) ⟶ ⟨PUnit.unit, 0⟩ :=
  ⟨(MvPolynomial.X n : MvPolynomial ℕ ℂ), by
    rw [show (0 : ℤ) - 0 = 0 by ring]
    exact trivialCoaction_apply _, fun h => absurd le_rfl h⟩

/-- The polynomial of a morphism. -/
def polynomial {A B : infiniteSpace.Site} (f : A ⟶ B) : MvPolynomial ℕ ℂ := f.1

/-- Polynomials multiply. -/
theorem polynomial_comp {A B D : infiniteSpace.Site} (f : A ⟶ B) (g : B ⟶ D) :
    polynomial (f ≫ g) = polynomial f * polynomial g :=
  Site.compVal_eq f.2.2 g.1 le_rfl

/-- **Finitely many relations are asked.**  The functions on the origin of the affine space with
infinitely many coordinates have one generator, but all the coordinates are needed for the
relations. -/
theorem not_isCoherent_originSheaf : ¬ IsCoherent originSheaf := fun h => by
  obtain ⟨a, b, w, v, x, c, hh⟩ := h PUnit.unit
  let x₀ (i : Fin a) : ℂ := (show (⟨PUnit.unit, 0⟩ : point.Site) ⟶ ⟨PUnit.unit, w i⟩ from x i).1
  let e : MvPolynomial ℕ ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval 0
  have hsum (A : infiniteSpace.Site) (f : ∀ i, (⟨PUnit.unit, w i⟩ : infiniteSpace.Site) ⟶ A) :
      (show (⟨PUnit.unit, 0⟩ : point.Site) ⟶ ⟨PUnit.unit, A.wt⟩ from
        ∑ i, originSheaf.obj.map (f i) (x i)).1 = ∑ i, x₀ i * e (polynomial (f i)) :=
    (map_sum (Site.homSubmodule (⟨PUnit.unit, 0⟩ : point.Site) ⟨PUnit.unit, A.wt⟩).subtype
      _ _).trans (Finset.sum_congr rfl fun _ _ =>
        Site.compVal_eq (fun h => absurd le_rfl h) _ le_rfl)
  obtain ⟨f, hf⟩ := (hh ⟨PUnit.unit, 0⟩ le_rfl).1 (𝟙 (⟨PUnit.unit, 0⟩ : point.Site))
  have hone : ∑ i, x₀ i * e (polynomial (f i)) = 1 :=
    (hsum _ f).symm.trans (congrArg Subtype.val hf)
  have hrel (j : Fin b) : ∑ i, x₀ i * e (polynomial (c i j)) = 0 := by
    refine (hsum _ fun i => c i j).symm.trans (congrArg Subtype.val
      (((hh ⟨PUnit.unit, v j⟩ le_rfl).2 fun i => c i j).2
        ⟨fun k => if hk : k = j then eqToHom (by rw [hk]) else 0, fun i => ?_⟩))
    rw [Finset.sum_eq_single j] <;> simp +contextual
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (polynomial (c i j)).vars)
  obtain ⟨g, hg⟩ := ((hh ⟨PUnit.unit, 0⟩ le_rfl).2 fun i => f i ≫ coordinate n).1
    (Subtype.ext ((hsum _ _).trans (Finset.sum_eq_zero fun i _ => by
      rw [polynomial_comp, map_mul, show e (polynomial (coordinate n)) = 0 from
        MvPolynomial.aeval_X _ _, mul_zero, mul_zero]
      rfl)))
  have hval (i : Fin a) : e (polynomial (f i)) =
      ∑ j, e (polynomial (c i j)) * e (MvPolynomial.pderiv n (polynomial (g j))) := by
    have hX : e (MvPolynomial.pderiv n (polynomial (f i ≫ coordinate n))) =
        e (polynomial (f i)) := by
      rw [polynomial_comp, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        show polynomial (coordinate n) = MvPolynomial.X n from rfl, MvPolynomial.pderiv_X_self]
      simp [e]
    rw [← hX, hg i]
    refine (map_sum ((e.toLinearMap ∘ₗ (MvPolynomial.pderiv n).toLinearMap) ∘ₗ
      (Site.homSubmodule (⟨PUnit.unit, w i⟩ : infiniteSpace.Site) ⟨PUnit.unit, 0⟩).subtype)
      _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    have hc : MvPolynomial.pderiv n (polynomial (c i j)) = 0 :=
      MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => hn (by simpa using ⟨i, j, h⟩)
    show e (MvPolynomial.pderiv n (polynomial (c i j ≫ g j))) = _
    rw [polynomial_comp, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul, map_mul]
  refine one_ne_zero (α := ℂ) (hone.symm.trans ?_)
  simp only [hval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, hrel j, zero_mul]

end InfinitelyMany

/-! ### The derived category -/

/-- On a smooth variety the objects with bounded coherent cohomology are those that come from
complexes of coherent sheaves with bounded cohomology. -/
theorem isBoundedCoherent_iff [FurtherTheory.EquivariantSheaf.IsSmoothVariety X]
    (K : DerivedCategory X.Modules) : isBoundedCoherent X K ↔
      ∃ A : FurtherTheory.EquivariantSheaf.BoundedDerived X,
        Nonempty ((FurtherTheory.EquivariantSheaf.toModules X).obj A ≅ K) :=
  (congrFun (FurtherTheory.EquivariantSheaf.essImage_toModules X) K).symm.to_iff

/-- **On a smooth variety** the inclusion of the coherent sheaves among all modules is an
equivalence from the bounded derived category of the former to the category tested here. -/
theorem exists_equivalence_boundedDerived [FurtherTheory.EquivariantSheaf.IsSmoothVariety X] :
    ∃ e : FurtherTheory.EquivariantSheaf.BoundedDerived X ≌ BoundedCoherentDerived X,
      Nonempty (e.functor ⋙ ObjectProperty.ι _ ≅
        FurtherTheory.EquivariantSheaf.toModules X) := by
  let F := (isBoundedCoherent X).lift (FurtherTheory.EquivariantSheaf.toModules X)
    FurtherTheory.EquivariantSheaf.isBoundedCoherent_toModules
  have : F.EssSurj := ⟨fun K => by
    obtain ⟨A, ⟨i⟩⟩ := (isBoundedCoherent_iff K.obj).1 K.property
    exact ⟨A, ⟨ObjectProperty.isoMk _ i⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence, ⟨Iso.refl _⟩⟩

/-- A coherent sheaf in one degree lies in the bounded derived category. -/
theorem isBoundedCoherent_single_unit (n : ℤ) :
    isBoundedCoherent point ((DerivedCategory.singleFunctor point.Modules n).obj
      (freeModule (⟨PUnit.unit, 0⟩ : point.Site))) :=
  isBoundedCoherent_singleFunctor isCoherent_point_unit n

/-- A sheaf that is not coherent does not. -/
theorem not_isBoundedCoherent_single {M : X.Modules} (hM : ¬ IsCoherent M) (n : ℤ) :
    ¬ isBoundedCoherent X ((DerivedCategory.singleFunctor X.Modules n).obj M) := fun h =>
  hM ((h.2 n).of_iso ((DerivedCategory.nonempty_homology_singleFunctor_iso M n n).some ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ n M))

/-- The complex with one module in every degree and zero differential. -/
def constantComplex (M : X.Modules) : CochainComplex X.Modules ℤ where
  X _ := M
  d _ _ := 0

/-- A complex with cohomology in every degree is not bounded. -/
theorem not_isBoundedCoherent_constantComplex :
    ¬ isBoundedCoherent point (DerivedCategory.Q.obj
      (constantComplex (freeModule (⟨PUnit.unit, 0⟩ : point.Site)))) := by
  rintro ⟨⟨a, b, hab⟩, -⟩
  have hz : IsZero (freeModule (⟨PUnit.unit, 0⟩ : point.Site)) :=
    (hab (b + 1) (Or.inr (by omega))).of_iso
      ((DerivedCategory.homologyFunctorFactors point.Modules (b + 1)).app _ ≪≫
        (ShortComplex.HomologyData.ofZeros
          ((constantComplex (freeModule (⟨PUnit.unit, 0⟩ : point.Site))).sc (b + 1))
          rfl rfl).left.homologyIso).symm
  have h0 := congrArg (fun φ => (φ.hom.app (⟨PUnit.unit, 0⟩ : point.Site)) (𝟙 _))
    (hz.eq_of_src (𝟙 _) 0)
  exact one_ne_zero (α := ℂ) (congrArg Subtype.val h0)

/-- The complex with one module in every degree up to zero and zero differential. -/
def downwardComplex (M : X.Modules) : CochainComplex X.Modules ℤ where
  X i := if i ≤ 0 then M else 0
  d _ _ := 0

/-- Boundedness is asked on both sides: cohomology in every degree up to zero is not bounded. -/
theorem not_isBoundedCoherent_downwardComplex :
    ¬ isBoundedCoherent point (DerivedCategory.Q.obj
      (downwardComplex (freeModule (⟨PUnit.unit, 0⟩ : point.Site)))) := by
  rintro ⟨⟨a, b, hab⟩, -⟩
  have hz : IsZero ((downwardComplex (freeModule (⟨PUnit.unit, 0⟩ : point.Site))).X (min a 0 - 1)) :=
    (hab (min a 0 - 1) (Or.inl (by omega))).of_iso
      ((DerivedCategory.homologyFunctorFactors point.Modules (min a 0 - 1)).app _ ≪≫
        (ShortComplex.HomologyData.ofZeros
          ((downwardComplex (freeModule (⟨PUnit.unit, 0⟩ : point.Site))).sc (min a 0 - 1))
          rfl rfl).left.homologyIso).symm
  have hz' : IsZero (freeModule (⟨PUnit.unit, 0⟩ : point.Site)) := hz.of_iso (eqToIso (by
    show _ = if min a 0 - 1 ≤ 0 then _ else _
    rw [if_pos (by omega)]))
  have h0 := congrArg (fun φ => (φ.hom.app (⟨PUnit.unit, 0⟩ : point.Site)) (𝟙 _))
    (hz'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero (α := ℂ) (congrArg Subtype.val h0)

/-- On a point the objects of the bounded derived category have finite-dimensional cohomology. -/
theorem finite_homology_point (A : BoundedCoherentDerived point) (i j : ℤ) : Module.Finite ℂ
    (((DerivedCategory.homologyFunctor point.Modules i).obj A.obj).obj.obj ⟨PUnit.unit, j⟩) :=
  ((isCoherent_point_iff_finite _).1 (A.property.2 i)).1 j

/-- It lives in finitely many degrees and weights. -/
theorem exists_finset_point (A : BoundedCoherentDerived point) : ∃ s : Finset (ℤ × ℤ),
    ∀ i j, (i, j) ∉ s → Subsingleton (((DerivedCategory.homologyFunctor point.Modules i).obj
      A.toDerivedCategory).obj.obj ⟨PUnit.unit, j⟩) := by
  obtain ⟨hfin, s, t, hs, ht⟩ := finite_of_isBoundedCoherent_point A.property
  refine ⟨s ×ˢ t, fun i j hij => ?_⟩
  change Subsingleton (pointWeightPiece A.obj i j)
  by_cases hj : j ∈ t
  · exact ModuleCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).2
      (congrArg (fun φ => φ.hom.app (⟨PUnit.unit, j⟩ : point.Site))
        ((hs i fun hi => hij (Finset.mk_mem_product hi hj)).eq_of_src (𝟙 _) 0)))
  · have := hfin i j
    exact Module.finrank_zero_iff.1 (ht i j hj)

/-- Every finite table of dimensions is that of an object of the bounded derived category. -/
theorem exists_object (d : ℤ × ℤ →₀ ℕ) : ∃ A : BoundedCoherentDerived point,
    ∀ i j, Module.finrank ℂ (pointWeightPiece A.obj i j) = d (i, j) :=
  exists_object_point d

/-! ### The projective line -/

section ProjectiveLine

open ProjectiveLine (projectiveLine lineBundle lineSections HasSection lineMap evalOne)

/-- The maps that include the sections of `O(k)` in those of `O(l)`. -/
def lineInclusion {k l : ℤ} (h : k ≤ l) : lineBundle k ⟶ lineBundle l :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom (Submodule.inclusion (fun r (hr : ¬HasSection k A → r = 0) =>
        fun (hA : ¬HasSection l A) => hr fun h' => hA ⟨h'.1, fun h0 => (h'.2 h0).trans h⟩))
      naturality := fun _ _ _ => rfl }

/-- The open orbit and a weight. -/
def orbitAt (j : ℤ) : (projectiveLine.prod point).Site :=
  ⟨(⟨Finset.univ, Finset.univ_nonempty⟩, PUnit.unit), j⟩

/-- On the open orbit every line bundle has sections in every weight. -/
theorem hasSection_orbitAt (k j : ℤ) : HasSection k (orbitAt j) :=
  ⟨fun h => absurd (Finset.mem_univ _) h, fun h => absurd (Finset.mem_univ _) h⟩

/-- Sections of `O(k)` on the open orbit are multiples of the section of weight `k` near the fixed
point where no weight is higher. -/
theorem exists_lineMap_eq {k j : ℤ} (y : lineSections k (orbitAt j)) :
    ∃ (A : (projectiveLine.prod point).Site) (f : A ⟶ orbitAt j) (x : lineSections k A),
      lineMap k f x = y ∧ ∀ l < k, ¬HasSection l A := by
  obtain ⟨f, hf, hf'⟩ := FurtherTheory.EquivariantSheaf.exists_evalOne_eq_one
    (U := (orbitAt j).pos) (d := j - k)
    ⟨fun h => absurd (Finset.mem_univ _) h, fun h => absurd (Finset.mem_univ _) h⟩
  let A : (projectiveLine.prod point).Site := ⟨(⟨{1}, Finset.singleton_nonempty 1⟩, PUnit.unit), k⟩
  refine ⟨A, Site.homMk (U := A.pos) (w := k) ⟨Finset.subset_univ _, le_rfl⟩ hf,
    ⟨y.1, fun h => absurd ⟨fun h1 => absurd (Finset.mem_singleton_self _) h1, fun _ => le_rfl⟩ h⟩,
    Subtype.ext ?_, fun l hl h => ?_⟩
  · show y.1 * evalOne _ f = y.1
    rw [hf', mul_one]
  · exact absurd (h.2 (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide)) (not_le.2 hl)

/-- Sections are determined on the open orbit. -/
theorem exists_injective_lineMap (l : ℤ) (A : (projectiveLine.prod point).Site) :
    ∃ f : A ⟶ orbitAt A.wt, Function.Injective (lineMap l f) := by
  refine ⟨Site.homMk (U := A.pos) (w := A.wt) ⟨Finset.subset_univ _, le_rfl⟩
    (a := (1 : (projectiveLine.prod point).ring (orbitAt A.wt).pos))
    (by rw [show (orbitAt A.wt).wt - A.wt = 0 from sub_self _]; exact one_mem_piece _),
    fun x y h => Subtype.ext ?_⟩
  have h1 : x.1 * evalOne (orbitAt A.wt).pos 1 = y.1 * evalOne (orbitAt A.wt).pos 1 :=
    congrArg Subtype.val h
  rwa [map_one, mul_one, mul_one] at h1

/-- On the projective line there are maps from `O(k)` to `O(l)` only for `k ≤ l`. -/
theorem nontrivial_hom_lineBundle_iff (k l : ℤ) :
    Nontrivial (lineBundle k ⟶ lineBundle l) ↔ k ≤ l := by
  constructor
  · intro h
    by_contra hkl
    obtain ⟨φ, hφ⟩ := exists_ne (0 : lineBundle k ⟶ lineBundle l)
    refine hφ (ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A => ModuleCat.hom_ext <|
      LinearMap.ext fun (x : lineSections k A) => ?_)
    obtain ⟨f, hf⟩ := exists_injective_lineMap l A
    refine hf (Eq.trans ?_ (map_zero (lineMap l f)).symm)
    obtain ⟨B, g, y, hy, hB⟩ := exists_lineMap_eq (lineMap k f x)
    have h1 := congrArg (fun ψ => ψ.hom x) (φ.hom.naturality f)
    have h2 := congrArg (fun ψ => ψ.hom y) (φ.hom.naturality g)
    have h3 : φ.hom.app B y = (0 : lineSections l B) :=
      Subtype.ext ((φ.hom.app B y : lineSections l B).2 (hB l (not_le.1 hkl)))
    refine h1.symm.trans ((congrArg (φ.hom.app (orbitAt A.wt)) hy.symm).trans (h2.trans ?_))
    exact (congrArg (lineMap l g) h3).trans (map_zero _)
  · intro h
    refine nontrivial_of_ne (lineInclusion h) 0 fun h0 => ?_
    have h1 := congrArg (fun φ => φ.hom.app (orbitAt 0)
      (⟨1, fun h => absurd (hasSection_orbitAt k 0) h⟩ : lineSections k (orbitAt 0))) h0
    exact one_ne_zero (α := ℂ) (congrArg Subtype.val h1)

/-- The line bundle `O(k)` in degree zero, as an object of the bounded derived category of the
projective line. -/
def lineObject (k : ℤ) : BoundedCoherentDerived (projectiveLine.prod point) :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj (lineBundle k),
    isBoundedCoherent_singleFunctor (isCoherent_lineBundle k) 0⟩

/-- **Maps of line bundles in the bounded derived category** of the projective line. -/
theorem nontrivial_hom_lineObject_iff (k l : ℤ) :
    Nontrivial (lineObject k ⟶ lineObject l) ↔ k ≤ l :=
  (Equiv.nontrivial_congr ((isBoundedCoherent (projectiveLine.prod point)).fullyFaithfulι.homEquiv
    (X := lineObject k) (Y := lineObject l))).trans
    ((Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor
      (projectiveLine.prod point).Modules 0)).homEquiv.symm.nontrivial_congr.trans
        (nontrivial_hom_lineBundle_iff k l))

end ProjectiveLine

/-! ### The twist -/

/-- On a point the twist by `m` moves the weight `0` to the weight `m`. -/
theorem nontrivial_twist_iff (m : ℤ) (A : point.Site) :
    Nontrivial (((point.twist m).obj (freeModule (⟨PUnit.unit, 0⟩ : point.Site))).obj.obj A) ↔
      A.wt = m := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y : (⟨PUnit.unit, 0⟩ : point.Site) ⟶ ((Site.shiftWeight m).obj A), y ≠ 0 :=
      @exists_ne _ h 0
    exact hy (Subtype.ext (pointScalar_eq_zero (by show (0 : ℤ) ≠ A.wt - m; omega) y))
  · rintro rfl
    refine nontrivial_of_ne
      (⟨(1 : ℂ), by
          show (1 : point.ring PUnit.unit) ∈ point.piece PUnit.unit (A.wt - A.wt - 0)
          rw [show (A.wt - A.wt) - 0 = (0 : ℤ) by ring]
          exact one_mem_piece _,
        fun hn => absurd le_rfl hn⟩ : (⟨PUnit.unit, 0⟩ : point.Site) ⟶
          ((Site.shiftWeight A.wt).obj A)) 0 fun e => one_ne_zero (α := ℂ) (congrArg Subtype.val e)

/-- On every diagram the twist by `m` takes the structure sheaf of an open with the constants in
weight `w` to that with the constants in weight `w + m`. -/
theorem nonempty_twist_freeModule_iso (m : ℤ) (U : P) (w : ℤ) :
    Nonempty ((X.twist m).obj (freeModule (⟨U, w⟩ : X.Site)) ≅ freeModule ⟨U, w + m⟩) :=
  ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun A => (Checks.TwistedFunctions.reweigh m U w A.pos A.wt).toModuleIso) fun g =>
      ModuleCat.hom_ext (LinearMap.ext fun x =>
        Checks.TwistedFunctions.reweigh_comp m U w x _ (Site.shiftWeight_map_coe m g)))⟩

/-- The twist of authors for whom a section `f` of `F`, as a section `f'` of `F{k}`, has
`t • f' = t ^ (-k) (t • f)`, is the twist by `-k`. -/
theorem nonempty_twist_toModules_iso [FurtherTheory.EquivariantSheaf.IsSmoothVariety X] (k : ℤ) :
    Nonempty (FurtherTheory.EquivariantSheaf.twist k ⋙
        FurtherTheory.EquivariantSheaf.toModules X ≅
      FurtherTheory.EquivariantSheaf.toModules X ⋙ X.derivedTwist (-k)) :=
  ⟨FurtherTheory.EquivariantSheaf.twistToModules k⟩

/-- Twists add. -/
theorem twist_twist_obj (M : X.Modules) (a b : ℤ) (A : X.Site) :
    ((X.twist a).obj ((X.twist b).obj M)).obj.obj A =
      ((X.twist (a + b)).obj M).obj.obj A := by
  show M.obj.obj ⟨A.pos, A.wt - a - b⟩ = M.obj.obj ⟨A.pos, A.wt - (a + b)⟩
  rw [show A.wt - a - b = A.wt - (a + b) by ring]

/-- The twist of coherent sheaves is coherent. -/
theorem isCoherent_twist_unit (m : ℤ) :
    IsCoherent ((point.twist m).obj (freeModule (⟨PUnit.unit, 0⟩ : point.Site))) :=
  isCoherent_point_unit.twist m

/-- On the derived category the twist by `m` moves the cohomology in weight `0` to weight `m`. -/
theorem derivedTwist_single (m n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor point.Modules n).obj
        ((point.derivedTwist m).obj ((DerivedCategory.singleFunctor point.Modules n).obj
          (freeModule (⟨PUnit.unit, 0⟩ : point.Site)))) ≅
      (point.twist m).obj (freeModule (⟨PUnit.unit, 0⟩ : point.Site))) :=
  ⟨(DerivedCategory.nonempty_homology_mapDerivedCategory_iso (point.twist m) _ n).some ≪≫
    (point.twist m).mapIso ((DerivedCategory.nonempty_homology_singleFunctor_iso _ n n).some ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ n _)⟩

/-- So the cohomology of a twisted line lies in weight `m` alone. -/
theorem nontrivial_derivedTwist_iff (m n : ℤ) (A : point.Site) :
    Nontrivial (((DerivedCategory.homologyFunctor point.Modules n).obj
        ((point.derivedTwist m).obj ((DerivedCategory.singleFunctor point.Modules n).obj
          (freeModule (⟨PUnit.unit, 0⟩ : point.Site))))).obj.obj A) ↔ A.wt = m :=
  (((ObjectProperty.ι _ ⋙ (evaluation _ _).obj A).mapIso
    (derivedTwist_single m n).some).toLinearEquiv.toEquiv.nontrivial_congr).trans
    (nontrivial_twist_iff m A)

/-- A function from the generator of one free module to that of another gives a map. -/
def freeModuleHom {A B : X.Site} (f : B ⟶ A) : freeModule A ⟶ freeModule B :=
  ObjectProperty.homMk ((linearCoyoneda ℂ X.Site).map f.op)

/-- Every map of free modules is the multiplication by a function. -/
theorem eq_freeModuleHom {A B : X.Site} (φ : freeModule A ⟶ freeModule B) :
    ∃ f : B ⟶ A, φ = freeModuleHom f := by
  refine ⟨φ.hom.app A (𝟙 A), ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun D =>
    ModuleCat.hom_ext <| LinearMap.ext fun (g : A ⟶ D) => ?_⟩
  have h := congrArg (fun ψ => ψ.hom (𝟙 A)) (φ.hom.naturality g)
  exact (congrArg (φ.hom.app D) (Category.id_comp g).symm).trans h

/-- **On the affine line** whose coordinate has weight one there are maps from the functions to
their twist by `m` only for `m ≤ 0`: the multiplications by the powers of the coordinate. -/
theorem nontrivial_hom_twist_iff (m : ℤ) :
    Nontrivial (freeModule (lineAt 0) ⟶
      (weightOneLine.twist m).obj (freeModule (lineAt 0))) ↔ m ≤ 0 := by
  obtain ⟨e⟩ := nonempty_twist_freeModule_iso (X := weightOneLine) m PUnit.unit 0
  refine (e.homToEquiv (Z := freeModule (lineAt 0))).nontrivial_congr.trans ?_
  constructor
  · intro h
    by_contra hm
    obtain ⟨φ, hφ⟩ := exists_ne (0 : freeModule (lineAt 0) ⟶ freeModule (lineAt (0 + m)))
    obtain ⟨f, rfl⟩ := eq_freeModuleHom φ
    refine hφ ?_
    rw [Checks.LineModules.eq_zero_of_not_le f (by show ¬ 0 + m ≤ 0; omega)]
    refine ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun D =>
      ModuleCat.hom_ext <| LinearMap.ext fun (g : lineAt 0 ⟶ D) => ?_
    exact zero_comp (C := weightOneLine.Site)
  · intro hm
    refine nontrivial_of_ne
      (freeModuleHom (Checks.LineModules.power (a := 0 + m) (b := 0) (by omega))) 0 fun h => ?_
    have h1 := congrArg (fun ψ => ψ.hom.app (lineAt 0) (𝟙 (lineAt 0))) h
    have h2 : Checks.LineModules.power (a := 0 + m) (b := 0) (by omega) = 0 :=
      (Category.comp_id _).symm.trans h1
    have h3 := Checks.LineModules.coefficient_power (a := 0 + m) (b := 0) (by omega)
    rw [h2] at h3
    exact zero_ne_one (α := ℂ) ((Polynomial.coeff_zero _).symm.trans h3)

/-- The twist of a sheaf in one degree of the derived category is that of the sheaf. -/
theorem nonempty_derivedTwist_single_iso (m n : ℤ) (M : X.Modules) :
    Nonempty ((X.derivedTwist m).obj ((DerivedCategory.singleFunctor X.Modules n).obj M) ≅
      (DerivedCategory.singleFunctor X.Modules n).obj ((X.twist m).obj M)) :=
  ⟨((X.twist m).mapDerivedCategorySingleFunctor n).app M⟩

/-- **The twists are automorphisms of the triangulated category**: the twist by `-m` is inverse to
the twist by `m`, and both commute with shifts and keep distinguished triangles. -/
theorem exists_derivedTwist_equivalence (m : ℤ) :
    ∃ (e : DerivedCategory X.Modules ≌ DerivedCategory X.Modules) (_ : e.functor.CommShift ℤ)
      (_ : e.inverse.CommShift ℤ) (_ : e.CommShift ℤ),
      e.functor = X.derivedTwist m ∧ e.inverse = X.derivedTwist (-m) ∧ e.IsTriangulated :=
  ⟨X.derivedTwistEquivalence m, inferInstance, inferInstance, inferInstance, rfl, rfl,
    inferInstance⟩

/-- In the derived category of the affine line too there are maps from the functions to their twist
by `m` only for `m ≤ 0`. -/
theorem nontrivial_hom_derivedTwist_iff (m : ℤ) :
    Nontrivial ((DerivedCategory.singleFunctor weightOneLine.Modules 0).obj
        (freeModule (lineAt 0)) ⟶
      (weightOneLine.derivedTwist m).obj ((DerivedCategory.singleFunctor weightOneLine.Modules 0).obj
        (freeModule (lineAt 0)))) ↔ m ≤ 0 := by
  obtain ⟨e⟩ := nonempty_derivedTwist_single_iso m 0 (freeModule (lineAt 0))
  exact (e.homToEquiv.trans (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor
    weightOneLine.Modules 0)).homEquiv.symm).nontrivial_congr.trans (nontrivial_hom_twist_iff m)

/-- The dimension of the part of weight `j` of the cohomology in degree `i`. -/
def weightDim (K : DerivedCategory point.Modules) (i j : ℤ) : ℕ :=
  Module.finrank ℂ (pointWeightPiece K i j)

/-- The class of a complex on a point in the Grothendieck group `ℤ[q, q⁻¹]`: the alternating sum of
the graded dimensions of its cohomology. -/
def gradedClass (K : DerivedCategory point.Modules) : ℤ[T;T⁻¹] :=
  ∑ᶠ p : ℤ × ℤ, (((-1 : ℤˣ) ^ p.1 : ℤˣ) * weightDim K p.1 p.2 : ℤ) • T p.2

/-- The twist by `m` moves the cohomology of weight `j - m` to the weight `j`. -/
theorem weightDim_derivedTwist (m : ℤ) (K : DerivedCategory point.Modules) (i j : ℤ) :
    weightDim ((point.derivedTwist m).obj K) i j = weightDim K i (j - m) :=
  ((ObjectProperty.ι _ ⋙ (evaluation _ _).obj (⟨PUnit.unit, j⟩ : point.Site)).mapIso
    (DerivedCategory.nonempty_homology_mapDerivedCategory_iso (point.twist m) K
      i).some).toLinearEquiv.finrank_eq

/-- **In the Grothendieck group of a point** the twist by `m` is the multiplication by `q ^ m`. -/
theorem gradedClass_derivedTwist (m : ℤ) (K : DerivedCategory point.Modules) :
    gradedClass ((point.derivedTwist m).obj K) = T m * gradedClass K := by
  rw [← smul_eq_mul, gradedClass, gradedClass, smul_finsum,
    ← finsum_comp_equiv ((Equiv.refl ℤ).prodCongr (Equiv.addRight m))]
  refine finsum_congr fun p => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    Equiv.coe_addRight, weightDim_derivedTwist, add_sub_cancel_right, smul_comm (T m), smul_eq_mul,
    ← T_add, add_comm m]

end AlgebraicGeometry.GradedRingDiagram.EquivariantBasicSanity

end
