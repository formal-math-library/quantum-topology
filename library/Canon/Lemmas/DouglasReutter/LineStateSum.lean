import Canon.DouglasReutter.TenJ
import Canon.Lemmas.Bicategory.GradedWords.Lines
import Canon.Lemmas.Bicategory.GradedWords.Pentagon
import Canon.Lemmas.Bicategory.GradedWords.Prefusion
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.Colouring
import Canon.Lemmas.DouglasReutter.LineState
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The state sum of the lines of the 2-category of words

In the pivotal 2-category of words of graded finite sets, for a bicharacter `c` of the group
`G`, the pairing of the associator state spaces of every state is nondegenerate, so every
basis of a positive associator state space has a dual family in the negative one.  The lines
form a simplicial skeleton, and the states with values in it are the states of the lines of
the functions `g` on the triangles.  For such a state the associator state space of a
tetrahedron is a line when `g` satisfies the relation `g(012) + g(023) = g(123) + g(013)` of a
2-cocycle there and is zero otherwise, and a 10j symbol is the product of the entries of its
five matrices and of the value `c (g(234)) (g(012))` of the bicharacter or its inverse.

Over an oriented triangulation of dimension four, the sum over the indices of the bases of the
product of the 10j symbols of the 4-simplices, on basis vectors and their dual vectors, is
then zero unless `g` is a 2-cocycle, and for a 2-cocycle it is the product of the values of the
bicharacter, inverted on the 4-simplices of sign `-1`: the entries of the basis vectors cancel
against those of the dual vectors, because the signed sum of the 4-simplices is a cycle.

## Main definitions

* `DouglasReutter.lineSkeleton`: the simplicial skeleton of the lines.

## Main results

* `DouglasReutter.exists_dual_family`: a perfect pairing has dual families.
* `DouglasReutter.exists_pairing_eq_ite`: the dual family of a basis of an associator state
  space of a state of the 2-category of words.
* `DouglasReutter.tenJ_true_lineState`, `DouglasReutter.tenJ_false_lineState`: the 10j symbol
  of a line state, for the two signs of the 4-simplex.
* `DouglasReutter.finsum_isIn_lineSkeleton`: a sum over the states with values in the skeleton
  of the lines is a sum over the functions on the triangles.
* `DouglasReutter.finprod_mul_crossing`: the cancellation of the entries over an oriented
  triangulation.
* `DouglasReutter.finsum_finprod_tenJ_lineState`: the sum of the products of the 10j symbols of
  a line state on dual families.
* `DouglasReutter.finsum_finprod_tenJ_lineState_zero`: that sum vanishes when the vectors of
  the negative spaces are zero.
* `DouglasReutter.finsum_mul_finsum_finprod_tenJ`: a weighted sum of these sums over the
  states with values in the skeleton of the lines is a sum over the 2-cocycles.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe v u u₁

section Dual

/-- A pairing of two vector spaces that is nondegenerate in its second variable, the first
space being finite-dimensional, has a dual family for every basis of the second space. -/
theorem exists_dual_family {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [DecidableEq ι]
    (B : W →ₗ[k] V →ₗ[k] k) (hB : ∀ β : V, (∀ α : W, B α β = 0) → β = 0)
    (e : Module.Basis ι k V) :
    ∃ e' : ι → W, ∀ i j, B (e' i) (e j) = if i = j then 1 else 0 := by
  have hinj : Function.Injective B.flip := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    exact hB β fun α => LinearMap.congr_fun hβ α
  have hsurj := LinearMap.dualMap_surjective_of_injective hinj
  choose ψ hψ using fun i => hsurj (e.coord i)
  refine ⟨fun i => (Module.evalEquiv k W).symm (ψ i), fun i j => ?_⟩
  have h1 : B ((Module.evalEquiv k W).symm (ψ i)) (e j) = ψ i (B.flip (e j)) :=
    Module.apply_evalEquiv_symm_apply k W (B.flip (e j)) (ψ i)
  have h2 : ψ i (B.flip (e j)) = e.coord i (e j) := LinearMap.congr_fun (hψ i) (e j)
  rw [h1, h2, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

end Dual

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  (c : Bichar G k) {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

section Pairing

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

/-- In the pivotal 2-category of words, every basis of the positive associator state space
of a state at a tetrahedron has a dual family in the negative associator state space. -/
theorem exists_pairing_eq_ite (Γ : State (semistrict c) K) (κ : K.OrdTetrahedron) {ι : Type*}
    [DecidableEq ι] (e : Module.Basis ι k (Γ.AssocSpace true κ)) :
    ∃ e' : ι → Γ.AssocSpace false κ,
      ∀ i j, Γ.pairing h (pivotal c) κ (e' i) (e j) = if i = j then 1 else 0 :=
  haveI : FiniteDimensional k (Γ.AssocSpace false κ) :=
    instFiniteDimensionalHomWord ((Γ.assocLabels κ).2) ((Γ.assocLabels κ).1)
  exists_dual_family (Γ.pairing h (pivotal c) κ)
    (eq_zero_of_tracePairing_eq_zero c h ((Γ.assocLabels κ).2) ((Γ.assocLabels κ).1)) e

end Pairing

section Lines

/-- The only multi-index of the 1-morphism `[(012)3]` of a line state. -/
theorem Ix_leftAssoc_lineState (g : K.OrdTriangle → G) (κ : K.OrdTetrahedron) :
    Ix (Word.letters (((lineState c K g).assocLabels κ).1)) = {[(g κ.face3, 0), (g κ.face1, 0)]} :=
  Ix_append_eq_singleton (Ix_line (k := k) (g κ.face3)) (Ix_line (k := k) (g κ.face1))

/-- The only multi-index of the 1-morphism `[0(123)]` of a line state. -/
theorem Ix_rightAssoc_lineState (g : K.OrdTriangle → G) (κ : K.OrdTetrahedron) :
    Ix (Word.letters (((lineState c K g).assocLabels κ).2)) = {[(g κ.face0, 0), (g κ.face2, 0)]} :=
  Ix_append_eq_singleton (Ix_line (k := k) (g κ.face0)) (Ix_line (k := k) (g κ.face2))

/-- The positive associator state space of a line state at a tetrahedron is a line when the
function satisfies the relation of a 2-cocycle there, and is zero otherwise. -/
theorem finrank_posSpace_lineState (g : K.OrdTriangle → G) (κ : K.OrdTetrahedron) :
    Module.finrank k ((lineState c K g).AssocSpace true κ) =
      if g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2 then 1 else 0 := by
  refine (finrank_hom_of_Ix_eq_singleton (Ix_leftAssoc_lineState c g κ)
    (Ix_rightAssoc_lineState c g κ)).trans ?_
  simp

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

/-- The pairing of the associator state spaces of a line state is the product of the entries
of the two matrices. -/
theorem pairing_lineState (g : K.OrdTriangle → G) (κ : K.OrdTetrahedron)
    (α : (lineState c K g).AssocSpace false κ) (β : (lineState c K g).AssocSpace true κ) :
    (lineState c K g).pairing h (pivotal c) κ α β =
      Hom.toFun α [(g κ.face0, 0), (g κ.face2, 0)] [(g κ.face3, 0), (g κ.face1, 0)] *
        Hom.toFun β [(g κ.face3, 0), (g κ.face1, 0)] [(g κ.face0, 0), (g κ.face2, 0)] := by
  refine (tracePairing_apply c h (((lineState c K g).assocLabels κ).2)
    (((lineState c K g).assocLabels κ).1) α β).trans ?_
  rw [Ix_leftAssoc_lineState, Ix_rightAssoc_lineState, Finset.sum_singleton,
    Finset.sum_singleton, mul_comm]

/-- The 1-morphism of a line state at a triangle has dimension `1`. -/
theorem dim_hom_lineState (g : K.OrdTriangle → G) (t : K.OrdTriangle) :
    h.dim (pivotal c) ((lineState c K g).hom t) = 1 := by
  rw [dim_eq_card, Ix_lineState_hom, Finset.card_singleton, Nat.cast_one]

/-- The 10j symbol of a line state at a positive 4-simplex is the product of the entries of
the five matrices and of the value `c (g(234)) (g(012))` of the bicharacter. -/
theorem tenJ_true_lineState (g : K.OrdTriangle → G) (ξ : K.OrdFourSimplex)
    (a₄ : (lineState c K g).AssocSpace true ξ.face4)
    (a₂ : (lineState c K g).AssocSpace true ξ.face2)
    (a₀ : (lineState c K g).AssocSpace true ξ.face0)
    (b₃ : (lineState c K g).AssocSpace false ξ.face3)
    (b₁ : (lineState c K g).AssocSpace false ξ.face1) :
    (lineState c K g).tenJOfSign h (pivotal c) ξ true a₀ b₁ a₂ b₃ a₄ =
      Hom.toFun a₄ [(g ξ.face4.face3, 0), (g ξ.face4.face1, 0)]
          [(g ξ.face4.face0, 0), (g ξ.face4.face2, 0)] *
        Hom.toFun a₂ [(g ξ.face2.face3, 0), (g ξ.face2.face1, 0)]
          [(g ξ.face2.face0, 0), (g ξ.face2.face2, 0)] *
        Hom.toFun a₀ [(g ξ.face0.face3, 0), (g ξ.face0.face1, 0)]
          [(g ξ.face0.face0, 0), (g ξ.face0.face2, 0)] *
        Hom.toFun b₃ [(g ξ.face3.face0, 0), (g ξ.face3.face2, 0)]
          [(g ξ.face3.face3, 0), (g ξ.face3.face1, 0)] *
        c (g ξ.face0.face0) (g ξ.face4.face3) *
        Hom.toFun b₁ [(g ξ.face1.face0, 0), (g ξ.face1.face2, 0)]
          [(g ξ.face1.face3, 0), (g ξ.face1.face1, 0)] := by
  have hx : ∀ t, Ix (Word.letters ((lineState c K g).hom t)) = {[(g t, 0)]} :=
    Ix_lineState_hom c g
  refine (endUnitEquiv_backTrace_pentagonPos c _ _ _ _ _ _ _ _ _ _
    (hx ξ.face4.face3) (hx ξ.face4.face0) (hx ξ.face0.face0) (hx ξ.face4.face2)
    (hx ξ.face4.face1) (hx ξ.face0.face2) (hx ξ.face0.face1) (hx ξ.face2.face2)
    (hx ξ.face3.face1) (hx ξ.face1.face1) h _ _ _ _ _).trans ?_
  rw [deg_singleton, deg_singleton]
  rfl

/-- The 10j symbol of a line state at a negative 4-simplex is the product of the entries of
the five matrices and of the inverse of the value `c (g(234)) (g(012))` of the bicharacter. -/
theorem tenJ_false_lineState (g : K.OrdTriangle → G) (ξ : K.OrdFourSimplex)
    (a₁ : (lineState c K g).AssocSpace true ξ.face1)
    (a₃ : (lineState c K g).AssocSpace true ξ.face3)
    (b₀ : (lineState c K g).AssocSpace false ξ.face0)
    (b₂ : (lineState c K g).AssocSpace false ξ.face2)
    (b₄ : (lineState c K g).AssocSpace false ξ.face4) :
    (lineState c K g).tenJOfSign h (pivotal c) ξ false b₀ a₁ b₂ a₃ b₄ =
      Hom.toFun a₁ [(g ξ.face1.face3, 0), (g ξ.face1.face1, 0)]
          [(g ξ.face1.face0, 0), (g ξ.face1.face2, 0)] *
        (c (g ξ.face0.face0) (g ξ.face4.face3))⁻¹ *
        Hom.toFun a₃ [(g ξ.face3.face3, 0), (g ξ.face3.face1, 0)]
          [(g ξ.face3.face0, 0), (g ξ.face3.face2, 0)] *
        Hom.toFun b₀ [(g ξ.face0.face0, 0), (g ξ.face0.face2, 0)]
          [(g ξ.face0.face3, 0), (g ξ.face0.face1, 0)] *
        Hom.toFun b₂ [(g ξ.face2.face0, 0), (g ξ.face2.face2, 0)]
          [(g ξ.face2.face3, 0), (g ξ.face2.face1, 0)] *
        Hom.toFun b₄ [(g ξ.face4.face0, 0), (g ξ.face4.face2, 0)]
          [(g ξ.face4.face3, 0), (g ξ.face4.face1, 0)] := by
  have hx : ∀ t, Ix (Word.letters ((lineState c K g).hom t)) = {[(g t, 0)]} :=
    Ix_lineState_hom c g
  refine (endUnitEquiv_backTrace_pentagonNeg c _ _ _ _ _ _ _ _ _ _
    (hx ξ.face4.face3) (hx ξ.face4.face0) (hx ξ.face0.face0) (hx ξ.face4.face2)
    (hx ξ.face4.face1) (hx ξ.face0.face2) (hx ξ.face0.face1) (hx ξ.face2.face2)
    (hx ξ.face3.face1) (hx ξ.face1.face1) h _ _ _ _ _).trans ?_
  rw [deg_singleton, deg_singleton]
  rfl

end Lines

section Skeleton

/-- The simplicial skeleton of the lines of the 2-category of words: its only object, and the
lines as the chosen simple 1-morphisms. -/
def lineSkeleton : Skeleton (semistrict c) where
  obj := Set.univ
  hom _ _ _ := Set.range fun g : G => (line g : Word G k)
  isSimple_of_mem _ := isSimple_deloop _
  simple_of_mem := by
    rintro A X Y f ⟨g, rfl⟩
    exact simple_line g
  mem_obj_of_mem_hom _ := ⟨trivial, trivial, trivial⟩
  existsUnique_obj A _ := ⟨A, ⟨trivial, ⟨Bicategory.Equivalence.id A⟩⟩, fun _ _ => rfl⟩
  existsUnique_hom := by
    intro A X Y f _ _ _ hf
    obtain ⟨g, ⟨e⟩⟩ := exists_line_iso_of_simple (f : Word G k)
    refine ⟨(line g : Word G k), ⟨⟨g, rfl⟩, ⟨e.symm⟩⟩, ?_⟩
    rintro _ ⟨⟨g', rfl⟩, ⟨e'⟩⟩
    rw [eq_of_line_iso_line (e ≪≫ e')]

/-- The line states take their values in the simplicial skeleton of the lines. -/
theorem lineState_isIn (g : K.OrdTriangle → G) : (lineState c K g).IsIn (lineSkeleton c) :=
  ⟨fun _ => trivial, fun t => ⟨g t, rfl⟩⟩

/-- The states with values in the simplicial skeleton of the lines are the line states of the
functions on the triangles, each of them once. -/
theorem bijective_lineState :
    Function.Bijective fun g : K.OrdTriangle → G =>
      (⟨lineState c K g, lineState_isIn c g⟩ :
        {Γ : State (semistrict c) K // Γ.IsIn (lineSkeleton c)}) := by
  refine ⟨fun g g' hgg' => funext fun t => ?_, ?_⟩
  · exact eq_of_line_iso_line (k := k) (eqToIso (congrArg
      (fun Γ : {Γ : State (semistrict c) K // Γ.IsIn (lineSkeleton c)} =>
        (Γ.1.hom t : Word G k)) hgg'))
  · rintro ⟨Γ, hΓ⟩
    choose g hg using hΓ.2
    refine ⟨g, Subtype.ext ?_⟩
    obtain ⟨obj, hom, h1, h2⟩ := Γ
    obtain rfl : (fun t => (line (g t) : Word G k)) = hom := funext hg
    rfl

/-- A sum over the states with values in the simplicial skeleton of the lines is a sum over
the functions on the triangles. -/
theorem finsum_isIn_lineSkeleton {N : Type*} [AddCommMonoid N]
    (F : State (semistrict c) K → N) :
    ∑ᶠ Γ : {Γ : State (semistrict c) K // Γ.IsIn (lineSkeleton c)}, F Γ.1 =
      ∑ᶠ g : K.OrdTriangle → G, F (lineState c K g) :=
  (finsum_comp_equiv (Equiv.ofBijective _ (bijective_lineState c))
    (f := fun Γ : {Γ : State (semistrict c) K // Γ.IsIn (lineSkeleton c)} => F Γ.1)).symm

end Skeleton

section Triangulation

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

open scoped Classical in
/-- Over an oriented triangulation of dimension four, let `r` and `s` be functions on the
tetrahedra with `s κ * r κ = 1`, and `C` a function on the 4-simplices.  The product over the
4-simplices `ξ` of `r(∂₄ ξ) r(∂₂ ξ) r(∂₀ ξ) s(∂₃ ξ) C(ξ) s(∂₁ ξ)` for `ξ` of sign `1`, and of
`r(∂₁ ξ) C(ξ)⁻¹ r(∂₃ ξ) s(∂₀ ξ) s(∂₂ ξ) s(∂₄ ξ)` for the others, is the product of the
`C(ξ)`, inverted on the 4-simplices of sign `-1`: the signed sum of the 4-simplices is a
cycle. -/
theorem finprod_mul_crossing (oT : T.Orientation 4)
    (r s : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → k) (hrs : ∀ κ, s κ * r κ = 1)
    (C : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex → k) :
    (∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
        r ξ.face4 * r ξ.face2 * r ξ.face0 * s ξ.face3 * C ξ * s ξ.face1
      else r ξ.face1 * (C ξ)⁻¹ * r ξ.face3 * s ξ.face0 * s ξ.face2 * s ξ.face4) =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then C ξ
        else (C ξ)⁻¹ := by
  have hr : ∀ κ, r κ ≠ 0 := fun κ => right_ne_zero_of_mul_eq_one (hrs κ)
  have hs : ∀ κ, s κ = (r κ)⁻¹ := fun κ => eq_inv_of_mul_eq_one_left (hrs κ)
  set P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    {ξ | ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1} with hP
  have h0 : ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      (if ξ ∈ P then
          Units.mk0 (r ξ.face4) (hr _) * Units.mk0 (r ξ.face2) (hr _) *
            Units.mk0 (r ξ.face0) (hr _) * (Units.mk0 (r ξ.face3) (hr _))⁻¹ *
            (Units.mk0 (r ξ.face1) (hr _))⁻¹
        else (Units.mk0 (r ξ.face4) (hr _) * Units.mk0 (r ξ.face2) (hr _) *
            Units.mk0 (r ξ.face0) (hr _) * (Units.mk0 (r ξ.face3) (hr _))⁻¹ *
            (Units.mk0 (r ξ.face1) (hr _))⁻¹)⁻¹) = (1 : kˣ) := by
    convert CraneYetter.finprod_dumbbell_eq_one oT P (fun _ => Iff.rfl)
      fun κ => Units.mk0 (r κ) (hr κ)
  have h1 := congrArg (Units.coeHom k) h0
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h1
  have hterm : ∀ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      (if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
        r ξ.face4 * r ξ.face2 * r ξ.face0 * s ξ.face3 * C ξ * s ξ.face1
      else r ξ.face1 * (C ξ)⁻¹ * r ξ.face3 * s ξ.face0 * s ξ.face2 * s ξ.face4) =
      Units.coeHom k (if ξ ∈ P then
          Units.mk0 (r ξ.face4) (hr _) * Units.mk0 (r ξ.face2) (hr _) *
            Units.mk0 (r ξ.face0) (hr _) * (Units.mk0 (r ξ.face3) (hr _))⁻¹ *
            (Units.mk0 (r ξ.face1) (hr _))⁻¹
        else (Units.mk0 (r ξ.face4) (hr _) * Units.mk0 (r ξ.face2) (hr _) *
            Units.mk0 (r ξ.face0) (hr _) * (Units.mk0 (r ξ.face3) (hr _))⁻¹ *
            (Units.mk0 (r ξ.face1) (hr _))⁻¹)⁻¹) *
        (if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then C ξ
          else (C ξ)⁻¹) := by
    intro ξ
    by_cases hξ : ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1
    · have hξ' : ξ ∈ P := hξ
      rw [if_pos hξ, if_pos hξ, if_pos hξ', hs, hs]
      simp only [Units.coeHom_apply, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
      ring
    · have hξ' : ξ ∉ P := hξ
      rw [if_neg hξ, if_neg hξ, if_neg hξ', hs, hs, hs]
      simp only [Units.coeHom_apply, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val,
        mul_inv_rev, inv_inv]
      ring
  rw [finprod_congr hterm, finprod_mul_distrib (Set.toFinite _) (Set.toFinite _), h1, one_mul]

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

open scoped Classical in
/-- Over an oriented triangulation of dimension four, for the state of the lines of a
function `g` on the triangles, families `e κ` in the positive and `e' κ` in the negative
associator state spaces, indexed by the dimension of the former, that are dual under the
pairing: the sum over the choices of an index at every tetrahedron of the product over the
4-simplices of the 10j symbols on the chosen vectors of the five faces is zero unless `g`
satisfies the relation `g(012) + g(023) = g(123) + g(013)` of a 2-cocycle at every tetrahedron,
and then it is the product of the values `c (g(234)) (g(012))` of the bicharacter, inverted on
the 4-simplices of sign `-1`. -/
theorem finsum_finprod_tenJ_lineState (oT : T.Orientation 4)
    (g : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G)
    (e : ∀ κ, Fin (Module.finrank k ((lineState c _ g).AssocSpace true κ)) →
      (lineState c _ g).AssocSpace true κ)
    (e' : ∀ κ, Fin (Module.finrank k ((lineState c _ g).AssocSpace true κ)) →
      (lineState c _ g).AssocSpace false κ)
    (hdual : ∀ κ i j,
      (lineState c _ g).pairing h (pivotal c) κ (e' κ i) (e κ j) = if i = j then 1 else 0) :
    (∑ᶠ cc : ∀ κ, Fin (Module.finrank k ((lineState c _ g).AssocSpace true κ)),
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
          (lineState c _ g).tenJOfSign h (pivotal c) ξ true (e ξ.face0 (cc ξ.face0))
            (e' ξ.face1 (cc ξ.face1)) (e ξ.face2 (cc ξ.face2)) (e' ξ.face3 (cc ξ.face3))
            (e ξ.face4 (cc ξ.face4))
        else
          (lineState c _ g).tenJOfSign h (pivotal c) ξ false (e' ξ.face0 (cc ξ.face0))
            (e ξ.face1 (cc ξ.face1)) (e' ξ.face2 (cc ξ.face2)) (e ξ.face3 (cc ξ.face3))
            (e' ξ.face4 (cc ξ.face4))) =
      if ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
          g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2 then
        ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
          if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
            c (g ξ.face0.face0) (g ξ.face4.face3)
          else (c (g ξ.face0.face0) (g ξ.face4.face3))⁻¹
      else 0 := by
  by_cases hg : ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2
  · refine Eq.trans ?_ (if_pos hg).symm
    have hfin : ∀ κ, Module.finrank k ((lineState c _ g).AssocSpace true κ) = 1 := fun κ =>
      (finrank_posSpace_lineState c g κ).trans (if_pos (hg κ))
    have hU : ∀ κ, Unique (Fin (Module.finrank k ((lineState c _ g).AssocSpace true κ))) :=
      fun κ => by
      rw [hfin κ]
      infer_instance
    rw [finsum_unique]
    let r : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → k := fun κ =>
      Hom.toFun (e κ default) [(g κ.face3, 0), (g κ.face1, 0)] [(g κ.face0, 0), (g κ.face2, 0)]
    let s : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → k := fun κ =>
      Hom.toFun (e' κ default) [(g κ.face0, 0), (g κ.face2, 0)] [(g κ.face3, 0), (g κ.face1, 0)]
    have hterm : ∀ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        (if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
          (lineState c _ g).tenJOfSign h (pivotal c) ξ true (e ξ.face0 default) (e' ξ.face1 default)
            (e ξ.face2 default) (e' ξ.face3 default) (e ξ.face4 default)
        else
          (lineState c _ g).tenJOfSign h (pivotal c) ξ false (e' ξ.face0 default) (e ξ.face1 default)
            (e' ξ.face2 default) (e ξ.face3 default) (e' ξ.face4 default)) =
        if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
          r ξ.face4 * r ξ.face2 * r ξ.face0 * s ξ.face3 * c (g ξ.face0.face0) (g ξ.face4.face3) *
            s ξ.face1
        else
          r ξ.face1 * (c (g ξ.face0.face0) (g ξ.face4.face3))⁻¹ * r ξ.face3 * s ξ.face0 *
            s ξ.face2 * s ξ.face4 :=
    fun ξ => if_congr Iff.rfl (tenJ_true_lineState c h g ξ _ _ _ _ _)
      (tenJ_false_lineState c h g ξ _ _ _ _ _)
    refine (finprod_congr hterm).trans (finprod_mul_crossing oT r s (fun κ => ?_)
      fun ξ => c (g ξ.face0.face0) (g ξ.face4.face3))
    have h1 := hdual κ default default
    rwa [pairing_lineState, if_pos rfl] at h1
  · refine Eq.trans ?_ (if_neg hg).symm
    refine (not_forall.1 hg).elim fun κ hκ => ?_
    have hfin : Module.finrank k ((lineState c _ g).AssocSpace true κ) = 0 :=
      (finrank_posSpace_lineState c g κ).trans (if_neg hκ)
    have : IsEmpty (∀ κ, Fin (Module.finrank k ((lineState c _ g).AssocSpace true κ))) :=
      ⟨fun cc => (Fin.cast hfin (cc κ)).elim0⟩
    exact finsum_of_isEmpty _

open scoped Classical in
/-- Over an oriented triangulation of dimension four with a 4-simplex, for the state of the
lines of a function `g` on the triangles and families `e κ` in the positive associator state
spaces: with the zero vectors in the negative associator state spaces, the sum over the
choices of an index at every tetrahedron of the product over the 4-simplices of the 10j
symbols is zero. -/
theorem finsum_finprod_tenJ_lineState_zero
    [Nonempty T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex] (oT : T.Orientation 4)
    (g : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G)
    {ι : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (e : ∀ κ, ι κ → (lineState c _ g).AssocSpace true κ) :
    (∑ᶠ cc : ∀ κ, ι κ,
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
          (lineState c _ g).tenJOfSign h (pivotal c) ξ true (e ξ.face0 (cc ξ.face0))
            (0 : (lineState c _ g).AssocSpace false ξ.face1) (e ξ.face2 (cc ξ.face2))
            (0 : (lineState c _ g).AssocSpace false ξ.face3) (e ξ.face4 (cc ξ.face4))
        else
          (lineState c _ g).tenJOfSign h (pivotal c) ξ false
            (0 : (lineState c _ g).AssocSpace false ξ.face0)
            (e ξ.face1 (cc ξ.face1)) (0 : (lineState c _ g).AssocSpace false ξ.face2)
            (e ξ.face3 (cc ξ.face3)) (0 : (lineState c _ g).AssocSpace false ξ.face4)) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun cc => ?_
  refine ‹Nonempty T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex›.elim fun ξ => ?_
  refine finprod_eq_zero _ ξ ?_ (Set.toFinite _)
  split_ifs
  · erw [tenJ_true_lineState, zero_toFun]
    exact mul_zero _
  · erw [tenJ_false_lineState, zero_toFun]
    exact mul_zero _

open scoped Classical in
/-- Over an oriented triangulation of dimension four, for every state `Γ` families `e Γ κ` in
the positive and `e' Γ κ` in the negative associator state spaces, indexed by the dimension of
the former, that are dual under the pairing, and a weight `A Γ`: the sum over the states `Γ`
with values in the simplicial skeleton of the lines of `A Γ` times the sum over the choices of
an index at every tetrahedron of the product over the 4-simplices of the 10j symbols on the
chosen vectors of the five faces is the sum over the functions `g` on the triangles with
`g(012) + g(023) = g(123) + g(013)` on every tetrahedron of the weight of the line state of
`g` times the product over the 4-simplices of the values `c (g(234)) (g(012))` of the
bicharacter, inverted on the 4-simplices of sign `-1`. -/
theorem finsum_mul_finsum_finprod_tenJ (oT : T.Orientation 4)
    (A : State (semistrict c) T.complex.toPreAbstractSimplicialComplex → k)
    (e : ∀ (Γ : State (semistrict c) T.complex.toPreAbstractSimplicialComplex) κ,
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace true κ)
    (e' : ∀ (Γ : State (semistrict c) T.complex.toPreAbstractSimplicialComplex) κ,
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ)
    (hdual : ∀ (Γ : State (semistrict c) T.complex.toPreAbstractSimplicialComplex) κ i j,
      Γ.pairing h (pivotal c) κ (e' Γ κ i) (e Γ κ j) = if i = j then 1 else 0) :
    (∑ᶠ Γ : {Γ : State (semistrict c) T.complex.toPreAbstractSimplicialComplex //
        Γ.IsIn (lineSkeleton c)},
      A Γ.1 * ∑ᶠ cc : ∀ κ, Fin (Module.finrank k (Γ.1.AssocSpace true κ)),
        ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
          if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
            Γ.1.tenJOfSign h (pivotal c) ξ true (e Γ.1 ξ.face0 (cc ξ.face0)) (e' Γ.1 ξ.face1 (cc ξ.face1))
              (e Γ.1 ξ.face2 (cc ξ.face2)) (e' Γ.1 ξ.face3 (cc ξ.face3))
              (e Γ.1 ξ.face4 (cc ξ.face4))
          else
            Γ.1.tenJOfSign h (pivotal c) ξ false (e' Γ.1 ξ.face0 (cc ξ.face0))
              (e Γ.1 ξ.face1 (cc ξ.face1)) (e' Γ.1 ξ.face2 (cc ξ.face2))
              (e Γ.1 ξ.face3 (cc ξ.face3)) (e' Γ.1 ξ.face4 (cc ξ.face4))) =
      ∑ᶠ g : {g : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G //
          ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
            g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2},
        A (lineState c _ g.1) *
          ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
            if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
              c (g.1 ξ.face0.face0) (g.1 ξ.face4.face3)
            else (c (g.1 ξ.face0.face0) (g.1 ξ.face4.face3))⁻¹ := by
  refine (finsum_isIn_lineSkeleton c fun Γ =>
    A Γ * ∑ᶠ cc : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ)),
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
          Γ.tenJOfSign h (pivotal c) ξ true (e Γ ξ.face0 (cc ξ.face0)) (e' Γ ξ.face1 (cc ξ.face1))
            (e Γ ξ.face2 (cc ξ.face2)) (e' Γ ξ.face3 (cc ξ.face3)) (e Γ ξ.face4 (cc ξ.face4))
        else
          Γ.tenJOfSign h (pivotal c) ξ false (e' Γ ξ.face0 (cc ξ.face0)) (e Γ ξ.face1 (cc ξ.face1))
            (e' Γ ξ.face2 (cc ξ.face2)) (e Γ ξ.face3 (cc ξ.face3))
            (e' Γ ξ.face4 (cc ξ.face4))).trans ?_
  refine (finsum_congr fun g => ?_).trans (finsum_subtype_eq_finsum_cond
    (f := fun g : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G =>
      A (lineState c _ g) *
        ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
          if ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
            c (g ξ.face0.face0) (g ξ.face4.face3)
          else (c (g ξ.face0.face0) (g ξ.face4.face3))⁻¹)
    fun g => ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2).symm
  rw [finsum_finprod_tenJ_lineState c h oT g (e (lineState c _ g)) (e' (lineState c _ g))
    (hdual (lineState c _ g)), finsum_eq_if, mul_ite, mul_zero]

end Triangulation

end DouglasReutter
