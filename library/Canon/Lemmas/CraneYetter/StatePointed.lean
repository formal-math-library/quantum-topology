/-
The sum over the states of the Crane–Yetter–Kauffman invariant for the pointed category of a
bicharacter.
-/
import Canon.CraneYetter.InvariantValue
import Canon.Lemmas.CategoryTheory.AdjointMate
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.SimplexBoundary
import Canon.Lemmas.CraneYetter.TraceDual

/-!
# States for the pointed category of a bicharacter

For the pointed category of a bicharacter `b` on an abelian group `G`, with the object of
degree `g` on the label `g`, a fusion space of a labelling `l` of the triangles is a line when
`l(abc) + l(acd) = l(abd) + l(bcd)` on the tetrahedron `a < b < c < d` and zero otherwise.

* `CraneYetter.IsInvariantValue.scalar_dualVector_pointed`: the dual vector of a basis vector
  of scalar `x`, on an object of dimension `d ≠ 0`, has the scalar `(x d)⁻¹`.
* `CraneYetter.IsInvariantValue.symbol_pointed`: the symbol of a 4-simplex in a state, for a
  ribbon structure with all dimensions `1`: basis scalars, inverse basis scalars and the
  crossings `b(l₁₂₃, l₀₃₄) b(l₁₂₃, l₁₃₄)⁻¹`.
* `CraneYetter.IsInvariantValue.finprod_symbol_pointed`: over an oriented triangulation the
  basis scalars cancel, and the product of the symbols is the product of the crossings.
* `CraneYetter.IsInvariantValue.finprod_symbol_simplexBoundary_pointed`,
  `CraneYetter.IsInvariantValue.natCard_state_simplexBoundary_pointed`: over the boundary of
  the 5-simplex the product of the symbols of every state is `1`, and there are `|G| ^ 10`
  states.
-/

namespace CraneYetter

namespace IsInvariantValue

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex fifteenJ

universe v u

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

open Classical in
/-- The dual vector of a basis vector of a space of morphisms of the pointed category: when
the dimension `d` of the source is not zero, its scalar is `(x d)⁻¹`, for the scalar `x` of
the basis vector. -/
theorem scalar_dualVector_pointed (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) {x y : Pointed b}
    {ι : Type*} (bs : Module.Basis ι k (x ⟶ y)) (hd : ribbonScalarDim k θ x ≠ 0) (i : ι) :
    Pointed.scalar (dualVector k θ bs i) =
      (Pointed.scalar (bs i) * ribbonScalarDim k θ x)⁻¹ := by
  have hsub := subsingleton_index_pointed bs
  have hs : Pointed.scalar (bs i) ≠ 0 := fun h0 => bs.ne_zero i (Pointed.hom_ext h0)
  have hxy : x.deg = y.deg := by
    by_contra h
    exact hs (Pointed.scalar_eq_zero _ h)
  have htr : ∀ g : y ⟶ x, endScalar k (ribbonTrace θ (bs i ≫ g)) =
      Pointed.scalar (bs i) * ribbonScalarDim k θ x * Pointed.scalar g := fun g => by
    rw [Pointed.endScalar_eq_scalar, Pointed.scalar_ribbonTrace, Pointed.scalar_comp,
      Pointed.ribbonScalarDim_eq]
    ring
  have key : dualVector k θ bs i =
      Pointed.ofScalar (Pointed.scalar (bs i) * ribbonScalarDim k θ x)⁻¹ hxy.symm := by
    refine dite_existsUnique_choose_eq fun g => ⟨fun hg => ?_, fun hg j => ?_⟩
    · have h1 := hg i
      rw [if_pos rfl, htr] at h1
      exact Pointed.hom_ext ((eq_inv_of_mul_eq_one_right h1).trans
        (Pointed.scalar_ofScalar _ _).symm)
    · obtain rfl : j = i := Subsingleton.elim _ _
      rw [if_pos rfl, htr, hg, Pointed.scalar_ofScalar]
      exact mul_inv_cancel₀ (mul_ne_zero hs hd)
  rw [key, Pointed.scalar_ofScalar]

section Symbol

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {ι : (K.OrdTriangle → G) → K.OrdTetrahedron → Type*}
  (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace (Pointed.mk : G → Pointed b) l τ))
  (l : K.OrdTriangle → G) (s : ∀ τ, ι l τ)

/-- The scalar of the basis vector of a tetrahedron in a state, a unit of the field. -/
noncomputable def pointedScalar (τ : K.OrdTetrahedron) : kˣ :=
  Units.mk0 (Pointed.scalar (B l τ (s τ))) fun h0 =>
    (B l τ).ne_zero (s τ) (Pointed.hom_ext h0)

/-- The crossings `b(l₁₂₃, l₀₃₄) b(l₁₂₃, l₁₃₄)⁻¹` of a 4-simplex `0 < 1 < 2 < 3 < 4` for a
labelling `l` of the triangles: the strand of the triangle `123` passes over the strands of
`034` and `134`. -/
def labelCrossing (b : Bicharacter G k) (l : K.OrdTriangle → G) (ξ : K.OrdFourSimplex) : kˣ :=
  b.toFun (l ξ.face0.face3) (l ξ.face2.face1) * (b.toFun (l ξ.face0.face3) (l ξ.face0.face1))⁻¹

include B in
/-- A labelling with a basis vector on a tetrahedron `a < b < c < d` satisfies
`l(abc) + l(acd) = l(abd) + l(bcd)` there. -/
theorem add_eq_of_index_pointed (τ : K.OrdTetrahedron) (i : ι l τ) :
    l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0 := by
  by_contra h
  exact (B l τ).ne_zero i (Pointed.eq_zero_of_deg_ne _ h)

open Classical in
/-- The symbol of a 4-simplex `0 < 1 < 2 < 3 < 4` in a state of the pointed category, for a
ribbon structure for which all objects have the dimension `1`: the product of the scalars
of the basis vectors of the tetrahedra `0123`, `0134`, `1234`, of the inverse scalars of
those of `0124`, `0234` and of the crossings `b(l₁₂₃, l₀₃₄) b(l₁₂₃, l₁₃₄)⁻¹`; for a 4-simplex
that is not positive the scalars and the crossings are inverted. -/
theorem symbol_pointed {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)} (hθ : IsRibbon θ)
    (hd : ∀ x : Pointed b, ribbonScalarDim k θ x = 1) (ξ : K.OrdFourSimplex)
    (positive : Prop) :
    symbol k θ Pointed.mk B l s ξ positive =
      ((if positive then
          pointedScalar B l s ξ.face4 * pointedScalar B l s ξ.face2 *
            pointedScalar B l s ξ.face0 * (pointedScalar B l s ξ.face3)⁻¹ *
            (pointedScalar B l s ξ.face1)⁻¹
        else (pointedScalar B l s ξ.face4 * pointedScalar B l s ξ.face2 *
            pointedScalar B l s ξ.face0 * (pointedScalar B l s ξ.face3)⁻¹ *
            (pointedScalar B l s ξ.face1)⁻¹)⁻¹ : kˣ) : k) *
        ((if positive then labelCrossing b l ξ else (labelCrossing b l ξ)⁻¹ : kˣ) : k) := by
  have hdual : ∀ τ : K.OrdTetrahedron,
      Pointed.scalar (ᘁ((dualVector k θ (B l τ) (s τ))ᘁ) :
        (Pointed.mk (l τ.face2) : Pointed b) ⊗ Pointed.mk (l τ.face0) ⟶
          Pointed.mk (l τ.face3) ⊗ Pointed.mk (l τ.face1)) =
        (((pointedScalar B l s τ)⁻¹ : kˣ) : k) := fun τ => by
    rw [leftAdjointMate_rightAdjointMate,
      scalar_dualVector_pointed θ (B l τ) (by rw [hd]; exact one_ne_zero), hd, mul_one,
      Units.val_inv_eq_inv_val]
    rfl
  unfold symbol
  split_ifs with h
  · refine (scalar_network θ _ _ _ _ _).trans ?_
    change (pointedScalar B l s ξ.face4 : k) * (pointedScalar B l s ξ.face2 : k) *
        (pointedScalar B l s ξ.face0 : k) *
        Pointed.scalar (ᘁ((dualVector k θ (B l ξ.face3) (s ξ.face3))ᘁ) :
          (Pointed.mk (l ξ.face3.face2) : Pointed b) ⊗ Pointed.mk (l ξ.face3.face0) ⟶
            Pointed.mk (l ξ.face3.face3) ⊗ Pointed.mk (l ξ.face3.face1)) *
        Pointed.scalar (ᘁ((dualVector k θ (B l ξ.face1) (s ξ.face1))ᘁ) :
          (Pointed.mk (l ξ.face1.face2) : Pointed b) ⊗ Pointed.mk (l ξ.face1.face0) ⟶
            Pointed.mk (l ξ.face1.face3) ⊗ Pointed.mk (l ξ.face1.face1)) *
        ((labelCrossing b l ξ : kˣ) : k) *
        ribbonScalarDim k θ ((Pointed.mk (l ξ.face4.face3) : Pointed b) ⊗
          Pointed.mk (l ξ.face4.face1) ⊗ Pointed.mk (l ξ.face2.face1)) = _
    rw [hdual, hdual, hd]
    push_cast
    ring
  · refine (scalar_networkMirror θ hθ _ _ _ _ _).trans ?_
    change (pointedScalar B l s ξ.face1 : k) * (pointedScalar B l s ξ.face3 : k) *
        Pointed.scalar (ᘁ((dualVector k θ (B l ξ.face0) (s ξ.face0))ᘁ) :
          (Pointed.mk (l ξ.face0.face2) : Pointed b) ⊗ Pointed.mk (l ξ.face0.face0) ⟶
            Pointed.mk (l ξ.face0.face3) ⊗ Pointed.mk (l ξ.face0.face1)) *
        Pointed.scalar (ᘁ((dualVector k θ (B l ξ.face2) (s ξ.face2))ᘁ) :
          (Pointed.mk (l ξ.face2.face2) : Pointed b) ⊗ Pointed.mk (l ξ.face2.face0) ⟶
            Pointed.mk (l ξ.face2.face3) ⊗ Pointed.mk (l ξ.face2.face1)) *
        Pointed.scalar (ᘁ((dualVector k θ (B l ξ.face4) (s ξ.face4))ᘁ) :
          (Pointed.mk (l ξ.face4.face2) : Pointed b) ⊗ Pointed.mk (l ξ.face4.face0) ⟶
            Pointed.mk (l ξ.face4.face3) ⊗ Pointed.mk (l ξ.face4.face1)) *
        (((labelCrossing b l ξ)⁻¹ : kˣ) : k) *
        ribbonScalarDim k θ ((Pointed.mk (l ξ.face4.face3) : Pointed b) ⊗
          Pointed.mk (l ξ.face4.face1) ⊗ Pointed.mk (l ξ.face2.face1)) = _
    rw [hdual, hdual, hdual, hd]
    push_cast
    simp only [mul_inv, inv_inv]
    ring

end Symbol

section Triangulation

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G) →
    T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
  (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace (Pointed.mk : G → Pointed b) l τ))

/-- Over an oriented triangulation of dimension four, with `P` the set of the 4-simplices of
sign `1`, the scalars of the basis vectors cancel in the product of the symbols of a state
of the pointed category, taken as positive on `P`, for a ribbon structure with all
dimensions `1`: what remains is the product of the crossings
`b(l₁₂₃, l₀₃₄) b(l₁₂₃, l₁₃₄)⁻¹`, inverted on the 4-simplices outside `P`. -/
theorem finprod_symbol_pointed (oT : T.Orientation 4)
    (P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1)
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G) (s : ∀ τ, ι l τ)
    {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)} (hθ : IsRibbon θ)
    (hd : ∀ x : Pointed b, ribbonScalarDim k θ x = 1) :
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        symbol k θ Pointed.mk B l s ξ (ξ ∈ P) =
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        ((open Classical in
          if ξ ∈ P then labelCrossing b l ξ else (labelCrossing b l ξ)⁻¹ : kˣ) : k) := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  simp_rw [symbol_pointed B l s hθ hd]
  have h := congrArg (Units.coeHom k) (finprod_dumbbell_eq_one oT P hP (pointedScalar B l s))
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h
  rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  change (∏ᶠ ξ, Units.coeHom k _) * _ = _
  rw [h, one_mul]

end Triangulation

section SimplexBoundary

open simplexBoundaryB TriangulationB.simplexBoundaryB

variable {ι : (simplexBoundaryB.complex.OrdTriangle → G) →
    simplexBoundaryB.complex.OrdTetrahedron → Type*}
  (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace (Pointed.mk : G → Pointed b) l τ))

/-- The colouring, for bases of the spaces of morphisms `g ⊗ h ⟶ g + h` chosen freely, with
the labels `l` on the triangles and the label `l(bcd) + l(abd)` on a tetrahedron
`a < b < c < d`, for a labelling with `l(abc) + l(acd) = l(abd) + l(bcd)`. -/
noncomputable def colouringOfLabels (b : Bicharacter G k)
    (l : simplexBoundaryB.complex.OrdTriangle → G)
    (hl : ∀ τ : simplexBoundaryB.complex.OrdTetrahedron,
      l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0) :
    Colouring simplexBoundaryB.complex G fun x y z : G =>
      Module.Free.ChooseBasisIndex k ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z) :=
  ⟨l, fun τ => l τ.face0 + l τ.face2,
    fun _ => Classical.choice (nonempty_index_pointed
      (fun x y z : G => Module.Free.chooseBasis k
        ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z)) rfl),
    fun τ => Classical.choice (nonempty_index_pointed
      (fun x y z : G => Module.Free.chooseBasis k
        ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z))
      ((add_comm _ _).trans ((hl τ).trans (add_comm _ _))))⟩

open Classical in
/-- Over the boundary of the 5-simplex, with `P` the set of the 4-simplices of sign `1`, the
product of the crossings `b(l₁₂₃, l₀₃₄) b(l₁₂₃, l₁₃₄)⁻¹` of the six 4-simplices, inverted on
those outside `P`, is `1` for every labelling with `l(abc) + l(acd) = l(abd) + l(bcd)`. -/
theorem finprod_labelCrossing_simplexBoundary (P : Set simplexBoundaryB.complex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
      (∀ i, t.vertex i = ξ.toFun i) ∧ (orientation 4).sign t = 1)
    (l : simplexBoundaryB.complex.OrdTriangle → G)
    (hl : ∀ τ : simplexBoundaryB.complex.OrdTetrahedron,
      l τ.face3 + l τ.face1 = l τ.face2 + l τ.face0) :
    ∏ᶠ ξ : simplexBoundaryB.complex.OrdFourSimplex,
      (if ξ ∈ P then labelCrossing b l ξ else (labelCrossing b l ξ)⁻¹) = 1 :=
  (finprod_crossing_pointed
    (fun x y z : G => Module.Free.chooseBasis k
      ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z))
    (orientation 4) P hP (colouringOfLabels b l hl)).symm.trans
    (simplexBoundaryB.finprod_crossing
      (fun x y z : G => Module.Free.chooseBasis k
        ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z))
      P hP (colouringOfLabels b l hl))

include B in
/-- Over the boundary of the 5-simplex, oriented by the signs `(-1) ^ a`, the product of the
symbols of the pointed category with the ribbon structure of its quadratic form is `1` for
every state. -/
theorem finprod_symbol_simplexBoundary_pointed
    (l : simplexBoundaryB.complex.OrdTriangle → G) (s : ∀ τ, ι l τ) :
    ∏ᶠ ξ : simplexBoundaryB.complex.OrdFourSimplex,
      symbol k (Pointed.quadraticTwist b) Pointed.mk B l s ξ
        (∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
          (∀ i, t.vertex i = ξ.toFun i) ∧ (orientation 4).sign t = 1) = 1 := by
  have hP : ∀ ξ : simplexBoundaryB.complex.OrdFourSimplex,
      ξ ∈ {ξ : simplexBoundaryB.complex.OrdFourSimplex |
        ∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
          (∀ i, t.vertex i = ξ.toFun i) ∧ (orientation 4).sign t = 1} ↔
      ∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
        (∀ i, t.vertex i = ξ.toFun i) ∧ (orientation 4).sign t = 1 := fun _ => Iff.rfl
  refine (finprod_symbol_pointed (T := TriangulationB.simplexBoundaryB 4) B (orientation 4) _ hP
    l s (Pointed.isRibbon_quadraticTwist b) (Pointed.ribbonScalarDim_quadraticTwist b)).trans ?_
  have h := congrArg (Units.coeHom k) (finprod_labelCrossing_simplexBoundary (b := b) _ hP l
    fun τ => add_eq_of_index_pointed B l τ (s τ))
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h
  exact h

include B in
/-- The boundary of the 5-simplex has `|G| ^ 10` states for the pointed category of a finite
abelian group `G`: the labellings `l` of the triangles with
`l(abc) + l(acd) = l(abd) + l(bcd)` on every tetrahedron `a < b < c < d`, each with one
basis vector on every tetrahedron. -/
theorem natCard_state_simplexBoundary_pointed [Finite G] :
    Nat.card (Σ l : simplexBoundaryB.complex.OrdTriangle → G, ∀ τ, ι l τ) = Nat.card G ^ 10 := by
  have hsub : ∀ l τ, Subsingleton (ι l τ) := fun l τ => subsingleton_index_pointed (B l τ)
  let B' := fun x y z : G => Module.Free.chooseBasis k
    ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z)
  rw [← simplexBoundaryB.natCard_colouring B']
  refine Nat.card_eq_of_bijective
    (fun p => colouringOfLabels b p.1 fun τ => add_eq_of_index_pointed B p.1 τ (p.2 τ)) ⟨?_, ?_⟩
  · rintro ⟨l, s⟩ ⟨l', s'⟩ h
    obtain rfl : l = l' := congrArg Colouring.face h
    exact congrArg _ (funext fun τ => Subsingleton.elim _ _)
  · intro c
    have hc : ∀ τ : simplexBoundaryB.complex.OrdTetrahedron,
        c.face τ.face3 + c.face τ.face1 = c.face τ.face2 + c.face τ.face0 := fun τ =>
      (add_comm _ _).trans ((face_add_face_pointed B' c τ).symm.trans (add_comm _ _))
    have hne : ∀ τ, Nonempty (ι c.face τ) := fun τ => by
      have : Nontrivial (FusionSpace (Pointed.mk : G → Pointed b) c.face τ) :=
        ⟨⟨0, Pointed.ofScalar 1 (hc τ), fun h0 => zero_ne_one (congrArg Pointed.scalar h0)⟩⟩
      exact (B c.face τ).index_nonempty
    exact ⟨⟨c.face, fun τ => Classical.choice (hne τ)⟩, eq_of_face_eq_pointed B' rfl⟩

end SimplexBoundary

end IsInvariantValue

end CraneYetter
