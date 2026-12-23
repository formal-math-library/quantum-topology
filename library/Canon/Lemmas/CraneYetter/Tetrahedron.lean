/-
The colourings of one tetrahedron and the sum of a weight of the labels over them.
-/
import Canon.CraneYetter.Colouring
import Canon.Lemmas.CraneYetter.Colouring
import Canon.Lemmas.TensorCat.FusionDimSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.SimplicialComplex.OrdFourSimplex
import Canon.Triangulation.Basic
import Canon.Triangulation.Simplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sums over the colourings of one tetrahedron

A colouring of a complex with ordered vertices labels the triangles and the tetrahedra and
gives every tetrahedron two indices of bases of coupling spaces. A weight that depends on the
labels alone is summed over the colourings by counting the indices.

* `CraneYetter.finsum_colouring_labels`: the sum over the colourings of a function of the
  labels is the sum over the labellings of the function times the number of choices of
  indices.
* `CraneYetter.tetrahedron.complex`: the complex of one tetrahedron, the non-empty sets of
  the vertices `0, 1, 2, 3`; it has four vertices, six edges, four triangles, one tetrahedron
  and no 4-simplex.
* `CraneYetter.tetrahedron.orientation`: a triangulation by one tetrahedron has no 4-simplex,
  so the empty family of signs is an orientation of it in dimension four.
* `CraneYetter.tetrahedron.finsum_colouring`: over the colourings of one tetrahedron, the sum
  of `A ∏_σ w(c σ) ∏_τ u(c τ)` is `A ∑_t u(t) (∑_{p,r} n(p, r, t) w(p) w(r))²`, where
  `n(p, r, t)` is the number of indices of the basis of the coupling space of `p`, `r`, `t`.
* `CraneYetter.tetrahedron.finsum_colouring_of_isRibbon`: for a braided fusion category over
  an algebraically closed field with a ribbon structure, simple objects `S a` in the classes
  `a` and the dimensions `d(S a)` as the weights of the triangles, this is
  `A N² ∑_t u(t) d(S t)²` with `N = ∑_a d(S a)²`, because
  `∑_{p,r} dim Hom(S p ⊗ S r, S t) d(S p) d(S r) = N d(S t)`.
-/

namespace CraneYetter

open PreAbstractSimplicialComplex

section Labels

variable {V : Type*} [LinearOrder V] [Finite V] (K : PreAbstractSimplicialComplex V)
  {I : Type*} [Finite I] {ι : I → I → I → Type*} [∀ a b c, Finite (ι a b c)]
  {M : Type*} [AddCommMonoid M]

/-- The sum over the colourings of a complex of a function of the labels of the triangles and
of the tetrahedra: the sum over these labels of the function, taken as often as there are
choices of the two indices on every tetrahedron. -/
theorem finsum_colouring_labels (g : (K.OrdTriangle → I) → (K.OrdTetrahedron → I) → M) :
    ∑ᶠ c : Colouring K I ι, g c.face c.tet =
      ∑ᶠ (f : K.OrdTriangle → I) (t : K.OrdTetrahedron → I),
        ((∏ᶠ τ, Nat.card (ι (f τ.face0) (f τ.face2) (t τ))) *
          ∏ᶠ τ, Nat.card (ι (f τ.face1) (f τ.face3) (t τ))) • g f t := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite K.OrdTriangle
  have := Fintype.ofFinite K.OrdTetrahedron
  have := fun a b c => Fintype.ofFinite (ι a b c)
  change ∑ᶠ c : (Σ (face : K.OrdTriangle → I) (tet : K.OrdTetrahedron → I),
    (∀ τ : K.OrdTetrahedron, ι (face τ.face0) (face τ.face2) (tet τ)) ×
      (∀ τ : K.OrdTetrahedron, ι (face τ.face1) (face τ.face3) (tet τ))), g c.1 c.2.1 = _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_sigma, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ∑ _y : (∀ τ : K.OrdTetrahedron, ι (f τ.face0) (f τ.face2) (t τ)) ×
      (∀ τ : K.OrdTetrahedron, ι (f τ.face1) (f τ.face3) (t τ)), g f t = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  simp only [Nat.card_eq_fintype_card]

end Labels

namespace tetrahedron

/-- The complex of one tetrahedron: the non-empty sets of the vertices `0, 1, 2, 3`. -/
abbrev complex : PreAbstractSimplicialComplex (Fin 4) :=
  (⊤ : AbstractSimplicialComplex (Fin 4)).toPreAbstractSimplicialComplex

/-- The tetrahedron `0 < 1 < 2 < 3`. -/
def tet : complex.OrdTetrahedron :=
  ⟨(0, 1, 2, 3), by decide, by decide, by decide, Finset.insert_nonempty _ _⟩

/-- The face of the tetrahedron that omits the vertex `i`. -/
def tri (i : Fin 4) : complex.OrdTriangle :=
  ![tet.face0, tet.face1, tet.face2, tet.face3] i

/-- The vertex that a triple `x < y < z` of vertices of the tetrahedron omits. -/
def omitted (x y z : Fin 4) : Fin 4 :=
  if x = 1 then 0 else if y = 2 then 1 else if z = 3 then 2 else 3

/-- The triangle that omits the vertex omitted by `x < y < z` has the vertices `x`, `y`, `z`. -/
theorem tri_omitted : ∀ x y z : Fin 4, x < y → y < z → (tri (omitted x y z)).1 = (x, y, z) := by
  decide

/-- The vertices of the triangle that omits the vertex `i` omit `i`. -/
theorem omitted_tri : ∀ i : Fin 4, omitted (tri i).1.1 (tri i).1.2.1 (tri i).1.2.2 = i := by
  decide

/-- The four triangles of the tetrahedron, by the vertex that they omit. -/
def triEquiv : Fin 4 ≃ complex.OrdTriangle where
  toFun := tri
  invFun σ := omitted σ.1.1 σ.1.2.1 σ.1.2.2
  left_inv := omitted_tri
  right_inv σ := Subtype.ext (tri_omitted _ _ _ σ.2.1 σ.2.2.1)

instance : Unique complex.OrdTetrahedron where
  default := tet
  uniq τ := by
    have key : ∀ w x y z : Fin 4, w < x → x < y → y < z → (w, x, y, z) = (0, 1, 2, 3) := by
      decide
    exact Subtype.ext (key _ _ _ _ τ.2.1 τ.2.2.1 τ.2.2.2.1)

instance : IsEmpty complex.OrdFourSimplex :=
  ⟨fun ξ => by
    have key : ∀ a b c d e : Fin 4, a < b → b < c → c < d → d < e → False := by decide
    exact key _ _ _ _ _ ξ.2.1 ξ.2.2.1 ξ.2.2.2.1 ξ.2.2.2.2.1⟩

/-- The tetrahedron has four vertices. -/
theorem ncard_vertices :
    Set.ncard {v : Fin 4 | ({v} : Finset (Fin 4)) ∈ complex.faces} = 4 := by
  have h : {v : Fin 4 | ({v} : Finset (Fin 4)) ∈ complex.faces} = Set.univ :=
    Set.eq_univ_of_forall fun v => Finset.singleton_nonempty v
  rw [h, Set.ncard_univ, Nat.card_fin]

/-- The tetrahedron has six edges. -/
theorem natCard_ordEdge : Nat.card complex.OrdEdge = 6 := by
  have e : complex.OrdEdge ≃ {p : Fin 4 × Fin 4 // p.1 < p.2} :=
    { toFun := fun e => ⟨e.1, e.2.1⟩
      invFun := fun p => ⟨p.1, p.2, Finset.insert_nonempty _ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

section Orientation

variable {X : Type*} [TopologicalSpace X]
  (h : (⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization ≃ₜ X)

/-- A triangulation by one tetrahedron has no 4-simplex. -/
instance isEmpty_simplex_four : IsEmpty ((TriangulationB.ofHomeomorph ⊤ h).Simplex 4) :=
  ⟨fun s => by
    have h5 : s.1.card ≤ Fintype.card (Fin 4) := Finset.card_le_univ s.1
    rw [s.2.2, Fintype.card_fin] at h5
    exact absurd h5 (by decide)⟩

/-- The orientation of dimension four of a triangulation by one tetrahedron: it has no
4-simplex, so there is no sign to choose. -/
def orientation : (TriangulationB.ofHomeomorph ⊤ h).Orientation 4 where
  sign s := isEmptyElim s
  boundary_eq_zero _ _ := finsum_of_isEmpty _

end Orientation

section Sum

variable {I : Type*} [Finite I] {ι : I → I → I → Type*} [∀ a b c, Finite (ι a b c)]
  {k : Type*} [CommSemiring k]

/-- The functions on the four triangles of the tetrahedron, as the pairs of their values on
the triangles that omit the vertices `0` and `2` and on those that omit `1` and `3`. -/
def faceEquiv (I : Type*) : (complex.OrdTriangle → I) ≃ (I × I) × (I × I) where
  toFun f := ((f (tri 0), f (tri 2)), (f (tri 1), f (tri 3)))
  invFun p σ := ![p.1.1, p.2.1, p.1.2, p.2.2] (triEquiv.symm σ)
  left_inv f := funext fun σ => by
    obtain ⟨i, rfl⟩ := triEquiv.surjective σ
    change ![f (tri 0), f (tri 1), f (tri 2), f (tri 3)] (triEquiv.symm (triEquiv i)) =
      f (triEquiv i)
    rw [Equiv.symm_apply_apply]
    fin_cases i <;> rfl
  right_inv p := by
    have h : ∀ i, triEquiv.symm (tri i) = i := triEquiv.symm_apply_apply
    simp only [h]
    rfl

omit [Finite I] in
/-- The values on the four triangles of the function with given values. -/
theorem faceEquiv_symm_apply (p : (I × I) × (I × I)) :
    (faceEquiv I).symm p (tri 0) = p.1.1 ∧ (faceEquiv I).symm p (tri 1) = p.2.1 ∧
      (faceEquiv I).symm p (tri 2) = p.1.2 ∧ (faceEquiv I).symm p (tri 3) = p.2.2 :=
  ⟨congrArg ![p.1.1, p.2.1, p.1.2, p.2.2] (triEquiv.symm_apply_apply 0),
    congrArg ![p.1.1, p.2.1, p.1.2, p.2.2] (triEquiv.symm_apply_apply 1),
    congrArg ![p.1.1, p.2.1, p.1.2, p.2.2] (triEquiv.symm_apply_apply 2),
    congrArg ![p.1.1, p.2.1, p.1.2, p.2.2] (triEquiv.symm_apply_apply 3)⟩

/-- The sum over the colourings of one tetrahedron of a weight that is a product of a
constant, of factors `w` of the labels of the four triangles, of a factor `u` of the label of
the tetrahedron and of factors of the 4-simplices, of which there are none: the sum over the
label `t` of the tetrahedron of `u t` times the square of the sum of `w p * w r` over the
labels `p`, `r` of two triangles, counted as often as there are indices of the basis of the
coupling space of `p`, `r`, `t`. -/
theorem finsum_colouring (A : k) (w u : I → k)
    (F : Colouring complex I ι → complex.OrdFourSimplex → k) :
    ∑ᶠ c : Colouring complex I ι,
        A * (∏ᶠ σ : complex.OrdTriangle, w (c.face σ)) *
          (∏ᶠ τ : complex.OrdTetrahedron, u (c.tet τ)) *
          ∏ᶠ ξ : complex.OrdFourSimplex, F c ξ =
      A * ∑ᶠ t : I, u t * (∑ᶠ (p : I) (r : I), (Nat.card (ι p r t) : k) * (w p * w r)) ^ 2 := by
  classical
  have := Fintype.ofFinite I
  have : Fintype complex.OrdTriangle := Fintype.ofEquiv (Fin 4) triEquiv
  let g : (complex.OrdTriangle → I) → (complex.OrdTetrahedron → I) → k := fun f t =>
    A * (∏ᶠ σ : complex.OrdTriangle, w (f σ)) * (∏ᶠ τ : complex.OrdTetrahedron, u (t τ))
  have hg : ∀ c : Colouring complex I ι,
      A * (∏ᶠ σ : complex.OrdTriangle, w (c.face σ)) *
          (∏ᶠ τ : complex.OrdTetrahedron, u (c.tet τ)) *
          ∏ᶠ ξ : complex.OrdFourSimplex, F c ξ = g c.face c.tet := fun c => by
    rw [finprod_of_isEmpty (α := complex.OrdFourSimplex), mul_one]
  have hw : ∀ f : complex.OrdTriangle → I, ∏ᶠ σ : complex.OrdTriangle, w (f σ) =
      w (f (tri 0)) * w (f (tri 1)) * w (f (tri 2)) * w (f (tri 3)) := fun f => by
    rw [← finprod_comp_equiv triEquiv, finprod_eq_prod_of_fintype, Fin.prod_univ_four]
    rfl
  have h0 : (default : complex.OrdTetrahedron).face0 = tri 0 := rfl
  have h1 : (default : complex.OrdTetrahedron).face1 = tri 1 := rfl
  have h2 : (default : complex.OrdTetrahedron).face2 = tri 2 := rfl
  have h3 : (default : complex.OrdTetrahedron).face3 = tri 3 := rfl
  rw [finsum_congr hg, finsum_colouring_labels complex g]
  simp only [g, finprod_unique, hw, h0, h1, h2, h3, finsum_eq_sum_of_fintype]
  rw [← (faceEquiv I).symm.sum_comp]
  simp only [← (Equiv.funUnique complex.OrdTetrahedron I).symm.sum_comp,
    (faceEquiv_symm_apply _).1, (faceEquiv_symm_apply _).2.1, (faceEquiv_symm_apply _).2.2.1,
    (faceEquiv_symm_apply _).2.2.2]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, sq, ← Fintype.sum_prod_type' (f := fun p r =>
    (Nat.card (ι p r t) : k) * (w p * w r)), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.funUnique_symm_apply, uniqueElim_default, nsmul_eq_mul, Nat.cast_mul]
  ring

end Sum

section Fusion

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- For a braided fusion category over an algebraically closed field with a ribbon structure
`θ`, a simple object `S a` in each class `a` of simple objects and bases `B` of the spaces of
morphisms `S a ⊗ S b ⟶ S c`: the sum over the colourings of one tetrahedron of the weight
`A ∏_σ d(S (c σ)) ∏_τ u(c τ)`, with the dimensions `d` with respect to `θ` on the triangles
and any factor `u` on the tetrahedron, is `A N² ∑_t u(t) d(S t)²`, where `N = ∑_a d(S a)²`. -/
theorem finsum_colouring_of_isRibbon (hθ : IsRibbon θ) {S : SimpleClass C → C}
    (hS : ∀ a, Nonempty (S a ≅ a.out))
    {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
    (B : ∀ a b c : SimpleClass C, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) (A : k)
    (u : SimpleClass C → k)
    (F : Colouring complex (SimpleClass C) ι → complex.OrdFourSimplex → k) :
    ∑ᶠ c : Colouring complex (SimpleClass C) ι,
        A * (∏ᶠ σ : complex.OrdTriangle, ribbonScalarDim k θ (S (c.face σ))) *
          (∏ᶠ τ : complex.OrdTetrahedron, u (c.tet τ)) *
          ∏ᶠ ξ : complex.OrdFourSimplex, F c ξ =
      A * (∑ᶠ a : SimpleClass C, ribbonScalarDim k θ (S a) ^ 2) ^ 2 *
        ∑ᶠ t : SimpleClass C, u t * ribbonScalarDim k θ (S t) ^ 2 := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := fun a b c : SimpleClass C => Module.Finite.finite_basis (B a b c)
  rw [finsum_colouring A (fun a => ribbonScalarDim k θ (S a)) u F]
  have key : ∀ t : SimpleClass C,
      ∑ᶠ (p : SimpleClass C) (r : SimpleClass C), (Nat.card (ι p r t) : k) *
          (ribbonScalarDim k θ (S p) * ribbonScalarDim k θ (S r)) =
        (∑ᶠ a : SimpleClass C, ribbonScalarDim k θ (S a) ^ 2) * ribbonScalarDim k θ (S t) :=
    fun t => by
      simp only [finsum_eq_sum_of_fintype, ← Module.finrank_eq_nat_card_basis (B _ _ t)]
      exact sum_sum_finrank_tensor_hom_mul_ribbonScalarDim k hθ hS (S t)
  simp only [key]
  rw [mul_assoc, mul_finsum (fun t => u t * ribbonScalarDim k θ (S t) ^ 2)]
  exact congrArg (A * ·) (finsum_congr fun t => by ring)

end Fusion

end tetrahedron

end CraneYetter
