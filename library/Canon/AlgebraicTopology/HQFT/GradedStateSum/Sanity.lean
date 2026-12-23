/-
Tests for the state sum of a graded spherical category with holonomies.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Lemmas.FiniteGauge.LensStateSum
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Lines
import Canon.Lemmas.Triangulation.LensSingularManifold
import Canon.Lemmas.StateSum.VecGLines
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.StateSum.Invariant.Sanity
import Canon.StateSum.ManifoldInvariant.Sanity
import Canon.Lemmas.Triangulation.SimplexBoundaryColouring
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily
import Canon.Lemmas.Triangulation.CoverLift
import Canon.Lemmas.DefectTQFT.StateSum.NeutralSphere
import Canon.Lemmas.TensorCat.VecG.FunctorCommutator

/-!
# Tests for the state sum of a graded spherical category

* Orientations: the signs of the oriented tangent spaces are the signs one started with.
* For `Vec_G^θ` graded by `G` and any representatives the state sum is the product of
  `θ(α₂₃⁻¹, α₁₂⁻¹, α₀₁⁻¹) ^ ε` over the tetrahedra when `α` multiplies along the triangles, and
  zero otherwise, whatever the number of vertices.  So it is `1` for a flat connection with
  values in a non-abelian group, and a third root of unity that is not real on the lens space
  `L(3, 1)`: the direction of the edges and the orientation enter.
* For the trivial group it is the state sum of Barrett and Westbury for the opposite signs, the
  Dijkgraaf–Witten sum of graded vector spaces, `-i / √3` on `L(3, 1)`.
* The space of a triangle vanishes unless its holonomies multiply as those of a map do, and
  does not vanish for graded lines when they do, in any group.
* Holonomies multiply around the triangles, with concatenation of loops as product.
* The 3-sphere with a map homotopic to the constant one has the invariant `dim(C₁)⁻¹` for every
  category and either orientation, whatever the dimensions of the simple objects: `1 / |ker p|`
  for graded vector spaces graded along a surjection `p`, for instance `1 / 2` for `ℤ/4 → ℤ/2`.
* On a manifold triangulated as the lens space `L(3, 1)` the invariant is
  `exp (-2 π i / 3)` for holonomies in `ℤ/3` and `-i / √3` for the trivial group: the invariant
  itself sees the orientation and the direction of the edges.
* With an empty degree the sum changes when the map moves a vertex round a loop: simple objects
  in every degree are needed.
* A manifold with a map has at most one invariant; for graded vector spaces the 3-sphere and the
  empty manifold have the invariant `1` and no other; Euclidean space and a category with
  `dim(C₁) = 0` have none.
* The 3-sphere sent to a point of `Bool` other than the base point has no invariant: the map that
  sends the vertices to the base point must be homotopic to the given one.
* The lines of a group, without their direct sums, give no manifold an invariant.
-/

noncomputable section

namespace HQFT

universe u v w v' u₁

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

namespace GradedStateSumSanity

section Orientation

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] (o : ManifoldOrientation I M)

/-- The signs of the oriented tangent spaces with respect to the standard orientation of the
model space are the signs one started with. -/
theorem sign_toOrientation (m : M) :
    o.toOrientation.sign (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation) m =
        ((o.sign m : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or (o.sign m) with h | h
  · rw [Manifold.Orientation.sign_of_eq (if_pos h), h]
    simp
  · rw [Manifold.Orientation.sign, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    refine if_neg fun he => ?_
    have h' : ¬ o.sign m = 1 := by rw [h]; decide
    exact Module.Ray.ne_neg_self _ (he.symm.trans (if_neg h'))

/-- Reversed signs give the reversed orientation. -/
theorem toOrientation_reverse (m : M) :
    o.reverse.toOrientation.toFun m = -o.toOrientation.toFun m := by
  rcases Int.units_eq_one_or (o.sign m) with h | h <;>
    simp [ManifoldOrientation.toOrientation, ManifoldOrientation.reverse, h,
      show (-1 : ℤˣ) ≠ 1 by decide] <;>
    first | rfl | exact (@neg_neg (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) _) _ _).symm

end Orientation

section VecG

variable {k : Type w} [Field k] {G : Type v} [Group G] [Finite G]
  {θ : groupCohomology.mulCocycles₃ G kˣ}

omit [Finite G] in
/-- An object with one basis vector is isomorphic to the line of its degree. -/
theorem nonempty_iso_single {Y : VecG k θ} {g : G} (a : Y.ι) (ha : ∀ b, b = a)
    (hg : Y.deg a = g) : Nonempty (Y ≅ VecG.single k θ g) := by
  subst hg
  refine ⟨⟨VecG.proj Y a, VecG.incl Y a, ?_, VecG.incl_proj Y a⟩⟩

  have : Subsingleton Y.ι := ⟨fun b c => (ha b).trans (ha c).symm⟩
  rw [← VecG.proj_incl_total Y]
  exact (Fintype.sum_subsingleton (fun b => VecG.proj Y b ≫ VecG.incl Y b) a).symm

variable (k θ) in
/-- Representatives of the simple objects of each degree of `Vec_G^θ` graded by `G`. -/
abbrev IsLines (n : G → ℕ) (S : ∀ a, Fin (n a) → VecG k θ) : Prop :=
  ∀ a, (VecG.gradingOfHom (k := k) (ω := θ) (MonoidHom.id G)).IsRepresentativeSimples k a (S a)

omit [Finite G] in
theorem exists_unique_line {n : G → ℕ} {S : ∀ a, Fin (n a) → VecG k θ} (h : IsLines k θ n S)
    (a : G) : ∃ i : Fin (n a), (∀ j, j = i) ∧ Nonempty (S a i ≅ VecG.single k θ a) := by
  obtain ⟨e, he⟩ := VecG.exists_equiv_fibre (MonoidHom.id G) a (h a)
  refine ⟨e.symm ⟨a, rfl⟩, fun j => (e.eq_symm_apply).2 (Subtype.ext (e j).2), ?_⟩
  obtain ⟨⟨b, hb⟩, hdeg⟩ := he (e.symm ⟨a, rfl⟩)
  exact nonempty_iso_single b hb ((hdeg b).trans (by rw [e.apply_symm_apply]))

variable {M : Type u} [TopologicalSpace M] {T : TriangulationB M}

open Classical in
/-- **The value for twisted graded vector spaces.**  The state sum is the product over the
tetrahedra of `θ(α₂₃⁻¹, α₁₂⁻¹, α₀₁⁻¹)`, inverted on the negative ones, when the holonomies
multiply along the triangles, and zero otherwise. -/
theorem gradedStateSum_vecG {n : G → ℕ} {S : ∀ a, Fin (n a) → VecG k θ} (h : IsLines k θ n S)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (oT : T.Orientation 3)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    gradedStateSum k n S (fun a i => (h a).end_scalar i) T oT α =
      ∏ᶠ t : T.Simplex 3, if t.IsFlat (α ∘ T.ordEdgeEquiv.symm) then
        ((θ.1 (α (T.ordEdgeEquiv.symm (t.edge 2 3 (by decide))))⁻¹
            (α (T.ordEdgeEquiv.symm (t.edge 1 2 (by decide))))⁻¹
            (α (T.ordEdgeEquiv.symm (t.edge 0 1 (by decide))))⁻¹ ^
          ((oT.sign t : ℤˣ) : ℤ) : kˣ) : k)
      else 0 := by
  choose i hi hiso using exists_unique_line h
  let : ∀ a : G, Unique (Fin (n a)) := fun a => ⟨⟨i a⟩, hi a⟩
  have hdim : ∀ a j, StateSum.sphericalTrace k (S a j) (𝟙 _) = 1 := fun a j => by
    rw [StateSum.sphericalTrace_id, hi a j, PivotalCategoryB.scalarDim_eq_of_iso k (hiso a).some,
      VecG.scalarDim_eq]
    simp
  have hK1 : PivotalCategoryB.categoryDim k (S 1) = 1 := by
    rw [PivotalCategoryB.categoryDim, finsum_unique, ← StateSum.sphericalTrace_id, hdim, one_pow]
  unfold gradedStateSum
  rw [finsum_unique, hK1, inv_one, one_pow, one_mul]
  simp only [Pi.default_apply, hdim, finprod_one, mul_one]
  refine (VecG.simplicialInvariant_lines hK oT.negSigns (fun a => S a (i a))
    (fun a => (h a).end_scalar _) (fun a => (hiso a).some) fun d => (α d)⁻¹).trans ?_
  refine finprod_congr fun t => ?_
  simp only [inv_inv, TriangulationB.Orientation.negSigns, Units.val_neg, neg_neg]
  rfl

/-- **A flat connection of a non-abelian group.**  For the untwisted graded vector spaces and
holonomies `(a i)⁻¹ * a j` on the edges `i < j`, with values in any finite group, the state sum
is `1`, whatever the number of vertices. -/
theorem gradedStateSum_vecG_coboundary {n : G → ℕ} {S : ∀ a, Fin (n a) → VecG k 1}
    (h : IsLines k 1 n S) (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (oT : T.Orientation 3) (a : Fin T.numVertices → G) :
    gradedStateSum k n S (fun a i => (h a).end_scalar i) T oT
      (fun e => (a e.1.1)⁻¹ * a e.1.2) = 1 := by
  rw [gradedStateSum_vecG h hK]
  refine finprod_eq_one_of_forall_eq_one fun t => ?_
  have hedge : ∀ (i j : Fin 4) (hij : i < j),
      (T.ordEdgeEquiv.symm (t.edge i j hij)).1 = (t.vertex i, t.vertex j) := fun i j hij => by
    have hm := t.vertex.strictMono hij
    let e : T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
      ⟨(t.vertex i, t.vertex j), hm, (t.edge i j hij).2.1⟩
    have he : T.ordEdgeEquiv e = t.edge i j hij := Subtype.ext rfl
    rw [← he, Equiv.symm_apply_apply]
  rw [if_pos]
  · rw [show ∀ x y z : G, (1 : groupCohomology.mulCocycles₃ G kˣ).1 x y z = 1 from
      fun _ _ _ => rfl, one_zpow, Units.val_one]
  · simp only [TriangulationB.Simplex.IsFlat, Function.comp_apply, hedge]
    simp [mul_assoc]

end VecG

section EmptyDegree

/-- **Why every degree needs a simple object.**  `Vec` graded by `ℤ/2` with
all objects in the neutral degree has one line there and no simple object in the other degree.
On the boundary of the 4-simplex the holonomies `(a i)⁻¹ * a j` all come from the trivial map by
moving the vertices round loops.  For `a = 1` the state sum is `1`, for `a` non-trivial at one
vertex only it is `0`: without simple objects in every degree it depends on the choice of the
map. -/
theorem gradedStateSum_emptyDegree :
    let n : Multiplicative (ZMod 2) → ℕ := fun b => if b = 1 then 1 else 0
    let S : ∀ b, Fin (n b) → VecG ℂ (1 : groupCohomology.mulCocycles₃ _ ℂˣ) :=
      fun b _ => VecG.single ℂ 1 b
    let z := fun a : Fin (Manifold.sphereTriangulation 3).numVertices → Multiplicative (ZMod 2) =>
      gradedStateSum ℂ n S (fun _ _ => VecG.isSimpleObject_single _)
        (Manifold.sphereTriangulation 3) (Manifold.sphereTriangulationOrientation 3)
        (fun e => (a e.1.1)⁻¹ * a e.1.2)
    z 1 = 1 ∧ z (Function.update 1 (⟨0, by decide⟩ : Fin 5) (Multiplicative.ofAdd 1)) = 0 := by
  intro n S z
  constructor
  · have h : IsLines ℂ 1 (fun _ => 1)
        (fun b _ => VecG.single ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
          b) := fun b =>
      VecG.isRepresentativeSimples_fibre (MonoidHom.id _) Function.surjective_id b
        ⟨fun _ => 0, fun _ => ⟨b, rfl⟩, fun c => Subtype.ext c.2.symm,
          fun _ => Subsingleton.elim _ _⟩
    refine Eq.trans ?_ (gradedStateSum_vecG_coboundary h
      (T := Manifold.sphereTriangulation 3) StateSum.isSingularManifold_simplexBoundary
      (Manifold.sphereTriangulationOrientation 3) 1)
    with_unfolding_all exact rfl
  · let i₀ : Fin (Manifold.sphereTriangulation 3).numVertices := (⟨0, by decide⟩ : Fin 5)
    let i₁ : Fin (Manifold.sphereTriangulation 3).numVertices := (⟨1, by decide⟩ : Fin 5)
    have hmem : ({i₀, i₁} : Finset _) ∈
        (Manifold.sphereTriangulation 3).complex.toPreAbstractSimplicialComplex := by
      exact StateSum.complex_simplexBoundary.symm ▸
        ⟨Finset.insert_nonempty _ _, Finset.card_le_two.trans (by norm_num)⟩
    let e : (Manifold.sphereTriangulation 3).complex.toPreAbstractSimplicialComplex.OrdEdge :=
      ⟨(i₀, i₁), (by decide : (⟨0, _⟩ : Fin 5) < ⟨1, _⟩), hmem⟩
    set a := Function.update (1 : Fin (Manifold.sphereTriangulation 3).numVertices →
      Multiplicative (ZMod 2)) i₀ (Multiplicative.ofAdd 1)
    have he : n ((a e.1.1)⁻¹ * a e.1.2)⁻¹ = 0 := rfl
    have : IsEmpty (∀ e' :
        (Manifold.sphereTriangulation 3).complex.toPreAbstractSimplicialComplex.OrdEdge,
        Fin (n ((a e'.1.1)⁻¹ * a e'.1.2)⁻¹)) :=
      ⟨fun ℓ => (Fin.cast he (ℓ e)).elim0⟩
    show _ * finsum _ = 0
    rw [finsum_of_isEmpty, mul_zero]

end EmptyDegree

section Lens

open LensThreeOne groupCohomology

variable {n : Multiplicative (ZMod 3) → ℕ}
  {S : ∀ a, Fin (n a) → VecG ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle)}

/-- **The orientation and the direction of the edges.**  On the triangulated lens space
`L(3, 1)`, with holonomy minus the table of colours, the graded vector spaces twisted by the
reversed inverse of the cocycle have the state sum `exp (-2 * π * I / 3)`, which is not real. -/
theorem gradedStateSum_lens (h : IsLines ℂ _ n S) :
    gradedStateSum ℂ n S (fun a i => (h a).end_scalar i) triangulation orientation
      (fun e => (gauged 1 0 (triangulation.ordEdgeEquiv e))⁻¹) =
        (((ZMod.toCircle (1 : ZMod 3))⁻¹ : Circle) : ℂ) := by
  have hflat : ∀ t : triangulation.Simplex 3,
      t.IsFlat fun e => gauged (1 : ZMod 3) 0 e :=
    (TriangulationB.forall_isFlat_iff LensThreeOne.isSingularManifold _).2 (gauged 1 0).2
  rw [gradedStateSum_vecG h LensThreeOne.isSingularManifold]
  have hw := prod_cocycle_gauged_zero 1
  rw [if_neg (show (1 : ZMod 3) ≠ 0 by decide)] at hw
  rw [finprod_eq_prod_of_fintype, ← hw, ← Finset.prod_inv_distrib]
  rw [show ∀ f : triangulation.Simplex 3 → Circle, ((∏ t, f t : Circle) : ℂ) = ∏ t, (f t : ℂ) from
    fun f => map_prod Circle.coeHom f _]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [if_pos]
  · simp only [Equiv.apply_symm_apply, inv_inv, Units.val_zpow_eq_zpow_val,
      mulCocycles₃.coe_reverseInv_apply, Circle.coe_inv, Circle.coe_zpow, inv_zpow]
  · obtain ⟨h1, h2, h3, h4⟩ := hflat t
    simp only [TriangulationB.Simplex.IsFlat, Function.comp_apply, Equiv.apply_symm_apply,
      ← mul_inv, h1, h2, h3, h4, and_self]

end Lens

section Trivial

variable {k : Type w} [Field k] {C : Type v} [Category.{v'} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {G : Type*} [Group G] [Subsingleton G] {M : Type u} [TopologicalSpace M] {T : TriangulationB M}

/-- **The trivial group.**  When the group is trivial the state sum is the Turaev–Viro state sum
of Barrett and Westbury for the signs opposite to the orientation, computed with the same simple
objects. -/
theorem gradedStateSum_of_subsingleton (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a i, IsSimpleObject k (S a i))
    (hne : ∀ i j, i ≠ j → IsEmpty (S 1 i ≅ S 1 j))
    (hJ : ∀ Y : C, IsSimpleObject k Y → ∃ i, Nonempty (Y ≅ S 1 i))
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (oT : T.Orientation 3)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    gradedStateSum k n S hS T oT α =
      StateSum.invariant k (Set.range fun i => (⟨S 1 i, hS 1 i⟩ : {Y : C // IsSimpleObject k Y}))
        T.complex.toPreAbstractSimplicialComplex oT.negSigns.positiveOrderings := by
  set f := fun i => (⟨S 1 i, hS 1 i⟩ : {Y : C // IsSimpleObject k Y})
  have hinj : Function.Injective f := fun i j hij => by_contra fun h =>
    (hne i j h).false (eqToIso (congrArg Subtype.val hij))
  have hA : ∀ Y : C, IsSimpleObject k Y →
      ∃! a : {Y : C // IsSimpleObject k Y}, a ∈ Set.range f ∧ Nonempty (Y ≅ (a : C)) := by
    intro Y hY
    obtain ⟨i, ⟨e⟩⟩ := hJ Y hY
    refine ⟨f i, ⟨⟨i, rfl⟩, ⟨e⟩⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, ⟨e'⟩⟩
    exact congrArg f (by_contra fun h => (hne j i h).false (e'.symm ≪≫ e))
  have he : ∀ a : G, ∃ e : Fin (n a) ≃ Set.range f,
      ∀ i, ((e i : {Y : C // IsSimpleObject k Y}) : C) = S a i := fun a => by
    obtain rfl : a = 1 := Subsingleton.elim _ _
    exact ⟨Equiv.ofInjective f hinj, fun i => rfl⟩
  choose e he using he
  have hP := oT.negSigns.isOrientation_positiveOrderings hK
  unfold StateSum.invariant gradedStateSum
  rw [if_pos ⟨hK, hP, hA⟩, TriangulationB.ncard_vertices_complex,
    IsAdditiveSpherical.categoryDim_eq_of_existsUnique (Set.range f) hA]
  congr 2
  · congr 1
    unfold PivotalCategoryB.categoryDim
    rw [← finsum_comp_equiv (Equiv.ofInjective f hinj)]
    rfl
  · rw [← finsum_comp_equiv (Equiv.piCongrRight fun d => e (α d)⁻¹)]
    refine finsum_congr fun ℓ => ?_
    congr 1
    · congr 1
      funext d
      exact Subtype.ext (he _ _).symm
    · refine finprod_congr fun d => ?_
      exact (congrArg (fun Y : C => StateSum.sphericalTrace k Y (𝟙 Y)) (he _ _)).symm

open groupCohomology in
/-- With the trivial group the graded vector spaces twisted by the reversed inverse of a cocycle
`ω` have the Dijkgraaf–Witten state sum of `ω` for the opposite orientation. -/
theorem gradedStateSum_dijkgraafWitten {A : Type} [CommGroup A] [Finite A] {m : ℕ}
    (f : Fin m ≃ A) (ω : A → A → A → Circle) (hω : IsMulCocycle₃B ω)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (oT : T.Orientation 3)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    gradedStateSum ℂ (fun _ : G => m)
      (fun _ i => VecG.single ℂ (mulCocycles₃.reverseInv ω hω) (f i))
      (fun _ _ => VecG.isSimpleObject_single _) T oT α = T.dijkgraafWitten oT.negSigns ω := by
  refine (gradedStateSum_of_subsingleton (fun _ : G => m)
      (fun _ i => VecG.single ℂ (mulCocycles₃.reverseInv ω hω) (f i))
      (fun _ _ => VecG.isSimpleObject_single _)
      (fun i j h => ⟨fun φ => h (f.injective (VecG.single_iso_iff.1 ⟨φ⟩))⟩)
      (fun Y hY => ?_) hK oT α).trans ?_
  · obtain ⟨g, hg, -⟩ := VecG.existsUnique_iso_single hY
    exact ⟨f.symm g, by rw [Equiv.apply_symm_apply]; exact hg⟩
  · rw [← StateSum.InvariantSanity.invariant_vecG_eq_dijkgraafWitten ω hω hK oT.negSigns]
    congr 1
    exact f.surjective.range_comp fun g : A =>
      (⟨VecG.single ℂ (mulCocycles₃.reverseInv ω hω) g, VecG.isSimpleObject_single g⟩ :
        {Y : VecG ℂ (mulCocycles₃.reverseInv ω hω) // IsSimpleObject ℂ Y})

/-- On the lens space `L(3, 1)` this is `-i / √3`. -/
theorem gradedStateSum_lens_trivial (f : Fin 3 ≃ Multiplicative (ZMod 3)) :
    gradedStateSum ℂ (G := PUnit.{1}) (fun _ => 3)
      (fun _ i => VecG.single ℂ (groupCohomology.mulCocycles₃.reverseInv LensThreeOne.cocycle
        LensThreeOne.isMulCocycle₃_cocycle) (f i))
      (fun _ _ => VecG.isSimpleObject_single _) LensThreeOne.triangulation
      LensThreeOne.orientation (fun _ => PUnit.unit) = -Complex.I / (Real.sqrt 3 : ℝ) := by
  rw [gradedStateSum_dijkgraafWitten f _ _ LensThreeOne.isSingularManifold,
    TriangulationB.dijkgraafWitten_negSigns, LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt,
    map_div₀, Complex.conj_I, Complex.conj_ofReal]

end Trivial

section Triangle

variable {k : Type w} [Field k] {G : Type v} [Group G]

/-- **The colouring condition.**  A triangle `i < j < l` whose edges `jl`, `il`, `ij` are coloured
in degrees `(α_jl)⁻¹`, `(α_il)⁻¹`, `(α_ij)⁻¹`, in this order of arguments of the model, has state
space zero unless `α_ij * α_jl = α_il`, the law of `holonomy_mul`. -/
theorem triangleSpace_subsingleton {C : Type u₁} [Category.{v'} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] (γ : Grading G C)
    {αij αjl αil : G} {a b c : {Y : C // IsSimpleObject k Y}}
    (ha : γ.component αjl⁻¹ a.1) (hb : γ.component αil⁻¹ b.1) (hc : γ.component αij⁻¹ c.1)
    (h : αij * αjl ≠ αil) : Subsingleton ((StateSum.categoryModel k C).H a b c) := by
  have hz : ∀ f : b.1 ⟶ a.1 ⊗ c.1, f = 0 :=
    γ.eq_zero_of_ne (fun e => h (inv_injective (by rw [mul_inv_rev]; exact e.symm))) hb
      (γ.tensor_mem ha hc)
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

/-- For graded lines of holonomies that multiply the space is not zero, whatever the group: a
colouring of a flat connection with values in a non-commutative group is not killed. -/
theorem triangleSpace_nontrivial [Finite G] {θ : groupCohomology.mulCocycles₃ G kˣ}
    (αij αjl : G) :
    Nontrivial ((StateSum.categoryModel k (VecG k θ)).H
      ⟨VecG.single k θ αjl⁻¹, VecG.isSimpleObject_single _⟩
      ⟨VecG.single k θ (αij * αjl)⁻¹, VecG.isSimpleObject_single _⟩
      ⟨VecG.single k θ αij⁻¹, VecG.isSimpleObject_single _⟩) := by
  let e := VecG.singleMulIso (k := k) (ω := θ) αjl⁻¹ αij⁻¹ (αij * αjl)⁻¹ (mul_inv_rev _ _)
  refine ⟨e.inv, 0, fun he => VecG.id_single_ne_zero (k := k) (ω := θ) (αij * αjl)⁻¹ ?_⟩
  have hi := e.inv_hom_id
  rw [show e.inv = 0 from he, Limits.zero_comp] at hi
  exact hi.symm

end Triangle

section Holonomy

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {M : Type u} [TopologicalSpace M] {T : TriangulationB M} {g : C(M, X)}
  {φ : FundamentalGroup.Concat X x ≃* G}
  {α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}

/-- The edge read in the increasing order of its vertices is the path along it from the smaller
to the larger end. -/
theorem toSingular_edge (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) (t : unitInterval) :
    TriangulationB.Simplex.toSingular
        (⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair e.2.1.ne⟩ : T.Simplex 1)
        (stdSimplexHomeomorphUnitInterval.symm t) =
      T.edgePath (v := e.1.1) (w := e.1.2) e.2.2 t := by
  set s : T.Simplex 1 := ⟨{e.1.1, e.1.2}, e.2.2, Finset.card_pair e.2.1.ne⟩ with hs
  have hord : ![e.1.1, e.1.2] = s.vertex :=
    Finset.orderEmbOfFin_unique s.2.2 (fun i => by fin_cases i <;> simp [hs])
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i; simpa using e.2.1)
  have h0 : (s.vertex 0 : Fin T.numVertices) = e.1.1 := by rw [← hord]; rfl
  have h1 : (s.vertex 1 : Fin T.numVertices) = e.1.2 := by rw [← hord]; rfl
  have hcongr : ∀ {u v u' v' : Fin T.numVertices} (h : {u, v} ∈ T.complex.faces)
      (h' : {u', v'} ∈ T.complex.faces), u = u' → v = v' → T.edgePath h t = T.edgePath h' t := by
    rintro u v u' v' h h' rfl rfl; rfl
  rw [s.toSingular_eq_edgePath (by rw [h0, h1]; exact e.2.2) t _ ?_]
  · exact hcongr _ _ h0 h1
  · funext i
    fin_cases i <;> simp [stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc] <;> rfl

/-- Reading each edge as a singular simplex on its increasing vertices gives the same condition. -/
theorem hasEdgeHolonomy_iff : HasEdgeHolonomy T g φ α ↔ IsEdgeHolonomy T g φ α := by
  simp only [HasEdgeHolonomy, IsEdgeHolonomy, toSingular_edge]

/-- The map sends both ends of every edge to the base point. -/
theorem apply_vertex_of_hasEdgeHolonomy (h : HasEdgeHolonomy T g φ α)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    g (T.vertex e.1.1) = x ∧ g (T.vertex e.1.2) = x := by
  obtain ⟨p, hp, -⟩ := h e
  constructor
  · simpa only [Path.source] using (hp 0).symm
  · simpa only [Path.target] using (hp 1).symm

/-- The segment of the standard simplex from the vertex `i` to the vertex `j`. -/
def segmentPath {d : ℕ} (i j : Fin (d + 1)) :
    Path (stdSimplex.vertex i : stdSimplex ℝ (Fin (d + 1))) (stdSimplex.vertex j) where
  toFun t := stdSimplex.map ![i, j] (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun :=
    (stdSimplex.continuous_map _).comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    rw [show stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex (0 : Fin 2) from
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 rfl, stdSimplex.map_vertex]
    rfl
  target' := by
    rw [show stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex (1 : Fin 2) from
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 rfl, stdSimplex.map_vertex]
    rfl

/-- The holonomy of the edge from the vertex `i` to the vertex `j` of a simplex `s` is the class
of the image of the segment from `i` to `j`. -/
theorem exists_path_holonomy (h : HasEdgeHolonomy T g φ α) {d : ℕ} (s : T.Simplex d)
    (i j : Fin (d + 1)) (hij : i < j) :
    ∃ (hi : g (s.toSingular (stdSimplex.vertex i)) = x)
      (hj : g (s.toSingular (stdSimplex.vertex j)) = x),
      φ (FundamentalGroup.Concat.mk
        (((segmentPath i j).map (g.comp s.toSingular).continuous).cast hi.symm hj.symm)) =
          α (T.ordEdgeEquiv.symm (s.edge i j hij)) := by
  obtain ⟨p, hp, hφ⟩ := hasEdgeHolonomy_iff.1 h (T.ordEdgeEquiv.symm (s.edge i j hij))
  have he := T.ordEdgeEquiv.apply_symm_apply (s.edge i j hij)
  have hv : ∀ b : Fin 2, (s.edge i j hij).vertex b = s.vertex (![i, j] b) := fun b => by
    fin_cases b
    · exact (s.vertex_edge i j hij).1
    · exact (s.vertex_edge i j hij).2
  have hq : ∀ t, p t = g (s.toSingular (segmentPath i j t)) := fun t => by
    refine (hp t).trans ?_
    change g ((T.ordEdgeEquiv (T.ordEdgeEquiv.symm (s.edge i j hij))).toSingular _) = _
    rw [he]
    refine congrArg (fun y => g (T.toHomeomorph y)) (Subtype.ext ?_)
    change (stdSimplex.map _ _ : Fin T.numVertices → ℝ) =
      stdSimplex.map _ (stdSimplex.map ![i, j] _)
    rw [stdSimplex.map_comp_apply]
    exact congrArg (fun f => (stdSimplex.map f (stdSimplexHomeomorphUnitInterval.symm t) :
      Fin T.numVertices → ℝ)) (funext hv)
  refine ⟨?_, ?_, ?_⟩
  · rw [← (segmentPath i j).source, ← hq, p.source]
  · rw [← (segmentPath i j).target, ← hq, p.target]
  · rw [← hφ]
    congr 2
    exact Path.ext (funext fun t => (hq t).symm)

/-- **The holonomies multiply around every triangle**, with concatenation of loops as product
and each edge run from its smaller to its larger end. -/
theorem holonomy_mul (h : HasEdgeHolonomy T g φ α) (s : T.Simplex 2) :
    α (T.ordEdgeEquiv.symm (s.edge 0 1 (by decide))) *
        α (T.ordEdgeEquiv.symm (s.edge 1 2 (by decide))) =
      α (T.ordEdgeEquiv.symm (s.edge 0 2 (by decide))) := by
  obtain ⟨h0, h1, e01⟩ := exists_path_holonomy h s 0 1 (by decide)
  obtain ⟨_, h2, e12⟩ := exists_path_holonomy h s 1 2 (by decide)
  obtain ⟨_, _, e02⟩ := exists_path_holonomy h s 0 2 (by decide)
  have := (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ (0 : Fin 3)⟩
  have hpath : Path.Homotopic ((segmentPath (0 : Fin 3) 1).trans (segmentPath 1 2))
      (segmentPath 0 2) := SimplyConnectedSpace.paths_homotopic _ _
  rw [← e01, ← e12, ← e02, ← map_mul, FundamentalGroup.Concat.mk_mul_mk]
  refine congrArg φ ?_
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.2 ?_))
  have hm := (hpath.map (g.comp s.toSingular)).pathCast h0.symm h2.symm
  rwa [Path.map_trans] at hm

end Holonomy

section Relation

variable {k : Type w} [Field k] {X : Type v} [TopologicalSpace X] {x : X} {G : Type v} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type u} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {g : C(M, X)} {z : k}

section Category

variable {C : Type u₁} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}

/-- One value: a manifold with a map has at most one invariant. -/
theorem isGradedStateSum_unique {z' : k} (h : IsGradedStateSum k γ φ o g z)
    (h' : IsGradedStateSum k γ φ o g z') : z = z' :=
  (h' z).1 ((h z).2 rfl)

/-- A manifold with an invariant is compact, so Euclidean 3-space has none. -/
theorem not_isGradedStateSum_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (g : C(EuclideanSpace ℝ (Fin 3), X)) : ¬ IsGradedStateSum k γ φ o g z := fun h => by
  obtain ⟨T, -⟩ := (h z).2 rfl
  have : CompactSpace T.complex.stdRealization := inferInstance
  exact not_compactSpace_iff.2 inferInstance T.toHomeomorph.compactSpace

/-- An invariant needs a fusion grading whose neutral component has non-zero dimension. -/
theorem not_isGradedStateSum_of_dim_eq_zero (h0 : ∀ (n : ℕ) (S : Fin n → C),
      γ.IsRepresentativeSimples k 1 S → PivotalCategoryB.categoryDim k S = 0) :
    ¬ IsGradedStateSum k γ φ o g z := fun h => by
  obtain ⟨T, oT, g', α, n, S, hS, -, hd, -⟩ := (h z).2 rfl
  exact hd (h0 _ _ (hS 1))

/-- Only manifolds of dimension three have invariants. -/
theorem finrank_eq_three (h : IsGradedStateSum k γ φ o g z) : Module.finrank ℝ E = 3 := by
  obtain ⟨T, oT, g', α, n, S, hS, -, -, -, hfc, -⟩ := (h z).2 rfl
  exact hfc.1

/-- An invariant of `(M, o)` is the state sum of every oriented triangulation of `(M, o)` with
every map homotopic to `g` that sends the vertices to the base point. -/
theorem eq_gradedStateSum (h : IsGradedStateSum k γ φ o g z) (hγ : γ.IsGFusion k)
    {n : G → ℕ} {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hd : PivotalCategoryB.categoryDim k (S 1) ≠ 0) (T : TriangulationB M)
    (oT : T.Orientation 3) (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hfc : Manifold.IsFundamentalCycle o oT.singularChain) (g' : C(M, X)) (hg : g.Homotopic g')
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) (hα : HasEdgeHolonomy T g' φ α) :
    gradedStateSum k n S (fun a i => (hS a).end_scalar i) T oT α = z :=
  (h _).1 ⟨T, oT, g', α, n, S, hS, hγ, hd, hK, hfc, hg, hα, rfl⟩

end Category

/-- The constant map has trivial holonomy. -/
theorem isEdgeHolonomy_const (T : TriangulationB M) :
    HasEdgeHolonomy T (ContinuousMap.const M x) φ fun _ => 1 :=
  fun _ => ⟨Path.refl x, fun _ => rfl, by rw [← FundamentalGroup.Concat.one_eq_mk_refl, map_one]⟩

variable [Finite G]

/-- **The example of the source: the trivial cocycle.**  For the graded vector spaces of a finite
group, graded by the group, every closed oriented 3-manifold that has a triangulation and a map
homotopic to one with the vertices at the base point has the invariant `1` and no other: every
holonomy multiplies around the triangles. -/
theorem isGradedStateSum_vecG_one_iff (T : TriangulationB M) (oT : T.Orientation 3)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hfc : Manifold.IsFundamentalCycle o oT.singularChain) (g' : C(M, X)) (hg : g.Homotopic g')
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) (hα : HasEdgeHolonomy T g' φ α) :
    IsGradedStateSum k (VecG.gradingOfHom (k := k) (ω := 1) (MonoidHom.id G)) φ o g z ↔ z = 1 := by
  have hval : ∀ (T : TriangulationB M) (oT : T.Orientation 3) (g' : C(M, X))
      (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) (n : G → ℕ)
      (S : ∀ a, Fin (n a) → VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      (h : IsLines k 1 n S), T.complex.toPreAbstractSimplicialComplex.IsSingularManifold →
      HasEdgeHolonomy T g' φ α →
      gradedStateSum k n S (fun a i => (h a).end_scalar i) T oT α = 1 := by
    intro T oT g' α n S h hK hα
    rw [gradedStateSum_vecG h hK]
    refine finprod_eq_one_of_forall_eq_one fun t => ?_
    rw [if_pos ((TriangulationB.forall_isFlat_iff hK _).2 (holonomy_mul hα) t),
      show ∀ a b c : G, (1 : groupCohomology.mulCocycles₃ G kˣ).1 a b c = 1 from
        fun _ _ _ => rfl, one_zpow, Units.val_one]
  let e := fun a : G => Finite.equivFin {b : G // MonoidHom.id G b = a}
  have hS : IsLines k (1 : groupCohomology.mulCocycles₃ G kˣ) _ fun a i =>
      VecG.single k 1 ((e a).symm i).1 :=
    fun a => VecG.isRepresentativeSimples_fibre _ Function.surjective_id a (e a)
  have hd : PivotalCategoryB.categoryDim k (fun i =>
      VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) ((e 1).symm i).1) ≠ 0 := by
    have := (e 1).symm.injective.subsingleton
    have := uniqueOfSubsingleton (e 1 ⟨1, rfl⟩)
    simp [PivotalCategoryB.categoryDim, finsum_unique, VecG.scalarDim_eq]
  have hwit := fun z' : k => (⟨T, oT, g', α, _, _, hS,
    VecG.isGFusion_gradingOfHom _ Function.surjective_id, hd, hK, hfc, hg, hα,
    (hval T oT g' α _ _ hS hK hα).symm⟩ : ∃ (T : TriangulationB M) (oT : T.Orientation 3)
      (g' : C(M, X)) (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) (n : G → ℕ)
      (S : ∀ a, Fin (n a) → VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      (hS : IsLines k 1 n S),
      (VecG.gradingOfHom (k := k) (ω := (1 : groupCohomology.mulCocycles₃ G kˣ))
        (MonoidHom.id G)).IsGFusion k ∧
      PivotalCategoryB.categoryDim k (S 1) ≠ 0 ∧
      T.complex.toPreAbstractSimplicialComplex.IsSingularManifold ∧
      Manifold.IsFundamentalCycle o oT.singularChain ∧ g.Homotopic g' ∧
      HasEdgeHolonomy T g' φ α ∧
      1 = gradedStateSum k n S (fun a i => (hS a).end_scalar i) T oT α)
  constructor
  · intro h
    exact ((h 1).1 (hwit 1)).symm
  · rintro rfl z'
    refine ⟨?_, fun hz => hz ▸ hwit 1⟩
    rintro ⟨T, oT, g', α, n, S, hS, -, -, hK, -, -, hα, rfl⟩
    exact hval T oT g' α n S hS hK hα

/-- **The 3-sphere** with a map to a target, constant up to homotopy, has the invariant `1` for
the graded vector spaces of every finite group. -/
theorem isGradedStateSum_sphere
    (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X))
    (hg : g.Homotopic (ContinuousMap.const _ x)) :
    IsGradedStateSum k (VecG.gradingOfHom (k := k) (ω := 1) (MonoidHom.id G)) φ
      (Manifold.sphereOrientation 3) g z ↔ z = 1 :=
  isGradedStateSum_vecG_one_iff (Manifold.sphereTriangulation 3)
    (Manifold.sphereTriangulationOrientation 3) StateSum.isSingularManifold_simplexBoundary
    (Manifold.isFundamentalCycle_sphereTriangulation 3) _ hg _ (isEdgeHolonomy_const _)

/-- **The empty manifold** has the invariant `1`, so not `2` over a field where `2 ≠ 1`. -/
theorem isGradedStateSum_empty_iff [IsEmpty M] (hE : Module.finrank ℝ E = 3) :
    IsGradedStateSum k (VecG.gradingOfHom (k := k) (ω := 1) (MonoidHom.id G)) φ o g z ↔ z = 1 := by
  refine isGradedStateSum_vecG_one_iff (StateSum.emptyTriangulation M)
    (StateSum.emptyOrientation M 3)
    ⟨Set.finite_empty, fun s hs => absurd hs id, fun s hs => absurd hs id,
      fun s hs => absurd hs id⟩ ?_ _ (ContinuousMap.Homotopic.refl g) (fun _ => 1)
    fun e => absurd e.2.2 id
  rw [show (StateSum.emptyOrientation M 3).singularChain = 0 from
    Finset.sum_eq_zero fun s _ => absurd s.2.1 (Set.notMem_empty _)]
  exact ⟨hE, by simp, fun x => isEmptyElim x⟩

end Relation

section SphereValue

variable {k : Type w} [Field k] {G : Type v} [Group G] {C : Type u₁} [Category.{v'} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {n : G → ℕ} {S : ∀ a, Fin (n a) → C}

open StateSum in
/-- **The 3-sphere, every category.**  With trivial holonomies the state sum of the boundary of
the 4-simplex is `dim(C₁)⁻¹` for either orientation: five vertices weigh `dim(C₁)⁻⁵` and the sum
over the colourings is `dim(C₁)⁴`, whatever the dimensions of the simple objects. -/
theorem gradedStateSum_sphereTriangulation (hγ : γ.IsGFusion k)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hd : PivotalCategoryB.categoryDim k (S 1) ≠ 0) :
    gradedStateSum k n S (fun a i => (hS a).end_scalar i) (Manifold.sphereTriangulation 3)
        (Manifold.sphereTriangulationOrientation 3) (fun _ => 1) =
      (PivotalCategoryB.categoryDim k (S 1))⁻¹ ∧
    gradedStateSum k n S (fun a i => (hS a).end_scalar i) (Manifold.sphereTriangulation 3)
        (Manifold.sphereTriangulationOrientation 3).negSigns (fun _ => 1) =
      (PivotalCategoryB.categoryDim k (S 1))⁻¹ := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  obtain ⟨N, B, B', hB⟩ :=
    _root_.StateSum.exists_isDualPair_scalarTraceForm k hγ.unit_end hγ.isNonDegenerate (S 1)
  set K := (Manifold.sphereTriangulation 3).complex.toPreAbstractSimplicialComplex with hK
  have hKs : K = skeleton (Fin 5) 3 := _root_.StateSum.complex_simplexBoundary
  have hsm : K.IsSingularManifold := _root_.StateSum.isSingularManifold_simplexBoundary
  have key : ∀ a, a = (1 : G) → ∀ P : Set (Fin 4 → Fin 5), K.IsOrientation P →
      (∑ᶠ ℓ : K.OrdEdge → Fin (n a),
        _root_.StateSum.simplicialInvariant (_root_.StateSum.categoryModel k C) K P
            (fun e => ⟨S a (ℓ e), (hS a).end_scalar (ℓ e)⟩) *
          ∏ᶠ e, _root_.StateSum.sphericalTrace k (S a (ℓ e)) (𝟙 _)) =
        (_root_.StateSum.categoryLabelModel (_root_.StateSum.scalarTraceForm k) (S 1) B B'
          hB).combSum K P := by
    rintro a rfl P hP
    unfold _root_.StateSum.LabelModel.combSum _root_.StateSum.combSum
    refine finsum_congr fun ℓ => congrArg₂ (· * ·) ?_ (finprod_congr fun e => ?_)
    · rw [show _root_.StateSum.simplicialInvariant (_root_.StateSum.categoryModel k C) K P
            (fun e => ⟨S 1 (ℓ e), (hS 1).end_scalar (ℓ e)⟩) =
          _root_.StateSum.simplicialInvariant
            (_root_.StateSum.familyModel (_root_.StateSum.scalarTraceForm k) (S 1)) K P ℓ by
        rw [← _root_.StateSum.sphericalTrace_eq_scalarTraceForm]; rfl]
      exact _root_.StateSum.simplicialInvariant_familyModel _ (S 1) B B' hB hsm hP ℓ
    · rw [_root_.StateSum.sphericalTrace_eq_scalarTraceForm]
      rfl
  have h5 : (Manifold.sphereTriangulation 3).numVertices = 5 := rfl
  have hfin : ∀ y : k, y = PivotalCategoryB.categoryDim k (S 1) ^ 4 →
      (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ (Manifold.sphereTriangulation 3).numVertices *
        y = (PivotalCategoryB.categoryDim k (S 1))⁻¹ := by
    rintro y rfl
    rw [h5]
    field_simp
  constructor
  · refine hfin _ ((key (1 : G)⁻¹ inv_one _ ((Manifold.sphereTriangulationOrientation
      3).negSigns.isOrientation_positiveOrderings hsm)).trans ?_)
    refine Eq.trans ?_ (Neutral.combSum_sphere_opposite hγ (hS 1) B B' hB)
    exact congrArg₂ (fun (L : PreAbstractSimplicialComplex (Fin 5)) P =>
      (_root_.StateSum.categoryLabelModel (_root_.StateSum.scalarTraceForm k) (S 1) B B'
        hB).combSum L P) hKs _root_.StateSum.positiveOrderings_negSigns_simplexBoundary
  · refine hfin _ ((key (1 : G)⁻¹ inv_one _
      (((Manifold.sphereTriangulationOrientation 3).negSigns.negSigns)
        |>.isOrientation_positiveOrderings
        hsm)).trans ?_)
    rw [TriangulationB.Orientation.negSigns_negSigns]
    refine Eq.trans ?_ (Neutral.combSum_sphere hγ (hS 1) B B' hB)
    exact congrArg₂ (fun (L : PreAbstractSimplicialComplex (Fin 5)) P =>
      (_root_.StateSum.categoryLabelModel (_root_.StateSum.scalarTraceForm k) (S 1) B B'
        hB).combSum L P) hKs _root_.StateSum.positiveOrderings_simplexBoundary

variable {X : Type v} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)} {z : k}

/-- **`|S³|_C = dim(C₁)⁻¹`.**  An invariant of the 3-sphere, with either orientation and a map
homotopic to the constant one, is the inverse of the dimension of the neutral component. -/
theorem isGradedStateSum_sphere_eq_inv_dim (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hd : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
    (hg : g.Homotopic (ContinuousMap.const _ x))
    (h : IsGradedStateSum k γ φ (Manifold.sphereOrientation 3) g z ∨
      IsGradedStateSum k γ φ (-Manifold.sphereOrientation 3) g z) :
    z = (PivotalCategoryB.categoryDim k (S 1))⁻¹ := by
  have hγ : γ.IsGFusion k := by
    rcases h with h | h <;> obtain ⟨_, _, _, _, _, _, _, hγ, -⟩ := (h z).2 rfl <;> exact hγ
  obtain ⟨hpos, hneg⟩ := gradedStateSum_sphereTriangulation hγ hS hd
  rcases h with h | h
  · exact (eq_gradedStateSum h hγ hS hd _ _ _root_.StateSum.isSingularManifold_simplexBoundary
      (Manifold.isFundamentalCycle_sphereTriangulation 3) _ hg _
      (isEdgeHolonomy_const _)).symm.trans hpos
  · refine (eq_gradedStateSum h hγ hS hd _ (Manifold.sphereTriangulationOrientation 3).negSigns
      _root_.StateSum.isSingularManifold_simplexBoundary ?_ _ hg _
      (isEdgeHolonomy_const _)).symm.trans hneg
    rw [TriangulationB.Orientation.singularChain_negSigns, Manifold.isFundamentalCycle_neg_iff,
      neg_neg]
    exact Manifold.isFundamentalCycle_sphereTriangulation 3

end SphereValue

section Kernel

variable {k : Type w} [Field k] {A : Type v} [Group A] [Finite A] {G : Type v} [Group G]
  (p : A →* G) {X : Type v} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)} {z : k}

/-- **A neutral component of dimension other than one.**  For the vector spaces graded by a
finite group, regraded along a surjection `p`, the 3-sphere has the invariant `1 / |ker p|`. -/
theorem isGradedStateSum_sphere_kernel (hp : Function.Surjective p)
    (hk : (Nat.card p.ker : k) ≠ 0) (hg : g.Homotopic (ContinuousMap.const _ x))
    (h : IsGradedStateSum k (VecG.gradingOfHom (k := k) (ω := 1) p) φ
      (Manifold.sphereOrientation 3) g z) : z = (Nat.card p.ker : k)⁻¹ := by
  let e := fun a : G => Finite.equivFin {b : A // p b = a}
  have hS : ∀ a, (VecG.gradingOfHom (k := k) (ω := 1) p).IsRepresentativeSimples k a
      fun i => VecG.single k (1 : groupCohomology.mulCocycles₃ A kˣ) ((e a).symm i).1 := fun a => by
    exact VecG.isRepresentativeSimples_fibre p hp a (e a)
  have hdim : PivotalCategoryB.categoryDim k (fun i =>
      VecG.single k (1 : groupCohomology.mulCocycles₃ A kˣ) ((e 1).symm i).1) =
        (Nat.card p.ker : k) := by
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
    simp [VecG.scalarDim_eq]
  refine (isGradedStateSum_sphere_eq_inv_dim hS (by rw [hdim]; exact hk) hg (Or.inl h)).trans ?_
  rw [hdim]

/-- For `ℤ/4 → ℤ/2` the invariant of the 3-sphere is `1 / 2`. -/
theorem isGradedStateSum_sphere_four_two {X : Type} [TopologicalSpace X] {x : X}
    (φ : FundamentalGroup.Concat X x ≃* Multiplicative (ZMod 2)) {z : ℂ}
    {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)}
    (hg : g.Homotopic (ContinuousMap.const _ x))
    (h : IsGradedStateSum ℂ (VecG.gradingOfHom (k := ℂ) (ω := 1)
      (AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom))
      φ (Manifold.sphereOrientation 3) g z) : z = 1 / 2 := by
  set p := AddMonoidHom.toMultiplicative
    (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom
  have hp : Function.Surjective p := fun a => by
    obtain ⟨b, hb⟩ := ZMod.castHom_surjective (show 2 ∣ 4 by decide) a.toAdd
    exact ⟨Multiplicative.ofAdd b, congrArg Multiplicative.ofAdd hb⟩
  have hc : Nat.card p.ker = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun b : Multiplicative (ZMod 4) =>
      MonoidHom.mem_ker (f := p) (x := b)), Nat.card_eq_fintype_card]
    decide
  rw [isGradedStateSum_sphere_kernel p hp (by rw [hc]; norm_num) hg h, hc]
  norm_num

end Kernel

section LensValue

open LensThreeOne groupCohomology

variable {M : Type} [TopologicalSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {X : Type} [TopologicalSpace X] {x : X}
  {g g' : C(M, X)} {z : ℂ} (e : LensThreeOne.complex.stdRealization ≃ₜ M)

/-- **The direction of the edges in the invariant.**  A manifold triangulated as `L(3, 1)` with
holonomies minus the table of colours has, for the lines of the reversed inverse cocycle, the
invariant `exp (-2 π i / 3)`; colours of the degree of the holonomy would give its conjugate. -/
theorem isGradedStateSum_lens {φ : FundamentalGroup.Concat X x ≃* Multiplicative (ZMod 3)}
    (hfc : Manifold.IsFundamentalCycle o (LensThreeOne.orientation.mapHomeomorph e).singularChain)
    (hg : g.Homotopic g')
    (hα : HasEdgeHolonomy (LensThreeOne.triangulation.mapHomeomorph e) g' φ
      fun d => (gauged (1 : ZMod 3) 0 (triangulation.ordEdgeEquiv d))⁻¹)
    (h : IsGradedStateSum ℂ
      (VecG.gradingOfHom (k := ℂ) (ω := mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle)
        (MonoidHom.id _)) φ o g z) :
    z = (((ZMod.toCircle (1 : ZMod 3))⁻¹ : Circle) : ℂ) := by
  let e' := fun a : Multiplicative (ZMod 3) => Finite.equivFin {b // MonoidHom.id _ b = a}
  have hS : IsLines ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle) _ fun a i =>
      VecG.single ℂ _ ((e' a).symm i).1 :=
    fun a => VecG.isRepresentativeSimples_fibre _ Function.surjective_id a (e' a)
  refine (eq_gradedStateSum h (VecG.isGFusion_gradingOfHom _ Function.surjective_id) hS ?_
    (LensThreeOne.triangulation.mapHomeomorph e) (LensThreeOne.orientation.mapHomeomorph e)
    LensThreeOne.isSingularManifold hfc g' hg _ hα).symm.trans (gradedStateSum_lens hS)
  have := (e' 1).symm.injective.subsingleton
  have := uniqueOfSubsingleton (e' 1 ⟨1, rfl⟩)
  simp [PivotalCategoryB.categoryDim, finsum_unique, VecG.scalarDim_eq]

/-- **The orientation in the invariant.**  Over the trivial group a manifold triangulated as
`L(3, 1)` has the invariant `-i / √3`, the conjugate of the state sum with the signs of the
orientation. -/
theorem isGradedStateSum_lens_trivial {φ : FundamentalGroup.Concat X x ≃* PUnit.{1}}
    (hfc : Manifold.IsFundamentalCycle o (LensThreeOne.orientation.mapHomeomorph e).singularChain)
    (hg : g.Homotopic g')
    (hα : HasEdgeHolonomy (LensThreeOne.triangulation.mapHomeomorph e) g' φ fun _ => PUnit.unit)
    (h : IsGradedStateSum ℂ
      (VecG.gradingOfHom (k := ℂ) (ω := mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle)
        (1 : Multiplicative (ZMod 3) →* PUnit.{1})) φ o g z) :
    z = -Complex.I / (Real.sqrt 3 : ℝ) := by
  let f : Fin 3 ≃ Multiplicative (ZMod 3) := (Fintype.equivFinOfCardEq (by simp)).symm
  let e' := fun a : PUnit.{1} =>
    (Equiv.subtypeUnivEquiv fun b : Multiplicative (ZMod 3) =>
      Subsingleton.elim ((1 : Multiplicative (ZMod 3) →* PUnit.{1}) b) a).trans f.symm
  have hS : ∀ a, (VecG.gradingOfHom (k := ℂ)
      (ω := mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle)
      (1 : Multiplicative (ZMod 3) →* PUnit.{1})).IsRepresentativeSimples ℂ a
      fun i => VecG.single ℂ _ (f i) :=
    fun a => VecG.isRepresentativeSimples_fibre _ (fun b => ⟨1, Subsingleton.elim _ b⟩) a (e' a)
  refine (eq_gradedStateSum h (VecG.isGFusion_gradingOfHom _ fun a => ⟨1, Subsingleton.elim _ a⟩)
    (n := fun _ => 3) (S := fun _ i => VecG.single ℂ _ (f i)) hS ?_
    (LensThreeOne.triangulation.mapHomeomorph e) (LensThreeOne.orientation.mapHomeomorph e)
    LensThreeOne.isSingularManifold hfc g' hg _ hα).symm.trans (gradedStateSum_lens_trivial f)
  simp [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype, VecG.scalarDim_eq]

end LensValue

section OtherComponent

/-- An invariant needs a map that can be moved to send the vertices to the base point: the
3-sphere sent to the point of `Bool` other than the base point has none. -/
theorem not_isGradedStateSum_otherComponent (φ : FundamentalGroup.Concat Bool false ≃* PUnit.{1})
    (z : ℚ) :
    ¬ IsGradedStateSum ℚ
      (VecG.gradingOfHom (k := ℚ) (ω := (1 : groupCohomology.mulCocycles₃ PUnit.{1} ℚˣ))
        (MonoidHom.id PUnit.{1}))
      φ (Manifold.sphereOrientation 3) (ContinuousMap.const _ true) z := fun h => by
  obtain ⟨T, oT, g', α, n, S, hS, -, -, -, -, ⟨F⟩, hα, -⟩ := (h z).2 rfl
  have hg' : ∀ m, g' m = true := fun m => by
    have := PreconnectedSpace.constant (α := unitInterval) inferInstance
      (f := fun t => F (t, m)) (by fun_prop) (x := 1) (y := 0)
    simpa using this
  obtain ⟨e⟩ : Nonempty T.complex.toPreAbstractSimplicialComplex.OrdEdge := by
    by_contra hne
    have hpt : ∀ s ∈ T.faces, ∀ a ∈ s, ∀ b ∈ s, a ≤ b := fun s hs a ha b hb => not_lt.1 fun hab =>
      hne ⟨⟨(b, a), hab, T.down_closed s hs {b, a}
        (Finset.insert_subset hb (Finset.singleton_subset_iff.2 ha)) ⟨b, by simp⟩⟩⟩
    have hfin : (⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s).Finite := by
      refine (Set.finite_range fun a : Fin T.numVertices => Pi.single a (1 : ℝ)).subset ?_
      intro y hy
      obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨a, ha⟩ := T.nonempty_of_mem s hs
      have h0 : ∀ i, i ≠ a → y i = 0 := fun i hi =>
        hy.2 i fun his => hi (le_antisymm (hpt s hs i his a ha) (hpt s hs a ha i his))
      refine ⟨a, funext fun i => ?_⟩
      rcases eq_or_ne i a with rfl | hi
      · have hsum := hy.1.2
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => h0 j hj] at hsum
        simp [hsum]
      · simp [hi, h0 i hi]
    have : Finite (⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s :
        Set (Fin T.numVertices → ℝ)) := hfin
    have hsph : Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Finite.of_equiv _ T.toHomeomorph.toEquiv
    have hnt : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).Nontrivial :=
      ⟨EuclideanSpace.single 0 1, by simp, EuclideanSpace.single 1 1, by simp,
        fun he => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) he⟩
    exact (isConnected_sphere (by simp [← Module.finrank_eq_rank]) (0 : EuclideanSpace ℝ (Fin 4))
      zero_le_one).isPreconnected.infinite_of_nontrivial hnt (Set.toFinite _)
  obtain ⟨p, hp, -⟩ := hα e
  exact Bool.false_ne_true ((p.source.symm.trans (hp 0)).trans (hg' _))

end OtherComponent

section Lines

variable {k : Type w} [Field k] {G : Type v} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  {M : Type u} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M]

/-- **An invariant needs direct sums.**  The lines of a group, one in each degree, are an additive
spherical category without direct sums: it gives no manifold an invariant, not even the empty
one. -/
theorem not_isGradedStateSum_lines (φ : FundamentalGroup.Concat X x ≃* G)
    (o : Manifold.Orientation I M) (g : C(M, X)) (z : k) :
    letI := PointedSkel.charPivotal (1 : G →* kˣ)
    ∃ _ : IsAdditiveSpherical k (PointedSkel k G),
      ¬ IsGradedStateSum k (PointedSkel.grading k (MonoidHom.id G)) φ o g z := by
  let := PointedSkel.charPivotal (1 : G →* kˣ)
  have : IsSpherical (PointedSkel k G) := PointedSkel.isSpherical_iff.2 fun Y => by
    simp [PointedSkel.charPivotal_hom_val]
  refine ⟨⟨FurtherTheory.bijective_algebraMap_end_line _, fun Y Z =>
    inferInstanceAs (Module.Finite k (PointedSkel.homSubmodule Y Z))⟩, fun h => ?_⟩
  obtain ⟨T, oT, g', α, n, S, hS, hγ, -⟩ := (h z).2 rfl
  have := hγ.hasFiniteBiproducts
  have := Limits.hasZeroObject_of_hasFiniteBiproducts (PointedSkel k G)
  exact PointedSkel.not_isZero _ (Limits.isZero_zero (PointedSkel k G))

end Lines

end GradedStateSumSanity

end HQFT

end
