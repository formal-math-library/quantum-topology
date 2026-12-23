import Canon.DefectTQFT.FusionStateSum
import Canon.DefectTQFT.RelativeStateSum.Sanity
import Canon.Lemmas.DefectTQFT.HQFT.GradedLines
import Canon.Lemmas.DefectTQFT.StateSum.ComplementaryBalls.Main
import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours
import Canon.Lemmas.FurtherTheory.DefectTQFT.SignCategory
import Canon.Lemmas.FurtherTheory.DefectTQFT.SmallComplexes
import Canon.Lemmas.FurtherTheory.DefectTQFT.StateSumBases
import Canon.Lemmas.TensorCat.VecG.Grading

/-!
# Tests for the state sum of a graded fusion category

* The lines of the graded vector spaces of a group `A`, twisted by a 3-cocycle, are a system of
  colours, sorted by any homomorphism from `A`; its neutral component has as dimension the order
  of the kernel.
* All colours are simple objects.  A class of simples taken twice or left out, or the unit object in
  a wrong degree, gives zero.
* A vertex outside the outgoing end weighs the inverse of the dimension of the neutral component;
  an edge of the incoming end keeps the dimension of its object, one of the outgoing end does not,
  and ends that disagree on a common edge give zero.
* Labels that do not multiply around a triangle give zero.
* It is the vector of the manifold times the factor of the outgoing end.
* In other bases of the state spaces it is multiplied by the invertible changes of bases of the two
  ends.
* Without ends it is the invariant of Barrett and Westbury for the trivial group, which on the lens
  space `L(3, 1)` with a cocycle is `-i / √3`, and the state sum of Turaev and Virelizier for a
  graded category and the holonomies of a map.
* Two tetrahedra glued along their boundaries give `1 / |A|`, a cobordism between spheres has rank
  one, and the two complementary balls of a Pachner move have the same state sum.
-/

noncomputable section

namespace FurtherTheory.FusionStateSumSanity

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex DefectTQFT
open DefectTQFT.RelativeStateSumSanity (relativeStateSum_points relativeStateSum_eq_vector
  relativeStateSum_lens tetrahedron₁ tetrahedronBoundary colourDim_family
  sum_relativeStateSum_tetrahedron_eq_inv)

universe u v w u₁ v' w'

section Lines

variable {k : Type u} [Field k] {A : Type v} [Group A] [Fintype A] {Z : Type w} [Group Z]
  (θ : groupCohomology.mulCocycles₃ A kˣ)

/-- The lines of all degrees. -/
abbrev lines (a : A) : {Y : VecG k θ // IsSimpleObject k Y} :=
  ⟨VecG.single k θ a, VecG.isSimpleObject_single a⟩

open Classical in
/-- **Example.**  The lines of the graded vector spaces of a finite group `A`, twisted by a
3-cocycle, represent their simple objects, sorted by any homomorphism from `A`. -/
theorem isGradedColours_lines (φ : A →* Z) :
    IsGradedColours k (lines θ) fun z => Finset.univ.filter fun a => φ a = z :=
  ⟨VecG.isFiniteSemisimpleSpherical.1, fun X hX => VecG.existsUnique_iso_single hX,
    VecG.gradingOfHom φ, fun z a => by
      rw [Finset.mem_filter, VecG.gradingOfHom_component]
      exact ⟨fun h _ => h.2, fun h => ⟨Finset.mem_univ a, h PUnit.unit⟩⟩⟩

open Classical in
/-- The neutral component of these colours has as dimension the order of the kernel. -/
theorem colourDim_lines (φ : A →* Z) (z : Z) :
    colourDim k (lines θ) (Finset.univ.filter fun a => φ a = z) =
      (Nat.card {a // φ a = z} : k) := by
  rw [colourDim, PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  simp [VecG.scalarDim_eq, Fintype.card_subtype]

end Lines

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {G : Type v'} [Group G] {J : Type w'} {S : J → {X : C // IsSimpleObject k X}}
  {I : G → Finset J}

section Domain

/-- **No other objects.**  The colours are simple: an object is isomorphic to exactly one of them if
and only if it is simple. -/
theorem existsUnique_iso_iff (h : IsGradedColours k S I) (X : C) :
    (∃! j, Nonempty (X ≅ (S j : C))) ↔ IsSimpleObject k X :=
  ⟨fun ⟨j, ⟨e⟩, _⟩ => (S j).2.of_iso e.symm, h.2.1 X⟩

variable {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [LinearOrder U₁]
  [Fintype U₁] (K : PreAbstractSimplicialComplex V) (ℓ : K.OrdEdge → G) (P : Set (Fin 4 → V))
  (K₀ : PreAbstractSimplicialComplex U₀) (ℓ₀ : K₀.OrdEdge → G) (ι₀ : U₀ → V)
  (K₁ : PreAbstractSimplicialComplex U₁) (ℓ₁ : K₁.OrdEdge → G) (ι₁ : U₁ → V)

/-- **A class twice.**  If two of the objects are isomorphic the state sum is zero. -/
theorem fusionStateSum_eq_zero_of_iso {i j : J} (hij : i ≠ j) (e : (S i : C) ≅ S j) :
    fusionStateSum k S I K ℓ P K₀ ℓ₀ ι₀ K₁ ℓ₁ ι₁ = 0 :=
  funext fun _ => funext fun _ => if_neg fun h =>
    hij ((h.2.1 _ (S i).2).unique ⟨Iso.refl _⟩ ⟨e⟩)

/-- **A missing class.**  If a simple object is isomorphic to none of the objects the state sum is
zero. -/
theorem fusionStateSum_eq_zero_of_forall {X : C} (hX : IsSimpleObject k X)
    (h : ∀ j, IsEmpty (X ≅ (S j : C))) :
    fusionStateSum k S I K ℓ P K₀ ℓ₀ ι₀ K₁ ℓ₁ ι₁ = 0 :=
  funext fun _ => funext fun _ => if_neg fun hS =>
    let ⟨j, ⟨e⟩, _⟩ := hS.2.1 X hX
    (h j).false e

/-- **A wrong degree.**  If the unit object has another degree than one the state sum is zero. -/
theorem fusionStateSum_eq_zero_of_unit {j : J} (e : (S j : C) ≅ 𝟙_ C) (hj : j ∉ I 1) :
    fusionStateSum k S I K ℓ P K₀ ℓ₀ ι₀ K₁ ℓ₁ ι₁ = 0 :=
  funext fun _ => funext fun _ => if_neg fun ⟨_, _, γ, hγ⟩ =>
    hj ((hγ 1 j).2 (γ.of_iso e.symm γ.unit_mem))

end Domain

section Values

variable (h : IsGradedColours k S I)

include h

/-- **Vertices.**  Points weigh the inverse of the dimension of the neutral component each, except
those of the outgoing end. -/
theorem fusionStateSum_points {m m₁ : ℕ} (K : PreAbstractSimplicialComplex (Fin m))
    (K₁ : PreAbstractSimplicialComplex (Fin m₁)) [IsEmpty K.OrdEdge] [IsEmpty K.OrdTriangle]
    [IsEmpty K.OrdTetrahedron] [IsEmpty K₁.OrdEdge] [IsEmpty K₁.OrdTriangle]
    (ℓ : K.OrdEdge → G) (ℓ₀ : noVertices.OrdEdge → G) (ℓ₁ : K₁.OrdEdge → G) (P : Set (Fin 4 → Fin m))
    (ι₀ : Fin 0 → Fin m) (ι₁ : Fin m₁ → Fin m) (c₁ : Colouring k S K₁ fun e => I (ℓ₁ e))
    (c₀ : Colouring k S noVertices fun e => I (ℓ₀ e)) :
    fusionStateSum k S I K ℓ P noVertices ℓ₀ ι₀ K₁ ℓ₁ ι₁ c₁ c₀ =
      (colourDim k S (I 1))⁻¹ ^ (m - m₁) := by
  rw [fusionStateSum_eq h]
  exact relativeStateSum_points S (I 1) K K₁ _ _ _ P ι₀ ι₁ c₁ c₀

/-- **Flat labels.**  If the labels of the edges of a triangle do not multiply, the state sum is
zero: there is no morphism between the objects of these degrees. -/
theorem fusionStateSum_eq_zero_of_ne {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀]
    [LinearOrder U₁] [Fintype U₁] {K : PreAbstractSimplicialComplex V} {ℓ : K.OrdEdge → G}
    {t : K.OrdTriangle} (ht : ℓ t.edge1 ≠ ℓ t.edge0 * ℓ t.edge2) (P : Set (Fin 4 → V))
    (K₀ : PreAbstractSimplicialComplex U₀) (ℓ₀ : K₀.OrdEdge → G) (ι₀ : U₀ → V)
    (K₁ : PreAbstractSimplicialComplex U₁) (ℓ₁ : K₁.OrdEdge → G) (ι₁ : U₁ → V) :
    fusionStateSum k S I K ℓ P K₀ ℓ₀ ι₀ K₁ ℓ₁ ι₁ = 0 := by
  obtain ⟨-, -, γ, hγ⟩ := h
  have : IsEmpty (Colouring k S K fun e => I (ℓ e)) := ⟨fun c => by
    have : Subsingleton ((StateSum.categoryModel k C).H (S (c.1 t.edge0).1) (S (c.1 t.edge1).1)
        (S (c.1 t.edge2).1)) :=
      subsingleton_of_forall_eq (0 : (S (c.1 t.edge1).1 : C) ⟶
          (S (c.1 t.edge0).1 : C) ⊗ S (c.1 t.edge2).1)
        (γ.eq_zero_of_ne ht ((hγ _ _).1 (c.1 t.edge1).2)
          (γ.tensor_mem ((hγ _ _).1 (c.1 t.edge0).2) ((hγ _ _).1 (c.1 t.edge2).2)))
    exact (Fin.cast (Module.finrank_zero_of_subsingleton (R := k)) (c.2 t)).elim0⟩
  funext c₁ c₀
  unfold fusionStateSum
  simp

/-- **The incoming end.**  An edge of the incoming end keeps the dimension of its object, and its
two vertices have their weights. -/
theorem fusionStateSum_incomingEdge (P : Set (Fin 4 → Fin 2)) (g : G) (j : {j // j ∈ I g})
    (ℓ₁ : noVertices.OrdEdge → G) (c₁ : Colouring k S noVertices fun e => I (ℓ₁ e)) :
    fusionStateSum k S I oneEdge (fun _ => g) P oneEdge (fun _ => g) id noVertices ℓ₁ Fin.elim0 c₁
        (colourEdge (I g) j) =
      (colourDim k S (I 1))⁻¹ ^ 2 * StateSum.sphericalTrace k (S j : C) (𝟙 _) := by
  classical
  rw [fusionStateSum, if_pos h, Finset.sum_eq_single (colourEdge (I g) j)]
  · rw [if_pos ⟨⟨fun e e' _ => by rw [Subsingleton.elim e' e], fun t => isEmptyElim t⟩,
      ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩⟩,
      finprod_eq_one_of_forall_eq_one fun σ => isEmptyElim σ, one_mul, finprod_unique,
      if_neg fun ⟨e, _⟩ => e.1.1.elim0]
    rfl
  · intro c _ hc
    refine if_neg fun h => hc ?_
    rw [eq_colourEdge c]
    exact congrArg _ (Subtype.ext (h.1.1 theEdge theEdge rfl))
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The outgoing end.**  An edge of the outgoing end and its vertices weigh nothing. -/
theorem fusionStateSum_outgoingEdge (P : Set (Fin 4 → Fin 2)) (g : G) (j : {j // j ∈ I g})
    (ℓ₀ : noVertices.OrdEdge → G) (c₀ : Colouring k S noVertices fun e => I (ℓ₀ e)) :
    fusionStateSum k S I oneEdge (fun _ => g) P noVertices ℓ₀ Fin.elim0 oneEdge (fun _ => g) id
        (colourEdge (I g) j) c₀ = 1 := by
  classical
  rw [fusionStateSum, if_pos h, Finset.sum_eq_single (colourEdge (I g) j)]
  · rw [if_pos ⟨⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩,
      ⟨fun e e' _ => by rw [Subsingleton.elim e' e], fun t => isEmptyElim t⟩⟩,
      finprod_eq_one_of_forall_eq_one fun σ => isEmptyElim σ, one_mul, finprod_unique,
      if_pos ⟨theEdge, rfl⟩]
    simp
  · intro c _ hc
    refine if_neg fun h => hc ?_
    rw [eq_colourEdge c]
    exact congrArg _ (Subtype.ext (h.2.1 theEdge theEdge rfl))
  · exact fun h => absurd (Finset.mem_univ _) h

omit h in
/-- **Different colours.**  An edge common to the two ends must have one colour. -/
theorem fusionStateSum_eq_zero_of_colour_ne (P : Set (Fin 4 → Fin 2)) {g : G} {i j : {j // j ∈ I g}}
    (hij : i ≠ j) :
    fusionStateSum k S I oneEdge (fun _ => g) P oneEdge (fun _ => g) id oneEdge (fun _ => g) id
        (colourEdge (I g) j) (colourEdge (I g) i) = 0 := by
  classical
  unfold fusionStateSum
  rw [Finset.sum_eq_zero fun c _ => if_neg fun h => hij (Subtype.ext ?_), mul_zero, ite_self]
  exact (h.1.1 theEdge theEdge rfl).symm.trans (h.2.1 theEdge theEdge rfl)

end Values

section Bases

open StateSumBases
open scoped Matrix

/-- **The bases.**  In any other bases `b` of the state spaces the state sum is multiplied at each
end by the change of bases of the colourings of that end, so the choice of the bases changes
nothing but the coordinates. -/
theorem stateSumIn_eq_mul_fusionStateSum (h : IsGradedColours k S I) (b : TriangleBases k C)
    {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [Fintype U₀] [LinearOrder U₁]
    [Fintype U₁] {K : PreAbstractSimplicialComplex V} {K₀ : PreAbstractSimplicialComplex U₀}
    {K₁ : PreAbstractSimplicialComplex U₁} {ι₀ : U₀ → V} {ι₁ : U₁ → V} {P : Set (Fin 4 → V)}
    {h₀ : Lines.IsEnd ι₀ K K₀} {h₁ : Lines.IsEnd ι₁ K K₁} (hP : IsOrientedWithEnds P h₀ h₁)
    (ℓ : K.OrdEdge → G) (ℓ₀ : K₀.OrdEdge → G) (ℓ₁ : K₁.OrdEdge → G) :
    stateSumIn S b (I 1) K (fun e => I (ℓ e)) P K₀ (fun e => I (ℓ₀ e)) ι₀ K₁
        (fun e => I (ℓ₁ e)) ι₁ =
      baseChange (S := S) (B := fun e => I (ℓ₁ e)) (fun _ _ _ => Module.finBasis k _) b
          (fun t => ∃ σ : K.OrdTetrahedron, IsInput P σ (h₁.triangle t)) *
        fusionStateSum k S I K ℓ P K₀ ℓ₀ ι₀ K₁ ℓ₁ ι₁ *
        (baseChange (S := S) (B := fun e => I (ℓ₀ e)) (fun _ _ _ => Module.finBasis k _) b fun t =>
          ∃ σ : K.OrdTetrahedron, IsInput P σ (h₀.triangle t))ᵀ := by
  rw [fusionStateSum_eq h, relativeStateSum_eq_stateSumIn]
  exact stateSumIn_eq_mul _ b _ hP

omit [Group G] in
open Classical in
/-- The change of bases of the colourings of an end is invertible. -/
theorem isUnit_baseChange {U : Type} [LinearOrder U] [Fintype U]
    {L : PreAbstractSimplicialComplex U} (b b' : TriangleBases k C) (Q : L.OrdTriangle → Prop)
    (ℓ : L.OrdEdge → G) :
    ∃ M : Matrix (Colouring k S L fun e => I (ℓ e)) (Colouring k S L fun e => I (ℓ e)) k,
      baseChange b b' Q * M = 1 ∧ M * baseChange b b' Q = 1 :=
  ⟨baseChange b' b Q, baseChange_mul_baseChange b b' Q, baseChange_mul_baseChange b' b Q⟩

/-- A tetrahedron whose boundary is the outgoing end is of the kind considered there. -/
theorem isOrientedWithEnds_tetrahedron (P : Set (Fin 4 → Fin 4))
    (h₀ : Lines.IsEnd (Fin.elim0 : Fin 0 → Fin 4) tetrahedron₁ noVertices)
    (h₁ : Lines.IsEnd (id : Fin 4 → Fin 4) tetrahedron₁ tetrahedronBoundary) :
    IsOrientedWithEnds P h₀ h₁ := by
  have hσ (σ σ' : tetrahedron₁.OrdTetrahedron) : σ = σ' := by
    have key : ∀ a b c d : Fin 4, a < b → b < c → c < d → (a, b, c, d) = (0, 1, 2, 3) := by decide
    exact Subtype.ext ((key _ _ _ _ σ.2.1 σ.2.2.1 σ.2.2.2.1).trans
      (key _ _ _ _ σ'.2.1 σ'.2.2.1 σ'.2.2.2.1).symm)
  let σ : tetrahedron₁.OrdTetrahedron :=
    ⟨(0, 1, 2, 3), by decide, by decide, by decide, Finset.insert_nonempty _ _⟩
  have hface (t : tetrahedron₁.OrdTriangle) : (t = σ.face1 ∨ t = σ.face3) ↔
      ¬ (t = σ.face0 ∨ t = σ.face2) := by
    have key : ∀ a b c : Fin 4, a < b → b < c → ((a, b, c) = (0, 2, 3) ∨ (a, b, c) = (0, 1, 2) ↔
        ¬ ((a, b, c) = (1, 2, 3) ∨ (a, b, c) = (0, 1, 3))) := by decide
    have he (t' : tetrahedron₁.OrdTriangle) : t = t' ↔ t.1 = t'.1 := Subtype.ext_iff
    rw [he, he, he, he]
    exact key _ _ _ t.2.1 t.2.2.1
  have hio (t : tetrahedron₁.OrdTriangle) : (∃ σ : tetrahedron₁.OrdTetrahedron, IsInput P σ t) ↔
      ¬ ∃ σ : tetrahedron₁.OrdTetrahedron, IsOutput P σ t := by
    rw [show (∃ σ : tetrahedron₁.OrdTetrahedron, IsInput P σ t) ↔ IsInput P σ t from
        ⟨fun ⟨σ', h⟩ => hσ σ' σ ▸ h, fun h => ⟨σ, h⟩⟩,
      show (∃ σ : tetrahedron₁.OrdTetrahedron, IsOutput P σ t) ↔ IsOutput P σ t from
        ⟨fun ⟨σ', h⟩ => hσ σ' σ ▸ h, fun h => ⟨σ, h⟩⟩]
    unfold IsInput IsOutput TensorNetwork.IsVectorSlot TensorNetwork.IsCovectorSlot
    by_cases h : σ.toFun ∈ P
    · rw [if_pos h, if_pos h]
      exact hface t
    · rw [if_neg h, if_neg h]
      exact (not_iff_comm.1 (hface t).symm).symm
  exact ⟨fun a => a.elim0, fun _ σ σ' _ _ => hσ σ σ', fun _ σ σ' _ _ => hσ σ σ',
    fun t _ ht => absurd rfl (ht ⟨t.1, t.2.1, t.2.2.1, Finset.insert_nonempty _ _,
      Finset.card_le_three⟩), fun t => hio _, fun t => hio _⟩

end Bases

open Classical in
/-- **The neutral component.**  For the lines of a group `A` graded along a homomorphism a point
weighs the inverse of the order of the kernel. -/
theorem fusionStateSum_lines_point {k : Type u} [Field k] {A : Type v} [Group A] [Fintype A]
    {Z : Type w} [Group Z] (θ : groupCohomology.mulCocycles₃ A kˣ) (φ : A →* Z) :
    fusionStateSum k (lines θ) (fun z => Finset.univ.filter fun a => φ a = z) onePoint (fun _ => 1)
        ∅ noVertices (fun _ => 1) Fin.elim0 noVertices (fun _ => 1) Fin.elim0 (colourNothing _)
        (colourNothing _) = (Nat.card φ.ker : k)⁻¹ := by
  rw [fusionStateSum_points (isGradedColours_lines θ φ), colourDim_lines]
  exact pow_one _

section Sign

/-- **Example.**  The two lines graded by `ℤ/2`, of dimensions `1` and `-1`, are a system of colours
without a grading. -/
theorem isGradedColours_line :
    IsGradedColours ℚ SignCategory.line fun _ : Unit => Finset.univ :=
  isGradedColours_of_existsUnique Unit SignCategory.isSemisimpleSpherical fun X _ =>
    SignCategory.existsUnique_iso X

/-- A point weighs `1 / 2`. -/
theorem fusionStateSum_line_point :
    fusionStateSum ℚ SignCategory.line (fun _ : Unit => Finset.univ) onePoint (fun _ => 1) ∅
        noVertices (fun _ => 1) Fin.elim0 noVertices (fun _ => 1) Fin.elim0
        (colourNothing Finset.univ) (colourNothing Finset.univ) = 1 / 2 := by
  rw [fusionStateSum_points isGradedColours_line, SignCategory.colourDim_line]
  norm_num

/-- A point that is the outgoing end weighs nothing. -/
theorem fusionStateSum_line_outgoingPoint (c : Colouring ℚ SignCategory.line onePoint fun _ => Finset.univ) :
    fusionStateSum ℚ SignCategory.line (fun _ : Unit => Finset.univ) onePoint (fun _ => 1) ∅
        noVertices (fun _ => 1) Fin.elim0 onePoint (fun _ => 1) id c
        (colourNothing Finset.univ) = 1 := by
  rw [fusionStateSum_points isGradedColours_line]
  norm_num

/-- An edge of the incoming end with the object of dimension `-1` gives `-1 / 4`. -/
theorem fusionStateSum_line_incomingEdge :
    fusionStateSum ℚ SignCategory.line (fun _ : Unit => Finset.univ) oneEdge (fun _ => 1) ∅
        oneEdge (fun _ => 1) id noVertices (fun _ => 1) Fin.elim0 (colourNothing Finset.univ)
        (colourEdge Finset.univ ⟨1, Finset.mem_univ _⟩) = -1 / 4 := by
  rw [fusionStateSum_incomingEdge isGradedColours_line ∅ 1 ⟨1, Finset.mem_univ _⟩,
    SignCategory.colourDim_line,
    StateSum.sphericalTrace_id, SignCategory.scalarDim_line, Pointed.signCharacter_one]
  norm_num

/-- The same edge in the outgoing end gives `1`. -/
theorem fusionStateSum_line_outgoingEdge :
    fusionStateSum ℚ SignCategory.line (fun _ : Unit => Finset.univ) oneEdge (fun _ => 1) ∅
        noVertices (fun _ => 1) Fin.elim0 oneEdge (fun _ => 1) id
        (colourEdge Finset.univ ⟨1, Finset.mem_univ _⟩) (colourNothing Finset.univ) = 1 :=
  fusionStateSum_outgoingEdge isGradedColours_line ∅ 1 ⟨1, Finset.mem_univ _⟩ _ _

/-- The edge with two different objects at the two ends gives `0`. -/
theorem fusionStateSum_line_ne :
    fusionStateSum ℚ SignCategory.line (fun _ : Unit => Finset.univ) oneEdge (fun _ => 1) ∅
        oneEdge (fun _ => 1) id oneEdge (fun _ => 1) id
        (colourEdge Finset.univ ⟨1, Finset.mem_univ _⟩)
        (colourEdge Finset.univ ⟨0, Finset.mem_univ _⟩) = 0 :=
  fusionStateSum_eq_zero_of_colour_ne (g := 1) ∅ fun h => zero_ne_one (congrArg Subtype.val h)

/-- With both lines taken twice the point gives `0`. -/
theorem fusionStateSum_line_twice :
    fusionStateSum ℚ (fun j : ZMod 2 × Bool => SignCategory.line j.1)
        (fun _ : Unit => Finset.univ) onePoint (fun _ => 1) ∅ noVertices (fun _ => 1) Fin.elim0
        noVertices (fun _ => 1) Fin.elim0 (colourNothing Finset.univ)
        (colourNothing Finset.univ) = 0 := by
  rw [fusionStateSum_eq_zero_of_iso (i := (0, true)) (j := (0, false)) _ _ _ _ _ _ _ _ _
    (by decide) (Iso.refl _)]
  rfl

end Sign

section Closed

variable {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} {P : Set (Fin 4 → Fin m)}

/-- **No grading, no ends.**  Over a trivial group, without ends, it is the invariant of Barrett and
Westbury of the closed manifold. -/
theorem fusionStateSum_eq_invariant [Subsingleton G] [Fintype J] (hC : IsSemisimpleSpherical k C)
    (hS : ∀ X : C, IsSimpleObject k X → ∃! j, Nonempty (X ≅ (S j : C)))
    (hK : K.IsSingularManifold) (hv : ∀ v, {v} ∈ K.faces) (hP : K.IsOrientation P)
    (ℓ : K.OrdEdge → G) (ℓ₀ ℓ₁ : noVertices.OrdEdge → G)
    (c₀ c₁ : Colouring k S noVertices fun _ => (Finset.univ : Finset J)) :
    fusionStateSum k S (fun _ : G => Finset.univ) K ℓ P noVertices ℓ₀ Fin.elim0 noVertices ℓ₁ Fin.elim0
        c₁ c₀ = StateSum.invariant k (Set.range S) K P := by
  rw [fusionStateSum_of_subsingleton hC hS]
  refine DefectTQFT.relativeStateSum_eq_invariant S (fun i j hij => (hS _ (S i).2).unique
    ⟨Iso.refl _⟩ ⟨eqToIso (congrArg Subtype.val hij)⟩) (fun X hX => ?_) hK hv hP _ _ c₀ c₁
  obtain ⟨j, hj, hu⟩ := hS X hX
  refine ⟨S j, ⟨⟨j, rfl⟩, hj⟩, ?_⟩
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  rw [hu i hi]

omit [IsAdditiveSpherical k C] in
/-- **Holonomies, no ends.**  For a `G`-fusion category and labels inverse to the holonomies of a
map to a `K(G, 1)` it is, without ends, the state sum of the closed manifold with this map. -/
theorem fusionStateSum_eq_gradedStateSum [IsAdditiveSpherical k C] {γ : TensorCat.Grading G C}
    (hγ : γ.IsGFusion k) {n : G → ℕ} {R : ∀ a, Fin (n a) → C}
    (hR : ∀ a, γ.IsRepresentativeSimples k a (R a)) {M : Type w} [TopologicalSpace M]
    (T : TriangulationB M) (oT : T.Orientation 3)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) (ℓ₀ ℓ₁ : noVertices.OrdEdge → G)
    (c₀ : Colouring k (fun j : Σ a, Fin (n a) => (⟨R j.1 j.2, (hR j.1).end_scalar j.2⟩ :
      {X : C // IsSimpleObject k X})) noVertices fun e =>
        (Finset.univ : Finset (Fin (n (ℓ₀ e)))).map ⟨Sigma.mk (ℓ₀ e), sigma_mk_injective⟩)
    (c₁ : Colouring k (fun j : Σ a, Fin (n a) => (⟨R j.1 j.2, (hR j.1).end_scalar j.2⟩ :
      {X : C // IsSimpleObject k X})) noVertices fun e =>
        (Finset.univ : Finset (Fin (n (ℓ₁ e)))).map ⟨Sigma.mk (ℓ₁ e), sigma_mk_injective⟩) :
    fusionStateSum k _ (fun a => (Finset.univ : Finset (Fin (n a))).map
        ⟨Sigma.mk a, sigma_mk_injective⟩) T.complex.toPreAbstractSimplicialComplex
        (fun e => (α e)⁻¹) oT.negSigns.positiveOrderings noVertices ℓ₀ Fin.elim0 noVertices ℓ₁ Fin.elim0
        c₁ c₀ =
      HQFT.gradedStateSum k n R (fun a i => (hR a).end_scalar i) T oT α := by
  rw [fusionStateSum_eq (isGradedColours_of_isGFusion hγ hR)]
  exact relativeStateSum_eq_gradedStateSum (fun a i => ⟨R a i, (hR a).end_scalar i⟩) T oT hK α
    _ _ _ _ _ _ c₀ c₁

end Closed

section Lens

open groupCohomology LensThreeOne

/-- **The orientation.**  On the lens space `L(3, 1)`, with the graded vector spaces of a cocycle,
without a grading and with the signs opposite to the orientation, the value is `-i / √3`. -/
theorem fusionStateSum_lens
    (c₀ c₁ : Colouring ℂ (lines (k := ℂ) (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle))
      noVertices fun _ => Finset.univ) :
    fusionStateSum ℂ (lines _) (fun _ : Unit => Finset.univ)
        triangulation.complex.toPreAbstractSimplicialComplex (fun _ => 1)
        orientation.negSigns.positiveOrderings noVertices (fun _ => 1) Fin.elim0 noVertices (fun _ => 1)
        Fin.elim0 c₁ c₀ = -Complex.I / (Real.sqrt 3 : ℝ) := by
  rw [fusionStateSum_of_subsingleton VecG.isFiniteSemisimpleSpherical.1 fun X hX =>
    VecG.existsUnique_iso_single hX]
  exact relativeStateSum_lens _ _ c₀ c₁

end Lens

section Vector

variable {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [LinearOrder U₁]
  [Fintype U₁] {K : PreAbstractSimplicialComplex V}
  {K₀ : PreAbstractSimplicialComplex U₀} {K₁ : PreAbstractSimplicialComplex U₁}

open Classical in
/-- **The vector and the linear map.**  If the dimensions are not zero and the outgoing end is
embedded, an entry is `D ^ |U₁| / ∏ d` over that end, `D` the dimension of the neutral component,
times the entry of the vector of the manifold: `D⁻¹` at every vertex, the dimension at every edge,
the sum over the colourings by objects of the degrees of the labels extending those of both ends. -/
theorem fusionStateSum_eq_vector (h : IsGradedColours k S I) (hD : colourDim k S (I 1) ≠ 0)
    (ℓ : K.OrdEdge → G) (P : Set (Fin 4 → V)) (ℓ₀ : K₀.OrdEdge → G) (ι₀ : U₀ → V)
    (ℓ₁ : K₁.OrdEdge → G) (ι₁ : U₁ → V) (hι₁ : Function.Injective ι₁)
    (f₁ : K₁.OrdEdge ↪ K.OrdEdge) (hf₁ : ∀ e, (f₁ e).1 = (ι₁ e.1.1, ι₁ e.1.2))
    (c₁ : Colouring k S K₁ fun e => I (ℓ₁ e)) (c₀ : Colouring k S K₀ fun e => I (ℓ₀ e)) :
    fusionStateSum k S I K ℓ P K₀ ℓ₀ ι₀ K₁ ℓ₁ ι₁ c₁ c₀ =
      colourDim k S (I 1) ^ Fintype.card U₁ /
          (∏ᶠ e, StateSum.sphericalTrace k (S (c₁.1 e).1 : C) (𝟙 _)) *
        ((colourDim k S (I 1))⁻¹ ^ Fintype.card V * ∑ c : Colouring k S K fun e => I (ℓ e),
          if Restricts ι₀ c c₀ ∧ Restricts ι₁ c c₁ then
            (∏ᶠ σ : K.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
              (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
              (fun e => S (c.1 e).1) c.2 σ) *
              ∏ᶠ e : K.OrdEdge, StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)
          else 0) := by
  rw [fusionStateSum_eq h]
  refine relativeStateSum_eq_vector S (I 1) hD (fun j => ?_) _ P _ ι₀ _ ι₁ hι₁ f₁ hf₁ c₁ c₀
  rw [StateSum.sphericalTrace_id]
  exact StateSum.scalarDim_ne_zero_of_isSimpleObject k h.1.1.algebraMap_bijective h.1.2.1 (S j).2

end Vector

section Sphere

variable {A : Type v} [Group A] [Finite A] {n : ℕ} (f : Fin n ≃ A)

/-- Without a grading the lines of a finite group are a system of colours. -/
theorem isGradedColours_family {k : Type w'} [Field k] :
    IsGradedColours k (Lines.family k f) fun _ : Unit => Finset.univ :=
  isGradedColours_of_existsUnique Unit VecG.isFiniteSemisimpleSpherical.1 fun X hX => by
    obtain ⟨a, ha, hu⟩ := VecG.existsUnique_iso_single hX
    exact ⟨f.symm a, by simpa [Lines.family] using ha, fun j hj => f.injective (by
      simpa using hu (f j) hj)⟩

variable {k : Type w'} [Field k] [CharZero k]

/-- **The 3-sphere.**  For the graded vector spaces of a finite group `A` without a grading, two
tetrahedra with opposite orientations glued along their boundaries give `1 / |A|`: gluing is the
product of matrices, and the vertices of the common sphere weigh once. -/
theorem sum_fusionStateSum_tetrahedron (P : Set (Fin 4 → Fin 4)) :
    ∑ c, fusionStateSum k (Lines.family k f) (fun _ : Unit => Finset.univ) tetrahedron₁
        (fun _ => 1) P noVertices (fun _ => 1) Fin.elim0 tetrahedronBoundary (fun _ => 1) id c
          (Lines.trivialColouring f) *
      fusionStateSum k (Lines.family k f) (fun _ : Unit => Finset.univ) tetrahedron₁
        (fun _ => 1) Pᶜ tetrahedronBoundary (fun _ => 1) id noVertices (fun _ => 1) Fin.elim0
          (Lines.trivialColouring f) c = (n : k)⁻¹ := by
  rw [fusionStateSum_eq (isGradedColours_family f), fusionStateSum_eq (isGradedColours_family f)]
  exact sum_relativeStateSum_tetrahedron_eq_inv f P

/-- **The space of a 2-sphere is a line.**  For the graded vector spaces of a finite group without
a grading the state sum of a cobordism between spheres has rank one; so has that between any two
surfaces whose triangulation has a vertex joined to all others by edges and triangles. -/
theorem rank_fusionStateSum {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀]
    [Fintype U₀] [LinearOrder U₁] [Fintype U₁] {K : PreAbstractSimplicialComplex V}
    {K₀ : PreAbstractSimplicialComplex U₀} {K₁ : PreAbstractSimplicialComplex U₁}
    [Fintype K.OrdTetrahedron] [Fintype K.OrdTriangle] [Fintype K₀.OrdTriangle]
    [Fintype K₁.OrdTriangle] {ι₀ : U₀ → V} {ι₁ : U₁ → V} (P : Set (Fin 4 → V))
    (h₀ : Lines.IsEnd ι₀ K K₀) (h₁ : Lines.IsEnd ι₁ K K₁) (hι : ∀ a b, ι₀ a ≠ ι₁ b)
    (hP : ∀ t : K.OrdTriangle, (∀ t₀, t ≠ h₀.triangle t₀) → (∀ t₁, t ≠ h₁.triangle t₁) →
      Lines.coefficient P t = 0)
    {v₀ : U₀} {v₁ : U₁} (hv₀ : Lines.IsConeVertex K₀ v₀) (hv₁ : Lines.IsConeVertex K₁ v₁) :
    (fusionStateSum k (Lines.family k f) (fun _ : Unit => Finset.univ) K (fun _ => 1) P K₀
      (fun _ => 1) ι₀ K₁ (fun _ => 1) ι₁).rank = 1 := by
  rw [fusionStateSum_eq (isGradedColours_family f)]
  refine Lines.rank_relativeStateSum f ?_ P h₀ h₁ hι hP hv₀ hv₁
  rw [colourDim_family, Finset.card_univ, Fintype.card_fin]
  exact Nat.cast_ne_zero.2 fun h => by subst h; exact (f.symm 1).elim0

end Sphere

section Moves

variable {n : ℕ} {R : Fin n → {X : C // IsSimpleObject k X}}

/-- **Pachner moves.**  Without a grading the two complementary balls of the boundary of the
4-simplex, for a division of its five tetrahedra into two parts, have the same state sum relative
to their common boundary, up to the weights of the numbers that are no vertices of them. -/
theorem fusionStateSum_pachner (hC : IsFiniteSemisimpleSpherical k C)
    (hR : ∀ X : C, IsSimpleObject k X → ∃! j, Nonempty (X ≅ (R j : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) {T : Finset (Fin 5)} (hT : T.Nonempty)
    (hT' : T ≠ Finset.univ) (ε : ℤˣ) {L : PreAbstractSimplicialComplex (Fin 5)}
    (hL : L.faces = (simplexBoundaryBall 3 T).faces ∩ (simplexBoundaryBall 3 Tᶜ).faces)
    {P P' : Set (Fin 4 → Fin 5)}
    (hP : ∀ σ : (simplexBoundaryBall 3 T).OrdTetrahedron, σ.toFun ∈ P ↔
      DefectTQFT.simplexBoundaryOrientation 3 ε (List.ofFn σ.toFun) = -1)
    (hP' : ∀ σ : (simplexBoundaryBall 3 Tᶜ).OrdTetrahedron, σ.toFun ∈ P' ↔
      DefectTQFT.simplexBoundaryOrientation 3 (-ε) (List.ofFn σ.toFun) = -1)
    (c₁ : Colouring k R noVertices fun _ => Finset.univ) (c₀ : Colouring k R L fun _ => Finset.univ) :
    IsAdditiveSpherical.categoryDim k C ^ (5 - (simplexBoundaryBall 3 T).vertices.ncard) *
        fusionStateSum k R (fun _ : Unit => Finset.univ) (simplexBoundaryBall 3 T) (fun _ => 1) P L
          (fun _ => 1) id noVertices (fun _ => 1) Fin.elim0 c₁ c₀ =
      IsAdditiveSpherical.categoryDim k C ^ (5 - (simplexBoundaryBall 3 Tᶜ).vertices.ncard) *
        fusionStateSum k R (fun _ : Unit => Finset.univ) (simplexBoundaryBall 3 Tᶜ) (fun _ => 1) P' L
          (fun _ => 1) id noVertices (fun _ => 1) Fin.elim0 c₁ c₀ := by
  rw [fusionStateSum_of_subsingleton hC.1 hR, fusionStateSum_of_subsingleton hC.1 hR]
  exact ComplementaryBalls.relativeStateSum_eq hC (fun i => (R i).2)
    (fun i j hij => (hR _ (R i).2).unique ⟨Iso.refl _⟩ hij) (fun X hX => (hR X hX).exists) hdim hT
    hT' ε hL hP hP' c₁ c₁ c₀

end Moves

end FurtherTheory.FusionStateSumSanity

end
