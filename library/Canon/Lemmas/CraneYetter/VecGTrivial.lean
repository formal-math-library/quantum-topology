/-
The Crane–Yetter state sum of graded vector spaces with the trivial braiding.
-/
import Canon.CraneYetter.Invariant
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.Colouring
import Canon.Lemmas.CraneYetter.Network
import Canon.Lemmas.CraneYetter.Unit
import Canon.Lemmas.CraneYetter.VecG
import Canon.Lemmas.TensorCat.VecG.Modular

/-!
# The state sum of graded vector spaces with the trivial braiding

For the graded vector spaces of a finite abelian group `G` with the trivial associator, the
trivial braiding and the trivial twist, every simple object is a line, every morphism between
tensor products of lines is a scalar and the scalars of the associators and braidings are `1`.
So the symbols of the 4-simplices of an oriented triangulation multiply to `1`, a colouring is
a 2-cocycle on the triangles with values in `G`, and the state sum is
`|G| ^ (n₀ - n₁)` times the number of these cocycles.

* `TensorCat.VecG.lineScalar`: the scalar of a morphism between lines.
* `CraneYetter.finprod_fifteenJ_vecGTrivial`: the product of the symbols is `1`.
* `CraneYetter.IsStateSum.eq_natCard_cocycle_vecGTrivial`: the value of every state sum.
-/

universe u v

open CategoryTheory MonoidalCategory Module groupCohomology groupCohomology.mulAbelianCocycles₃

namespace TensorCat.VecG

section Lines

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- A tensor product of lines is a line. -/
@[instance_reducible]
def uniqueLineTensor (X Y : VecG k ω) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι :=
  { default := ((default : X.ι), (default : Y.ι))
    uniq := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }

attribute [local instance] uniqueLineTensor

/-- The scalar of a morphism between two lines: the entry of its matrix. -/
def lineScalar {X Y : VecG k ω} [Unique X.ι] [Unique Y.ι] (f : X ⟶ Y) : k :=
  mat f default default

/-- A morphism between lines is determined by its scalar. -/
theorem hom_ext_lineScalar {X Y : VecG k ω} [Unique X.ι] [Unique Y.ι] {f g : X ⟶ Y}
    (h : lineScalar f = lineScalar g) : f = g :=
  hom_ext fun i j => by rw [Subsingleton.elim i default, Subsingleton.elim j default]; exact h

/-- The identity of a line has scalar `1`. -/
theorem lineScalar_id (X : VecG k ω) [Unique X.ι] : lineScalar (𝟙 X) = 1 := by
  rw [lineScalar, mat_id, Matrix.one_apply_eq]

/-- The scalar of a composite of morphisms of lines is the product of the scalars. -/
theorem lineScalar_comp {X Y Z : VecG k ω} [Unique X.ι] [Unique Y.ι] [Unique Z.ι] (f : X ⟶ Y)
    (g : Y ⟶ Z) : lineScalar (f ≫ g) = lineScalar f * lineScalar g := by
  rw [lineScalar, mat_comp_apply, Fintype.sum_unique]
  rfl

/-- Tensoring a morphism of lines with a line on the left keeps its scalar. -/
theorem lineScalar_whiskerLeft (W : VecG k ω) {X Y : VecG k ω} [Unique W.ι] [Unique X.ι]
    [Unique Y.ι] (f : X ⟶ Y) : lineScalar (W ◁ f) = lineScalar f := by
  rw [lineScalar, mat_whiskerLeft, if_pos (Subsingleton.elim _ _)]
  exact congrArg₂ (mat f) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Tensoring a morphism of lines with a line on the right keeps its scalar. -/
theorem lineScalar_whiskerRight (W : VecG k ω) {X Y : VecG k ω} [Unique W.ι] [Unique X.ι]
    [Unique Y.ι] (f : X ⟶ Y) : lineScalar (f ▷ W) = lineScalar f := by
  rw [lineScalar, mat_whiskerRight, if_pos (Subsingleton.elim _ _)]
  exact congrArg₂ (mat f) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- A morphism between lines with a non-zero scalar is an isomorphism. -/
theorem isIso_of_lineScalar_ne_zero {k : Type u} [Field k] {G : Type v} [Group G]
    {ω : mulCocycles₃ G kˣ} {X Y : VecG k ω} [Unique X.ι] [Unique Y.ι] {f : X ⟶ Y}
    (hf : lineScalar f ≠ 0) : IsIso f := by
  have hdeg : Y.deg default = X.deg default := by
    by_contra h
    exact hf (mat_eq_zero f (Ne.symm h))
  let e : X.ι ≃ Y.ι := Equiv.ofUnique _ _
  have he : Obj.DegPreserving X Y e := fun i => by
    rw [Subsingleton.elim (e i) default, Subsingleton.elim i default, hdeg]
  have : f = (monoIso e he fun _ => Units.mk0 _ hf).hom := hom_ext_lineScalar (by
    unfold lineScalar
    rw [monoIso_hom, mat_mono_apply, if_pos (Subsingleton.elim _ _)]
    rfl)
  rw [this]
  infer_instance

end Lines

section Trivial

attribute [local instance] uniqueLineTensor

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]
  {X Y Z : VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))} [Unique X.ι] [Unique Y.ι]

/-- The associator of lines has scalar `1` for the trivial cocycle. -/
theorem lineScalar_associator_hom [Unique Z.ι] : lineScalar (α_ X Y Z).hom = 1 := by
  rw [lineScalar, mat_associator_hom, if_pos (Subsingleton.elim _ _)]
  rfl

/-- The inverse associator of lines has scalar `1` for the trivial cocycle. -/
theorem lineScalar_associator_inv [Unique Z.ι] : lineScalar (α_ X Y Z).inv = 1 := by
  have h := lineScalar_comp (α_ X Y Z).hom (α_ X Y Z).inv
  rwa [Iso.hom_inv_id, lineScalar_id, lineScalar_associator_hom, one_mul, eq_comm] at h

/-- The trivial braiding of two lines has scalar `1`. -/
theorem lineScalar_braiding_hom : lineScalar (β_ X Y).hom = 1 := by
  change lineScalar (braidingIso (1 : mulAbelianCocycles₃ G kˣ).1.2 X Y).hom = 1
  rw [lineScalar, braidingIso_hom, mat_mono_apply, if_pos (Subsingleton.elim _ _)]
  rfl

/-- The inverse of the trivial braiding of two lines has scalar `1`. -/
theorem lineScalar_braiding_inv : lineScalar (β_ X Y).inv = 1 := by
  have h := lineScalar_comp (β_ X Y).hom (β_ X Y).inv
  rwa [Iso.hom_inv_id, lineScalar_id, lineScalar_braiding_hom, one_mul, eq_comm] at h

/-- The scalar of the trace of an endomorphism of a line. -/
theorem endScalar_ribbonTrace_line (f : X ⟶ X) :
    endScalar k (ribbonTrace (twist (1 : mulAbelianCocycles₃ G kˣ)) f) = lineScalar f := by
  rw [ribbonTrace_twist, endScalar_smul_id k (id_unit_ne_zero _), Matrix.trace,
    Fintype.sum_unique]
  rfl

/-- A line has dimension `1`. -/
theorem ribbonScalarDim_line :
    ribbonScalarDim k (twist (1 : mulAbelianCocycles₃ G kˣ)) X = 1 :=
  (endScalar_ribbonTrace_line (𝟙 X)).trans (lineScalar_id X)

end Trivial

end TensorCat.VecG

namespace CraneYetter

open TensorCat TensorCat.VecG PreAbstractSimplicialComplex fifteenJ

attribute [local instance] uniqueLineTensor

/- The state sum takes the left dual of a right dual to be the object itself. -/
attribute [local instance high] hasLeftDualRightDual

section Network

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]
  {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ :
    VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))}
  [Unique X₀₃₄.ι] [Unique X₀₂₃.ι] [Unique X₀₁₂.ι] [Unique X₀₁₃.ι] [Unique X₁₂₃.ι]
  [Unique X₀₁₄.ι] [Unique X₁₃₄.ι] [Unique X₁₂₄.ι] [Unique X₂₃₄.ι] [Unique X₀₂₄.ι]

/-- The scalar of the closed network of lines is the product of those of its five morphisms. -/
theorem lineScalar_network (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃) (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄)
    (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄) (d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ)
    (d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ) :
    endScalar k (network (twist (1 : mulAbelianCocycles₃ G kˣ)) u₄ u₂ u₀ d₃ d₁) =
      lineScalar u₄ * lineScalar u₂ * lineScalar u₀ *
        lineScalar (X := X₀₁₄ ⊗ X₁₂₄) (Y := X₀₁₂ ⊗ X₀₂₄) (ᘁd₃) *
        lineScalar (X := X₀₂₄ ⊗ X₂₃₄) (Y := X₀₂₃ ⊗ X₀₃₄) (ᘁd₁) := by
  have key : ∀ (e₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) (e₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄),
      endScalar k (ribbonTrace (twist (1 : mulAbelianCocycles₃ G kˣ))
        ((α_ X₀₁₂ X₀₂₃ X₀₃₄).inv ≫ u₄ ▷ X₀₃₄ ≫ (α_ X₀₁₃ X₁₂₃ X₀₃₄).hom ≫
          X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).hom ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).inv ≫ u₂ ▷ X₁₂₃ ≫
          (α_ X₀₁₄ X₁₃₄ X₁₂₃).hom ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).inv ≫ X₀₁₄ ◁ u₀ ≫
          (α_ X₀₁₄ X₁₂₄ X₂₃₄).inv ≫ e₃ ▷ X₂₃₄ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).hom ≫ X₀₁₂ ◁ e₁)) =
        lineScalar u₄ * lineScalar u₂ * lineScalar u₀ * lineScalar e₃ * lineScalar e₁ := by
    intro e₃ e₁
    rw [endScalar_ribbonTrace_line]
    simp only [lineScalar_comp, lineScalar_whiskerLeft, lineScalar_whiskerRight,
      lineScalar_associator_hom, lineScalar_associator_inv, lineScalar_braiding_hom,
      lineScalar_braiding_inv, one_mul]
    ring
  exact key (ᘁd₃) (ᘁd₁)

/-- The scalar of the mirror image of the closed network of lines is the product of those of
its five morphisms. -/
theorem lineScalar_networkMirror (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
    (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄) (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ)
    (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ) (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ) :
    endScalar k (networkMirror (twist (1 : mulAbelianCocycles₃ G kˣ)) u₁ u₃ d₀ d₂ d₄) =
      lineScalar u₁ * lineScalar u₃ *
        lineScalar (X := X₁₂₄ ⊗ X₂₃₄) (Y := X₁₂₃ ⊗ X₁₃₄) (ᘁd₀) *
        lineScalar (X := X₀₁₄ ⊗ X₁₃₄) (Y := X₀₁₃ ⊗ X₀₃₄) (ᘁd₂) *
        lineScalar (X := X₀₁₃ ⊗ X₁₂₃) (Y := X₀₁₂ ⊗ X₀₂₃) (ᘁd₄) := by
  have key : ∀ (e₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) (e₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄)
      (e₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃),
      endScalar k (ribbonTrace (twist (1 : mulAbelianCocycles₃ G kˣ))
        (X₀₁₂ ◁ u₁ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).inv ≫ u₃ ▷ X₂₃₄ ≫ (α_ X₀₁₄ X₁₂₄ X₂₃₄).hom ≫
          X₀₁₄ ◁ e₀ ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).hom ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).inv ≫
          e₂ ▷ X₁₂₃ ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).hom ≫ X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).inv ≫
          (α_ X₀₁₃ X₁₂₃ X₀₃₄).inv ≫ e₄ ▷ X₀₃₄ ≫ (α_ X₀₁₂ X₀₂₃ X₀₃₄).hom)) =
        lineScalar u₁ * lineScalar u₃ * lineScalar e₀ * lineScalar e₂ * lineScalar e₄ := by
    intro e₀ e₂ e₄
    rw [endScalar_ribbonTrace_line]
    simp only [lineScalar_comp, lineScalar_whiskerLeft, lineScalar_whiskerRight,
      lineScalar_associator_hom, lineScalar_associator_inv, lineScalar_braiding_hom,
      lineScalar_braiding_inv, one_mul, mul_one]
    ring
  rw [networkMirror_eq _ (isRibbon_twist _)]
  exact key (ᘁd₀) (ᘁd₂) (ᘁd₄)

end Network

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {L : Type*}
  (S : L → VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))) [∀ a, Unique (S a).ι]
  {ι : L → L → L → Type*} (B : ∀ a b c : L, Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K L ι)

omit [∀ a, Unique (S a).ι] in
/-- The space of morphisms between two lines has a basis of at most one member. -/
theorem subsingleton_index_line {X Y : VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))}
    [Unique X.ι] [Unique Y.ι] {κ : Type*} (b : Basis κ k (X ⟶ Y)) : Subsingleton κ := by
  refine ⟨fun i j => ?_⟩
  by_contra hij
  have heq : lineScalar (b j) • b i = lineScalar (b i) • b j := hom_ext_lineScalar (by
    unfold lineScalar
    rw [mat_smul, mat_smul]
    exact mul_comm _ _)
  have h := congrArg (fun f => b.repr f i) heq
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hij, smul_eq_mul, mul_one, mul_zero] at h
  exact b.ne_zero j (hom_ext_lineScalar h)

include B in
/-- A basis vector of a coupling space of lines is an isomorphism. -/
theorem isIso_basis_line (a b d : L) (i : ι a b d) : IsIso (B a b d i) :=
  isIso_of_lineScalar_ne_zero fun h => (B a b d).ne_zero i (hom_ext_lineScalar h)

/-- The inward dumbbell followed by the left mate of the outward dumbbell has scalar `1`. -/
theorem lineScalar_inward_mul_outward (τ : K.OrdTetrahedron) :
    lineScalar (inward k S B c τ) *
        lineScalar (X := S (c.face τ.face2) ⊗ S (c.face τ.face0))
          (Y := S (c.face τ.face3) ⊗ S (c.face τ.face1)) (ᘁ(outward k S B c τ)) =
      1 := by
  have := fun a b d => subsingleton_index_line (B a b d)
  rw [← lineScalar_comp, inward_comp_outward k S B c (isIso_basis_line S B) τ, lineScalar_id]

/-- The scalar of the inward dumbbell of a tetrahedron, a unit of the field. -/
noncomputable def lineRatio (τ : K.OrdTetrahedron) : kˣ :=
  Units.mk0 (lineScalar (inward k S B c τ))
    (left_ne_zero_of_mul_eq_one (lineScalar_inward_mul_outward S B c τ))

/-- The scalar of the left mate of the outward dumbbell is the inverse ratio. -/
theorem lineScalar_outward (τ : K.OrdTetrahedron) :
    lineScalar (X := S (c.face τ.face2) ⊗ S (c.face τ.face0))
        (Y := S (c.face τ.face3) ⊗ S (c.face τ.face1)) (ᘁ(outward k S B c τ)) =
      (((lineRatio S B c τ)⁻¹ : kˣ) : k) := by
  rw [Units.val_inv_eq_inv_val]
  exact eq_inv_of_mul_eq_one_right (lineScalar_inward_mul_outward S B c τ)

open Classical in
/-- The symbol of a 4-simplex is the alternating product of the scalars of its dumbbells. -/
theorem symbol_vecGTrivial (ξ : K.OrdFourSimplex) (positive : Prop) :
    fifteenJ.symbol k (twist (1 : mulAbelianCocycles₃ G kˣ)) S B c ξ positive =
      ((if positive then
          lineRatio S B c ξ.face4 * lineRatio S B c ξ.face2 * lineRatio S B c ξ.face0 *
            (lineRatio S B c ξ.face3)⁻¹ * (lineRatio S B c ξ.face1)⁻¹
        else (lineRatio S B c ξ.face4 * lineRatio S B c ξ.face2 * lineRatio S B c ξ.face0 *
            (lineRatio S B c ξ.face3)⁻¹ * (lineRatio S B c ξ.face1)⁻¹)⁻¹ : kˣ) : k) := by
  unfold fifteenJ.symbol
  split_ifs with h
  · refine (lineScalar_network _ _ _ _ _).trans ?_
    have h3 := lineScalar_outward S B c ξ.face3
    have h1 := lineScalar_outward S B c ξ.face1
    refine (congrArg₂ (· * ·) (congrArg (_ * ·) h3) h1).trans ?_
    change (lineRatio S B c ξ.face4 : k) * (lineRatio S B c ξ.face2 : k) *
      (lineRatio S B c ξ.face0 : k) * _ * _ = _
    push_cast
    ring
  · refine (lineScalar_networkMirror _ _ _ _ _).trans ?_
    have h0 := lineScalar_outward S B c ξ.face0
    have h2 := lineScalar_outward S B c ξ.face2
    have h4 := lineScalar_outward S B c ξ.face4
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (_ * ·) h0) h2) h4).trans ?_
    change (lineRatio S B c ξ.face1 : k) * (lineRatio S B c ξ.face3 : k) * _ * _ * _ = _
    push_cast
    simp only [mul_inv, inv_inv]
    ring

/-- Over an oriented triangulation the symbols of the trivially braided lines multiply to
`1`. -/
theorem finprod_fifteenJ_vecGTrivial [Finite G] {X : Type*} [TopologicalSpace X]
    {T : TriangulationB X} (oT : T.Orientation 4)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex L ι) :
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      fifteenJ k (twist (1 : mulAbelianCocycles₃ G kˣ)) S B oT c ξ = 1 := by
  classical
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  have hF : IsFusion k (VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))) := inferInstance
  simp_rw [fifteenJ_eq_symbol S B (isRibbon_twist _) oT c, symbol_vecGTrivial S B c]
  have h := congrArg (Units.coeHom k) (finprod_dumbbell_eq_one oT
    {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun _ => Iff.rfl)
    (lineRatio S B c))
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h
  refine Eq.trans (finprod_congr fun ξ => ?_) h
  simp only [Units.coeHom_apply, Set.mem_ofPred]

include B in
/-- A coupling space of lines has a basis vector exactly when the degrees multiply to the
degree of the target. -/
theorem nonempty_index_line_iff (a b d : L) :
    Nonempty (ι a b d) ↔
      (S a).deg default * (S b).deg default = (S d).deg default := by
  constructor
  · rintro ⟨i⟩
    by_contra hne
    exact (B a b d).ne_zero i (hom_ext fun p q => by
      rw [mat_zero, Matrix.zero_apply, Subsingleton.elim q default]
      refine mat_eq_zero _ ?_
      rw [tensor_deg, Subsingleton.elim p.1 default, Subsingleton.elim p.2 default]
      exact hne)
  · intro hdeg
    let e : (S a ⊗ S b).ι ≃ (S d).ι := Equiv.ofUnique _ _
    have he : Obj.DegPreserving (S a ⊗ S b) (S d) e := fun p => by
      rw [tensor_deg, Subsingleton.elim (e p) default, Subsingleton.elim p.1 default,
        Subsingleton.elim p.2 default, hdeg]
    have : Nontrivial (S a ⊗ S b ⟶ S d) := ⟨⟨mono e he fun _ => 1, 0, fun h => by
      have h' := congrArg (fun f => mat f default default) h
      simp only [mat_mono_apply, mat_zero, Matrix.zero_apply] at h'
      rw [if_pos (Subsingleton.elim _ _)] at h'
      exact one_ne_zero h'⟩⟩
    exact (B a b d).index_nonempty

end CraneYetter

namespace CraneYetter

open TensorCat TensorCat.VecG PreAbstractSimplicialComplex

attribute [local instance] uniqueLineTensor

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

/-- A simple object is a line. -/
theorem nonempty_unique_of_simple {X : VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))}
    (hX : Simple X) : Nonempty (Unique X.ι) := by
  obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
  refine ⟨{ default := i, uniq := fun j => ?_ }⟩
  by_contra hne
  have h0 : proj X j = 0 := (cancel_epi (incl X i)).1 (by
    rw [incl_proj_of_ne X (Ne.symm hne), Limits.comp_zero])
  have h1 := incl_proj X j
  rw [h0, Limits.comp_zero] at h1
  exact id_single_ne_zero (X.deg j) h1.symm

/-- A line isomorphic to the one-dimensional object of degree `g` has degree `g`. -/
theorem deg_eq_of_iso_single {X : VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))}
    [Unique X.ι] {g : G} (e : X ≅ single k _ g) : X.deg default = g := by
  refine deg_eq_of_mat_ne_zero e.hom (i := default) (j := PUnit.unit) fun h0 => ?_
  have h1 := congrArg lineScalar e.hom_inv_id
  rw [lineScalar_comp, lineScalar_id] at h1
  refine one_ne_zero (h1.symm.trans ?_)
  rw [show lineScalar e.hom = 0 from h0, zero_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M}

/-- **The state sum of graded vector spaces with the trivial braiding.** Every state sum of a
triangulation is the order of the group to the power `n₀ - n₁` times the number of the
2-cocycles on the triangles with values in the group. -/
theorem IsStateSum.eq_natCard_cocycle_vecGTrivial [Finite G] {z : k}
    (h : IsStateSum k (twist (1 : mulAbelianCocycles₃ G kˣ)) M o T z) :
    z = (Nat.card G : k) ^
        ((Set.ncard {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} : ℤ) -
          (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
      (Nat.card {f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G //
        ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
          f τ.face0 * f τ.face2 = f τ.face1 * f τ.face3} : k) := by
  classical
  obtain ⟨S, B, oT, -, hS, -, -, -, hN, -, rfl⟩ := h
  have hL : ∀ a, Nonempty (Unique (S a).ι) := fun a => nonempty_unique_of_simple (hS a).choose
  let _ : ∀ a, Unique (S a).ι := fun a => (hL a).some
  have hdim : ∀ a, ribbonScalarDim k (twist (1 : mulAbelianCocycles₃ G kˣ)) (S a) = 1 :=
    fun a => ribbonScalarDim_line
  let e := (simpleClassEquiv k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))).symm
  have hdeg : ∀ a, (S a).deg default = e a := by
    intro a
    obtain ⟨i⟩ := SimpleClass.nonempty_iso_out_of_mk_eq hS a
    obtain ⟨j⟩ := nonempty_out_simpleClassEquiv_iso k
      (toCocycle (1 : mulAbelianCocycles₃ G kˣ)) (e a)
    exact deg_eq_of_iso_single (i ≪≫ eqToIso (congrArg SimpleClass.out
      (e.symm_apply_apply a).symm) ≪≫ j :)
  have := Finite.of_equiv _ e.symm
  have := fun a b d => subsingleton_index_line (B a b d)
  have hN' : (∑ᶠ a, ribbonScalarDim k (twist (1 : mulAbelianCocycles₃ G kˣ)) (S a) ^ 2) =
      (Nat.card G : k) := by
    have := Fintype.ofFinite (SimpleClass (VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))))
    rw [finsum_eq_sum_of_fintype]
    simp only [hdim, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
  suffices hc : Nonempty (Colouring T.complex.toPreAbstractSimplicialComplex
      (SimpleClass (VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))))
      (fun a b d => Fin (finrank k (S a ⊗ S b ⟶ S d))) ≃
      {f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G //
        ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
          f τ.face0 * f τ.face2 = f τ.face1 * f τ.face3}) by
    obtain ⟨ec⟩ := hc
    have := Finite.of_equiv _ ec.symm
    let _ := Fintype.ofFinite (Colouring T.complex.toPreAbstractSimplicialComplex
      (SimpleClass (VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ))))
      (fun a b d => Fin (finrank k (S a ⊗ S b ⟶ S d))))
    unfold IsStateSum.stateSum
    rw [hN']
    simp only [hdim, inv_one, finprod_one, mul_one, finprod_fifteenJ_vecGTrivial S B oT]
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_congr ec, nsmul_eq_mul, mul_comm]
  refine ⟨(Equiv.ofBijective (fun c => ⟨fun σ => e (c.face σ), fun τ => ?_⟩)
    ⟨fun c c' hcc => ?_, fun f => ?_⟩)⟩
  · change e _ * e _ = e _ * e _
    rw [← hdeg, ← hdeg, ← hdeg, ← hdeg]
    exact ((nonempty_index_line_iff S B _ _ _).1 ⟨c.plus τ⟩).trans
      ((nonempty_index_line_iff S B _ _ _).1 ⟨c.minus τ⟩).symm
  · obtain ⟨f₁, t₁, p₁, m₁⟩ := c
    obtain ⟨f₂, t₂, p₂, m₂⟩ := c'
    obtain rfl : f₁ = f₂ := funext fun σ => e.injective (congrFun (congrArg Subtype.val hcc) σ)
    obtain rfl : t₁ = t₂ := funext fun τ => e.injective (by
      rw [← hdeg, ← hdeg, ← (nonempty_index_line_iff S B _ _ _).1 ⟨p₁ τ⟩,
        ← (nonempty_index_line_iff S B _ _ _).1 ⟨p₂ τ⟩])
    congr <;> funext τ <;> exact Subsingleton.elim _ _
  · let t := fun τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      e.symm (f.1 τ.face0 * f.1 τ.face2)
    have hp : ∀ τ, Nonempty (Fin (finrank k
        (S (e.symm (f.1 τ.face0)) ⊗ S (e.symm (f.1 τ.face2)) ⟶ S (t τ)))) := fun τ =>
      (nonempty_index_line_iff S B _ _ _).2 (by
        simp only [hdeg, t, Equiv.apply_symm_apply])
    have hm : ∀ τ, Nonempty (Fin (finrank k
        (S (e.symm (f.1 τ.face1)) ⊗ S (e.symm (f.1 τ.face3)) ⟶ S (t τ)))) := fun τ =>
      (nonempty_index_line_iff S B _ _ _).2 (by
        simp only [hdeg, t, Equiv.apply_symm_apply, f.2 τ])
    exact ⟨⟨fun σ => e.symm (f.1 σ), t, fun τ => (hp τ).some, fun τ => (hm τ).some⟩,
      Subtype.ext (funext fun σ => e.apply_symm_apply _)⟩

end CraneYetter
