/-
Points of the relative representation variety and of the relative character variety.
-/
import Canon.Skein.CharacterVariety.Relative

/-!
# Points of the relative character variety

The points of `R_SL₂(Σ)` with values in a `k`-algebra are the representations of the fundamental
groupoid that are trivial on the paths inside the arcs, and the points of the gauge group act on
them by a change of gauge.

## Main results

* `ComplementaryLemmas.RelativeCharacter.pointMatrix_representationPoint`: the point of a representation.
* `ComplementaryLemmas.RelativeCharacter.pointMatrix_gaugeChange`: the action of the gauge group.
* `ComplementaryLemmas.RelativeCharacter.gaugeChange_apply_of_mem`: coinvariant functions do not change.
-/

noncomputable section

open Set unitInterval CategoryTheory MvPolynomial Matrix.SpecialLinearGroup
open scoped MatrixGroups TensorProduct

namespace ComplementaryLemmas.RelativeCharacter

/-- The value of a functor to a group. -/
def groupValue {C G : Type*} [Category C] [Group G] (ρ : C ⥤ SingleObj G) {x y : C} (f : x ⟶ y) :
    G :=
  ρ.map f

section GroupValue

variable {C G : Type*} [Category C] [Group G] (ρ : C ⥤ SingleObj G)

theorem groupValue_id (x : C) : groupValue ρ (𝟙 x) = 1 :=
  ρ.map_id x

theorem groupValue_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    groupValue ρ (f ≫ g) = groupValue ρ g * groupValue ρ f :=
  ρ.map_comp f g

theorem groupValue_inv {C : Type*} [Groupoid C] (ρ : C ⥤ SingleObj G) {x y : C} (f : x ⟶ y) :
    groupValue ρ (Groupoid.inv f) = (groupValue ρ f)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← groupValue_comp, Groupoid.comp_inv, groupValue_id]

end GroupValue

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} {k T : Type*} [Field k] [CommRing T] [Algebra k T]

/-- The matrix `φ(M(α))` for a point `φ` of `R_SL₂(Σ)` with values in a `k`-algebra. -/
def pointMatrix (φ : S.RepresentationCoordinateRing k →ₐ[k] T) {x y : FundamentalGroupoid F}
    (f : x ⟶ y) : SL(2, T) :=
  ⟨_, S.det_map_representationCoordinateRing φ ⟨x, y, f⟩⟩

theorem pointMatrix_comp (φ : S.RepresentationCoordinateRing k →ₐ[k] T)
    {x y z : FundamentalGroupoid F} (f : x ⟶ y) (g : y ⟶ z) :
    pointMatrix φ (f ≫ g) = pointMatrix φ g * pointMatrix φ f :=
  Subtype.ext (S.map_representationCoordinateRing_comp φ f g)

/-- The representation of the fundamental groupoid that belongs to a point of `R_SL₂(Σ)` with values
in a `k`-algebra: `α ↦ φ(M(α))`. -/
def pointRepresentation (φ : S.RepresentationCoordinateRing k →ₐ[k] T) :
    FundamentalGroupoid F ⥤ SingleObj SL(2, T) where
  obj _ := SingleObj.star _
  map f := pointMatrix φ f
  map_id x := by
    have h := pointMatrix_comp φ (𝟙 x) (𝟙 x)
    rw [Category.comp_id] at h
    change pointMatrix φ (𝟙 x) = 1
    exact left_eq_mul.1 h
  map_comp f g := pointMatrix_comp φ f g

/-- The point of `R_SL₂(Σ)` with values in a `k`-algebra that belongs to a representation of the
fundamental groupoid. -/
def representationPoint (ρ : FundamentalGroupoid F ⥤ SingleObj SL(2, T))
    (hρ : ∀ (x y : F) (p : Path x y), (∀ t, p t ∈ ⋃ a, range (S.edge a)) →
      groupValue ρ (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) = 1) :
    S.RepresentationCoordinateRing k →ₐ[k] T :=
  have h : ∀ α : Σ x y : FundamentalGroupoid F, x ⟶ y, (coordMatrix _ k α).map
      (aeval fun x : (Σ x y : FundamentalGroupoid F, x ⟶ y) × Fin 2 × Fin 2 =>
        groupValue ρ x.1.2.2 x.2.1 x.2.2) = groupValue ρ α.2.2 := fun α => by
    ext i j
    simp only [coordMatrix, Matrix.map_apply, Matrix.of_apply, aeval_X]
  Ideal.Quotient.liftₐ _ (aeval fun x => groupValue ρ x.1.2.2 x.2.1 x.2.2) <|
    S.map_eq_zero_of_mem_representationIdeal _
      (fun α => by rw [h]; exact (groupValue ρ α.2.2).det_coe)
      (fun x y z f g => by rw [h, h, h, groupValue_comp, Matrix.SpecialLinearGroup.coe_mul])
      fun x y p hp => by rw [h, hρ x y p hp, Matrix.SpecialLinearGroup.coe_one]

theorem pointMatrix_representationPoint (ρ : FundamentalGroupoid F ⥤ SingleObj SL(2, T))
    (hρ : ∀ (x y : F) (p : Path x y), (∀ t, p t ∈ ⋃ a, range (S.edge a)) →
      groupValue ρ (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) = 1)
    {x y : FundamentalGroupoid F} (f : x ⟶ y) :
    pointMatrix (representationPoint (k := k) ρ hρ) f = groupValue ρ f :=
  Subtype.ext (Matrix.ext fun _ _ => aeval_X _ _)

/-- The point of the gauge group `G` with values in a `k`-algebra that belongs to a map to `SL₂`. -/
def gaugePoint (g : F → SL(2, T)) (hg : ∀ a t, g (S.edge a t) = 1) :
    S.GaugeCoordinateRing k →ₐ[k] T :=
  have h : ∀ v, (coordMatrix F k v).map (aeval fun x : F × Fin 2 × Fin 2 => g x.1 x.2.1 x.2.2) =
      g v := fun v => by
    ext i j
    simp only [coordMatrix, Matrix.map_apply, Matrix.of_apply, aeval_X]
  Ideal.Quotient.liftₐ _ (aeval fun x => g x.1 x.2.1 x.2.2) <|
    S.map_eq_zero_of_mem_gaugeIdeal _ (fun v => by rw [h]; exact (g v).det_coe)
      fun a t => by rw [h, hg, Matrix.SpecialLinearGroup.coe_one]

/-- The action of the points of the gauge group on those of `R_SL₂(Σ)`. -/
def gaugeChange (g : F → SL(2, T)) (hg : ∀ a t, g (S.edge a t) = 1)
    (φ : S.RepresentationCoordinateRing k →ₐ[k] T) : S.RepresentationCoordinateRing k →ₐ[k] T :=
  (Algebra.TensorProduct.lift (gaugePoint g hg) φ fun _ _ => .all _ _).comp
    (S.representationCoaction k)

/-- `∆_L(M(α)) = M(t(α)) M(α) M(s(α))⁻¹`, after an algebra map. -/
theorem mapMatrix_gaugeCoaction {B : Type*} [CommRing B] [Algebra k B]
    (L : S.GaugeCoordinateRing k →ₐ[k] B) (R : S.RepresentationCoordinateRing k →ₐ[k] B)
    (Λ : B →ₐ[k] T) (α : Σ x y : FundamentalGroupoid F, x ⟶ y) :
    Λ.mapMatrix ((coordMatrix _ k α).map ((aeval (Sum.elim
      (fun v => L (Ideal.Quotient.mk _ (X v))) fun α => R (Ideal.Quotient.mk _ (X α)))).comp
        (FundamentalGroupoid.gaugeCoaction F k))) =
      (coordMatrix F k α.2.1.as).map ((Λ.comp L).comp (Ideal.Quotient.mkₐ k (S.gaugeIdeal k))) *
        (coordMatrix _ k α).map
          ((Λ.comp R).comp (Ideal.Quotient.mkₐ k (S.representationIdeal k))) *
        ((coordMatrix F k α.1.as).map
          ((Λ.comp L).comp (Ideal.Quotient.mkₐ k (S.gaugeIdeal k)))).adjugate := by
  rw [S.map_gaugeCoaction, map_mul, map_mul, AlgHom.map_adjugate]
  rfl

/-- The gauge transformation `g` takes the matrix of a path from `x` to `y` to
`g(y) φ(M(α)) g(x)⁻¹`. -/
theorem pointMatrix_gaugeChange (g : F → SL(2, T)) (hg : ∀ a t, g (S.edge a t) = 1)
    (φ : S.RepresentationCoordinateRing k →ₐ[k] T) {x y : FundamentalGroupoid F} (f : x ⟶ y) :
    pointMatrix (gaugeChange g hg φ) f = g y.as * pointMatrix φ f * (g x.as)⁻¹ := by
  have hL : ∀ v, (coordMatrix F k v).map
      ((gaugePoint g hg).comp (Ideal.Quotient.mkₐ k (S.gaugeIdeal k))) = g v := fun v => by
    ext i j
    exact aeval_X _ _
  have h := mapMatrix_gaugeCoaction (S := S) (k := k)
    (B := S.GaugeCoordinateRing k ⊗[k] S.RepresentationCoordinateRing k)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.lift (gaugePoint g hg) φ fun _ _ => .all _ _) ⟨x, y, f⟩
  have hR : (Algebra.TensorProduct.lift (gaugePoint g hg) φ fun _ _ => .all _ _).comp
      Algebra.TensorProduct.includeRight = φ :=
    Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => .all _ _
  rw [Algebra.TensorProduct.lift_comp_includeLeft, hR, hL, hL] at h
  exact Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)

/-- The matrix `L(M(v))` for a point `L` of the gauge group with values in a `k`-algebra. -/
def gaugeMatrix (L : S.GaugeCoordinateRing k →ₐ[k] T) (v : F) : SL(2, T) :=
  ⟨_, S.det_map_gaugeCoordinateRing L v⟩

/-- The points of the gauge group are trivial on the arcs. -/
theorem gaugeMatrix_edge (L : S.GaugeCoordinateRing k →ₐ[k] T) (a : S.Edge) (t : I) :
    gaugeMatrix L (S.edge a t) = 1 := by
  ext i j
  have h : Ideal.Quotient.mk (S.gaugeIdeal k) (coordMatrix F k (S.edge a t) i j) =
      Ideal.Quotient.mk _ ((1 : Matrix (Fin 2) (Fin 2) _) i j) :=
    Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨a, t, i, j, rfl⟩))
  refine (congrArg L h).trans ?_
  rw [Matrix.one_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
  split_ifs
  exacts [map_one L, map_zero L]

/-- `∆_L(M(α)) = M(t(α)) M(α) M(s(α))⁻¹`. -/
theorem pointMatrix_representationCoaction {x y : FundamentalGroupoid F} (f : x ⟶ y) :
    pointMatrix (S.representationCoaction k) f =
      gaugeMatrix (T := S.GaugeCoordinateRing k ⊗[k] S.RepresentationCoordinateRing k)
          Algebra.TensorProduct.includeLeft y.as *
        pointMatrix Algebra.TensorProduct.includeRight f *
        (gaugeMatrix Algebra.TensorProduct.includeLeft x.as)⁻¹ := by
  have h := S.map_gaugeCoaction (k := k)
    (T := S.GaugeCoordinateRing k ⊗[k] S.RepresentationCoordinateRing k)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight ⟨x, y, f⟩
  exact Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)

/-- A point of `R_SL₂(Σ)` is determined by its matrices. -/
theorem algHom_eq {φ φ' : S.RepresentationCoordinateRing k →ₐ[k] T}
    (h : ∀ {x y : FundamentalGroupoid F} (f : x ⟶ y), pointMatrix φ f = pointMatrix φ' f) :
    φ = φ' := by
  refine Ideal.Quotient.algHom_ext _ (algHom_ext ?_)
  rintro ⟨⟨x, y, f⟩, i, j⟩
  exact congrFun (congrFun (congrArg Subtype.val (h f)) i) j

/-- The trace function of a loop does not see a change of gauge. -/
theorem trace_map_gaugeCoaction (L : S.GaugeCoordinateRing k →ₐ[k] T)
    (R : S.RepresentationCoordinateRing k →ₐ[k] T) {x : FundamentalGroupoid F} (f : x ⟶ x) :
    ((coordMatrix _ k ⟨x, x, f⟩).map ((aeval (Sum.elim (fun v => L (Ideal.Quotient.mk _ (X v)))
      fun α => R (Ideal.Quotient.mk _ (X α)))).comp
        (FundamentalGroupoid.gaugeCoaction F k))).trace =
      ((coordMatrix _ k ⟨x, x, f⟩).map
        (R.comp (Ideal.Quotient.mkₐ k (S.representationIdeal k)))).trace := by
  rw [S.map_gaugeCoaction, Matrix.trace_mul_cycle, Matrix.adjugate_mul,
    S.det_map_gaugeCoordinateRing, one_smul, Matrix.one_mul]

/-- Coinvariant functions have the same values at equivalent points. -/
theorem gaugeChange_apply_of_mem (g : F → SL(2, T)) (hg : ∀ a t, g (S.edge a t) = 1)
    (φ : S.RepresentationCoordinateRing k →ₐ[k] T) {f : S.RepresentationCoordinateRing k}
    (hf : f ∈ characterCoordinateRing k S) : gaugeChange g hg φ f = φ f := by
  have h : S.representationCoaction k f = Algebra.TensorProduct.includeRight f := hf
  rw [gaugeChange, AlgHom.comp_apply, h, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end ComplementaryLemmas.RelativeCharacter
